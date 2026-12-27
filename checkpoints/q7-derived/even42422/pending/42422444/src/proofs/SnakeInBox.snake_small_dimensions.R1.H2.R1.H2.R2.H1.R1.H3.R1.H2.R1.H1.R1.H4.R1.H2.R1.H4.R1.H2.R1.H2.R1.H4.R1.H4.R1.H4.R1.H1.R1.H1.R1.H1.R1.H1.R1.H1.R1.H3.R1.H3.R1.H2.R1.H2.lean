import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s39535 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195163) (lf 114360618450986) (lf 155653)) (node (lf 1351717) (lf 1106006) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 125351037157428) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 55531981545509) (lf 128651317035094) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 95118293049477) (lf 3408201) (lf 7010456383720266088468) (lf 95118293049477)) (node (lf 11068262641749675245580) (lf 1008892084880834588) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 15906513037) (lf 1117009263874179126) (lf 15906513037) (lf 15906513037)) (node (lf 136355080093896) (lf 16845668388) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 117108525670533) (lf 3539321) (lf 855785095410728998) (lf 117108525670533)) (node (lf 1387172460461703188) (lf 94566456131628) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 102762974726248130400632900) (lf 125356808634426) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007251) (lf 1130514567882424352) (lf 2007251) (lf 2007251))) (node (node (lf 103914386137229) (lf 128651921014836) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691389089) (lf 9150593961442522431532) (lf 106115691389089) (lf 106115691389089)) (node (lf 6241869909) (lf 9150593976835685220424) (lf 6241869909) (lf 6241869909)) (node (lf 893021) (lf 111060607123476) (lf 893021) (lf 893021)))) (node (node (node (lf 1204363) (lf 3408169) (lf 15973417070) (lf 1204363)) (node (lf 1368103) (lf 1117012563684425818) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 123153758814260) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108474179749) (lf 9150639022727563657306) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1433735) (lf 3539285) (lf 828759098526138390) (lf 1433735)) (node (lf 8707709974640019669132) (lf 8043618171436002656284) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731147) (lf 1026943867054456886) (lf 7449731147) (lf 7449731147)) (node (lf 131407411765419) (lf 16845946950) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14563942549) (lf 9060401163) (lf 972878686393663536) (lf 14563942549)) (node (lf 11585104751532957909034) (lf 8043618180232095678508) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 5973401623) (lf 8043735284817523802176) (lf 5973401623) (lf 5973401623)) (node (lf 958549) (lf 1130534359494672422) (lf 958549) (lf 958549))) (node (node (lf 253975) (lf 125351036895243) (lf 253975) (lf 253975)) (node (lf 9445602263833815416992) (lf 105557411676212) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6510305367) (lf 1035944469373567060) (lf 6510305367) (lf 6510305367)) (node (lf 9445858999802391134396) (lf 114359276273686) (lf 9445858999802391134396) (lf 9445858999802391134396)))) (node (node (node (lf 13221601413) (lf 3391797) (lf 127556637229126) (lf 13221601413)) (node (lf 1333122667527847972) (lf 15301959780) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 128107668906181) (lf 102260353220662) (lf 128107668906181) (lf 128107668906181)) (node (lf 135805726957799) (lf 136354475212896) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 11879587985) (lf 3457381) (lf 6272631660065350516762) (lf 11879587985)) (node (lf 16040468655) (lf 10469687324) (lf 16040468655) (lf 16040468655)) (node (lf 1513262256791076880) (lf 1032246) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 15906676909) (lf 1103478675124649996) (lf 15906676909) (lf 15906676909))) (node (node (lf 120407194837147) (lf 1053928084040663068) (lf 1071965575314260038) (lf 120407194837147)) (node (lf 12685107357) (lf 900814489246040108) (lf 12685107357) (lf 12685107357)) (node (lf 66526963769417) (lf 1008911878103760960) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130791) (lf 127555697860712) (lf 16712130791) (lf 16712130791))) (node (node (lf 10625756967207516209168) (lf 954868679756480523) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15235375299) (lf 12482723892) (lf 15235375299) (lf 15235375299)) (node (lf 123709890961617) (lf 8634103163766457532500) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293443) (lf 96767761055776) (lf 3293443) (lf 3293443)))) (node (node (node (lf 614411) (lf 3309887) (lf 6272586616372495335436) (lf 614411)) (node (lf 129205167022243) (lf 1032203) (lf 129205167022243) (lf 129205167022243)) (node (lf 14698504387) (lf 954873077803057206) (lf 14698504387) (lf 14698504387)) (node (lf 57731273498697) (lf 1117021358905032810) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 12013756563) (lf 3309935) (lf 8781623044573571514400) (lf 12013756563)) (node (lf 105564995961004) (lf 128653330300956) (lf 105564995961004) (lf 105564995961004)) (node (lf 102157552558725185994768402) (lf 116560715481146) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 131407076245678) (lf 1130493676758532122) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 51129237069845) (lf 11543863340) (lf 51129237069845) (lf 51129237069845)) (node (lf 106115691405487) (lf 1008900880974135340) (lf 106115691405487) (lf 106115691405487)) (node (lf 6241869899) (lf 116561655005256) (lf 6241869899) (lf 6241869899)) (node (lf 136904835801273) (lf 93467883945996) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8265006124671624773776) (lf 1008922874092453972) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14295834821) (lf 1026930672914726964) (lf 14295834821) (lf 14295834821)) (node (lf 7181492323) (lf 1117012562409111638) (lf 7181492323) (lf 7181492323)) (node (lf 3211535) (lf 127554355527716) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548883) (lf 3375389) (lf 108863462883376) (lf 548883)) (node (lf 6778363941) (lf 8456421387) (lf 6778363941) (lf 6778363941)) (node (lf 127007083520195) (lf 8456421428) (lf 127007083520195) (lf 127007083520195)) (node (lf 59930162274341) (lf 8412724223781565628506) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 6346382602072256233604) (lf 3244363) (lf 8560036929110215540756) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 837755296490635292) (lf 97318390292645) (lf 97318390292645)) (node (lf 990906280788394124) (lf 125351037157430) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 61030211084331) (lf 16845717546) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 47832447049751) (lf 3391869) (lf 8560145025396877279270) (lf 47832447049751)) (node (lf 34638307581975) (lf 954857684640120876) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726248130400518164) (lf 1035930177333149754) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023635) (lf 792723702625468452) (lf 2023635) (lf 2023635))) (node (node (lf 8117414157133615939724) (lf 425995) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557171377) (lf 125355869110316) (lf 106115557171377) (lf 106115557171377)) (node (lf 6241820701) (lf 9150611991234194735176) (lf 6241820701) (lf 6241820701)) (node (lf 2056413) (lf 130851816718356) (lf 2056413) (lf 2056413)))) (node (node (node (lf 1597587) (lf 3162411) (lf 114361960628286) (lf 1597587)) (node (lf 56628540203047) (lf 1053965467167572064) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333745221) (lf 1117018059967332404) (lf 57730333745221) (lf 57730333745221)) (node (lf 9003074083391570215076) (lf 1117012562812010586) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1695919) (lf 3391835) (lf 855785094336987158) (lf 1695919)) (node (lf 3288719399) (lf 7822284264148849655836) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 1117015860944044086) (lf 14027448523) (lf 14027448523)) (node (lf 9224444023324234301610) (lf 16846028880) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118757994446996) (lf 85765531074567) (lf 7969849220534656024624) (lf 118757994446996)) (node (lf 94905178124557991190806554) (lf 102266124582956) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 5839052823) (lf 954868682575216704) (lf 5839052823) (lf 5839052823)) (node (lf 2007253) (lf 1130514568553513002) (lf 2007253) (lf 2007253))) (node (node (lf 12819112095) (lf 1105974) (lf 12819112095) (lf 12819112095)) (node (lf 5570601027) (lf 119852807667764) (lf 5570601027) (lf 5570601027)) (node (lf 8523571287) (lf 8265123246295321624660) (lf 8523571287) (lf 8523571287)) (node (lf 17249018081) (lf 90170288537626) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 882795696851353733) (lf 3522869) (lf 118761215164496) (lf 882795696851353733)) (node (lf 1400875) (lf 15436177510) (lf 1400875) (lf 1400875)) (node (lf 1044949476249747652) (lf 1035930175722176566) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 128108608413863) (lf 1035953267077333092) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1204243) (lf 3408231) (lf 828755800259641370) (lf 1204243)) (node (lf 12819226791) (lf 8412697168098940895260) (lf 12819226791) (lf 12819226791)) (node (lf 14027399313) (lf 8043645209526441345082) (lf 14027399313) (lf 14027399313)) (node (lf 61030076833839) (lf 1130496974890811412) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 120407194820755) (lf 10470121500) (lf 8560181067388035842110) (lf 120407194820755)) (node (lf 864795044787617948) (lf 9150485875051465343020) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 136904298930389) (lf 8634112159970596012096) (lf 136904298930389) (lf 136904298930389)) (node (lf 1693419988264583272) (lf 1130534361105285182) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12953329823) (lf 12886007872) (lf 12953329823) (lf 12953329823)) (node (lf 55531042021443) (lf 954868679756480564) (lf 55531042021443) (lf 55531042021443)) (node (lf 141302345441441) (lf 126458065109076) (lf 141302345441441) (lf 141302345441441)) (node (lf 3416479) (lf 118757993938976) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1663115) (lf 3440961) (lf 6272613637970259607564) (lf 1663115)) (node (lf 8633913990596238000266) (lf 6862963500321660567580) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129207314768067) (lf 1026930672914726966) (lf 129207314768067) (lf 129207314768067)) (node (lf 7047274569) (lf 138001460928574) (lf 7047274569) (lf 7047274569))) (node (node (lf 29139004465171) (lf 3391859) (lf 828759099465662500) (lf 29139004465171)) (node (lf 1466419) (lf 94561624293420) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 1026922976333447226) (lf 14698569923) (lf 14698569923)) (node (lf 974931) (lf 1130500273828397082) (lf 974931) (lf 974931))) (node (node (lf 10478164982626875817996) (lf 102258474123275) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 105565935583390) (lf 1116987273641639980) (lf 105565935583390) (lf 105565935583390)) (node (lf 6107586587) (lf 1008916274136924232) (lf 6107586587) (lf 6107586587)) (node (lf 9187586568371679461560) (lf 114358605185036) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2886000675) (lf 14228185172) (lf 2886000675) (lf 2886000675)) (node (lf 117111478853765) (lf 109959619084340) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789603) (lf 15033172054) (lf 15369789603) (lf 15369789603)) (node (lf 3326223) (lf 12349390886) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 130853695766576) (lf 1138821)) (node (lf 125905692565667) (lf 1026940568519524363) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035937878814244998) (lf 14630469684) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 107598678076771388835266596) (lf 1008926171754922074) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1187975) (lf 3178833) (lf 7305793440084505690132) (lf 1187975)) (node (lf 103915728511141) (lf 85767678771228) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062970472298741900) (lf 8456421430) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 61030076604459) (lf 2007224) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 84023517546408279781031942) (lf 3506557) (lf 8781559997477323096102) (lf 84023517546408279781031942)) (node (lf 11437512784544503578646) (lf 1026915279751790636) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311307415701) (lf 12483280954) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056371) (lf 1103509463061299236) (lf 2056371) (lf 2056371))) (node (node (lf 2214846491) (lf 116553870131211) (lf 2214846491) (lf 2214846491)) (node (lf 141300197695665) (lf 126455380754476) (lf 141300197695665) (lf 141300197695665)) (node (lf 1810651) (lf 128656283091016) (lf 1810651) (lf 1810651)) (node (lf 2105565) (lf 91269531746326) (lf 2105565) (lf 2105565)))) (node (node (node (lf 1409392645) (lf 3309867) (lf 108864805060676) (lf 1409392645)) (node (lf 1035923583015338118) (lf 15033524320) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12101532535098593321028) (lf 15704342580) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 61029942616103) (lf 9150612004428334268512) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3288473613) (lf 3211615) (lf 1071957876451164182) (lf 3288473613)) (node (lf 4228243499) (lf 8412580074508629049372) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 15301640246) (lf 16040714443) (lf 16040714443)) (node (lf 7315742821) (lf 16846225512) (lf 7315742821) (lf 7315742821))) (node (node (lf 118759605141652) (lf 900805696709787676) (lf 891817192172601406) (lf 118759605141652)) (node (lf 102816351084699) (lf 8043645201829859950636) (lf 102816351084699) (lf 102816351084699)) (node (lf 48934106603593) (lf 8265123235300205346880) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121147479) (lf 1130511270421233712) (lf 8121147479) (lf 8121147479))) (node (node (lf 855771900802187414) (lf 954865381221548043) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 13356277955) (lf 442420) (lf 13356277955) (lf 13356277955)) (node (lf 12913153246644708950046) (lf 9150566961834990714964) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3162371) (lf 12349292570) (lf 3162371) (lf 3162371)))) (node (node (node (lf 581639) (lf 3473719) (lf 130856380121176) (lf 581639)) (node (lf 90068884532267569981440010) (lf 15704342539) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 900825483422728246) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394310) (lf 136354743648356) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1812127763) (lf 3359083) (lf 855785094605422618) (lf 1812127763)) (node (lf 1450033) (lf 8486511165991677591580) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 105565599039546) (lf 1728595) (lf 1728595)) (node (lf 69826438291503) (lf 1130493676490096662) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 8043618172539944263818) (lf 94567328546860) (lf 8560262132181328658494) (lf 8043618172539944263818)) (node (lf 69823350956091) (lf 8265096202707324796972) (lf 69823350956091) (lf 69823350956091)) (node (lf 16711885013) (lf 1053947874377547840) (lf 16711885013) (lf 16711885013)) (node (lf 141303956299993) (lf 1130534361910591562) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 12953329821) (lf 1053952273296474184) (lf 12953329821) (lf 12953329821)) (node (lf 11953868501719538221060) (lf 1026926274868150324) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1153045214430691488) (lf 1053958869493825620) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3383707) (lf 96768029491236) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9887580933094851559428) (lf 3547567) (lf 828755799320117260) (lf 9887580933094851559428)) (node (lf 26941055131661) (lf 8633850931400998748188) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027415693) (lf 109959619084342) (lf 14027415693) (lf 14027415693)) (node (lf 8121032777) (lf 16845537300) (lf 8121032777) (lf 8121032777))) (node (node (lf 46732801122309) (lf 3539315) (lf 7969786163542802956324) (lf 46732801122309)) (node (lf 3557187603) (lf 94563771777068) (lf 3557187603) (lf 3557187603)) (node (lf 48933972369429) (lf 8265123232001670463546) (lf 48933972369429) (lf 48933972369429)) (node (lf 1007667) (lf 1130514567479771162) (lf 1007667) (lf 1007667))) (node (node (lf 88521223397517) (lf 116553870114827) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581121) (lf 8634058105779951190060) (lf 1581121) (lf 1581121)) (node (lf 120410684874907) (lf 109959619199048) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007723) (lf 87970862596116) (lf 1007723) (lf 1007723))) (node (node (lf 12013838499) (lf 119855827861590) (lf 12013838499) (lf 12013838499)) (node (lf 15369543813) (lf 1026937269984591924) (lf 15369543813) (lf 15369543813)) (node (lf 15772442819) (lf 15301640278) (lf 15772442819) (lf 15772442819)) (node (lf 3277077) (lf 114360350015526) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138823) (lf 3244321) (lf 13557497930) (lf 1138823)) (node (lf 1026915284114751620) (lf 1053962168901124186) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453701) (lf 1035951066443415604) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108474425509) (lf 8634112174264247173210) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1302667) (lf 3375445) (lf 6272631657866327261206) (lf 1302667)) (node (lf 6936768500368374268044) (lf 10469425180) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 663631) (lf 1053962166686400566) (lf 663631) (lf 663631)) (node (lf 109412288167125515646877738) (lf 16845881406) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 12416458903) (lf 3408255) (lf 855785095679164458) (lf 12416458903)) (node (lf 16644571321) (lf 1116987273641377836) (lf 16644571321) (lf 16644571321)) (node (lf 9003002017000365523092) (lf 8265042170506912530496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056518695862450) (lf 138001058676774) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2080595991) (lf 119855827861558) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595545776) (lf 136350985551916) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101304989) (lf 1117002667207360584) (lf 15101304989) (lf 15101304989)) (node (lf 2007229) (lf 104463671476246) (lf 2007229) (lf 2007229)))) (node (node (node (lf 4630683653) (lf 3522861) (lf 127556503011396) (lf 4630683653)) (node (lf 3288653861) (lf 1035953267949748324) (lf 3288653861) (lf 3288653861)) (node (lf 119311039013063) (lf 1032244) (lf 119311039013063) (lf 119311039013063)) (node (lf 108203214782563847118798886) (lf 1035951068054077536) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5436219409) (lf 3490145) (lf 7969876227838769135638) (lf 5436219409)) (node (lf 7449600047) (lf 8412670146501176623132) (lf 7449600047) (lf 7449600047)) (node (lf 53331750412361) (lf 15704342582) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906726117) (lf 1103472078054785036) (lf 15906726117) (lf 15906726117))) (node (node (lf 85231410240267290920763402) (lf 981870490002604060) (lf 972885284000301124) (lf 85231410240267290920763402)) (node (lf 9224218816401005428890) (lf 8633941012189639344172) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66526426882121) (lf 8486511185782886891584) (lf 66526426882121) (lf 66526426882121)) (node (lf 8523800631) (lf 134702926594110) (lf 8523800631) (lf 8523800631))) (node (node (lf 10625612834976808796176) (lf 1035930178205564986) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13624729795) (lf 981886979388424244) (lf 13624729795) (lf 13624729795)) (node (lf 6510288929) (lf 123159530176596) (lf 6510288929) (lf 6510288929)) (node (lf 3227907) (lf 127553684439066) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1138699) (lf 3440955) (lf 7010429357724455305228) (lf 1138699)) (node (lf 129204227498147) (lf 16644104312) (lf 129204227498147) (lf 129204227498147)) (node (lf 12175328513094792527882) (lf 1026926274868150326) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9076870068535266164902) (lf 136354877866086) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161191059) (lf 3506539) (lf 828755800662294560) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 125354795368476) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5704933395) (lf 954865381355978810) (lf 5704933395) (lf 5704933395)) (node (lf 131407344877774) (lf 1130514567211335702) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 18143888236565) (lf 981879282806915083) (lf 8781560015069509140550) (lf 18143888236565)) (node (lf 34638576148527) (lf 116559775957036) (lf 34638576148527) (lf 34638576148527)) (node (lf 16711885001) (lf 954873077937373256) (lf 16711885001) (lf 16711885001)) (node (lf 136905775325369) (lf 82472767504396) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 123708011454621) (lf 13422911560) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907571876035) (lf 954873077803057204) (lf 125907571876035) (lf 125907571876035)) (node (lf 1859683) (lf 1008926169741606998) (lf 1859683) (lf 1859683)) (node (lf 3260685) (lf 108862657576996) (lf 3260685) (lf 3260685)))) (node (node (node (lf 95117487743109) (lf 3211591) (lf 5682272796012252938260) (lf 95117487743109)) (node (lf 26941055082509) (lf 864776894657495068) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832771269) (lf 1026937269984591926) (lf 14832771269) (lf 14832771269)) (node (lf 136904835899593) (lf 16845586458) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 117108525670547) (lf 3424633) (lf 1071957877390688292) (lf 117108525670547)) (node (lf 12550824099) (lf 1035922479140732972) (lf 12550824099) (lf 12550824099)) (node (lf 51133264076869) (lf 8412724206189379584058) (lf 51133264076869) (lf 51133264076869)) (node (lf 111830139851395718072385586) (lf 1130493677161185312) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 103914386186381) (lf 125351036878855) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926222913568) (lf 8412724198492798189612) (lf 175926222913568) (lf 175926222913568)) (node (lf 9224362949183415074970) (lf 981894678385999944) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2056411) (lf 12349243412) (lf 2056411) (lf 2056411))) (node (node (lf 15235080355) (lf 123154631229526) (lf 15235080355) (lf 15235080355)) (node (lf 47833655337027) (lf 1117009263874179124) (lf 47833655337027) (lf 47833655337027)) (node (lf 57731139264581) (lf 15435874390) (lf 57731139264581) (lf 57731139264581)) (node (lf 3277079) (lf 96768432144426) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 286725) (lf 3244315) (lf 12349472816) (lf 286725)) (node (lf 3557072931) (lf 704523) (lf 3557072931) (lf 3557072931)) (node (lf 98531217821735768226848774) (lf 128649974693940) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 59930430971973) (lf 16643981398) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 10537246853) (lf 3424585) (lf 6272613642368306118676) (lf 10537246853)) (node (lf 11068532859376786292772) (lf 1026906483658752028) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14832672909) (lf 116556688949302) (lf 14832672909) (lf 14832672909)) (node (lf 136355080077512) (lf 16443031590) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 954848892909928580) (lf 3187075) (lf 972878685722574886) (lf 954848892909928580)) (node (lf 11363716796102272647188) (lf 837764092583657516) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 102762974726248130400632852) (lf 9150611983537613340730) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007219) (lf 1103475378200330276) (lf 2007219) (lf 2007219))) (node (node (lf 6936696433977169445004) (lf 128652189450292) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 141300197744825) (lf 1008900882987483180) (lf 141300197744825) (lf 141300197744825)) (node (lf 6241869853) (lf 1008916276150272072) (lf 6241869853) (lf 6241869853)) (node (lf 1711434936395595868) (lf 114359142055956) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 1335435) (lf 3424553) (lf 107764890763326) (lf 1335435)) (node (lf 3691307043) (lf 119855223881739) (lf 3691307043) (lf 3691307043)) (node (lf 57730333745223) (lf 1035953265466703924) (lf 57730333745223) (lf 57730333745223)) (node (lf 9003074085041039229124) (lf 1053962168028708954) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1695879) (lf 3359063) (lf 7305703369191469744150) (lf 1695879)) (node (lf 8707709976289488437388) (lf 8412553052910864777244) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 647239) (lf 1035951066443415606) (lf 647239) (lf 647239)) (node (lf 129207851638955) (lf 16443326538) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14564139157) (lf 1105931) (lf 1044936280431722544) (lf 14564139157)) (node (lf 11585104751532957909018) (lf 8264979109117012951084) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 48934106488855) (lf 8265096213702441074752) (lf 48934106488855) (lf 48934106488855)) (node (lf 958517) (lf 1103478677137915946) (lf 958517) (lf 958517))) (node (node (lf 516127) (lf 125353654517814) (lf 516127) (lf 516127)) (node (lf 1597507) (lf 109955995058228) (lf 1597507) (lf 1597507)) (node (lf 8523620443) (lf 14227783764) (lf 8523620443) (lf 8523620443)) (node (lf 8523800639) (lf 118757322850326) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 11074183301) (lf 3424565) (lf 130855172161606) (lf 11074183301)) (node (lf 162734700544036) (lf 1053968765970890854) (lf 162734700544036) (lf 162734700544036)) (node (lf 128107668971721) (lf 981886979388424246) (lf 128107668971721) (lf 128107668971721)) (node (lf 131407277777095) (lf 15033417824) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14027071633) (lf 3506533) (lf 6493992588950267789338) (lf 14027071633)) (node (lf 11745452199) (lf 1116978477548617756) (lf 11745452199) (lf 11745452199)) (node (lf 14027448521) (lf 136347898544182) (lf 14027448521) (lf 14027448521)) (node (lf 1941677) (lf 1130500272888872972) (lf 1941677) (lf 1941677))) (node (node (lf 102814874558611) (lf 10469212167) (lf 1044953873154637912) (lf 102814874558611)) (node (lf 12953559213) (lf 8265042159511796252716) (lf 12953559213) (lf 12953559213)) (node (lf 12691900407449987498068) (lf 8486529200181396406336) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16645021926) (lf 1130514569895690302) (lf 16645021926) (lf 16645021926))) (node (node (lf 10805829789) (lf 981890277923356683) (lf 10805829789) (lf 10805829789)) (node (lf 8338874188302428700867) (lf 1116994970222805044) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890896033) (lf 125358553464916) (lf 123709890896033) (lf 123709890896033)) (node (lf 3318163) (lf 12349341728) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155211) (lf 3350935) (lf 6493947545257412608012) (lf 1155211)) (node (lf 6862972516324592599178) (lf 1138814) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15772246211) (lf 109956934729782) (lf 15772246211) (lf 15772246211)) (node (lf 7047274597) (lf 16644030584) (lf 7047274597) (lf 7047274597))) (node (node (lf 14161240211) (lf 3342703) (lf 6272640672762163413028) (lf 14161240211)) (node (lf 97318457409680) (lf 1053928083168247836) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698586323) (lf 954865384040333370) (lf 14698586323) (lf 14698586323)) (node (lf 1076488969238724782) (lf 1130494776270176282) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 18143888187405) (lf 94567329153068) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691405471) (lf 1026915279752052780) (lf 106115691405471) (lf 106115691405471)) (node (lf 51133398278219) (lf 9150539933640156676168) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812360920) (lf 96766418878476) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1335331) (lf 1026937269984591883) (lf 1335331) (lf 1335331)) (node (lf 15369576645) (lf 1053952271081603124) (lf 15369576645) (lf 15369576645)) (node (lf 15504023779) (lf 119855223881814) (lf 15504023779) (lf 15504023779)) (node (lf 3244303) (lf 130852890460196) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548899) (lf 3391773) (lf 114361021104176) (lf 548899)) (node (lf 6778429477) (lf 9329164374) (lf 6778429477) (lf 6778429477)) (node (lf 127007486189767) (lf 1008926169741606964) (lf 127007486189767) (lf 127007486189767)) (node (lf 107598678076773038304280644) (lf 8634085152666482901082) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 253969) (lf 3260747) (lf 8781397857995132813332) (lf 253969)) (node (lf 97318390292621) (lf 864776894657511452) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963874826322060) (lf 128649974693942) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 59930565173291) (lf 16443113520) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 10256632915856606773254) (lf 3416479) (lf 8781505954281794551846) (lf 10256632915856606773254)) (node (lf 65424633159703) (lf 94563771793452) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307530437) (lf 128655343566906) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023603) (lf 1130500274499485732) (lf 2023603) (lf 2023603))) (node (node (lf 8117414155484147122316) (lf 1138740) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557171361) (lf 9150611975841031946284) (lf 106115557171361) (lf 106115557171361)) (node (lf 12839366271999406669852) (lf 1026930674659786824) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2056381) (lf 84672461881366) (lf 2056381) (lf 2056381)))) (node (node (node (lf 1597603) (lf 3195179) (lf 118760007204926) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 1053965467436007520) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333810761) (lf 125352782102580) (lf 57730333810761) (lf 57730333810761)) (node (lf 9003074085041038983332) (lf 8486529217773582450784) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7600842271574581133446) (lf 3490139) (lf 891813891356016662) (lf 7600842271574581133446)) (node (lf 4228259887) (lf 864776896133988380) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 123153758814262) (lf 14027448519) (lf 14027448519)) (node (lf 9224435015574619766954) (lf 16443441240) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 972878685320429716) (lf 85771235541020) (lf 7969885249331675054128) (lf 972878685320429716)) (node (lf 105016045559963) (lf 837764097147093036) (lf 105016045559963) (lf 105016045559963)) (node (lf 103367511405016791359471638) (lf 1008911876090413120) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023543) (lf 1103509463463952426) (lf 2023543) (lf 2023543))) (node (node (lf 10671579287) (lf 442379) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 123151745204276) (lf 5033746499) (lf 5033746499)) (node (lf 8523571279) (lf 8412697198885266473044) (lf 8523571279) (lf 8523571279)) (node (lf 17249018049) (lf 91269800181786) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1105927) (lf 3359031) (lf 127557308317776) (lf 1105927)) (node (lf 58827831877675) (lf 1117019160754192486) (lf 58827831877675) (lf 58827831877675)) (node (lf 1044953874296258756) (lf 12482723894) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 127008828350631) (lf 128658162139236) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1543675923) (lf 3424615) (lf 7453250302382673575962) (lf 1543675923)) (node (lf 16040452263) (lf 119857237147676) (lf 16040452263) (lf 16040452263)) (node (lf 15101206673) (lf 8265006138411358617658) (lf 15101206673) (lf 15101206673)) (node (lf 69826438324303) (lf 1130522263658627092) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 120409073868947) (lf 85770362912779) (lf 8781541996272953114686) (lf 120409073868947)) (node (lf 1564735) (lf 900814491930394668) (lf 1564735) (lf 1564735)) (node (lf 15101272277) (lf 126456722931776) (lf 15101272277) (lf 15101272277)) (node (lf 1693419988264583256) (lf 1103509465343000646) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 15100813471) (lf 12885426187) (lf 15100813471) (lf 15100813471)) (node (lf 55531042054213) (lf 105558888153140) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345375905) (lf 1035944470984310868) (lf 141302345375905) (lf 141302345375905)) (node (lf 3449251) (lf 127554087092256) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1155085) (lf 3473729) (lf 7010483400919983849484) (lf 1155085)) (node (lf 8633913991695749628042) (lf 7822194192156302082076) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058124478159274122) (lf 1053952271081603126) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66527500738633) (lf 16442818572) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 46731190509587) (lf 3424627) (lf 7010555471708161441828) (lf 46731190509587)) (node (lf 3691421747) (lf 837764092583641132) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 1053944574500323386) (lf 14698569875) (lf 14698569875)) (node (lf 974899) (lf 138001058578458) (lf 974899) (lf 974899))) (node (node (lf 10478164980977407000588) (lf 105557411659783) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 864796144299262110) (lf 94566456410156) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6107521051) (lf 1026930672914841672) (lf 6107521051) (lf 6107521051)) (node (lf 9445854496202495295672) (lf 118756651761676) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 3422871587) (lf 14227767307) (lf 3422871587) (lf 3422871587)) (node (lf 125907571875973) (lf 116554004594740) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772475619) (lf 1117015860944044118) (lf 15772475619) (lf 15772475619)) (node (lf 3178773) (lf 104464745218086) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 12752191550) (lf 1204357)) (node (lf 125905692565637) (lf 1026940571136852058) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035941177416278150) (lf 1117012562409111604) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 107598678076773038304034852) (lf 8634103167064992415834) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1302673) (lf 3244369) (lf 8781623037976501747732) (lf 1302673)) (node (lf 97318390243469) (lf 981870486713974812) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 1008926169741606966) (lf 1695823) (lf 1695823)) (node (lf 58830516477995) (lf 1507451) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 86871553228934) (lf 3539325) (lf 8781623047872106397734) (lf 86871553228934)) (node (lf 11437512780695877238806) (lf 1035922479140749356) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9003002018649834406084) (lf 1116994970625966138) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1859795) (lf 1044925281758674980) (lf 1859795) (lf 1859795))) (node (node (lf 2214846487) (lf 116557561364534) (lf 2214846487) (lf 2214846487)) (node (lf 141300197695649) (lf 128654404042796) (lf 141300197695649) (lf 141300197695649)) (node (lf 14832853149) (lf 1053952272424058952) (lf 14832853149) (lf 14832853149)) (node (lf 2105533) (lf 93468555034646) (lf 2105533) (lf 2105533)))) (node (node (node (lf 2483134469) (lf 3391789) (lf 111063828348996) (lf 2483134469)) (node (lf 126455045701766) (lf 1117015861950873696) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912455614661) (lf 1117021358502264884) (lf 114912455614661) (lf 114912455614661)) (node (lf 57731273252903) (lf 1026943868799320160) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5435957261) (lf 3318163) (lf 7305766419586253045782) (lf 5435957261)) (node (lf 7449468971) (lf 105563585773596) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 125352782102582) (lf 16040714439) (lf 16040714439)) (node (lf 7315742765) (lf 16443621486) (lf 7315742765) (lf 7315742765))) (node (node (lf 1269787) (lf 954848892238331932) (lf 972881985465417790) (lf 1269787)) (node (lf 9224227824150620029098) (lf 8265006130714777223212) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526426882133) (lf 119859653066816) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147447) (lf 1130512369932877872) (lf 8121147447) (lf 8121147447))) (node (node (lf 1318945) (lf 102260353220619) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 8456159284) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 981901275455766612) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 107762474844186) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1237127) (lf 3522871) (lf 130857453863016) (lf 1237127)) (node (lf 102816082665643) (lf 15704612970) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829979639883) (lf 954868679756480566) (lf 58829979639883) (lf 58829979639883)) (node (lf 9076870068535266394278) (lf 15301853284) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10134659219) (lf 3391851) (lf 7969849208440028119066) (lf 10134659219)) (node (lf 4362477615) (lf 123155772080156) (lf 4362477615) (lf 4362477615)) (node (lf 5839167571) (lf 9150449853951027707962) (lf 5839167571) (lf 5839167571)) (node (lf 13503516619794991923246) (lf 1130494776001740822) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 8043618171440365453450) (lf 94561624227851) (lf 8781695118660283990078) (lf 8043618171440365453450)) (node (lf 35738356211759) (lf 8412670155297269645356) (lf 35738356211759) (lf 35738356211759)) (node (lf 136904298930377) (lf 136352327729216) (lf 136904298930377) (lf 136904298930377)) (node (lf 141303956299961) (lf 1103512766159634536) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 15100813469) (lf 13422362631) (lf 15100813469) (lf 15100813469)) (node (lf 11953940559313576148996) (lf 1053947873035026484) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1153045214430625952) (lf 136353669906516) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3178765) (lf 12349374500) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9887652990688889487364) (lf 3178821) (lf 828759097855049740) (lf 9887652990688889487364)) (node (lf 24741897609229) (lf 94568469331996) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832722117) (lf 116554004594742) (lf 14832722117) (lf 14832722117)) (node (lf 136904835916005) (lf 16442900502) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10182981046450943836164) (lf 3252619) (lf 855785095276511268) (lf 10182981046450943836164)) (node (lf 3959873587) (lf 981879282806980652) (lf 3959873587) (lf 3959873587)) (node (lf 51132995625029) (lf 8634058113476532584506) (lf 51132995625029) (lf 51132995625029)) (node (lf 811091) (lf 1130517866014703642) (lf 811091) (lf 811091))) (node (node (lf 103914654638235) (lf 5771788299) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738356162593) (lf 119858310889516) (lf 35738356162593) (lf 35738356162593)) (node (lf 1126020867820241098) (lf 8265123239698251857992) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1007707) (lf 90169885884436) (lf 1007707) (lf 1007707))) (node (node (lf 15235063971) (lf 119852807929867) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 1035944469373550644) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772442787) (lf 1117018059967332438) (lf 15772442787) (lf 15772442787)) (node (lf 3162391) (lf 118758396592166) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 13960151120) (lf 1204359)) (node (lf 125355399856260) (lf 14630469643) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933166964805) (lf 1053965465221333044) (lf 48933166964805) (lf 48933166964805)) (node (lf 125909316706469) (lf 126458467762266) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1433739) (lf 3391829) (lf 7969732112650693017622) (lf 1433739)) (node (lf 8707709976289488486564) (lf 85770363125788) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449747535) (lf 14630469686) (lf 7449747535) (lf 7449747535)) (node (lf 109412288176132714901618730) (lf 16443277380) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 14563942551) (lf 3441023) (lf 909828291207708714) (lf 14563942551)) (node (lf 1531963) (lf 94566456148012) (lf 1531963) (lf 1531963)) (node (lf 9003002018649834291348) (lf 109964048269376) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007157) (lf 1130507971215212582) (lf 2007157) (lf 2007157))) (node (node (lf 4228112411) (lf 119856096297014) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595545760) (lf 11543756844) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1810645) (lf 981901273039814740) (lf 1810645) (lf 1810645)) (node (lf 1941725) (lf 107762206408726) (lf 1941725) (lf 1941725)))) (node (node (node (lf 4630814725) (lf 3178801) (lf 111063962566726) (lf 4630814725)) (node (lf 7046750245) (lf 1053967666459263076) (lf 7046750245) (lf 7046750245)) (node (lf 128107132035271) (lf 136347898544180) (lf 128107132035271) (lf 128107132035271)) (node (lf 108203214755541699262988326) (lf 128657893703776) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10805715085) (lf 3514795) (lf 6125039693076896153626) (lf 10805715085)) (node (lf 11879702699) (lf 116558702215196) (lf 11879702699) (lf 11879702699)) (node (lf 53331750363153) (lf 1117021358502264886) (lf 53331750363153) (lf 53331750363153)) (node (lf 1941739) (lf 1130493675819008012) (lf 1941739) (lf 1941739))) (node (node (lf 85232590831888008332066826) (lf 1008892087766876188) (lf 1044942878038360132) (lf 85232590831888008332066826)) (node (lf 9224227823600260169882) (lf 105564659515436) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287332425) (lf 8634085138372831739968) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986798679) (lf 138001461477438) (lf 7986798679) (lf 7986798679))) (node (node (lf 10625756950164884652048) (lf 1053944576715079738) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161600707) (lf 1008908577555300404) (lf 14161600707) (lf 14161600707)) (node (lf 6510223393) (lf 9150593983432754987092) (lf 6510223393) (lf 6510223393)) (node (lf 3252619) (lf 90170691190816) (lf 3252619) (lf 3252619)))) (node (node (node (lf 106507) (lf 3473723) (lf 5682272791614206427148) (lf 106507)) (node (lf 129205167038635) (lf 16643981323) (lf 129205167038635) (lf 129205167038635)) (node (lf 12175328519692063694858) (lf 1035933474257109046) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 9076870067985174806694) (lf 15436071014) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403111059) (lf 3539307) (lf 7674701306558673305632) (lf 10403111059)) (node (lf 106114751783085) (lf 1026906485403975708) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107619411) (lf 8043735281518988918842) (lf 6107619411) (lf 6107619411)) (node (lf 131407344877742) (lf 1103509462121775126) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 18143888236557) (lf 1035922481624170540) (lf 8560262136579375169606) (lf 18143888236557)) (node (lf 34638576148511) (lf 9150539918246993887276) (lf 34638576148511) (lf 34638576148511)) (node (lf 1117015867454554312) (lf 8265096218100487585864) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 141303956185305) (lf 84671790792716) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12953329809) (lf 116557292945492) (lf 12953329809) (lf 12953329809)) (node (lf 14295802051) (lf 109956934729780) (lf 14295802051) (lf 14295802051)) (node (lf 6913040483) (lf 1026940568519524438) (lf 6913040483) (lf 6913040483)) (node (lf 3293453) (lf 111061680865316) (lf 3293453) (lf 3293453)))) (node (node (node (lf 95118293082253) (lf 3227975) (lf 7231799298206673846292) (lf 95118293082253)) (node (lf 59926672416805) (lf 954848888547082268) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906513093) (lf 1035944469373550646) (lf 15906513093) (lf 15906513093)) (node (lf 1117020816129425608) (lf 16442982432) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10537312389) (lf 3449251) (lf 7969885242734605287460) (lf 10537312389)) (node (lf 12550824083) (lf 1053936877918650412) (lf 12550824083) (lf 12550824083)) (node (lf 51133264076821) (lf 8634085135074296856634) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023669) (lf 1130496975696117792) (lf 2023669) (lf 2023669))) (node (node (lf 88521223348365) (lf 125351036878859) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691421881) (lf 8486511174787770613804) (lf 106115691421881) (lf 106115691421881)) (node (lf 1126020317460381850) (lf 8412724213885960978504) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056379) (lf 104463537258516) (lf 2056379) (lf 2056379))) (node (node (lf 12013887651) (lf 125353654517846) (lf 12013887651) (lf 12013887651)) (node (lf 56630687899719) (lf 116556688949300) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731139264549) (lf 126452293746774) (lf 57731139264549) (lf 57731139264549)) (node (lf 3293463) (lf 12349423658) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 548871) (lf 3277083) (lf 104465416306736) (lf 548871)) (node (lf 55528894275619) (lf 136348502523990) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821735768159698950) (lf 704564) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 59930430971941) (lf 1032278) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 11610988677) (lf 3457353) (lf 828750302298767380) (lf 11610988677)) (node (lf 11068532857727317475340) (lf 10469408796) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15906414733) (lf 119852807929910) (lf 15906414733) (lf 15906414733)) (node (lf 1925227) (lf 16845684774) (lf 1925227) (lf 1925227))) (node (node (lf 1237015) (lf 3219847) (lf 1044936279760633894) (lf 1237015)) (node (lf 1387172460461588500) (lf 864785690750533676) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 102762974708232082422267924) (lf 1026922978078392378) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056439) (lf 1130496975964553252) (lf 2056439) (lf 2056439))) (node (node (lf 8117288054694580748428) (lf 425991) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691323553) (lf 8486529189186280128556) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510321749) (lf 8486529204579442917448) (lf 6510321749) (lf 6510321749)) (node (lf 2105595) (lf 118757188632596) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597579) (lf 3457321) (lf 108864402407486) (lf 1597579)) (node (lf 6912532515) (lf 119856096591962) (lf 6912532515) (lf 6912532515)) (node (lf 48933703852101) (lf 1053967664244621364) (lf 48933703852101) (lf 48933703852101)) (node (lf 9003074085041039229092) (lf 136354072559706) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1433759) (lf 3178841) (lf 7674638250666331865110) (lf 1433759)) (node (lf 1433647) (lf 102265050841116) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 1053965465221333046) (lf 7449731143) (lf 7449731143)) (node (lf 9224444023324234498250) (lf 16845979722) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 14564139169) (lf 774704900767711243) (lf 1071957878195994672) (lf 14564139169)) (node (lf 11585104751532957843482) (lf 8412553061706957799468) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 5839151175) (lf 8412670166292385923136) (lf 5839151175) (lf 5839151175)) (node (lf 2040053) (lf 1130500274902138922) (lf 2040053) (lf 2040053))) (node (node (lf 10805829787) (lf 126453166161974) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 116553870131252) (lf 4765294659) (lf 4765294659)) (node (lf 8523620439) (lf 1117009263874195540) (lf 8523620439) (lf 8523620439)) (node (lf 8523735103) (lf 127553416003606) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 13221666949) (lf 3473717) (lf 114362765934666) (lf 13221666949)) (node (lf 162734700625958) (lf 15436144742) (lf 162734700625958) (lf 162734700625958)) (node (lf 8560262142083443769540) (lf 1008908577555300406) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 131407277777063) (lf 1117015861346893920) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14027202705) (lf 3539301) (lf 828753601236353050) (lf 14027202705)) (node (lf 12819226795) (lf 85770363387932) (lf 12819226795) (lf 12819226795)) (node (lf 15101206735) (lf 7379562422871689527354) (lf 15101206735) (lf 15101206735)) (node (lf 1957999) (lf 1130514566540247052) (lf 1957999) (lf 1957999))) (node (node (lf 120407060603027) (lf 10470088732) (lf 1071975470918910040) (lf 120407060603027)) (node (lf 12953559197) (lf 8633977040986658373676) (lf 12953559197) (lf 12953559197)) (node (lf 12691900403601495457864) (lf 125357211287616) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2039929) (lf 1130517868430622782) (lf 2039929) (lf 2039929))) (node (node (lf 106113677910173) (lf 1008911876090232843) (lf 106113677910173) (lf 106113677910173)) (node (lf 1613893) (lf 102263037575220) (lf 1613893) (lf 1613893)) (node (lf 141302345441489) (lf 9150611997831264501844) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326211) (lf 108862389141536) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1269899) (lf 3375425) (lf 828747003226963980) (lf 1269899)) (node (lf 8633859947400709554314) (lf 774704901304713244) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772377291) (lf 981894675969933366) (lf 15772377291) (lf 15772377291)) (node (lf 66527500755017) (lf 2056309) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 828755800930730020) (lf 7748434236364146507923)) (node (lf 105564995960976) (lf 136349911810076) (lf 105564995960976) (lf 105564995960976)) (node (lf 14295916739) (lf 981886979388653626) (lf 14295916739) (lf 14295916739)) (node (lf 1007735) (lf 765696606900404250) (lf 1007735) (lf 1007735))) (node (node (lf 51129505521685) (lf 3624304651) (lf 51129505521685) (lf 51129505521685)) (node (lf 864796144299262110) (lf 1053936877918928940) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 51133398278171) (lf 954873080621727816) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445854497302812360888) (lf 12349177868) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2617548835) (lf 1053958870097805396) (lf 2617548835) (lf 2617548835)) (node (lf 13490495621) (lf 13422362676) (lf 13490495621) (lf 13490495621)) (node (lf 15772459235) (lf 1026943867054456918) (lf 15772459235) (lf 15772459235)) (node (lf 3260687) (lf 93469628776486) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440925) (lf 118759067680816) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 1008926172358901850) (lf 29140078338053) (lf 29140078338053)) (node (lf 927851487757353094) (lf 1026940568519524404) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 107598678076773038304280612) (lf 123159932829786) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 81605370723245044590002182) (lf 3293515) (lf 8560081965106489327636) (lf 81605370723245044590002182)) (node (lf 95119232770189) (lf 900805692213346332) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472298791052) (lf 704566) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 59930564976683) (lf 16845766704) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 10256777031044682629126) (lf 3441021) (lf 7453376409769309945894) (lf 10256777031044682629126)) (node (lf 11437260579116744491030) (lf 981879282806997036) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311307530389) (lf 1053944575842664506) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056419) (lf 134702523777060) (lf 2056419) (lf 2056419))) (node (node (lf 8117414157133615890572) (lf 8456142859) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557105825) (lf 1026915281496997932) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101305051) (lf 126457259802696) (lf 15101305051) (lf 15101305051)) (node (lf 2105589) (lf 87970996813846) (lf 2105589) (lf 2105589)))) (node (node (node (lf 7158066364012550996100) (lf 3244331) (lf 127556100358206) (lf 7158066364012550996100)) (node (lf 127005338427555) (lf 15033491552) (lf 127005338427555) (lf 127005338427555)) (node (lf 12101532530700077023300) (lf 15435874356) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1892455) (lf 8634103170363527299168) (lf 1892455) (lf 1892455))) (node (node (lf 1187857) (lf 3539291) (lf 972878684648833046) (lf 1187857)) (node (lf 7449485359) (lf 8043645193033766928412) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 1035953265466703926) (lf 16040730831) (lf 16040730831)) (node (lf 9224444022773874507946) (lf 16846094424) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 118759605059732) (lf 837755296490422283) (lf 7969930285327948841008) (lf 118759605059732)) (node (lf 103916399583387) (lf 7822284272944942678060) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777753) (lf 1026926274868330560) (lf 1777753) (lf 1777753)) (node (lf 8523817079) (lf 138001058758704) (lf 8523817079) (lf 8523817079))) (node (node (lf 12819095707) (lf 1138742) (lf 12819095707) (lf 12819095707)) (node (lf 5570617411) (lf 125351036895284) (lf 5570617411) (lf 5570617411)) (node (lf 8523538511) (lf 8634058127770183745620) (lf 8523538511) (lf 8523538511)) (node (lf 17248821441) (lf 93468823470106) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 188423) (lf 3408183) (lf 130855843250256) (lf 188423)) (node (lf 90067113590792198824411146) (lf 126453166358630) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1044953874766045382) (lf 1116994970222805046) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 135805726941383) (lf 9150639028225121796196) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1812111379) (lf 3457383) (lf 7010555466210603302938) (lf 1812111379)) (node (lf 16040583343) (lf 981870489130188828) (lf 16040583343) (lf 16040583343)) (node (lf 123709085524113) (lf 8412580091001303466042) (lf 123709085524113) (lf 123709085524113)) (node (lf 69826438324271) (lf 1130488178931875862) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 6862900449933387776138) (lf 85771236130844) (lf 7969903271426765963326) (lf 6862900449933387776138)) (node (lf 35738356244535) (lf 954857684774584364) (lf 35738356244535) (lf 35738356244535)) (node (lf 136903762026697) (lf 1035933475868033088) (lf 136903762026697) (lf 136903762026697)) (node (lf 1693419988130267224) (lf 1130534361642156102) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 123708011454623) (lf 12886040640) (lf 123708011454623) (lf 123708011454623)) (node (lf 46734143692805) (lf 981890277923356724) (lf 46734143692805) (lf 46734143692805)) (node (lf 1153045214430691536) (lf 128657088397396) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3514795) (lf 91270471270436) (lf 3514795) (lf 3514795)))) (node (node (node (lf 24740957921293) (lf 3506497) (lf 828752500785184780) (lf 24740957921293)) (node (lf 1417261) (lf 8043555121041219354652) (lf 1417261) (lf 1417261)) (node (lf 14027415749) (lf 13422362678) (lf 14027415749) (lf 14027415749)) (node (lf 8121032805) (lf 16845471756) (lf 8121032805) (lf 8121032805))) (node (node (lf 46732801122323) (lf 3473779) (lf 7231916400593078714404) (lf 46732801122323)) (node (lf 3959857203) (lf 864785690750517292) (lf 3959857203) (lf 3959857203)) (node (lf 981901281160872082) (lf 12482953274) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1007715) (lf 1130507970409906202) (lf 1007715) (lf 1007715))) (node (node (lf 10478164982626875768844) (lf 105557411659787) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 105565935485086) (lf 8265123224305089069100) (lf 105565935485086) (lf 105565935485086)) (node (lf 104576584816600607743361050) (lf 13422477384) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2056315) (lf 82473304375316) (lf 2056315) (lf 2056315))) (node (node (lf 11208532131) (lf 14228217940) (lf 11208532131) (lf 11208532131)) (node (lf 15369674949) (lf 981901273039798324) (lf 15369674949) (lf 15369674949)) (node (lf 15504007363) (lf 123153758814294) (lf 15504007363) (lf 15504007363)) (node (lf 3195157) (lf 108862791794726) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335429) (lf 3178785) (lf 13154844740) (lf 1335429)) (node (lf 94569074278532) (lf 1035947770391609434) (lf 94569074278532) (lf 94569074278532)) (node (lf 1035941177349128326) (lf 119855223881780) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130307766132963) (lf 125358956118106) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 1433745) (lf 3342673) (lf 5903651740395191353366) (lf 1433745)) (node (lf 130304007577765) (lf 1008892084880850972) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465227) (lf 1026940568519524406) (lf 5436465227) (lf 5436465227)) (node (lf 109412288176133265261609034) (lf 2056376) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 12416376981) (lf 3359103) (lf 8781695105466144456742) (lf 12416376981)) (node (lf 11437512784544503480342) (lf 1053936877918666796) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9003002018649834406036) (lf 7822320312737077985344) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1859763) (lf 1130496976098770982) (lf 1859763) (lf 1859763))) (node (node (lf 4228128799) (lf 9060401206) (lf 4228128799) (lf 4228128799)) (node (lf 141300197630113) (lf 9150638997438796218412) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101305045) (lf 136352864600136) (lf 15101305045) (lf 15101305045)) (node (lf 2007277) (lf 96767089967126) (lf 2007277) (lf 2007277)))) (node (node (node (lf 4630618117) (lf 3457325) (lf 114362363281476) (lf 4630618117)) (node (lf 126455515504774) (lf 123153758814219) (lf 126455515504774) (lf 126455515504774)) (node (lf 119310502125765) (lf 128651317035060) (lf 119310502125765) (lf 119310502125765)) (node (lf 61029808136231) (lf 8634112177562782056544) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288604689) (lf 3342687) (lf 7969849206241004863510) (lf 3288604689)) (node (lf 4228243495) (lf 864776898818342940) (lf 4228243495) (lf 4228243495)) (node (lf 1071971074416656582) (lf 15435874358) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7315693613) (lf 16846274670) (lf 7315693613) (lf 7315693613))) (node (node (lf 50031738724379) (lf 85770967367708) (lf 1071961177267748926) (lf 50031738724379)) (node (lf 9224227824150620029082) (lf 8412580083304722071596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332287348809) (lf 981890280339488832) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523800679) (lf 1130514568956166192) (lf 8523800679) (lf 8523800679))) (node (node (lf 35736342732817) (lf 981886979388424203) (lf 35736342732817) (lf 35736342732817)) (node (lf 14161584323) (lf 864793387331960884) (lf 14161584323) (lf 14161584323)) (node (lf 6510321697) (lf 8412724220483030745172) (lf 6510321697) (lf 6510321697)) (node (lf 3195139) (lf 108861986488346) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1368199) (lf 3359035) (lf 6272559594774731063308) (lf 1368199)) (node (lf 129204361732267) (lf 128652189614186) (lf 129204361732267) (lf 129204361732267)) (node (lf 58829979607107) (lf 981890277923356726) (lf 58829979607107) (lf 58829979607107)) (node (lf 8781695141208057757862) (lf 128658296356966) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10403094675) (lf 3441003) (lf 7674584212968361459744) (lf 10403094675)) (node (lf 4362477613) (lf 8486529180390187106332) (lf 4362477613) (lf 4362477613)) (node (lf 6107603027) (lf 109963645616186) (lf 6107603027) (lf 6107603027)) (node (lf 131407411994831) (lf 1130496975025029142) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 8043618172539877081226) (lf 837764092583575563) (lf 7969885260326791331908) (lf 8043618172539877081226)) (node (lf 35738356211743) (lf 8486457131592242069548) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272265) (lf 12885934144) (lf 15101272265) (lf 15101272265)) (node (lf 136905775456473) (lf 1130534363923857512) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 106113677893777) (lf 13422878792) (lf 106113677893777) (lf 106113677893777)) (node (lf 13490495683) (lf 12885426228) (lf 13490495683) (lf 13490495683)) (node (lf 1153045214162190496) (lf 14228111444) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3195149) (lf 104464611000356) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9887652997286160605194) (lf 3227973) (lf 7010555458514021908492) (lf 9887652997286160605194)) (node (lf 59926403964965) (lf 774704906270769180) (lf 59926403964965) (lf 59926403964965)) (node (lf 13624713357) (lf 981901273039798326) (lf 13624713357) (lf 13624713357)) (node (lf 128108608659657) (lf 16845553686) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10537312403) (lf 3375481) (lf 891813892295540772) (lf 10537312403)) (node (lf 3691405347) (lf 1008900880973856812) (lf 3691405347) (lf 3691405347)) (node (lf 51132995624981) (lf 119859250413626) (lf 51132995624981) (lf 51132995624981)) (node (lf 811059) (lf 1103509462390210586) (lf 811059) (lf 811059))) (node (node (lf 86322065875085) (lf 119856096297012) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028272) (lf 9150566939844758159404) (lf 175926223028272) (lf 175926223028272)) (node (lf 1126020867820241050) (lf 8412697192288196706376) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1007675) (lf 91269397528596) (lf 1007675) (lf 1007675))) (node (node (lf 11476983971) (lf 119856096297046) (lf 11476983971) (lf 11476983971)) (node (lf 8412670170696942895236) (lf 1053958868151468084) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 125352782102614) (lf 1876069) (lf 1876069)) (node (lf 3211543) (lf 127554489745446) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1335431) (lf 3260711) (lf 14497022040) (lf 1335431)) (node (lf 1026915284114751620) (lf 14630871130) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259987013) (lf 15033172020) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307766132933) (lf 1035947769519194202) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1695883) (lf 3424597) (lf 6494001593950499291158) (lf 1695883)) (node (lf 8707655931444491223180) (lf 7084387479601361141788) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302214727) (lf 1117012562409111606) (lf 5302214727) (lf 5302214727)) (node (lf 131407411962059) (lf 16845930564) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14564139159) (lf 3473791) (lf 855785096081817648) (lf 14564139159)) (node (lf 34638576115755) (lf 7084387488397454164012) (lf 34638576115755) (lf 34638576115755)) (node (lf 48934106587207) (lf 900825487046672448) (lf 48934106587207) (lf 48934106587207)) (node (lf 991349) (lf 1130512369261789222) (lf 991349) (lf 991349))) (node (node (lf 253979) (lf 123151745204235) (lf 253979) (lf 253979)) (node (lf 9445602264933595480224) (lf 1116987274044571692) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 14832803997) (lf 1008922871206690900) (lf 14832803997) (lf 14832803997)) (node (lf 1941693) (lf 108861718052886) (lf 1941693) (lf 1941693)))) (node (node (node (lf 10000375941) (lf 3309873) (lf 114362497499206) (lf 10000375941)) (node (lf 7046832167) (lf 15301640199) (lf 7046832167) (lf 7046832167)) (node (lf 128107668906183) (lf 900822184887795766) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108608643271) (lf 9150639026026098540640) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 11879456909) (lf 3391845) (lf 6272613645666841002010) (lf 11879456909)) (node (lf 11879702695) (lf 981870486714236956) (lf 11879702695) (lf 11879702695)) (node (lf 12396644407632502259728) (lf 128651317035062) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 15906726061) (lf 1103475376589717516) (lf 15906726061) (lf 15906726061))) (node (node (lf 85232590957989897410068490) (lf 1026906483658555403) (lf 972886383511928902) (lf 85232590957989897410068490)) (node (lf 12953559227) (lf 864785694911365164) (lf 12953559227) (lf 12953559227)) (node (lf 66526963769429) (lf 123158187999296) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986798647) (lf 138002266783818) (lf 7986798647) (lf 7986798647))) (node (node (lf 10625756967207516225564) (lf 12482723851) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 15235342531) (lf 1026922976333217844) (lf 15235342531) (lf 15235342531)) (node (lf 53332287299617) (lf 1008922873220038740) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260675) (lf 91270202834976) (lf 3260675) (lf 3260675)))) (node (node (node (lf 221195) (lf 3506491) (lf 6051225687487578062860) (lf 221195)) (node (lf 102816082649251) (lf 16644137080) (lf 102816082649251) (lf 102816082649251)) (node (lf 14698537163) (lf 12885426230) (lf 14698537163) (lf 14698537163)) (node (lf 1908841) (lf 136355146301546) (lf 1908841) (lf 1908841))) (node (node (lf 12013723795) (lf 3195245) (lf 7969849211738563002400) (lf 12013723795)) (node (lf 106114751766673) (lf 126454307012636) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839151171) (lf 8265096210403906191418) (lf 5839151171) (lf 5839151171)) (node (lf 1076488969238724782) (lf 1103469879971020826) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 51129505521691) (lf 1053936880133685292) (lf 8781623065464292442182) (lf 51129505521691)) (node (lf 69823216705591) (lf 954857687458938924) (lf 69823216705591) (lf 69823216705591)) (node (lf 1794139) (lf 8412670170690432434248) (lf 1794139) (lf 1794139)) (node (lf 141303956185273) (lf 87970325725196) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15100813457) (lf 116554004594699) (lf 15100813457) (lf 15100813457)) (node (lf 15369543875) (lf 981894675969933364) (lf 15369543875) (lf 15369543875)) (node (lf 7181475939) (lf 1053962166686400598) (lf 7181475939) (lf 7181475939)) (node (lf 3326221) (lf 114360215797796) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10537279629) (lf 3260743) (lf 6125012668180596998164) (lf 10537279629)) (node (lf 59926672416781) (lf 85767678754844) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027366541) (lf 1053958868151468086) (lf 14027366541) (lf 14027366541)) (node (lf 136355080093924) (lf 16845635616) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 14295474325) (lf 3473785) (lf 7010555472807673069606) (lf 14295474325)) (node (lf 102266595197074) (lf 11543150636) (lf 102266595197074) (lf 102266595197074)) (node (lf 48933972254741) (lf 123157785346106) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056437) (lf 1130500274231050272) (lf 2056437) (lf 2056437))) (node (node (lf 103914654638221) (lf 125353654517812) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691421873) (lf 8634085127377715462188) (lf 106115691421873) (lf 106115691421873)) (node (lf 1810525) (lf 8634085142770878251080) (lf 1810525) (lf 1810525)) (node (lf 1007725) (lf 107762072190996) (lf 1007725) (lf 1007725))) (node (node (lf 15235113123) (lf 128649974693899) (lf 15235113123) (lf 15235113123)) (node (lf 98530627489893313900199942) (lf 119852807929908) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 59930162520133) (lf 15704342614) (lf 59930162520133) (lf 59930162520133)) (node (lf 3326231) (lf 104465013653546) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 286739) (lf 3293467) (lf 107763951239216) (lf 286739)) (node (lf 3557138469) (lf 9060728918) (lf 3557138469) (lf 3557138469)) (node (lf 113812943986883) (lf 136347495612468) (lf 113812943986883) (lf 113812943986883)) (node (lf 57731139018789) (lf 136347898544214) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11611119757) (lf 3195211) (lf 7010483405318030360596) (lf 11611119757)) (node (lf 11068532859376786243596) (lf 85770363109404) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1062970472298791108) (lf 123151745466422) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 61030211084387) (lf 16443064362) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 47832446984211) (lf 3375485) (lf 7305766428382346068006) (lf 47832446984211)) (node (lf 30239992635415) (lf 900814488306368556) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726246480931749908) (lf 126456320278586) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023651) (lf 1103478676735262756) (lf 2023651) (lf 2023651))) (node (node (lf 8117414157133615939732) (lf 1105972) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 141300197744817) (lf 8634103141776224976940) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510321693) (lf 125357748158536) (lf 6510321693) (lf 6510321693)) (node (lf 2056429) (lf 127553281785876) (lf 2056429) (lf 2056429)))) (node (node (node (lf 1335443) (lf 3522857) (lf 111063425695806) (lf 1335443)) (node (lf 6912663591) (lf 1026943869671735392) (lf 6912663591) (lf 6912663591)) (node (lf 57729796874309) (lf 15301640244) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003056068993060733092) (lf 14630764634) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1695903) (lf 3359067) (lf 7969786155846221561878) (lf 1695903)) (node (lf 3288719403) (lf 837755301054070812) (lf 3288719403) (lf 3288719403)) (node (lf 909391) (lf 15033172022) (lf 909391) (lf 909391)) (node (lf 9224444023324234498218) (lf 16443375696) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 101165808402580) (lf 85771235524636) (lf 7453340386469849055280) (lf 101165808402580)) (node (lf 11585104749883086422042) (lf 8633913990591875072044) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 5839151127) (lf 116561118134336) (lf 5839151127) (lf 5839151127)) (node (lf 2007269) (lf 1130507971483648042) (lf 2007269) (lf 2007269))) (node (node (lf 10805829783) (lf 128652189450294) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 5771804724) (lf 5033730115) (lf 5033730115)) (node (lf 6510272543) (lf 116556688965716) (lf 6510272543) (lf 6510272543)) (node (lf 14093884496544902529086) (lf 87971265249306) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 13221798021) (lf 3506485) (lf 127556905664586) (lf 13221798021)) (node (lf 162734700625956) (lf 15435874315) (lf 162734700625956) (lf 162734700625956)) (node (lf 972891882211819716) (lf 1026922976333217846) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 135805324288199) (lf 126459138850916) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 936845490254913676) (lf 3359079) (lf 6494019610548032061466) (lf 936845490254913676)) (node (lf 16040452267) (lf 8265123215508996046876) (lf 16040452267) (lf 16040452267)) (node (lf 15101206729) (lf 7822284280641524072506) (lf 15101206729) (lf 15101206729)) (node (lf 69826438324327) (lf 1103466581033435156) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 120409073885339) (lf 10469212171) (lf 7969885257028256448574) (lf 120409073885339)) (node (lf 12684992669) (lf 109962706092076) (lf 12684992669) (lf 12684992669)) (node (lf 123709622493385) (lf 1026926276613275712) (lf 123709622493385) (lf 123709622493385)) (node (lf 13872496543863466164312) (lf 1103509464806129726) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 123705863954589) (lf 1026926274868150279) (lf 123705863954589) (lf 123705863954589)) (node (lf 46734143692867) (lf 900825483422728244) (lf 46734143692867) (lf 46734143692867)) (node (lf 123709622460577) (lf 1026937271729553492) (lf 123709622460577) (lf 123709622460577)) (node (lf 3350935) (lf 114359947362336) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1400971) (lf 3408193) (lf 7010456379322219577356) (lf 1400971)) (node (lf 8633913991695816810634) (lf 774704901438930972) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129207314800843) (lf 1008916274136809526) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121032807) (lf 2007163) (lf 8121032807) (lf 8121032807))) (node (node (lf 1220629) (lf 3359091) (lf 7010528450110397169700) (lf 1220629)) (node (lf 105564995944592) (lf 10470015004) (lf 105564995944592) (lf 105564995944592)) (node (lf 14295916691) (lf 1008908577555529786) (lf 14295916691) (lf 14295916691)) (node (lf 974947) (lf 1130496975293464602) (lf 974947) (lf 974947))) (node (node (lf 10478164982626875818004) (lf 9328574516) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 105565935583406) (lf 11543429164) (lf 105565935583406) (lf 105565935583406)) (node (lf 6107586635) (lf 981894675970048072) (lf 6107586635) (lf 6107586635)) (node (lf 9445854497302812229816) (lf 108861046964236) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 2885984291) (lf 1053958870366240852) (lf 2885984291) (lf 2885984291)) (node (lf 125908377215173) (lf 1117002666804314164) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789635) (lf 1053965465221333078) (lf 15369789635) (lf 15369789635)) (node (lf 3293455) (lf 96768163708966) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1106053) (lf 3473693) (lf 127555160834096) (lf 1106053)) (node (lf 55528894341157) (lf 1008926172627337306) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486430125394151096454) (lf 1053962166686400564) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678058756990325784612) (lf 9150593986731289870426) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1187979) (lf 3342667) (lf 1044936278552674324) (lf 1187979)) (node (lf 103915460059277) (lf 954848888547098652) (lf 103915460059277) (lf 103915460059277)) (node (lf 1062970471896088716) (lf 136347495612470) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 61030076801067) (lf 1507445) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 10256777044239291965446) (lf 3473789) (lf 8560181054193896308774) (lf 10256777044239291965446)) (node (lf 11437512784544503578662) (lf 1008900880973873196) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 117112149942421) (lf 136351925076026) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056403) (lf 1130514568150859812) (lf 2056403) (lf 2056403))) (node (node (lf 1302559) (lf 102258474139659) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 8634112148975479734316) (lf 106115288670369) (lf 106115288670369)) (node (lf 14832853205) (lf 1035937873914544200) (lf 14832853205) (lf 14832853205)) (node (lf 2105581) (lf 90170020102166) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1089541) (lf 3260715) (lf 130854635290686) (lf 1089541)) (node (lf 95668720124038) (lf 15033171979) (lf 95668720124038) (lf 95668720124038)) (node (lf 12101532535098593321030) (lf 126452293746740) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 61029942616135) (lf 125359358771296) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 2214731789) (lf 3178845) (lf 1044936278686892054) (lf 2214731789)) (node (lf 3154468903) (lf 8265006121918684200988) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 1053967664244621366) (lf 13893198023) (lf 13893198023)) (node (lf 1941613) (lf 16443572328) (lf 1941613) (lf 1941613))) (node (node (lf 118759605141654) (lf 864776894657298443) (lf 8560262124484747264048) (lf 118759605141654)) (node (lf 105015911211163) (lf 864785692227010604) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287348821) (lf 12885606464) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147495) (lf 1130507971886301232) (lf 8121147495) (lf 8121147495))) (node (node (lf 12819095703) (lf 864793387331960843) (lf 12819095703) (lf 12819095703)) (node (lf 6644359235) (lf 128649974431796) (lf 6644359235) (lf 6644359235)) (node (lf 8523538463) (lf 119860995244116) (lf 8523538463) (lf 8523538463)) (node (lf 141303889002688) (lf 96767358402586) (lf 141303889002688) (lf 141303889002688)))) (node (node (node (lf 319495) (lf 3424567) (lf 127557845188696) (lf 319495)) (node (lf 90068884478223274941366282) (lf 15704342535) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044953874766045380) (lf 102263037575222) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 131407143297191) (lf 1053967665586847844) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5570207763) (lf 3539303) (lf 7969786158045244817434) (lf 5570207763)) (node (lf 8781505959783715651750) (lf 8412724189696705167388) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1008921229322158224) (lf 8486367067296275890234) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 69826438291535) (lf 1130491477466808342) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 8043492070650799079562) (lf 94561490010123) (lf 7969930293024530235454) (lf 8043492070650799079562)) (node (lf 35738356244511) (lf 8043735273822407524396) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564368585) (lf 128655746220096) (lf 14564368585) (lf 14564368585)) (node (lf 141303956300009) (lf 1130517869235929162) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10805813393) (lf 105561572507659) (lf 10805813393) (lf 10805813393)) (node (lf 55531042021381) (lf 1008911876090232884) (lf 55531042021381) (lf 55531042021381)) (node (lf 1013430876934635680) (lf 9150639019429028773972) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3547567) (lf 93469494558756) (lf 3547567) (lf 3547567)))) (node (node (node (lf 80999653353768227677749252) (lf 3522881) (lf 7010501415318493364236) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 8412490002516081475612) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906513099) (lf 1117002666804314166) (lf 15906513099) (lf 15906513099)) (node (lf 7047258185) (lf 16442884116) (lf 7047258185) (lf 7047258185))) (node (node (lf 46732801187861) (lf 3506547) (lf 7305703376888051138596) (lf 46732801187861)) (node (lf 3557187619) (lf 954857684640104492) (lf 3557187619) (lf 3557187619)) (node (lf 1744981) (lf 102263037804602) (lf 1744981) (lf 1744981)) (node (lf 1007699) (lf 1130512368456482842) (lf 1007699) (lf 1007699))) (node (node (lf 88521223397525) (lf 105562444922932) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015844126878) (lf 8412697176895033917484) (lf 105015844126878) (lf 105015844126878)) (node (lf 121510733373595) (lf 1117002666804428872) (lf 121510733373595) (lf 121510733373595)) (node (lf 1040507) (lf 84672327663636) (lf 1040507) (lf 1040507))) (node (node (lf 11476967587) (lf 116556688949259) (lf 11476967587) (lf 11476967587)) (node (lf 14295801989) (lf 1008922871206674484) (lf 14295801989) (lf 14295801989)) (node (lf 15504007331) (lf 1053967664244621398) (lf 15504007331) (lf 15504007331)) (node (lf 3227925) (lf 111061815083046) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1597573) (lf 3211553) (lf 13289062470) (lf 1597573)) (node (lf 125355869642914) (lf 1053962166686400523) (lf 125355869642914) (lf 125355869642914)) (node (lf 1646665) (lf 1026943867054456884) (lf 1646665) (lf 1646665)) (node (lf 128108474425541) (lf 1026940570264436826) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1695889) (lf 3277139) (lf 828747003898052630) (lf 1695889)) (node (lf 103915728511117) (lf 1026906483658768412) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465223) (lf 1035947767908483126) (lf 5436465223) (lf 5436465223)) (node (lf 109412288176133265261609002) (lf 16443228222) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 14563860629) (lf 3383707) (lf 828759099868315690) (lf 14563860629)) (node (lf 16711688377) (lf 11543167020) (lf 16711688377) (lf 16711688377)) (node (lf 9002984002601856041108) (lf 900825484362317888) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1728691) (lf 1130500274633703462) (lf 1728691) (lf 1728691))) (node (node (lf 270367) (lf 9328836662) (lf 270367) (lf 270367)) (node (lf 7121298999747529801888) (lf 1053936879261270060) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1843421) (lf 13422805064) (lf 1843421) (lf 1843421)) (node (lf 2007261) (lf 12349259798) (lf 2007261) (lf 2007261)))) (node (node (node (lf 2483200005) (lf 3506477) (lf 118760409858116) (lf 2483200005)) (node (lf 1035923583015338118) (lf 123154631475296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595147973) (lf 16643981364) (lf 128106595147973) (lf 128106595147973)) (node (lf 108203214782563847118798918) (lf 126458870415456) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5436088337) (lf 3408225) (lf 8560145016600784257046) (lf 5436088337)) (node (lf 7449468967) (lf 109961632350236) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 126452293746742) (lf 1712209) (lf 1712209)) (node (lf 1639370194860933164) (lf 1103466580496564236) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 50031738740763) (lf 85767678558219) (lf 891820490707484740) (lf 50031738740763)) (node (lf 9224227824150619963546) (lf 8486367059599694495788) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526963769431) (lf 8412724209487914467392) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800663) (lf 1130517867491098672) (lf 8523800663) (lf 8523800663))) (node (node (lf 53330676293661) (lf 1026922976333217803) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235326147) (lf 954865381221548084) (lf 15235326147) (lf 15235326147)) (node (lf 6510288977) (lf 8634085149367948017748) (lf 6510288977) (lf 6510288977)) (node (lf 3219847) (lf 114359544709146) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1630343) (lf 3391803) (lf 828743704692031500) (lf 1630343)) (node (lf 102815948431523) (lf 16643981319) (lf 102815948431523) (lf 102815948431523)) (node (lf 12175256455500754599946) (lf 1008911876090232886) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9076843046387410583718) (lf 1053968765098475622) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 12013707411) (lf 3457387) (lf 8560036935707285307424) (lf 12013707411)) (node (lf 4362477585) (lf 8634103132980131954716) (lf 4362477585) (lf 4362477585)) (node (lf 5704933443) (lf 900822188511789114) (lf 5704933443) (lf 5704933443)) (node (lf 131407411994799) (lf 1130500273559961622) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1286173) (lf 954857684640038923) (lf 8781623064364780814404) (lf 1286173)) (node (lf 69823350956087) (lf 8634031084182186917932) (lf 69823350956087) (lf 69823350956087)) (node (lf 16711950553) (lf 1116998269160849472) (lf 16711950553) (lf 16711950553)) (node (lf 136905775456441) (lf 81373255860236) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 123705863938193) (lf 13422362635) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111478853827) (lf 105561572507700) (lf 117111478853827) (lf 117111478853827)) (node (lf 9445746396616225063072) (lf 1117009264277127252) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3244301) (lf 107763145932836) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9887652997285959254020) (lf 3342661) (lf 1044936278015803404) (lf 9887652997285959254020)) (node (lf 59926403964941) (lf 85765531271196) (lf 59926403964941) (lf 59926403964941)) (node (lf 15906463885) (lf 1008922871206674486) (lf 15906463885) (lf 15906463885)) (node (lf 136904835915977) (lf 16442933274) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14295408787) (lf 3408249) (lf 1044936279626416164) (lf 14295408787)) (node (lf 3691405331) (lf 1026915279751774252) (lf 3691405331) (lf 3691405331)) (node (lf 46734814781461) (lf 981886981804605498) (lf 46734814781461) (lf 46734814781461)) (node (lf 679987) (lf 1130534358689366042) (lf 679987) (lf 679987))) (node (node (lf 103914386186389) (lf 123154631229492) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926223028256) (lf 981879285223211052) (lf 175926223028256) (lf 175926223028256)) (node (lf 1126020867820175514) (lf 119860189937736) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2056427) (lf 96766955749396) (lf 2056427) (lf 2056427))) (node (node (lf 12013854883) (lf 123154362794070) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 14227767348) (lf 1630279) (lf 1630279)) (node (lf 59930430972003) (lf 1053968763756265558) (lf 59930430972003) (lf 59930430972003)) (node (lf 3227927) (lf 130853024677926) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 15570763880) (lf 1597575)) (node (lf 125355869642884) (lf 1117012563415990362) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933703852103) (lf 1117015860944044084) (lf 48933703852103) (lf 48933703852103)) (node (lf 130307766132901) (lf 128657491050586) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1302663) (lf 3490133) (lf 828755799991205910) (lf 1302663)) (node (lf 8707709976289488486540) (lf 837755298369716252) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 647243) (lf 119855223881782) (lf 647243) (lf 647243)) (node (lf 131407411962027) (lf 16443293766) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 12416458901) (lf 3539327) (lf 891813893100847152) (lf 12416458901)) (node (lf 34638576050203) (lf 7822257251347178405932) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973401671) (lf 954868679890862144) (lf 5973401671) (lf 5973401671)) (node (lf 958565) (lf 1103509463195516966) (lf 958565) (lf 958565))) (node (node (lf 4228112407) (lf 123154631229494) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933327044768) (lf 102258474139700) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1810589) (lf 1026937269984608340) (lf 1810589) (lf 1810589)) (node (lf 1810621) (lf 111060741341206) (lf 1810621) (lf 1810621)))) (node (node (node (lf 11074117765) (lf 3375413) (lf 118760544075846) (lf 11074117765)) (node (lf 7046832165) (lf 15301640203) (lf 7046832165) (lf 7046832165)) (node (lf 128107132035269) (lf 954865381221548086) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608643239) (lf 1053965466563592288) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 14026940557) (lf 3424613) (lf 7010483408616565243930) (lf 14026940557)) (node (lf 12819243183) (lf 1026906483659030556) (lf 12819243183) (lf 12819243183)) (node (lf 1513254010252492816) (lf 16643981366) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1941733) (lf 1130496974353940492) (lf 1941733) (lf 1941733))) (node (node (lf 102815008792731) (lf 1026906486276390940) (lf 1044943977549987910) (lf 102815008792731)) (node (lf 12685107373) (lf 7822320301741961707564) (lf 12685107373) (lf 12685107373)) (node (lf 66526426865737) (lf 9150593972437638709312) (lf 66526426865737) (lf 66526426865737)) (node (lf 7986667575) (lf 134705745166440) (lf 7986667575) (lf 7986667575))) (node (node (lf 10625756967207516225552) (lf 12483387450) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161633475) (lf 1035930175722176564) (lf 14161633475) (lf 14161633475)) (node (lf 12986944727638820388896) (lf 8486529211176512684116) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3285391) (lf 93469226123296) (lf 3285391) (lf 3285391)))) (node (node (node (lf 352267) (lf 3522875) (lf 6125012663782550487052) (lf 352267)) (node (lf 129205167055019) (lf 1106046) (lf 129205167055019) (lf 129205167055019)) (node (lf 15772278987) (lf 1116998268757737526) (lf 15772278987) (lf 15772278987)) (node (lf 66527500755045) (lf 15704506474) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161207443) (lf 3285391) (lf 8560145022098342395936) (lf 14161207443)) (node (lf 864788446912544912) (lf 1035913684658733084) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839151123) (lf 8412670162993851039802) (lf 5839151123) (lf 5839151123)) (node (lf 131407344681134) (lf 1130491477735243802) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 15944730714125) (lf 11543085067) (lf 8781695123058330501190) (lf 15944730714125)) (node (lf 96114251522628260181950494) (lf 981879282807259180) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6241869907) (lf 8634031099575349706824) (lf 6241869907) (lf 6241869907)) (node (lf 141303956054201) (lf 90169349013516) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 15101075617) (lf 116557561380948) (lf 15101075617) (lf 15101075617)) (node (lf 125908377182403) (lf 1008916274136809524) (lf 125908377182403) (lf 125908377182403)) (node (lf 6778806307) (lf 14630469718) (lf 6778806307) (lf 6778806307)) (node (lf 3162383) (lf 118758262374436) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11611021453) (lf 3342663) (lf 6272586620770541846548) (lf 11611021453)) (node (lf 59926403915789) (lf 981870486713958428) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832771213) (lf 14227767350) (lf 14832771213) (lf 14832771213)) (node (lf 128108541542600) (lf 16443015204) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14295408773) (lf 3506553) (lf 7305703377987562766374) (lf 14295408773)) (node (lf 1387172460461703204) (lf 1116987273641361452) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 51132995510293) (lf 1008908579568877626) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007267) (lf 1130507970812559392) (lf 2007267) (lf 2007267))) (node (node (lf 121506840682637) (lf 126453166161972) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691389105) (lf 123156845821996) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510321755) (lf 123158724870216) (lf 6510321755) (lf 6510321755)) (node (lf 1007709) (lf 108861583835156) (lf 1007709) (lf 1007709))) (node (node (lf 8338730055520019054755) (lf 128652189450326) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 123151745466420) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930162520101) (lf 1117021358502264918) (lf 59930162520101) (lf 59930162520101)) (node (lf 3162395) (lf 108863060230186) (lf 3162395) (lf 3162395)))))))
set_option maxRecDepth 524288 in
private def p39535 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdbc1b882c5248a1edc91d87b71cf2045408e92530f66205473e81b9037e05642dc8ecaa4a7013c15687df011a494625084a5249f1de43bb8ea5238a3a82926c0051d090446026808d107a0442925c2ff23de0c8a924c91710a9491e058923908e239b2922c0b51cf9490e39182ff24021d22920d21d1d1148960c981991dbd48863bb8cb8a42f24143ea51858df21e0c8c288e69e6b00fc0444f1d920a20aa09bc1371a0d3c2e0c8815b011a01c4782c7df12061f4a76ac87f0f8f02343e387e89da31f8c0464ec5811a0ffc3f1887b91e621ea761c04f00a23c7275fc3ab0a5210123dbc065242d001675a80050f6e488275dc069095202aa3dbc88b243a0b2402a878b0f121dec3bc8777244a0dbc1178099014e063c0d6802b03c607b40c4846b1da21edc77e8ee91d863c2c7928f3502b615ac1398a6c8f6f013491d8ebf1d8a1edc13782711d753b161568f011d8a3bc405a815b094e3b8275fc78b0f1206243bc8ebf1e0a3b9c77d8f2904f2056c2b58a6c9da306bc04c921d1da23b52002c2c900aa484400252218f161e143bd922103520e841b3523f907a023291ec8f30fed20f63fb88f30fc51f0e04687e705b21f0c41e523b80ba017c773523981723aa2911c06302f63d423f9c9030fe53c3e1058afc9dc301349114005800a3b66164845b80aa08ba002c78b0f0e0b24031923905363ad43bc8777002a009c015921f2442024c053818f035202242358157000a06bc91d4005804e487c0f1878b0f0e0b2491c829b00be0acc76c804d000a3b847748f3501a2129c2b5869108b648bc09d4ef991be2012770c26f1d4a1ede159805f0ef21ddc250869116e2093c41587b70fc2023405a856b1dbd00167858ee11df23c3c06880b50009488616492209db31e2c3c382c924720a6c3bd836f1da3009c90f802b0ef21ddc05381af08d63b5c7688ecd1db209bc348856b16e148ee76a8efb1e4a3b9c79480b5055a01740688005894e15ac00252398ef61ddc0fa826aa46f1dec1bf8366a46b0dc41b3523382e248aa448c9051001222e3c587870ef61ddc14f82a300ce0b140f7826a8f77125c028819d011a1f7c3f187b30f76224443d84bd0b420ff23dfc9050fc1001609d8801100a1edc3df87e1111602340028456a46306a43bd82bf070a0daa917c80511be222a916c815037548ae3bd877902a301940a852298f161e143bd8367244f0dbc15f83a0a44b1dec0d4838106d5488e068808d0fbe1f843f187b30f6e1eec40a88010fee06ec09d85a1021948863bd836ea43f06b490547ed920a1fb290ec77b0eee087e033821e903f1f0c40f521b9232234e48588d2a42f1dec3bc9216843f0b141334217842e005410f52198ef60e041b3521781b605527a8c03d01113d363bc87770946127c7a691c51ea14856049809506dd484e02a82c9242307b4117520f8e5a1e9c8ba8746a41b015c1d88410922b005c01582148fa31cd43d389150fa2241e4838782a4171dec3bc920980ca05528bbc53916d50da6396917686cf0da40528366a40f029c1b548538e520f842cd85128f9f1f3c42947c98646215442b87d10f9220fc47a884d05fe1d2411d830ea3df47bc42a41f983ee07e438c51d9868a167c8ec52058e4a153433b87628f9b1f3447f520380fa12428f2d1e510a9480647b8841921621023e5c8f90f9621a41ba51ff85a20dd28fec7b3112212fa8fdd1ad005947e63e88864a3ef0ddc18891f590ca212e48b884aa3e703f40c3484390860ddc3e58868a3e324548f7c917107d47b618091af8f0646bc421474b8e3a1d2a8aec53507f645728f5c2eb044e0c3a475c8eb0df1227647d889c914f229c48b8808a3d322ac45d885ca3cf245c45351e5922e23d28f1c1d90bad228e48b88a2a3c31dec19a833705f209928efc80d23bb23ec42151db8b3e01f40eb8188a3b307548ebc07d031147561a287a0a3a70b0c13248738b361afc1f684868f630f44006887312061ec28e8c6bb0b22119424351cf8e4e188c3cd8512a39b1ce41ab830ea3971c8429884d30a0147260f881ef2381471e19a91c100ce07bc1628264a38b01a425783b908d5470e8e19049084240fa3b5c7a90ed5470e8de904b084640f219cc77b067e0ce28e0c77b067146fe1a187a0a37b10ac20f9040a377015c20651b991be1fe28dbc057095e103c31ec63d0c8e1c628dac09d014600b28d9c71f0c2646c63c188bf235f23ec48651ad83e207cc38c51ab80ae12bc20651a980ae1d8c3a08414a34f036427651a58f561daa8d1c7410ed146862cb8490a33f024404f81e0a33b1c943b5519b85ca466605281e0a32f1ddc3bd8d0ca32b03041c782e4a3270b0437045cb8b96170c3d051918ad63a928c7c78306ea24244858866a2cf24343e5884312121f2447b9166a31b1b0c38787012317167c1a387a0a3131c3c3808345230f167c3d05185922e241a8c1c1f504c5460638e87490c1a45fe47b88bd921622f28bec70f0e0245ee36191798b2e1e828bbc7490f4e45d647a9173922e24528b8c0e3029d45be8b78db90a6637a28b7c5370a7a368a8b6c71d0e661d2a8b5c4e509ce00b28b4c71d22cf1d2c37582fea2cb1dd4179834d064108de0fa82c3046d34668b285370a7234628b2cd170a8234aa8b1d16318c6150464351638a6e14e46335161844e09023a3c71d0e8d) (q (ReplayFast.packedGroup 6 0x2dc7804f29863e1e143c485d30ad64ad225dc4bb07f93bfe7a280b71dfd3c6e73e80b71d513c5678a82b1055e3c6a78acf151e4d03262598ec3092648ec0468f2901913d2616082e49e534a143c287890ba639e474c831f1d9e4ad2064c7e1120a20047938f291dce15ac06447f191be1fc2797c2bf06dd159e25892a48ac3159c2b091849e4b3cbc7a48f24a583018c034848c9e2b0ad478a52bda57a02aa95fc155004e08ba95ec0bd01820632942c4ad24e933261b98cc898ab4a1462a52bb863e0c2462152b98ef21ddc7138e1f0d8e386a956d2ad1d694ade0468ec90fc14ad63bc877b19ee33c42d28ce49c3b18d470e400b8016115a94dc77725354ace43c8ec9920a221a70ec7a51c3903260518113033602a404e805d0eee1dec01380c901a609ac09e813b063e3b2241ec08d107a0432958c0bd25554abe3bc877708d701a42354d078ef6341a956c2ad056e3c5a955c055057a02aa954c31f0d22342a22ac2cb08a949d63bb9274a54b1ddc95252a7812e02a417152a585961b7a951c2ab056a3c5a950c7770ef634443638d0aa4ef0aec93b529f8e7e461294bd29708d547f604691fd0fbd3cf608c8f3ca53b025c172529b8c5a1b6a94cc7890f0e123294bc01f01554a561378222a5270b3436f52918ef6019c3bb82c704d600ac3bc84b108d54a3e16386dea51b171c2674efb8ef21dec18f87a519ed1fa63f4808c9d933bec0ac8ec8a50f024c05282e2a3231f248c88ef6959b056c3bc87a50ad62b3222ac777250d002e158831f0012002c09e845504a14a2e3ef808c9e933cbc1558f269e433c8415b82b91e353c8679082b51e914a2605286de91d3242c47486f8a50b1de43bd9285069a0d5c67b4c558ef21dec62a8d3506ba332241dc0a7014a20ea797c2b1054e3cba943c64f0dc53d362538f4ca50b1de43bd8c9f06a2310a941c26d05bd4a0624f808ca4ff48f440147bf801a02343df87b4906322cc418526b83de49aa93ec0a9099d21d64798874a4f707bc14f487f90c621fa93cc37f05c949de03187770ef60a2c133527585821b7a782cf05011949ce01f828d24e307bc10a526f8fc202325e9c06717a549b66fb8378a4d71ddc3bd8067051209a20dcc157037149a60218828849b0c7c12652678b4238ca675c05519d5499615f836aa32f02948cb526380be093242ac71d10a9498690580d50319496616a8378a49701943c587890ef21dec0098043007e054c0aa81a5031948c61a88374a4530aec1354bd38eee1dec5e94d5181ce3542910c91910af242c42b482f91be20ba8cbc09305c93cee06082e4881b015c25583b108191f6e41888b30fb53cd603180bd05263cd2796c1d1030d39a60ef85d69bef23e443447c78f8e22525e9c1f5058609aa3e4c7c917a639a43bc8777193232f42d48df6845f0af41174f198e923bae3c188f712162422734c35d0eee397a70cc845104b23944124e13810e06326fbc77719160d747004d518a5a04a23e6c7cd113d33ae15e92108f931f245e9c7790eee1dec67991970b5233aa3e4c7c92441215639687488f9349643b687770ef60bcc42a82010f920d9c734924b17a51f2642a87c91e76354477581a92462487c91980270026222c10a4d51a45206b477547c99aa21ce43bc876d0eee0c5c93087c91e5922a648588a890ab354439c82f30eda3c6493187230646215442c891711f620fc42782ff061e082c11392610dfa1c343c38e1324ca1de43bb8e190b5237da709c7790eee384c2d48deea4cb19cc31252639aa21de43bb8f2d981e16a46014f198e721db438e87c91e321d2447b890b10ae490278cc6fd0e1a1e1c3bb865d0cda189461247c98e3a0bcc3e44d5185e61db43bb8d511cc21c7439987c9186935461798777186a1c8c3bb92591aa21db43bd832310aa245c41f83171e763bac0d6836f05920afc61a8f191e5a08e417f52598eee1dec1b883672442397c3b682f30646216447d884f10aa245c41f8e690eee49648e6823905fe30c2930c7771cc21de471085a91bfd497e3998749061e08f41ba48f991f623e23f3c7e70119226e485889aa4bb1c8c1768300a4b71ddc3bd8b27172e0d4459c5259a48247e61ba91f910a9495e17682fea4a301943bb877b24a149560d6836ea4a309a41338027014a482a8b3d1670f051ede0d587b6a49b01943bc877b01aa05d40a9524185e60d7419152238176488a91ac777059a489625686dea4331c74176832310aa245c47a8748a3233b9c3488ef09ea313548c2422384463a52767d1911cf13b3625680aa8f671ecc1b7483b8eee1b7a3fcc0d5243d088e16882230ff24932414c1ed0429207604980991ea10b6639182d88447088c3fcc2cd0ef60dbc16687770f67029c36f42d985da492a111c223031e486416c87b32416009c00982151d951ece9128ecd03223b3a16cc223031e1edc0ce8e7884473ad4154804f243a1ecc5cd8223103a047c73a8e891ce2017c0f480cb02161fe446f882f05b2093c9239240903b3ad490e92451d12494491a42d9809e1f9440e808d0d9e08aa111cb9b1d6a1dec1b3838106e24874111924505b23a223e1c24f011a1efc41542d980be0aa402787c305b21b2c41d824f120620a291ac04f1d6a0ab402f877b246a1f0a929c0b11cd9490692086911d493b2e11c8e808f671dec0d7921906ce) (ReplayFast.packedGroup 6 0x21c442f484990e2212241cc8711071209e4388826902721c440948b9917622e2455c8bb1155227e45d889e902322ec40848d791ca235a466c8e51199221647288849183239446047c5922e1f12468c91711a1231e48b88c690c7218c47148b590c622d244ac863112921de4318876916722cc47044e191be138235bc9050d6d1ed648287b48f07244c3c148e792221e0a46ec9090f0522be4878782912f24343c146f991e21be2447c8ef0df1218647686f88f8b239c37c46b791ba1ada2c5c8af0b15138644b84e0801b1f1400647c18f8200323dec7bd00191ee63dc800c8f6b1ed4006476d83221db2117c055045d20d63919256905f1d04902481580ce474a3b5c7250ed5201639291a290031c948d246258e4e1892353c7770d4d08ce02a823284630154118423580aa08d2135c06704d5098e033826284cb019c132426780ce099a3ffc067230509a60338268866b1dec19a47638e4a1d8a28ac7290a2915d63bc85748d571ddc35545778ef215da2bcc7790af115ce3bc8572881f015c207411380a6044a044c0630111188e39386228c571c9c31546278e4e189a314c7270c51146e394851a8a2f1ca428b45138e52144a28cc7290a311aa63bb86a88d5b1ddc35646a58eee1a923b2c7250ec91da639287688ecf1c943b3433b8ef60cea19bc77b066d0cce3bd83328fef01948b8414f80ca053a0a6c0650299054e03281528af71de42bd441180ae1042209c05708251f8e22881b88fc30ee48d5423780aa08da3efc6bf0f411f562f383c28edb0174066815902711a4e2f8802c8d1b1ebc3d04493908a06164728834830706143cf818288a71b0c14d44158f5a0d0c8bd439f80ae10521cbc82f10090c764598860837f0e7c3c983968373002c91b8e9482ab218c447408d92061ffa005c155001602347528e9900c20694915816f02ae48cc3db8e8d1cea494c7368e71055601340cf8031037201bc3ea89050fc24a020dcc26d04e24944744408d9d323a940aa81b917a63c943c2878b073a002c03087b71d1a491473a8e7d009a067c1b9831d1ce2032c24f808d0fbe1f8c48188f3102a1fdc0df810d0b42315218ece891d1a39943c587790eda1e1c3bd924d1cda0a7c138925b16622cf458e868d0d260c720dcce991d4a002c3c2878b02aa0e7462a81330f92114c03092a30f6e206c03287790ef63a1474692451cea39f4184819f06e602343ef87e3120623cc40a87f7092639c406a81b902a5124e065810a82ab124c02a800b00ca1de43bd8155034a4afa0aac493001605547a1813300aa2f4c79387c9045e1a440138eb52416029c95247a38542115605e82e482ab002c09987c909262f4c0058ea51d1205543488eb482ab39f40ca8061057a2f4c02a80650ef21ddc3bd8455250a3324400862d0dc608c4053802702a9124e00580650ef21dec24981a502aa009c3d187770ef648a23d1c00b0926069491981330f921e243c38ea51d121a443d18eb48927124c74c44bd8b7a12f2249c4930015221e1059180903701340278ed2892704cc3e487b700ca3a147528e7d1cea013c15a8061032a0c242498eb509421a44744925124d649dc1368e811cda02bc01981a28927018402787770ef60b049428ea91e36125404687e311e6206c249822b03c607a41358e8889270b0494d40c980aa4842005ce791d32221c18f849300162f4c70e80c89d9707b469a4e1d9c3a002a064cea501923ad270ecbd31d1a1e2c3bc87870ef634d40f68e81053609bc7678b209a6b0b2c22d44938926002c06082bd05ca0e3c74a4cc9857a1ddc32286da910f002c5e98e8889273a643c2878b09260e74443800a959b07b410d488797a62b32400ce891e363aa47508eb10562125402883ab08423b12249ce991d4a221c0058bd3250a124a22ac4b308a9124e4008e88801739e40058e9881931ddc3bd92a91d11002e7528cc90f0a002c3c583991a6a032408c84929a6b002c74687850f16002c1ce80c90ef23ad473e8ecf06e61e9469a40c9801603243bb8067058e1dec13581ef1d1a3b2c7424a9d814e4a22064ce1d1d12002c0648ecf02322a723f2c7e5011938763c2878b00160e745664cc98ad63152566c7790ef63a247468e7d1d9e0c7c6644a9d8f161e141cc8c5490030c7c400400b9cf23a640058ea4907702bc785400b801620ec249c7791d0a39d475a8ecf0612124a005c83b0016069c443c78b0f123ad47678e7d1df63a2493b8189159a39b241dc83b001520ae2aa85d690031e143c485d30ef21dec7678ea91cfa16ec678400b9d321dec005877700ce0aec135801d24ee200494c80c5095602aa400c8010e0a1c3432d87791d0a3ad47508ecf1c39200600592770f121e1c3d1d28509191586013801d0225068e78280728017002c0ce81a31dd912ee54483571539124e3d28c9e8017002c73c431d8f460c742b0400b80163a24064c7790ef63a1473a8e991d9e4aea005ce89001646443bc87770ef63a647528eb5063e1a447678cf2801749d473c80c91e7a12cc761849301923a2478a923b001624143f08879011a15ac2598ec309264a143c487790f0a1dec74c8ea91d420c7c1d58cf7097633c408d85cc8977169425d400b8926221c41588010ad6002c74c40c9a50a3c5477f8ef31dbe02dc06492749dff49d49428e891e2a032477f8f291e9e))) (q (ReplayFast.packedGroup 6 0x4e9282cd059210e057c83550bf90ae2132833d067217d4e9e9d18310a103212484053a586221d2c9d1c7cf12014e86010801102054e6603480670d661ad49cc89a6a73f133c246539d85da47b29cdc02100221ca40815399a352268a9cbc9e70a7a28aa9cac9930a7a267a9c9c06300ca16649c8c1d303114e3e04d808f05c54e369758896a7174c74280508192021d22833d08102c6419a82cc15902b641629c4c723108222ec13f83048fa31dbc35986c70fa14e1e359824b120e492419041fb83f607f438c53858e3207f48e0538380be0a9c3f3538181820e3c16f537f81a220f29bec1ad065e05329bdc7350f4d4de60d480aaa6ef0e3c17053758966104a9b9c1ef04c54dc683b8031211d45a61bb886710d2210447c9168a6df19ac6c6536d8d6a46ca9b5c6650cbe361a9b4d17f0e914d9e2ee8610862b3bac8b6415582aa0032186c30d0dd60c529b2c56b08ad1f6e138806f0fb6498a9b1c69108b14d8645c88e69ddb00e4776535f80ce0b14055535da38a4d6e35d86a6a6b30384904483d809a20f293fc0cb02be066409c927f02194d5e023862104354d56023802ca6a7025c04a86dea6a30b741a186c300fe0a7a9a7c6bf0c514d360d580db02254c962579324a47f064c91f810e85cf1a5c1a5824906650b86173809505c14d2e8ee88689c27167c7095349986e19b461353478aae1daa9a2c1df0b2a17429a1c5db0c194d06269852f0a054cfe28f8502a67b155c2cc85d0a6771eac3d053398b2a144a99bc0d502994cd61f0851aa667144c998c7130c454cbe2718852a65b0b141b6532b89c6144a994c54926254c9e18b8766a64b0ee420753238ec61c1c312532185d6212417f531f8e2a18a298ec89f11cd4c6e0d985d0a6330bac1ab931786ea473498ac23905fd4c4e2c784e30a294c4635892bea61f138c28c432586a20c92986c591010e051c0c5530b87da1462984c53d0e954c1e1f3851aa60b0bac1ab8310a60722bc46b8698a6030fb431452ff90b2477492e52fd84b60ce297dc53325da140a97cc5e50d494bde2c892f588ca15ca978c59325e14bce1e28512a5e3051c2ba51cf87ce473a977c5e900594bb644f88ff0e954bae44e8502a5d31cb43a5436b858a0daa973c8f70e954b960808518a5c717a42f3802ca553161c95452e18a7a140c28080e7078a063424881b3096e16fa96fc4e30ae54b7619f87a0a537160494d4df79bee0dda96dc1d7038e02aa96cc0fd0a294b5e077816aa5ab20e414252d38a661d2a968c53325754b3e12d86a6a59b048c0c352cb8f061b943a552c9920e0bb49248326a58f3bac3a352c584b60cca961c2ed064d4afe030805f25454aee775874aa553017402d92a5836e05a2951c5dd0d314a6e26a856ca4ab0b141979254a533018c05d80aaa517004c10a52898b3e47641a280ab00c6062221ac3b1086a46ea940c043043549de393821aa4eb17ac352526b8b32063292dc6c3091d495e2f586de8bab15542e7c5d50f22173a8d5c06f235606ea085c19f0612042a929c0d5034a05bc0a6524d816600d403951a98d7246a2920c14d02a2038c2b9523b81260b8a482c44312091a4e2f98692877b0ef41dd8718871b0e541c687a0a46f12ac2075233818a0b92916c09306c948ae02981af015548a61c487a0a4331aec35552118bca188a907c59b0f41481615f82e4a3a70d8c05551c78dc21b7c8e1c5eb0d5546de0698112a357485c40b51a98bca1aaa8d2c7ef0fad468e2f58656a337023409d519185da0c828c1c62d0cfd45ee41a91ef064145c62cd85149e9f00ac10d4f45895646ea7a1c2ff1e7b2104794c86706e93c9e08691b90f793c5692489069e170e0c3d04f05876246ea780c0f31dff04343f987ea9df721c49164ef3859a1b82776c4fd01e53b868e482149dbf03cc3f8c7f10f793b4e1d8839e9d7f007410a4e718762103a732c7c5107d38761d283fe853b12ac1cf4299853a1e7414c4cc98d761e8262ad1b10c21245e31083f492270ec41fa49118d7a0a7a487c78310de0dda1dbc3b7076a1c62486c2cd06d9242e1878909909620fa482c7610d01240e0ce8ee08f7701743dd41a380b6068a47dc733243123ce1dc91b6849b017c12648f1893e3afa1b4c76f06d123be39291a891db19748e148eb8ef6471a472c0c123350b663ba82d891c71dd492048e18086085246fc76f241d1a6e3b8869a8d331dc434c46978ee21a5a34ac7710d29183e38f860e8c231c7c308413980ba04e2039c05b00e501de02d8076849f017c127413b80ba04ea09ec05d02791006028840087ff01441ff406f80b601ba22cc06108b10ff602883fc880b0144202440380a2100a115c04f04550436026810c821f0134087410b809a042a22bc06108ad01c602d807080eb016c03a43038e460c0a180c72306010c1639183048a0b1c8428245098e421422283c7210a0d140e390850285ff1c8c17f425180be09423a4c71d0e910c863ba83208adb1dcc2b643298eea0ca2193c775064d0c963ba832486471dd4191474d8e3a1d32280c7210a011e9e3b787a68c271c7c309460b8e3e182a306c71f0c19237647d88ea919723ec465488391f6220a427c8fb109d208e47d8822917f23ec45f48bb92162372419c90b1065202e485880a8f7323cc3dc47ef91e61fba438c903251521be438886e90bf) (q (ReplayFast.packedGroup 6 0x1b413f85970afa1e6c17987330e3a1dd40348067127627842c88a0f09aa04d44478a2b23521aac51385d90d6a4612447c2f30d663ada1adc88f113e140213fc9a3146101b64b0806300ca01b413f88e7068a0d6a473c96100da239c13f90790e3a1dd449c857f12661e0c4248931127e249c4a8c20f106924c683c89390afe1c743ba8933117623dc3c188490b36249c399925d0e96039c2968541260e24c2499c06900ce1acc35a8941235224fa13fd0e704fd24ae2cf848c84ff0e2447387330e3a1dd403180671266161429e89270e9623dc42088bb106a09fc13a907091cf16cc38e877500c601949cc892b068a25449ca89930b0a239c44f81d10312060c2c980e7218525461a2806300ca0d6e2ce81d1031101b64a8806d132641e44cd85a1132d01b64a8858712c21c743ba838920be01b435a88bb11ee0d6c8b6853713bd0d6e82f838912c2254438e85870eea01b435a88bb11ee1e0c42f82f320f20d6c191813522da14dc4fa435ba0f228741ae85a114150d6637086ac80db1ccc2c3871d0eea01a4031805900ce019450988bb11ee1d2c29b806d13fe46a44fd406d85e6161c12590872192427c838911b06b60d64036849f26fd284e034806300ce1abc3598a412352279c2cd83ed091d25462c389610e3a1dd41c4853d12a2284c399874b11ee22ec35a8a40a0af1b143d34a138a7a161c38e9399117623dc3a58731132d25462c3853d1426227c27781570eea018c010801112a203bc08185030dd21d2c82b938911ed25460348067235214f42c3871d0eea26b48b688f712a222ea509c71d0eea23fc473916d2731259e47b884124b90e26509905f062e29741c489bf12ce258282ec48f091a131c1fa505986023efe42489010e95259e7df809b0046116c1c7837f07220d0c0318067135a1ccc4b390590d820a84100898b106a417439387a1109225242ce8599120227b49848a30a0bb055c9cd920f274141661bf838f12ce0d0c031806700462904940905d0541259e0318065030625247639059063e259a82ec7330d5e1af4529905d0416262a82ec5dd0cda46027dfc3431f5b018c033829f05321b049d54f938a8e144a78ac60d1dbb23044224a3b85d60c021c4c389137d268e1a2806300ca4ed24cfc0e703150e2682f90e70712008c1368011042a267c0338fce933f026c011845b04da019c4cf8fe50136018c03389a31f263d841bf93811ffa3efc184815b1255267e136809b011e018c033806520c641824bec71d06ba0da24bac66d14810e2604d826d011e0b8c1c4496780c6019478a905887130e243cf8791013602644b3836f0739259e13680630022008c1c08967063e267c10a897492cf09b4008802320d10e2682f831714ba09b45098389071e259c51d824b1dba25f482e4a3b80ce01947d64967a1ce077c4b349a384723fe24cfc27304de41d24bec0690022019c01182192352294a4b3c38b07260e041c7809b0046116c136806900c6004403382151346259c51d831f20de46a44be897492cf1dd438e899f2732259c2c38207210746bc41a4a3b84da0044011821500ce42644be87270fbd0e2618b8a5d21ce0e2451d908312923b1c09a93a1218341e450e5083a10641be125906f040e260a841c06900ce027404d86bb20ff471c354506f934e4ea43999079272e1d2c4c1905b91ee210441a4a3b84da0044011905b147641a676e821520b9416e04d826d011e018c033806520c2416c860906384f20b8c8634edd80c60194139826f20c5268e13680110046085404d845b00c6019c4958927040e417484c831f12eb41bc13890ea8713439c4a4826d0022008c4d1821507120dec82f90e700d2019c83489751d8e416476e831f235225f482e497584da0044011821507120dec04d845b274241e44cd90e312e941a613680110046085409a906920b925f6103820912f941a6103898a9d6f092c77249a38f5a0c5c52e90e714263adc4d189491d8e092c35d8a52a0ab17743064edd9d8e092c04d809906de4ec482c4ec780ce41fc763815b02be420a763d07f00c6019c82a815920d13ade034801100ce008c03287a10e021bfc9cd92770af21aac76e8eb712ea3b1c50c4edd8022008c93b8067124e2504763c20704963c0a75bc06300ca04d475b8ec702c63b72509c09b013201a41b7800a93474e8483c802304da2384509809b04da023c35f86bb13460b8c9db4a13a74241e4011826d11c21eb41798a12947709b49c74a1384da1c7404d808f0d7e1aec171839d06964edc49f8a131476160c84353b780ce082482e93a904963f3a9d4d3a912814ed62cc81d90311439e04e809b0132006403281d12511438e033820720ba426418f8fd4a133439c84c830921c54ece26a8502a187140c26a899aa0f301a4032858f20f142ee2819095860241f642488a0a0bb018c033806520ba430413890c2a0f3138c2bc505b8022008c10a4f159e2a0c2483c909502c6416a82fc0990042044a78ac06300ca42ec83e816320bd3b963ba806700ca0c9c7728f14a17b49dc150507f80c6019c0329061217a058c83f53b1934e0d7452a4a25944a0d744cd53af853e4eb604d808f05c94eae008802304354ea609a8a18a74b1dd445d495192a21acc4c1538794a61acc4b050878eea4e1a833ca410d62294a82cc06300ca4164833506b8e66) (ReplayFast.packedGroup 6 0x1f1a842d0e307230e4491447c7814602449e341118a22128c00493e3022216ec3e341119d2604440298f6d0342012c26080b70f8f04947b844c18f8e1302749c05b00c23d5c23a8f809d1f24043a64a0d82464f8a503c24b22c927de3e6874c8a2300249f1812300ae3dfa004c009218505de42483048013002420b851108da11ec5068e9527a64f8c0298f791f2e406429490bd0b8a1e840bb8fb10aee15ac4f845118012105c9f180a3012214444fb928d210927de02993948013406c86184a3141a4f8c02a805308424e647bc8fe91d1e3a4c7cb939b024206842948fc3016e16ec4fb85d30eb614b4025923f140a002450349f780a627dc7cb4a0d882e4f8c74a879b0f224f4c2c893a108e611e42cb901b1ef240647d8856b024228342dd8fc2a7d7405c20d9014a7d31cc43a553e78e92480418053e380ae014c9f1903f27c23e8a004c00911bd4f96211842920614f8e02b805327c63e742908a00a7c7147c50053e18a5228024fbc52913ed4f7e76e8612a7bb015c80b901d083e406a9edcfb527b30cfc0a653d7a082106c81c53d5a10228ea9e9c01f001e1ca439383f4a7a300d413881a2a52b4a5474453b38b024eca7dfcfbf24b9264e00f800f13254f3e35f8682a79b1bac180527991ee0ebe4208a3a8617105c85e411180aa3dd40508091056a0aa47bd92791eed002631a82b71da221ec2028009075e0eb4088830b060e1d1c9e5c7c511e94f263e68746a78f133c7c14243908a209412153c5883a40d29e1c5dd0d621832882c5e30c493fd68828ff4a7831a0c34085e30c5120ee02e883aa77f176c305465990820c1232ac6590e0e195248bc01f001e245a0bbc01b001e05dc08153bd8c42430210cc621052608629ddc59b26154ee623286a4a76f0a5c16f523f86120ad491f53b58d86021c24853b18756115a9d4c19926fd4e8604f801b029e421c9044fa791ee3dbe42082fe9ebb082c41a496792ce1d327adcf5b1ee23d5c0ad8f6e9eb73d6c7ae815f1f4d3d6e0b181591eb546968d280f2a737016c0308f6508ea4062490c92110794e6602b90170842407a9cbc05700a63e942108f9ca72b06cc09350eb868243aa9c3c0571efe10647be53098d821e82969c4d30a013d0e1758f42a4af0b94804525393aa14ec51651f79cca0bfa8e1c239201946fe76e82fea237195c92b8658a2330dd4437891ea20b08e48074e13868e384a875c593028e061a873c8410601438e050809105c943662c987a0a19308ec82550c780ae0154862c5e30cad430e02b9016a183003c00e821aa17b028c04884cea1771e6485e509f8332066c8fb5099a3ea0dda84bc7130e2e07fa403c33f06691f662c9818c849b0e9420d83fc827312cc20740078bd61ab2001c1f908b5000618f8271000604e400080070fb5000e4038ef910621f64126800300dd421e1a09186a10715ac09e47db854e1f6a83ac04d03421f9a838c0bb02e202221e0c3c10e3141be048808f07660114016506981be044a832c3f3008618a2831cdf70e9941760bb93369dcb0d1c0c4926b01aa482275bc7310e663232520c4510aed28de468883e914f23dc45e860a82d3229c0b44a318ef60cf43d04a278f5a46fa14ec44b053a113a429c54d10a5289637a830294330f2c509c5dd0c151ba637486eb2175283e2cc85d29417138c2e3857524a64c4a4ffc1a926bd27ee396874693f31bcc27b861093eb1194247493f8bc624fa4f6c7910f1e117c24643eb868e1b0c043829e87b30f641f5802c850f1ad410482d5050d27861ab837693bf152c98949d180d2019c8e1499b8e46420a4cbc227220925de3a089638f561d924aec0e70605253644b91dd05fd25063d583898aa21d9a13bc3e7089501b64df8389135a09dc3d6806d1282155c3b3899b12ba1a1404e809b01321d044ad86e306de258c363835d226925061c487ad1346026c04c806712ee27444a0824b06de25341ae911892ef0e243d68977026a155c3b3899b132e092c4ff85a914a9265e03380652191264e35f83f492ef0e243d6899712ee092c4c989d192a2266e04e809b00d2019c383874106b1264e0348065143216344c949978f5a28942c6806900ca264e2bc870912a125de04d809900ce0dbc88c49518aae1d9a036c06d14b924fe33a862292771cf42f091849273161439082f306ba421a499c27920e109de0368a5d00d2019413b85910aed09de13b89f513f2168c505427784ee24cc50785a9146d24ce2d08a1c911f026c13fc02308b509de1c4907904ee16443d587650ece01a4031827f08861104244427f813a023c0348063004a004413f809d011e01a403186bf273d09fe26783f5091109de03480650e1215ea036c9ad20be0e244b0806d04fe223c4a490c10e3a026c0318067004601942c1813505e61dd48649065212e09dc3c1885f06460c2422d90c4924f077c1d0488f92c201b41c4827f1292223c4f6824b0d660bcc03180670b123b94493907102b6077c86c49278d66162438e8775117623dc39992d313f1223e4b0806d04fe252438e877500d2019c44789e1145616248d48a270d6a1e0c424895112ed223e447892711ce279a493c06d04fe223c4a487750b12249c399871d270e22ec47b874b0f5a14b429f89d103be24c626385d6924f223c473c06900ce46a4031802500221aec82e488f92c2)))) (q (q (ReplayFast.packedGroup 6 0x747cb80cb05be406c20c8497273240540d085290552400c0258031006e3d9410c8fd280970d7c20b800900a63e5c06582df27ba406c0378497083240540d085290552400c18e87f50fda485c115939900aa3fa47488e950142024402583851326245c7e981e50f6a0eac80c847308ea0e347b280b3250601ca1c2c0531f2e032c02a8fe9013e024427780f302ae152c0f0838520260c244ca435f80de0b7c80d841927364052154c0531f2e01547f482a90172248218ec06f0012014c18e8f96865b11ec9e980a30142024491984cf05c611e4513431d81960a5a16fc22b082e028c048928d0012039c029812c852f0684294810c82fb05f43d0428f8b221232115c00901ce014c0934179813e024400d800f02f24f6404441bb801e3afa085c39105bd01be02b8ea10012028404880531d3e405c7ce80cb080a01bc81f810b1f8a064c086923d103208ac147903d0b8206ec05780b51ece4024871848107224eda0ddc5c10b66015c0298f9d03263a7c75081bb1ee2058c8718f66851f16cc02b80531f3a064c065810d247a20643fe88b5013e006c05b81bb02ae05647da814f0aba12642d8422b80ae014c7ce8009202e10140858fc50326032c086923d1032105c85e903d016e16ec0dd815702c63d9c02b8091001e0224136828f04563ffa147c0b700ae014c7ce81930196043491e88190fea3c7402a8fed013e006c02f82af03d220f493184b9063606ec0a681591f6908ae048800f0112015402b8fed04560a2c7ec825184724022115c091001e057e14680888217015c0378125207d01be02b8417013e024403784ef0a7613f429f903102161fbc0af859703c20c5c519415f9326015c74f8ea102be1e841c9919f0f5228120afc05700a63e7406580551fda028c050809f00360e2c442810d0fea1fec78e831d103e057c7da814d09820c6c19690251ffe0ad4184835f03d2094411586c70d0a18b4371904282bf015c0298f9d019604343fa9217001e01547f6809100ba057c7b3847508fa022481d903d051e0a5c24a90091eae02e49bf415f806249fc0af8077063609b41a4410b882e01bc277805709fa40c429d80531f3a032c2cf810b08fe015c7b380e71f8a06340578f7088ff074c929410b882e003c2cf899300aa015c7f680531f3a3a7c750847508fa021c81d903d00c212548429009055202e441e819303323f148388fb480df015c029852d01ce027c00d8ec900de3d9c0858fb5029e05c4094410b80ae014c7ce80e71d9201bc7b3852d0196066408687f51122042c49a847f13b627c428d813508ea420c81d447f80ae11fc2418d51a07a109481847ef80a63542085c05700a63e740658199021a1fd43f6889100de3d9c0ab80f3027600e481884750ad640ea037c05700a63e74065806f1f6a066477f8f7c80df00c402b80531f3a032c02a8fed0142027c00d814f2412055c07987eb0fde1fcc3eb810b021a40940458193065e01bc7e28fff04da09c49c090089d9314b498989da880b015c0298f9d080a3b227bec03102be03ca491c0f30fde200a260c09f00361302442c05700a63e7404f801b033e06648128fb5098305cc195814c880b015c2029017024a13042cb8f7c8983015c80b8885024a40f47e28499080a1eb402b80531f3a064c442903d0b6601547f680a10122495c05b82a90096248c2604f7d880a22142e94f7180ae014c7ce8193019601547f680a1013e3dc40dd8819102e48f4448810b204a0dec1b2831b06561db47da4f7180ae058c7b3809f0122015c00d800f02ae05649ed8088910b101400480e7110a3dc42ab8057208219c452c4f719ee2014c09448858012014c2028f7101ce04a432e8057096e405c2968761085e221447e874d14b13dc602b80531f3a171c764c521207d101620b80a30122133c2024a0d8c4623c63898518880b015c81e901700a63e74290903f024a3f14038c5bb1459002620b80a3012201c4267800900ae10143e3d017202a106480d4405801228347be407180124f8c03884052186171c0918f70880b01c400493e300ae405c80a8fc30832171c80d40719d9200249f18057032e1f1c74a8e911ef2405c80a84a308320e9480d85c1080a01c47b290e3030223c2038c7dd0096006c02d80af006a1fa415a82af20263fec038815702b64df47d8440580ae405c0298f970a52128c05180a110fe101431686350dc240823e3d3e300ae1f1c0918f7ea1c7171424087a08f8f4f8c00487c727c23a4a7abc2a91ead430e0918f7c9f13014c7cd84191f413e0621093c49efb4e1c7c14f6d8146027c029801f00361de473a92af241614a476789f09eaf0abc7fc4e93882e014c73a8e731f36106420e8fa11f4a17042e287611d251f1e3e3841d02463df23e3c7c71eae1e7c3cc878b0f3a003c00e8761042a289c18c47c78f3a105c3e38f5782463e1a764d3e300aa3fa40918f749d274f3c3d048f18036003c2a581028f8f1d849e045118bc6188a088c8fd0e99002600493e30246044222cc053032e06847c641118a224f8c08887c71eda430c0d084a30146028402a804b1f063dd47498f8708da11f42e386331f023d5c7b888f1075602bc43c887b1d923b4422c82b70d0a1b7c7c450c38a224f8c00481111eda14a41e2852d0cba1d84218888511fa1d345024f6d80a63db23e3c111082e) (q (ReplayFast.packedGroup 6 0x3e9aa22c3bf01c646d42354f8b93123e2c51f54438b3611b4254851309ca138c23552dd8ef64b72a20c4a9099d50fe3a0865aa87b025c235543ba4ba0c041758c46a8731cc470054379c16377629b8ddca86b4c343a55433a4021d32a18c66b17c950be45f89daa85b11ac2548490a857029c1b65429805211aaa13c5a51bb54b962cd83ef25c950961a19282a5e714b49795423869a4212a10c3572109297e52f8a2d0b4a28029e0d3c10c55507e15d826aa83b009c014826b015211aa9f6c0a5014e4fb2a0dc1332585506629e92e10e99505e0139208a82b04cc0c4541381ce0c02a08c4d311b9503e1a5830ea81b0bac181540b87c627c2a04d16d19714fe626480aa803f007c9fc54078e4a1ea43d0526da4da1d2aa02c5371b3d4a8e35892a2a807039c70954018e720d5c3d353ff838602aa9fec0e70266062a9fdc13f03114fe6051846aa5c3167c47b88ff113622e497053998ee2178439788e927314fde2698ddea7eb47bc8c853f38eea4e76391939ca7e349749008854a7df12c416393ec83fb07f40f78624a7db09ac015846aa7c7136c6d153e18a7a14fc6be53dd8a6614fc6b653db8a7a4f6629f8d7ea7a70bac7328a3aa79f47c43d353cd87c624fa9e3c53318094f163a58f5791ee210444d8f56a77b1bdc28153b7a0fa140a9dac201078a18a29d0c0c3099d4e6e4218a3a9f6b1dbc7da539991ee1d229cbc8f70e994e5645d889711ee47749e68748a70f19cc2f1937ca70706dc0b645118ce614429c0d31d0a0d4dfe3b08fc2a6fb1d04328536f95c203bc6e6536b907e0bfa9b3c6c71b194d863638e36a6831b1c6e4533d8b4616946cd533b8d8e30b26acc5370a823562986c65911ed23b6077930c892b23b424a530d836e28ec9a58378a3fb02e48fe53038d624bee2ee88878cda221a8dec4d323794be63588d36a5ab005c10d52c9834a0e7295fc53d0a1117162e2812ea5230b7415152838e4a4cea93fc2eb127549e696191ef1069495e2f086c70d35494e1a88ceca47f07bc314522f8cb6194c33b91baa453227c47f89fa870b14bc07781b7070a2652910c4c70aa617328dec0ef2379485e1f18628a37b1cc497d51ab808e12428aec3e50921438e4248300a18749e48b650bd9142212451d50bb986a169460150859bee45b2841c3f120e3084c314503b95ca03bc6e94fff834a02aa7fdc3f109213ed645d88f710a93e963b893029f470d4416c4f9b8ede22ec47b89fa9f270aec1724f8d8e3e3bda7c5c7231ded3e260db81669eff07d4161826a9efb03540814d6f8a7614f42978d6e9ee32b843588ad89edb1b1c8ae4f6786ba238c91087a69ecb1ac46e14ef78ee21ac477b4f59985a1b1c61c4f578a063c7637b83009dff1dd49644ef78bba4c0a778c76f0e5a4aea777ceeb0e993b9e396873317653b9629e852f180d3b8e29d853d17cd3b563b7877118693b2661386b118610aae2cc8ee480030aac00048fb8eea23ea037c4a300dd012e32f804a9d7f1e5485d47db81621f6a4cbc667132d130639884c0815f1af40574a198d6228624fac59113e9282e2ca8a0a9d27074c99e4d898cbe4dba6c2c34126190da638e8368946716547c949178b26245a3fdc58f0ff528160fb8232849b0af412649f18b3e4ed2473c59711cd276e358936692830c5c4a049958b0a4d02442c05d0eee1de40308ef1238a3bbc02f8ee717a63b8c9488ef70e1a1c1444249938ef21dec0a980290eee0544053846b035a002a49ac0571eda3a82490c6b925f11ffe16187fe8feb1fd44c44917828e15da45bc147116b15d438b91c0914f017402f92c2910b18d432d8a46903f0b441ce4819841e0a1240ac5470b991ff60ec8a0e8ff7051c23947f58d7e28fc357805b00be1b0c35d8a5112be4afc10792d511b51fbe33182090d6a4d0a3f6c2bd04691b76013801304351b6e0f682328db3179435c86248b8b46dc09845c189620b1c35086dc8a57010c08144c18a66134c29544b98b2a145224ad04b237a413a241cd8926d6361223fc79f0f360964150447389c615d2059c0b30936068a22cc719076e108e2f7802c865b0dbc1b6833d238104e63218138863b07d440a430b81c615c4904424d8c8a08d20ddc6bb0be2118c352417982f229941058a6e82f3081c1048a8282c706bc1b6410b8db202a436d40af84b60a6a038c041011101be02e80510a3e067476a824c80971cbc2ed88a70e910026004831d00de014c73a841700aa3e8c7c8841f0836108c7d08f9b1f4a0cb47ca93bd04723e3a004c053063a012c00481251f1900c62cf818c80130c740298009061601c47d0400988e6171c029831d1cea012c03780091ce63e3422c847f043202bc0188f58815f128c029847d02f23e6c2388f8b074a3e7c06681590ad6115c917813a8063014c18e847300de012c23f85c708b23e342e085b3001200c40578163021609b48d5410b863a014c02a8f911ce639d402580a1012206ec7c7823902163e5223fc79d08f63a4a239c053063a3e84025806f1f124e5c20b859727a6014c73a854b1326245c7c78473210a3e52239c05300aa08e47c844058b3614621c5c58109aa14021c2c89b116e16fa1afc99309190c769f0806e85bf4d842df42198b820862154c193016a20f2115c2150c5108662e287a080e7498c4189382809701bc0048053001e) (ReplayFast.packedGroup 6 0x559cabe87af0d7e08ac2cf942d00c6020c91f957f279a54e41a081d10e865614aa98053003e121cac383830666085498f5587868204bc093844302ea188c38a94f6ab0b167c35f942d2afe018c041955313a9358e6d285351ac5560e39694e8ab0316942d18dde8147028c00f84cf090d48fe91f80a104ba2752abfc3410e261c5c2768629028623aaabec6bf2afa08ae01580170bce08aaabed5390f5e559c2ad859f0d7e0d04a168063010601f4abf8487099e028cabe557f8d7e167ca16808300c654e41a0801f08d655f64ea95630152029c013923f02260ccc8e0838302ea04b2ab3c3ed2acd55ee61a85a3181d55e6abc85410a6a301aabccbe72aef14dc5ed4bfd982614dc5fe55758ee61dc46075567aa16559aab9d573182a168460455738b4a168c5fe557181420992ab7cc050b4a30e2ab6c1a9030d55ae3388be4aad3199c6164eef8e3a3bbaab3d5390f5e54e435f859d068203f40e885190062061c389871726024d34093927307060ccaab2c335066e019cab1514f80ca019c19b49d58682558c016814329ed002600489d4a1b716e42db90daa1bb43742dd914eaac70be417d802caac30194031818aaabf073c09451ed8e4647b2aaec7730ee23882965c901259550b6a16848eaab712a42355559891e555e05f84ceaaab1cc43998c86aaa71c9c3bd82f90bd21c62aa8ce5f0d662e6aa85c59d2a15553e70f86b316e5553672e86b31731552e3398768aa931acc58b55478b3a03f42a7851aa97b03f4a5e541389a21bdca0955458e12142c3b15119a2321e9aaa1c20705fd525631194950c5555063598b7eaa7f1344289553d8cae194ca9dc4b323754f3635f93ccaa731c9c35f9086aa6f50041ab9118a827504c28c5535826615b2a85c5512a1554ce2d48de8aa631dbc3b98e22aa5f01a425794870155267e3918897115e47740c28303050a01ac4cf552d81ce06cc0c3552b8e82167c0a383c108c211742ba831d251e1c4c9175529840e51e2a93c73328ad52de3b994b6aa4b219c1bc5507836e541c0b655239c76397c2d28dfc9b5b16142bf8dacaa431dec01682f908b1547e13c8304aa3b392c3358d90a8731cb4a1c551b9c3e16842d18e00aa33392c35a8b92a8131cc4a2b4eeba8121ad4775551790aa54568c088f70dea3dbaa89c6eb237d5446073852d2a1f4c343a65321841e4c82a86cb710b422d92a85c0fd0a3554265cb86b51c9d541e391880d102647743c186f10601541676e93429f13161c7c4550395ae1ad453854e5841e5392a13c5a3284d54065ba947b193953fe07e8518a9fb083ca6754fb8b52168c6f554f99856486c61154f7a3820cd41628264a9eb53d45408583181553d62bf858714fd53ce38e8315196553c61759058a9df32842bf8c94a9db1c7495d54eb8a8235aaa74c72f0e6237ea556caad0afe2aba963c71d258d539e38a8332a9cb225ca6bd1dd117e0c0ca6b8610a9c70f14a6254e1a2fe1d1aa6fc0e7147553763359180a9b71f8432a54d9a936276a537c6b10d6629baa6bc3c501ce1462a6acf15060916d62da9420a9a706dc4f054d18b1e138c02380430a31533e3919320a8e30d5c8c7521b8d8e51c490d937aa99b1c8c6e394a916b93db65ae8b51167e2d547b68b4ca9974774a3c523fa47e099263acc750afe31daa64cb4f0afe2d42a29c57f28a51f2e3e58748a98f0d5c7a154c58d624da4509548585a25212a61c4db1b49530635a88baa97f1e7c2cc814f2381480e2cf9202a36346c450954bd83a2063291fc5e9247d17e62fc9184a2cf52ec3908e23186a2e5c7308e3f0ee61ad4107853d22cd52c642494b0a97716042c28e0aa10f1dec84354b9917e21a2a5bc4d527154b9e17588e925cd52d62d48de4a96708248c049f993f24612a58c6eb05fd52be2c08585181538462c085851c2137b62998deca95b06dc9cd54ab8a7a3282a54c20f2895529e37d86ff0ca1425684a8508a8cf03bc2c4946713b54ede29884d3276d52962c28a94a9470bac39e87c4a9431ac43598af6a93f14f460c52ef8c5618941f892eea3ff0d2c8ff549da80a36d2a4dcedd060952663b7872d28ad525e1a0859108ba051c1e085750e261c5c47583350c520b1423a82650312521c00e89fea92b1c5447550bda17a2652a49c4d329234edc51d538b8e424e2aa47c5dd0ee21c84175873928f2211441f88c10f8a13cc4ed548d841e511ea23916ca917083c7d3c2eb1f4e1d2aa37c77b28dd52263a588f7117a21044ed84ff060951be1a0814728dd521e03e81cf031152160d98378a9071c8429f866b1f35520629f916ca8ff19ac50c547d8a663222a2dc72f28b551ee107947985d60bfa45bc4fd13b50f062c98341116d0efe1df83c082ef05dc3c15477867a4a0aa3ac5330a7a3792a39c20f060951c62f086c70d2951be2ba87010f414c869908782a8db14f4a35c0ef278951a676e8302a8cf230c4628849113e519c18153c58dd24f129cdc3572735519e37b8506a40328ec9008746a8cb1cbc33393d4a8c7212c187546189d6052c2ba545f84164d0aa2ec533157d516e32f87488ddf211c424889f0f061bbc283545981de3c7678e8506a8af1c8c95d531da63a1422a2ac6b11175514e17584db230951460d281a9066d513e19981ad029d513618c8126a8971dc42ee86b1289346c4306544785d6))) (q (ReplayFast.packedGroup 6 0x53e43918fa50b0a4e327d2cdc7243636fa6d0c4510d624a8c6d088d50b0a4baa6d0c4511b9a37542d2921b1b41111600f84451f4a54643598b889f4b111400f8fa5171a16945b14fa5888a4fe400f8fa52b4716146e14fa5ab46051c1a092f10e2e470412487230b2615dc22895231f4a1dc437a8207133d111600f84450d625462222c341028e4bc438b8445265946c62c28b589dc71dc48d84445828e0d04978871723820c7412485590e1213a438995a30b261c943bd80a703864a3c0c48577245e11d423884512a463b8c951844511aa197445f820b20a9568ead1801f1856569e2d28c00ab4b03ec041818aab47007c1a085931d924fe40a392f10e121c4c38b84e923820cd49968249063a0b141a580a70dbe15dc91784512b4216147c68c30ab432fec5fa921b17e5567e2c9814706824cb40e185772b3b11dc0c4558f8b0a563a6d5c5850afe36aaacdd4791dba4152acbc7730ee22dc2ac3c2eb2afb083cab3d1bf20a9546e1138638a897045408c8186a7f30f84aa3539f89864fe298fc20f129949fe1078b7298d731ac5a2932117c548fe1e594b69dc70ef41cf4d5b8e3e512a64bc2cb00050e4e31180470429007e1c9801e93ab1d2c8ba87a693331c74778401f9332007c60e4999803e55ca483cc852a522d7a400c559062e200204fc31712c5007e00f923f013d234629d852f1ad912d6a948b4685cf368c29a8d608457326c051d52916e5027e1c9931f13aa4e7c98f8d5b06821afca4b809f00ca04fc05183e30456188c25a87152b0e3b8c19940a3aace525c04f959700ca54c405183c524fe389cab39531292e027cacb806501460f1493f83dd028604fc35f951b05ce1c54ab1862513320804a6742e7aa621c8c48388d10d7e525c25a834106660db405092ef04025664a6782e7192d49fe391857f0b46375426a94b70a7631c493f8d8e8147525c2cf86bf0146561c311551baace16146d7539faa36356a4eac01f0e82431c2f183410d7e167ca4b93cd2afa1894311835f027e0f744ea939f03da2434329409f8d7e0d0404f5495823e1d9a98fc393263d4cb68e0932d06694c7e00f95390eba1d6c2cf86790d7e0d7ca4a86731ab6559c1a09497263e1c5417c82150c520f7452f9562a63f4c7cacbd5510b46553a98fd597263e2e6caccc5a316e54c7e39182e12b32355498f8d96ab331dc42c2890711a20b9c2d18e1aab2f1c8cac78b591baa1dc448388d105ce3722ac7c57f1b5d52566ad9567003e54e43ae8dcd0eb619e4a4a5533804e00ac276549585c22e4c6a78d91263f0b5429d9120a59b04949664d5b803e356c91fc7ab2a71356e721839306821afca999497247e027ea4a957d07ba027c050836d1ab548fea4b801f2a661c8c98f8e3b0ee20d0435f95411176246491f86731dc24d8431483dd1ab60d2c9bd8e36a63f563c1c9931eaafb167c35f8341292a0f8c1f8835f2af954ce0a393c99c1a54cc7214f2d81ce3cb28f0c36d23c139863b787711cc1472e39893c92395565618a8bb0ab270c545d7559185d647b20f3c1e70f7256364169262a5a31c8ca9895272b19189e2f186268fa31cc496842e78fa21b1c2f082e6ab1f559c6dc558d9de2327aac5c7730ee2382aa98c7712a615626965884905fe1bc437592baab0f17a42f389d4aafb0d0491f86bf0c4618941ee91c913a955c66e686b316b13fee2cf86bf01063feaa4bc59f0d7e005c04183f128594f666de85411ac94e7e938821505f20cca654cca90a7631ba98fc5811c194c764fb8504a5130bac399830ea47f1c542f494f6a36b16142c08e0e9ab70d0419a83371ab60be4ab84ee381420db26c0c2d506e92f9e6c08be7183e14ec5fc4d819b023b8c2a08bd89b032f7c29f8bee9ac731dc29f8c66803f007c1c9c6bf292e245a1afc06300d2023c04e939e803f559c91f83e30ab654e46b1931f0726007c1c18d80803f0fc41f183dd0b3e1afcab383411ab612d4199833705f20becab18175236a024400f84cf06bd36060e88d8100a604ba6c0c1d11b02019404c809b013a4a226c0c3f107ba1afc1a084b52ac655f48e04d639ac635beab98c1c9ac7559c91f83e31ab2156c1f883dd2a720d0498f839303a24f641c18d5b1ac61cac98e4d638c2e36026adc065003255926accd5b1ade35646b1531d8726039c391923f078a559cac395892a9a55746e9858526395626ab3874b11ee226c95f8daf0b42368a95fc585257d561e1c980e7247e0f14ab38e410e9623dc44d8db90a0a1bdc82c53d987e20f749ec557da69a04ba9ecc34127b204bc029934d2ac94f661b191b7025d0e4e35f923f07ba0fc41a0859f2ac20e4c25a931f2a724f641c183330e2a0be410a8624a7b3167c1a0957c896b07f4ab843938682167cab0931f247e0fc41f183dd2a72185c310958907260e0c0c3818d2b0e04fc03e847508fa562c38587430c82191c19984b527b255c2ac5c6172ace36066c08680ab1348fc1a0859f263e55f6ab383e30ab655f26c0d58913aa006c2768d80ab13009c2769552ab0f015418e9585aac60cca9ecc01d03fe09740554d818e4e554ca9091b500aa015c05086df0cb5356e6ad93d91b0155fe2bf8db0aafb07440c3934d025555c6ab889d49ab736746dd85391ab54c7e3d795389bd7019401194f69b0336042988dea81470244051523faa72) (q (ReplayFast.packedGroup 6 0x51c19a94f723820074520831d299616945b254cb803e5464598c72d25f50c7618e824906c60d841a592f10e261c243968b310b0a373400f951925f529060a3801f2a3209248b48a40a5e714dc7728beaa2d316145fb4a418b2629028b3c8f711a61a326cdc5370a7a366a5a6c5370a7a2d3285dd1692a5a50d2598c20f0d6a164c0a3872d0ede1c7c1a0952b112e22ec37a88bf1232169430687a70aee197c362952f0cb637e2520c76f0e3e22bc46b90bb0d1b290495145b5a2ce37fca59872d0ede1a342ce87fb25e62dc45988b0d16be1ac429b85b52a114bcead785dd1a43326c483c20f0d6a1c7c8fb84d10c211a368b394b30ede37fc38f868d120e2dc45a78b5f0d6216143e849078ede1ad4a6585851a4214dc4835167a9661dbc6ff871f088a4bcc3fd8af317fa2f345d486b522cd4bce6ff84450d1a2fb4a578af317fa5712346c44506821dec0a3859325e20cd49968701035215dc0c484770d191846107873305d60bfc42288491182240430892f30e9552cea5986071bfe1fecaa795090efe2dcc77b859d041e03f4ad785dd2b42134437b8519078a46fe8df89daab5f3bdc64c94372915568638f91f71935542677b94cb2b2e2d7c29b9456a997571429b9437190a1dc4a7e54b38c0e1fec60854a98e3e083c44b88bf23ba0c1417f80e70dea56bc28c4e65841e0bac732548f878a146a6ffd48f088a388c2bf87730aba573438f8dff2952083c5b484db2b4137feae686f30bba56f46ff54a98afe1dcc2ae95cd0e3e225ca6595b2a91f22d422287fb1c4945fe358917ea2cf16d418a4ef78e621ccc6424d218afe548c2da8d209bc72ddc26a8cbb8e3a2c049738b1a93f319b4a594607916a1c7422289f92a6236cc65d91670d621e0c45788491182378c3038c389bc72ddc45b8c14997736cc38e8b5d1ba22fec61ac66d295127e645a871d003e37542c2853d13f22e5ca8495c7186927e645a8dd50b0a0d040a391c104921c746f148b5888a007c45a8e50933f523ca6748b5888a39042228b99133e22d41748585088a573438f8e61263e388a45ac99f088a573445a8cbb13f2168c71049f98bba1114ae68cbb0b0a1c7c7308e23041e1e0c45788491182168c64e82eb0e7227e41814e23888a30da65dc5850e3e398461d820f0f062124a3c8cc2916b1614ae68e611c4630cc65d820f1169388e1a08147238209242c28e229bc7378c77b55d1987651ec66155cf8e2e4bc2ae6c6b50d622e524cfc4451ba522d62c9814705d60d044cf82491169572e38f947b05d61ce441f87c509a24bc2ae4c01f1c5d51cea938c00a72f111472848b78e3e1ad41079473116e5622303c53d0b0a1c7cac488bb296e181c9cb44bf817212faae2c6b50e3e5714ae3c20f2b115716aba8315175104464608110a0ab41543a655c383d201ce15380729ea30bac2c08f50ab831ad4a9355bf8cda45fa973c73325cd115e2508456ab7b557438f95a10bba168471055a1912e2374ad049078e3e2d3463989071b3553662bf894ca7974f2c8b65489a91213e427d94d8ab7730c4adcc7712b2b1c7caca55b793b613f41824fa59f4a15e2adac6b50d622d5a8bfc74720ab45fc82a55b3991e56862d08c9ca82341f42834839a8222dfa222c445003e20e471754cd8e3e253241cc445107238ea8fbc2eb23ed38467088dbc9073111441c94cd16fd55ce70685811b7153362ee877128231c7c6538e0d183a37a410782eb09b6399639f8e6528f14d8639f82eb1cc94d7e0418030a6431c5ca43529780d24a5a7d2c593028e0d0423095a52ac520e60a3834126be20e264fc01d2b6602aa41cc14706824bc438b8deb066a4704162883923c125069b08e429073051c1a092f10e2e470418e8249066a0d2c2c9894109d21c4c38484450d62029c0e18fa5031215dc03584512546236c41c88191706486c5bd4941888a3072483c57f2641111600f84452b6a5682222c44512821114ab98c9f2b6a563c4a087ab0e4a241c3579086920f241c3b7871f112e47742d18c9928f62dc2483c71f0ede1ac444b85a323ba177438f89070ede36bca088c9a9c473e346f1c451122d327eab98445003e533464f89418b3a250264fd5312a32327c71185a11c01327e6d98c9e91bb0bac39f88dc9b6716142bf8db2993f177438f88972b52378c64f8db328230bac39f9410a99b55cc222801f25e2134438484e3028e164c72f871f299a16146ea54cd8ee21c943d58a310d5e0d0444b889d062e07443b38963030e14b432e80e70a065332ab9d5732b6b11141a0814726bf4bc438b91d9866a4704a7b801d06c6051c8ec935f2b67117448b55b18266061a4a0c9410e12521aad6c20b16015466a8c86b30d622e22222c4452b0256b2ad7c3c50c2156b622295ab9c4e56a62d08e04ab43509c729552b841e267aa91c58518e953e62c294c8a3e347c4a3c548781fa154428a538586ae2ec2975c5dd0d2d3e96947922e9edb15fc70a4da18416566a2e0c77b270a53da222c341028e4bc438b94f709c6164ca43833506964704124801d09a2111400f857708a254ac22e85c113fe061c0c480e700d6548ca7c8da125d63e9429d852f1ad536862c981470aee53e43f084511b423db42c28f8c9edb4a8c46d88392b4220647b64da181ce164c0a385770a5a3682a7cd5510d6616945b352eb8ee2) (ReplayFast.packedGroup 6 0x373461295311c3e160426a89e488ef007c1a085990ef6501c35782e9116e11dc46a8a29186623742c0820f0ee20ba4a6648d5982228a45b9820f11aa083c3b88d79133e319246ec4d50b0217743b8871f296e225c1e58b4111ba2c1a619c4d50b0217743b8871f247e2f6c94f8ba2916f30945ac8daf0bba1dc45fb8da318fe136c45b4c25803e11de1a085990ef6501c38b81470af211dc9c84bfd97f6561c6414baf9732083c61b4b958b3204cc94d84510b9e05c42444b87803e16641a093908abf083c38f8739299e51ec17588490abe1be24f2c71f27160f2c63548d5879646fa44ecb5f1cba398c44e8e250b52380a44ecdd3003e16641a08147066a470412482c513ca071c9788917030e0624268845108e2039c95188d5113a14141e585d51b292dbe39b8739191d2da62cc946e96bf2bcc00f45538e82154a579c7a91d2528ae26285d694531ea42cc92208aa71ea42a98a218cee1d8a498c7a90aa624c250fc341028e47624f2c3411bd6007c0a394f723b6327a4c0c5dd116f1c7c73248b58e3e32749b095009073211c44f92d29057131c415444589aa530a18ec4cb098a02aa18acde50a720c7200fc315003e572218ed3f91af5007e18a8445003e0c7472688390a6e37ba41cc01f088a0c5418e8e4d170e32bc61285b5840e511a18ec31d062a007c2da87fb1ed90c7600f85b52a321fec18e8315107214dc2a093f91ad520e63b888390b4251cc64445b5862a007cad185b490731dc45b786b3192a549c60645b5803e0c5418e85b50ee25464a7995a72a4e169464446118e3a549c7788cb28b6b51d4a02431d803e4e5c18ac445063a1c5c17482f905f60c542da8c1b1c7a2df4652820f05fe212448086110b3a1ccc5158a29288e1d24296866b0a2a144c50f8d7c8c230c5418e85b518362df435a8ca51b6e38fc3b794fd2b9e52ea2dac31d0e2e22d42ce85b513ca260445b88b50bba1ac418a831d0e2e1c7c3088b0f16da20e45b046118b3a184465349e5863a0c544c088b705d22eac3998c0b0bba1dc438f874b11ee23a426d8bfe93030c741a08147116a1c5c51048b7888a0c5472048b5930222d418a8b69116d260645a831515ea2eac39989f88c0f16046494315863a1c5c4c0859d062a16d629692d8862b26042da831d062a27943038af30afe2cc664c948d16e12bce18e85b513020c544f2860705d2007ca8c89e78e3e4b2c42482ff041e565ca9646078b3a0ba438b8341028e15e430380e7287241624f2c3150b6a11145ca831d2b9a26042ce871713ca5574710857f295127964c0859d063a1c5ca9743158b6a0c7457d86b5088a30cc5d789810e2e1c7ca9f9575181e15fc18a49818b6a0c7438b88b5130214f45fa95b513ce31f46e889e516ae1dbca7e857d1b5a260e0a38fa4930322d42da94391302260c5b4950d2a621ad4a7e8cbd25a232624c1c58518fa522c5ab49818b6a55ec18e85b51302260c38b81470b263e924edc20f28d2276a50fc10107ae00b22daca1f0d620c74174871725e22bcc5988bfd0b6a523c2ee86b10ee237fc5b584db197516d65af8b770a6e16d25fec59d0bba1ac43b892e50afe3bdc6904b3195e60c7438b92f1143e1774358877105d22cc45a68dff1bc62d72598c6b10ee21c7c10794d91dee366c5984af3863a1c5c9788a1f0bba1dc4174871f088a3b9c5fe8af315e22ba497984db27952ff618e871725e2287c22295231dce2ff4a6552e58e3e5392711d4b315e52dd638f931e96d3573c18e4a218b26544a50fc4451c4617743588771063a1c7c50f8b1916d21cfcae7945316e9287e2228e23116a16742ee86b10ee20c7417d82f905d21c5c38f820f29ae225c2bf95791442287c972802d07b653faabcc31d0e2e22d4a9fc59d2a5f0d040a395138af203f4303c59d0a3211d40c5431d863a181c71d5509aa261832520c71309ca54f241cc4db0ee24b9c29c93f91685181e2ee87710c0e1fec18e8838884717b421146078c0e0c745208b7d041e1ad445a8e3f0e5a19b4a8b54378d621dc438f820f112e477445f95b6948322d418e95550bba1ac44438606916f290435887710e3e36f45c18e11112e477445f88b69bff1cb44434607863a306c18e8af50c0e37fc39689f8a8130f14a9f4dff863a3082645c3db0a31181e18e8445183d0c763038dff281214dca1b831d0afe1dcc5b286b529fa322a303c31d0b46181aa47c5410a6e54245a646079bfe50242a08537286e0c742bf87730c0e1674a479509a7f22d02a47c6b10a5a1c7c107889723ba22fc18289db01ce523a968c57f0e3e4b42a04d509286e0c746ff801f281154b6a938b14a81315fc3b9952d16ca5464a04552d8e3e1ad4ae35509a86e0c746ff86b10afe54b43589508aa5b1dcca95d4092a4e2c2aa84c71f2b8d4bcea8492f2aa47168460254cb8d620824adf49f98bba1ac44fc5437a86e1114a659509a7f255e2a65cdff286e11149795437863a37fc38f943715f61ad42bf87732b2550de18e94371bfd52ce2d08af0a86f1ac42bf87732b290446088860ca5a31ad47784b318d62083c7d3952325a10c766ff801f063a1feca8c8c1129661cb42da92fb286d16d63968b310b6934862ee859d1a4116d65b8948b19310c762da8dff0c0e0c746088d9b0ede29046d68b712b823262520c6b116610c766ff86070682))))) (q (q (q (ReplayFast.packedGroup 6 0x4e6266dccdb2005075e0eb86a699a70b2c11849d58e5a275262fccd306ba317a64cd33d1931336e11c8fe8998f0c648a14cbb831a062c0e19208993f32ec64f93d88363070c0d84cbd810e24aa654c7231dfd32066548c80997736646eb853b1c89327e29f853d1b0532760e985ce993336742d48da8992b0bf41db4c53998e0d746294c6b86ae0d446264c659906338c8b28d28987733642d48cda986b213c48d4c138b32501a607c0d701b21c62603c5590ec5300e0e793fe916b22d48014bfd8b3e496a5fac83506a24fd25f1c2ed05d631125b7d05b10a92da68f8940096bf089c8e64afb99820d3468841d78d7a179435581d70c4618940238211076601a41a384750b3e0fac16082e5012203040168e1301aa06220ebc6bd15f6075c35e862116be14443bb87270d7a0d1c3d7918696bf179435e86ab09621b8416083ea83af179435e86ab0ff6075a5a2c07b03110aae96d80ab00f60aaa583c4eb0ae92c063a4885529d1075e04383eb08ca0b04172809303ae0aaa57dc34705420a6c03d8f4893cf0d347a148b5847a3fa23fdc7fb0bca1af412d86ab00d21a9c1a380870b3e420c1f5846305420b0410882e501220304016814303111fee39388b704b6179435e86ab0d4e12c43fd88b50e1601a41a380870b3e420c1f584630542558c8c990c70cea18842678490920f0d848e948b78d7a1ddc2cc8a26916b0d1c1999539070e0faa3fdc34700f60b7414f41c782de14b45b781c688ef301429c8be4888b083ca6a41c782de14b400f8445038e2c1c23b88b50ff62d1429c8b648ff71cb44f3852d0b321fea45ad177169511de0b7852d088a54640e3801f160e11dca1c951d116a287c5f18539180522d66c985391c0111de00f852d160e16643b885dd08ee1cb445a8a1f120e19ac63648b58a5a1664a1887fb81fa538c28d44778ee2007c2968b070ff622d423b8cc0916b2fa429c8c08838f11140b79519116a071c5c9871f0ee217745ac88b70e5a2bf45b98f51162d22de5808b1b16ee1ccc7a841c78a5a007c0e981c6916b11140b795190a5a007c0e981c7116a373461895312a32387c2c094fd197122d6296801f03a6071c57d88b70a7e2f9445a8d76916f17743b88b5f0e5a36bc5fb820f29ba22da0e3c01f0b320d040a3818917ea071a5afc66d17f92bee00f88d583a6175626385d4916f31842af8d64916b1604a1b446f9a2a14e468f4445aa3205bc5af8b991cba398422287fb186e38947318cbf0bba157a222c52d003e0d043bd844508de1e3c3c681c70b96303a237c445003e16641a0877b15f622dc38b8703116a11bc3d048b7803e567c5b444459cba177473088d5116e389422282eb198616a464748d5980e304c2d48c3a838f007c2cc8341028e071c9968717116a01a48f080a111a9071e00f81c70b9d2bee2968afb003d30ce1e58ee2984b2f942988c04981f007c2cc8341028e06245fac471122d2e769ef82fe88ef0bac39985dd0e3e083cabe91f70cd635c426d8d7882df007c23b816f0a962dba5c3d48d19812dbe00f8b318b321eb40ec85d0960f16641f084c70a362bec3c7849102f6173a57dc5990b9928a62d48c04943f083ca8b49e78cd62d1a34cc2490d3122d60a3857882df11dc4f3816f003e166418c88b5143e4d3407e812a943f0d048f948b583a6007a0b7c477003e1664990801f08ee1ea41a085990ef6501c4f3872902de22d234cc4510d31283e04a809306d922d600f859906821dec99681c711692276341865082df166444e816f0ba11f6e01a87da93cf11dc2a5801e8d2b177434a49e589624a5a46ec6611cb1227628d847b0b9911de44e847718622e4ca468cb8913b1dec00f859913ca1eb41a089e70e061e84174871703b211dc46e85dd0ee21c7c44e88f71d6e23a450793e31b5d283e26a93f693cf279450f85dd0ee211dc38f8a0f13ce2dcc26a8afd25ce2c5a4f3ca1f141e1ac400f87ad03b216644f3858114522beca41882b18d92bee38f8c35176528a6399948d0e961eb447b88bd28fe1ff42638be493cf326ca468c10903f0d2c40f49e588ee27945b782e92a32573c5838afb13ce16045144afb8ee62fd457d858116612dbe5b78477173a303c5c385811821303e3588771181e2dcc2c0952a981f1ac438f820f2b12511c2c08c9a973b573c4f24b878d6256e25b7c47713ca0ba45ac86b117ee083c336956696830afc1b64b318e3e3baa583cb31181d28a65ab948d18f927964f2951908ee1c7c75b9531141e2dbc5838a291682387a5b7cafd16e62d062c09456960f54c438f8a29041e5224a2b4a29aa6230442c092ba941f3adc5ac8bf7041e3e9c63f49e5aa3211dc00f85990682051c19a91c1170e0d2c124806b13ca283c51492e911ee459c4198c3110322e4a514cc391736397c702820f0e625222507ca0f293256ea507c71f1872571c5cd49e59a4e37545ac8bf7041e1cb485d49838ede1dc46e8498186ae0dd245ac9810311227675b874a88ef227423b88b4930316643d08481141d23761a081472b3a15e246ac717130522d6ae682e91cc230dc45b95cf088a177472e44458e3e22d42228581112e46148ee8b6f2ba22e7245bce6116b6373c64088b71bae1774ae548b59bc2134c45a48b7aaba36945ad8dcf190236c426d898088ef11dc00f83410b321deca0386af1452) (q (ReplayFast.packedGroup 6 0x557635a955cab3b3abc21b8e9a9dc71ac477155978e6636daacacde9180a074cac9c0ef15814af63368df0899b1e5c3cc92bc83bb1e5c3c684cd03ba175aac4c2ed04960c9aac3c6bd2af717ac353557984162dbaa8dc73d2a35364e70c8d92aaeb0bac39e82272a8618e4463883eaac316248f6518f8eea463a8bdc2ed22f550ce073925d0a5a50caaaec20f28dd54fe12b8338aa5f0b24001552d841651baa95c6c10c49547e2cd83ed0a25245e2328916a7470d74399866726424e8c42a5321844e4c827facff51fc1087e3c587870536087a7cec04d00a23e723cdc79b0f3a0622a8ec02b0046007400a83412b09545e0f69280943f1cb435a8a1e95d72c941058aeaaa2b373c1d9800aa8ff51fc29f94e0aa270114289550d86ba0bcc19055098d7e18aa6a6c59d0a31333e3cc8797030d316e6a68ccf06ba316aa80c195016e1fa2a7fc2c704d553f639e8227259d53ce2558412a3f345941a691f8a9d3166c28d54e58b9a030c2e852538e42162445d51598f5215243b151119a5e494c702510da2b244343179110a2b318cc3189158a3471b7c8d186e0a9c75394a714c29840e08246144ae995d22eb41038b1095d3082c1048ae8a9cb199c3368e46a9c739443318e58a9bb19bc728427f84fe02aa086c0d1021953668d69280a9ab0d140c454cd83f6098aa65c1ad065e4902a61c55d029d0876310821ca983264c73c54bba45604ba219c43308190ffe1d5849d07fd318e399873118c53e9e2ca8fa6a9671654a59432385e60c8aa5bcafd24ba2ca2a59c54b0bad418602f805d20c132560158029192952a63608622a9330d1c35e8c12a1bb1ea42eb50dba1b64372a47c5e30ce61892161c1f50586116aa45c4af07720e7aa44c2c1253a464a25ec41f09794f2e35c93caa90f01340278312a90711942bd5473859608d2a37d46f0dce5422a37d5150e9151a607794538b124f123e6c7cd27d150e639192e6843b011c10e54378f1e1442914c0e7097122c626985332452140a2d8c5b10276224445854318eee1aec941541799f20d74650491d919a2472106c20d106950162c188baa7ff011c6f553f78a664b2c97453ef80a6559406d802c92131ce4484417f84be094c00f414d834a05320bec17f02f94f8e36182e0a7c307e411953df873e00ac1194de1834214846f053d9893a0eac1fe53cf8d424a3a9e5c5e50d4d4e269c4886688e7163c23953a9a0fa26529d3c7311f7d4e662f59296a72f429c294912a845308a431c5391a26a18d489852d98b3a4b629c4c85726794d862c88574a68b03bc51d533d85da0c8a995c54f26254c86179830ea63f04cc471530590ae0c82980c5890a1130d6a008c3523994a562a79294a5e70804a8752eb8eea0bb43e252e590821dd417687c5117615f4a0952d19fd218d480b52cf85e60d3418752cb91ee226c96952c5867e4b1295dc6c111e218a294fd29704b6539a94bc6bd259d4a561f3925e99a7193c66952218b2e48825fec08717f924c62cb89308d2b1ac434a52918b3a521a945c6b125d51ff63d687fca1071b0c841526b8d424fba509c6b11425498635f9300815f0cfc05749f58d7627d2583c593160d455e360915699ef1dbc67b4d0d8ede343292fc58f265537463bd8dd092771dc449d523f8e3a497a84fc191213d240e3d6934489170174481448989161e6c244522d80ba4ea290fd21f04fb1df413e93892a49487e45d889710ce4774a8f8378a43b1c7ca6051f785ba0b6c05551f381de49728efd1df24b937de2a584b89b6f37dc3a44d5fa7c2357c2a08db6a3e301ec94851e18d4e1ffc32d51db80c601a424751d980ca01a42bc4da5a06e369482751d385da0d4442151bf8bce0f7c311400181620002640c34503b249aa630cc61190145de27184e72411459e2ce80fd2ac1455e2f482110c49450e0fe826aa22f051407a818a9987330c6ab50e5805a050cab250c786ae1f2a85dc1d31f4f152c2e84fa583524cb27cdc351279e20d268bc24b050528de98d837688df11bc299853f1a2d1a5e51b869684473a341118e6c9c9b0bb47264f6d81fa277a686c7750ee2343267bc7730eea33da7a8c3df09ca14627a4c26f23213bfe3d290f29def019403391c09de31e4c0c64933a22e24cc8724eeba82e098a749d209031137ae0348dea9ccb0d5c1a88b029c9b0d44191421f9d1a002c10f8e809c7f16142df4e3d8f4a455a583c145160d38863d092610311384615d82c10d4d2d6e2f2862516b6383e023862287270b541234223a43a088c1388e8883e31c540f883929bff06b49044935804e4a2a3fcc935031206340328dd101aa1fe4022800b1bd70ecc0164de38e3a3e6a6f0c0cb0219375e162826a843f1ddc10f92949ba300ac01387792412487c0538dcfa55e002a6d9c54b0a3536c62ce94fe83af17940eb4d63a9f637842d28e0e98c3358c2a08c609087210c17f456990ae23a42b483229b5b1ce49824cc39a260d346614da986a20dda6d2c41d207d367618c812c921351e4484930498df05042ba4c6198c2319c29e8c6e98d71cb49d392e898bf31ac62f4c3d86a230f266dccdb1fa5366e1038d9985aa0a026c9c207048135f610388349acb36cc7084d21812a48b25c0c421202d2cfe5a1853d167d2d6e2f286ab24e218925a4c71d2b064aea29dcb49170214ec5ad4d158e3a) (ReplayFast.packedGroup 6 0x579c67d85dd25ce2eeaafbd2f119cd57ce4208ca728f657cc5f755f584965432af9cca7108251ec42b8e430ede57cca57921cabe7167c1368ca71c861c24af395f1003e2eeaaf8c8e32bdf04cc2ba4d8186ae3602af6d39904b61b14199834b13a957ae07a8e12abd3080493055e78e124bdaaf2c6bd04b61aaaaf1c02d0be60984abfc465243109960448095017e474413251b58d761b0c00f4dbba36a55fc6dd55e1817e0222aefc59d01060fbc2474cbd8d8632f29bcc2cd26f1558605a9560a6c70d141ce4ef18f223bc26c4c3a726c5120e2418d891b29577608586e109621aaaaedc0630682020c87255d988be575e35d9274abab0c643b08128aba707b41db55b78a6e14f468f559f858633ac150505f8576417aab0c2ad1da1387624b84191c394d862f28628a21b030c256910ca6ab031491983910d860b8a99bc597099d3b360628ecca5ff009c119528d815208c28f4d36108d53b361608ecc882b105426751d983f609aa8c2c6490461446e2ca8518880714a4201510d88864a3282fc28905c506be0d78112a0870a2417043b7876e4d52817d2ff267901ee1a3807b0319409e6c0934b2a85399628a92d9266d342681b8419209133ce3b88cf298b7316c684834d196d33366598d47069a3412661cc4918b20d746664c4986ae0d446234b3d98b60d5c1a88c48960b330c5828b1d06ba2cf2661ce6516360d345954c5f98be330a7fed16d19653fe662b835d19953d8619f8f6098df164c6374cf38ee61dd46794cd38b3e121a327c4b30c9d2b363938acc8c9f334c327802b073d043e0c98523021d12f624b84bc9fef00f40814ff5808a040a7f2c7250e523fd47f2852f0a6e2fe27f2cff50e4a3f94acf4ff58e4e1c947fa959f0a66082c7184ff58e4e1c94394852f0a6e56da7f7c4b3073d35ae2998d6a9fcf1c9418c8e909fcb14cc60f4f9f8e4a0c6479f4f8787660fd27bbd01f1fd208ec7e94f638aae1d8a7b0c339035a0cca763c1cb0ba130f645a901e94ab2eac587820f194129361a883571889290e7bb8f87047a3dd251ccff5148628e45218fd094970d5c61e4a499906338c1a68d2894873fd411f823b1fcd28e611e8fcc942b106481c49bb924604ea4bac01500560fd2003c007137625d22fdc5fb230926fe1a09393003d26ee4dd93cd000e199c52449bb93b219c400349b9840205da4d3c4d30a66140a4b0c0ef2ac1009635f8024929345b48f291648dc7018c032859d29a900962cd83ed23b5001e0038a5c803301a40328576800f006404e8025073e0274012801923761974400809b000e20bc031878f0f26023c008806700460b9414f82150dc62582003c9b90e82269c04d8099011e01a403180210022019c01180650cba15643b1876913761e3c3c88793000e15dc172829f042a26fc50a8cbb03c23b1c4a44a1580c6008400880650206047c0c449b98cba26e42ac89bb8e82027404d806900ce1d8c3c791c69373006432e89b9013a00943c9855911dd26e63a0809d01360094033802300ca470438a845b245d269e00c809d004a29748dd8553073d269635e89d092ff1b0c8c5495ba3d215b2447c45b0ca5001e0348067000d0cb638587150ca1027e35f835f07c6476a00cc09f0cba006419646e380c6019c2afcf610abe3d7c1378f628abf09c41398fd0865b292404d809f2b7e027437180230462410c31989ba8033023c00c8099013a026c13f95bf0dbe195204fc88f2ba6026c04c865d134e26ec3198a39149626945268f9f14aa290c35885dd065a1c5c4dc855f013e0db22afc97f0ede019c03283371f9e1e7c4ad91d90abe28524dcc09b01320dbc4dc432d813602640338065065a0cec4dc4a5580d2019c52a4f9f8136027437049bb81360274370809b004608c44dd4a558d761aa24ddcff70c5e29224d3c7070e16026c01182310132019c032832d067626e41ac89bb134d0d6604e809b00d2019c1ac49bb948629544dd863306ba3faa4dcd05f0136008c118809d00ce1a143718f9f1fde3f9431989a5149a0d744dc4fe59fca1a447fb4fef9ffa1a448174f9f8136008c1188069204e3e7c7f7910d06122692447ca5d0cba1d0404e809b111e446a7e7c06700ca0cfc19b4a53867a0cda4dfc06300ce0a644b08a53049626fa7b0cf611f9e09e47fc55d38136008c22d8fed0022574a821d0430c623fb2ae9c23b04363f62977c6bf25dd090e1218302a66b153499a55d1a64a48dc24655cf805600a417e55cd8d7e188a478c59b07da23c49304da18d623682871ca13298a231437590e2ab9713a42b94aa99a46161c55454e1a9c2284aa3fc66b28fd572619f828b057e47040d680aaaa5b1e04698c66d2a592ae62c3858515712ab655685870b0634c2ae3c1d101fa384aae2c33f2b8a095cac255c5805a052cab255c188ba15caadfc06700d246a2838c6c107e641c2adec5e904224982074c2f101d20c02addc58711751efe17a87beab470b34353559589623bca7b7cf6f0dea183a667d5a3199e1c947014ccf999e14f4aca55b9a556194a0f5c1e503d60bfaadbc20b1b894206399908128f1564e60b820915e9333e6678c049e9f011c7a783f4999f14b407381292b264d346674b798416081c5bc5593ab26568aad9c6f505fd56be3e788ceab471ca46d155a18e4e1c94341559f8e4e1ca46da820b17dd))) (q (ReplayFast.packedGroup 6 0x60cd8000a76312749d854db8b2a58c246ec6ff11b94c9e3d5932699171ddca6d488b8b36322a111c88b0445559e2c695c0a66b166c99a52b180c64ac2a4cc777293107762aa81dca79f12c49e752218f52488296fc58f25bd484635c9210a0c3016c83052938eee1c14386810b0cae12cc3bc91c52526002a2b4c7750ad153e62ca8db2933f1dbc4cf47d18e421f421adc72106b543961a090e4a97f1ac4ab346ef8e421bba917c741245d0e162c483849207152c48147f98f161fe285dc59921755116359957ca3f71ac4acd48198d6a2062775c58d297d20ae2cb882a9af3167cad24d738b6653e26b3c58928d935462b894449a13359c6bc85a51ae510363f0840d0919066602191fa821b0664086407b865e024c04a8dff1dd6035403d437d86fa0e1c3d04c0b9816342420f841b2069302e6a88c0aac9716542a487a90b99237638387150e1a2372b24c5970d7e131c1f18486ac8f0b2411a53078a9e4c1ab22d63f003d590e427830eac83089c31d563f8d86421ab1ec5f50cf94c8639e9320ac771d049c390c51d964412b1cc587112d58de2278ed3089958d633b8976ac67153499754b98fde52e492c56318a9214528dbd069236e14521ebc3d70a2558be2a592d8ac5b11442638486a3c716648f155b181ce56c2b15c5e324c13ed638e8fb4a64f1d0499356298d864b72984c7272611589e2569378a60303bc980416781de16240b3545b80960f14a2d88f725ca23d2b12ce590d8e3972b11c5910d7e11841ee848eac4312b4267561f8bc21b1c31c4d299a5203bc55a561d840e0824613561b8e3e1c846ae56198d561a9416386e0ac2f166c28947c380be1f0ab0ac9350a550ef6ae783bcac2709840ff549ba9364d0a9c6c721271947d68fa830eac231aec843560f8e663c6638e8f18a6c31ae49b0560d84161832b05c77505e623a2457c8cb2a35183639188af0f062304424860cab671ad410788bd10821836ad9860ca0af176437390570d4d5826abf96078e26520a9f4d05b25d14c1634493048e7714dc9f446f98bb61cec37c4b9d85da2e7297ac4e325e930ce3588c3284cb1794abf86bf26c227d40f7803f051a0992b02c64528e5580e1f195088cbf197c3979242ac0315cc0a94d8989423622affc06b04e224caafec3bd237557ee248859108d61222afcc7ad146157de1a6835d1a394d9624f9364abe7062401e8186abe3010c01f818aabdb06a40f0809506c9574e047809903c156be99095af2a35536e35e9424a82f03540a748dd877a1042335c6ab08ea0a82332cd631c89120e24188dd0cd6199472348dd91ba39429dcc6bb277109a6015826304d20b1c0dd53a784163c0418252e78a7a4b1a7e0cfbb1f8208e47de51af8eea53b28c5c6bd04b60cfc1504a25917a2104512860ca30f0fbc202503f8f2212427dfc347030d3c0676e860e9c1716542eb4cfb898e468264cce0d2b02389a60dce370b46396a605cd09207d248e02a95d28c8f138c39693130a3214b41e294e0872f0a0424982fe87070f84a7443298d8218a2083cde91c8616a4384810725e23832083c329194e390c3958709020e339c1c1839725d223dc420883517fd0e0e277815717fe4b641ae82f30a5a41ac7df81a1006e032c780410799fa0ca42778ca71c86055c38482f306ba0e0c96c852d25d241ac47b8109020e16a4420885718164e9c99e8835027600dc491438386521c241c183978a5a4b621c1c3290e1216747218ca725d223dc42b95f08653329c72187091bd2191c2c992f1065233741cb835d05e61cac38485210aea0c44099884d10ae0e0a1cbc35d25d223dc42b857502660e0e99e8bee8653390c3848ca70c8e4bc4194835d19f90ca632385930e1215d409985731c8637a429992e911ea212c653839725e232641c189d50d8a0ca460d822125122eea60dd3cd29b50ca629989d50d8a4ba447b885709a61dbc38e872b05e64cf4474832904921a3c9e58c1a9933164c6da8cf9282e51d497488f710ae15d4099933d182d191e6f483971c86191c1c18de9194e390c3838cfb0d8218943118201078a326429993f7288e52ba67dcde91c86382c7218ca719f64ba447b88411bd254a42d48c0a99f71d049e68d5899e346bca9443838e12390c6538de90b520e0c97885930cba215447b88572be233f21c1c3831c86197442a88f71082329c5b6952918150e0e72187091bd20e0c97885a91c19191e2d48e088707390c32e885511ea212c6f48397194e1cac3848cfd05e60d742ef8c6b0a5216a41c18e090b2615d460b813311f50e0e1a386470e821bec38286750d82156c8a3913d06ce0e0c8c343978e560e5c47b866d0e91177e2908310872f329c721876f02ae1c7439588572be636e467882f306ba33ec29984d325d231ac4ea88e911ea042408385a90bba177c425830f056e5434471824f072e04ea67dcca71c8633c4af98db910ae1d0439586fb0e0a1c245b08cfb1bb2164caf84cfb8ede1c748c54cf19c86329caf98db90ede1c743a0872b0df61c1467d8cf116c237648c5c58109aa462c44d884101ce141c5ff82eb11d21804181518b9c261b0c8c581d10f5d33c667d8e4319e2382e2d48b6c99e3134c2998ca71c861dbc38e870b068e33c4af685a91c1617749738c0a99e316a46784cfb994e390c3b7871d0e1257dc29984d325e2) (q (ReplayFast.packedGroup 6 0x17dc301835a81a30dd412482d107d50236179965d069a41ac84f837701a2057409d808d0b15518e3619424a6d7082c2ed82eb29464daa9cbc55703a643729c5c347010e2ff40c584512a6947862f591e0a61f0924353530b8a6635b28cfc6c3010e0a828a9ceb71e31452e12d94e72bc941961f990650a31442e3b78d96a1ff4bdc48b87130b221194abf94cb0aed43062f293b8a14f0024a41814b2bc5427634987189f83163c271930a8d2700243494f938b2233225cfc6bd0f41060e0a1818294bf00240318ff7005a45ac522c3db2c2d05461978150945b03047c949e9818a4aaa4e4c2eb01ce4f9a32fc4d32719003e176865e8013003c004494589a6582a13bc0ef2179070611c8e82837b3fc47ee82392015003e0078a5e81431af4353408b8382022c0de400f801e02463d681df1055015e2c7930e80ab45642a487090971014e8a9910b0c66452a00ec0ef274d003e004800f13d20074b6a805300a90076860801c80ab015c2a7827680a719e418c401d814202441728053003a5b544e48055063224c45168fc1036e2512500c3c524bd26a61759676930f176c9d34053adaa047c02981250705014e00789e8803b003c9fc89e880370d1c84e400f8036003c0e98a5e801f280416889a92daa272402a8053001e00745cf938b0cee19e4aea821b01ce261c52282eb14763f0439e8227107e0dcca31509d810e1b0c1514b9f80ae2e7c22684c714bd3dd61a386c118252e7eb6a8559063124ee359893a940328044d496d50142024402b805500a60b9418c8559173e154c8068a45044e427429190fe973f015c0298a2d0a5e4e5a52cc529214d006e5cf89a914b2006c4a280ef130d006e277800f0036040c02a82271ee9296652296d9233e154c52c519f89de014c00d800f233e5b5ab6cc55914b15b5e08181288f9b14cc3e696cb8b125b2a9c5c3192da92e7e5cf96d48bf317e49c556d59402015c0298f970a52405ab69c589134d5b463a08766902b165440a56cf8b2a1732b66d3b90e264bdab65c53325a542d68a390b4968b07545a256c984c2470264bc4e30fed285650a904a865b1c5438587110e2e195c64b832cad8f1a0c32b54cd8d4a1aac16394cc942b28548204a0d8d7e0fb42cd8a0cad8b0f8cae653818402580a377c6ef06021bc437b9380a66719e41f3854d0ec61e3c3c89332ad87198c8b051cf8e0e1c242a691cead831ca4607850f03315afe2f481ed0c49564e5a68b610a662d427ffc53d15dd2de65bc959282b701947ff400182b60002b5ec0051b9d5376a6e96bb8cda19c46c354dda9ba3652b5cc005001541b6137906cad6f0fd4b13c6bf22094c0698080ef2c4d5ad620c8ec4ad672e6c16a8d54ad6314cc6fc56af867e0ccab56c2d517315aae8b58518ad530d746684ec5874a3b128a3c5290a42451a762c051094a3b12b53d5cb0a2d5a9627584e90059039638980e4ad471b0c67d50a1a23e148c8505625a46602a4b1256738cf259ca06cc0d90a55469e28791a6ad4314ac7fa8628ad3f57942589296ad3b00fc10d4d138ede1dd4689569ba2de3904701852f1ba55a6671796979be21694729569583d20abc12756938d7a17cc12c86a6ad230cfc12d8910ad1f1c8c2c480ef02ed2ad64a08e3a954f024c05384ce897712ec55a8aa6ad07176c1059682a96b52d47194d718b4616846b855ad8be217ccae5505ba0b61d1a907c729241d47f619e8332a2eb45b48ba9400968714fc29e8b429da30824ad6418381ea060a24dc49b23f90a9e02f82a71da1589606284cea7b3589473152b3a7624acc9ec4e199c32091ab46c25b279542ce28f852121655a2e38587150ca501c62468071090d5a2604386c3285954161058f5d0cc65412b43c4652bad5a16afe865aad07198c3075681aa3e1c4c930538982664e22b3fc54f070559f62a7932ea9fb1b641f18680a3eb47d41bb507da0fa4eca84cd09929f959ee5e68a79026a2ed2b3cd65d217e53f2771c71f1dc547be51d91ef2cb959de39993e6aceb14fc3a653958e3a4e52b39c3e3242159c61d88512a1cf1bac8734cd79496335ab37c72f0cce1d22b36c67522094e269c48376acd71784a8d566987c64d82b33c319025548fe1a682f3060220fc424884110962404433923eab0f018c14c4231846208dc15e829882730ee499281392b0d599601480170205598e3588fb499c7338c18256619d6e4f9a0b3c13501de059ab2dc6d724e92e7e3a2831895132e7c54480ef187d338e5e28aa701de338a25dc4bb156b596c55a835d1515597e5da88e3174103960728422acbb0d34191565b86a20d3454d4a818b0a2a02a5fc2ed273b082ca5f4aaf8b1203bc9ce4aa9955216242c28aaeacb32f546d08d4ea5f337542c28e42a3bf02c40d14167a3be059a69dd2f91a75595e6708aa501de2f02b2accdf268a2a8ab29ce5f0d62394ab28ccb10d6232e2b27cd452c9b1ac46a7564584d60a627d1c2011f4558c60ac8da8ac4f41f41814ccd95b2309c6e1946b1ca1330e6618cccac3f03740d74e299ac638a2ae5c0f701fe00b2ae0c0c32c4d569639a961eab375844b2244038946100a25ec0b7097928562108a14aafb1184ae54d178d66345aabcc66d2af1087e3bd821e897f126c25f51f1868a47c23fcc77b0ff1071e2fa81c682df17d40b752d78b124b5a952c5872549) (ReplayFast.packedGroup 6 0x13d48614d498b0a53b259bcd490d662cdaa36cdc91c6e5884a368adc97d31d145f456f781ce37da985c6710cba4c2c3a296f717d15bfe361920eadfb160c70a56fb98622bf45ea905917815be67258cb11712340482c8d44adef178cb6c56bb98622bf45e095f518713e067c09031084e40f25c0cb81203555ae39687a6a61719c46b096bb26161974ab586710bc654ac1008c6d2deb4f74a23530ba61619c46b0530badea19c498556f5aad619c463685b5168d5bce00f8e3b1a7a329c5bf905919f953c6399952729e21dc40778ae0ade336443598b46a71b16249c656ef87163042b76c83f10964732b75cbfb288e320aa52c58929490526ac281490af54c061769300add314e429f8d9ea0b3092c4a4448b85d61ccc8b69469288e41644808ad90402039c24544f589ea50e28f2d1e52be95b9e4209528a993108c3294d739ae653242c08b6cadcb0f74ae656e3acae0c12b70c07f09195b7eab496dd8cce37e46e48d7515b95b6e01f804303192fbe2f190c5076254f2540ca8114f6161c5f756c18d7e5b02b6cc3ed2b993efe2ce865d0d7e2834a8480f91f7d47562cc87ad23a95b5e3608a26adab1dbc3b88e5ead871e3c2e85547805600a400b89150d82551ab10cdc90b0a38da72ace550d662e42785c6710cce36321bdc37b1e15565e9a9962087e7004c1f996c31f7f19748df8727000e188c389870d0e0e3efaab2d5970015551e003865d07b24b8c3114dbd87ce551a66ec3e70a9e559266cccd90a6e33726d3cdbd0a6e369aadbd5b71a5614cc69155658cba46fc00386230e2617a4ab256c3800e1974315862507e64b8a0f8c71503e14cc61f693312a3d5b06003865d0c560f7484f41f183e21892b55c0070cba46fc1f68a0d0c4617a4a9a5521812e029c0f053e9aa4204a27a4d2e9120221bc47b885706a24fa47a49230a71b03bc9c656a78b1a1e82b38c66d2ce152f61a294bca96b52d470456718cce3922705c54b03be382a3ecc3450fb1586e0bc858716f157de394877909c61c62acbc1b90445544e2b987970e3144a6894866d293944a6336947485730ae41569128a94319b45c654158b364f6c28a851307b654d29edc59b09ca41aca9a83ef0a3517b62f785eca7171394b3845ed8e2617b4a9a851495432a7c2d48aa0a6370a6cb4e829ea53f528461851bdaa2614527dfc1990a313e1e25595fc950316245404f2d8eea4872727c3d5090d35d62c491bc9ad720d49a592309ad3039c70995189abb1dbc3b88e4e99af370c68e8cd71c5d347655c8589159d335e3a2853d199931c619f929e98d332f44f880471f0d2fa6a6e8c6d18e223dc4208d8717ca2f86175820b05fd2f7698d890e974735ac6ae4b4b8b2e175a493cd090b4616a46b448fb868e0c8e043859f031104ee09d8d9486430d7492483210645122e4379484864304cc239413ba9ba0c8409d8cd518da365c1ae8c7111ee215c191813308e6249a190d4dd02761674190834519aa122c5d18d9706ba2f9447d93f1143e04cc0738b47010e062a245c3450b3a362c6348be106ba23ec9f881331e590c8609d859d02ae292c6c38c7111ee23d442b884b19aa31b439982f306460c84188830f02660abc5a5897d094e346cacb87cb016a122a5a5c73317d234749f3955d2b2e039c5a581b31f7d249e55b81351aed04ee6ca8d611b0e19b466a813b1b2e31b4179872d156e2f9407793e68bfb1eb4493413b9ac233546c38cd7027619b42c98d972c364c2c39689fb11ee215c471950d026609242ba84d12c161774abc9609186104ee66a8d9719ae0bcc6c3872d2c36442c2fe8d7709aa1604985813a8bfb33546cb8cd706ba0bcc39685fd17ba3ed42fb859f068e021c9ed8be511f6074ca0a4bdd8b0213ec9f38bdc99af361c66a8ba39b2e55e45d145fd98da1ccc3a38cd719aa17f41ae8d968bfb358417987332c36365c6bb874711ee226c1c585810ad217f47da4cd791ee22a444d910b1aba35d42c084d527660e2c77780e7078a17dc662c59f271531c63a488550e6631c22fbc5f71b0d314636a86d70155292e5258c51149657dc6624a4b99ae0d345258c7086b70d6c93a522989a248a2a2dc5db0e5e1c74a2d416982d215b2b52d06b0a29319e546858718cd466604a9198ad0b04fc8fb5677a8f228ec10080e72909578e1e295dba82650e2a17d42f10b1521670994850035572e1a380871975467e1a3919e8f471e8c14d55c9ab9e57f2ae2c7130e2e5a12ab6c1ad2ad957063988f189dbb3b74b4147ef84121fbc16a88c5104e5b0a004c0092d8156b600496aa82b700240ad558580125a92072c00901c9559600496a6aac70024ad6419980120662a9ac0092b95548600495c08847002421154e78012576a75dc0091d750ede00483b6a7ff00249ff4ecd80123b329bcc00926f1532e00495c8a73f0024ae252e380124b8a266c00909994bbe004958484ff002413f51f7801247da872c00921c9300e0048c029bd700246f549078012241a18ec00906390aae00482aaa5b700249cf52998012558a920c0092ac945ae0049520a13f00249774459801211621ecc00907b127fe00489fea123002494c507b80124b6a055c009015500b6004802ca0d700248b54603a12214a483d45f98d6236422fbc6b5168d162eb149611038d0d6e3f0865a82bb49042bb413b8bf2)))) (q (q (ReplayFast.packedGroup 6 0x51e43e5823925115cce16a8b66ae6354a45ac572f9c265cb600d8a2d233d5cae3a388f711a6578c57e541f8542507c15140f9820203e4971571d91e2498408080f9004a4b8ab8dc9f11bd632f2b8cc5871ddd5c5e399874711ee22f410593c2ae2b5c5459a952917a15c569e18aed841608245764c7587e61c74a8188bb291a31d4aae95daade7161452a56e58d662ceab6ecd1120b22e6a7accf59280230e2b45cb3b1aaa57d4668563b85e62ed2b1ccbcf28f62ccaaffc6b122da23d43b8873305d613cca2b47c1a8f6158a2b2cd25165a51ec5e4456380764c442ee87710e660bac51d82052872521c1d480cf0f821ef441884e10ac6159434a92a32cba0acc93155e38d62578a584cba518f25574584430789a61ccc18355e3a2fe1774a7084c184020f1434c43078bc234541fd863b060e1302aedca772c722eaa364c05717991806b07857d0c0108a62f086c9045157168358257212d2c2e644955d1615281e5b38a0719d91806a2383c50c02576aad7c4110776144a975c72325d504ee3a2813a8b17167c2c54f938ef23e4a5a2c3431689427e774909ea3c71eb48f14e0b8f5a382a0a8c1ad02a14e5e2cc9396a2970cfc8a551cf8cf2473a8d3c3b5234d55f62c8957c8ff31e243fc4ee98bce5b92445c4e511153b5e0c88ee903261edc76b52e58e464b92a0cc5852831177e39b85dea43f1c8c90f54cb8e7a56ba4cfc6b1133d4b9e2c292e69ec71ea47b1449b855a126aa51c063299516c60ce85b0a7df19ccb1d46f98e3e1be29cfc2d12bfd4bd62c892f49ccb45dc732514f8e46528a5add14f27dd266e3ba899a967f1ae45ad41d78d7a075a29dcb3f0a753f3e7e7939ea5df453c9775569917a1c74aae85dd14262c2c58183c50e624b9234cd19f0d322ff2a22c34d164d4806175944496a31d3447b8841117a1dc42ee95e31425280650094f496871ccc9004b3f967e2d0c2a08b50a7031c24ae252e1802e0214022942ca2530fcc78c4049810601226dad4f1225245bc6da44f38e3a1774a6284f30f8944a600f94f09cd3329c2c28c7e9c67370c9298ad89b6b5bcc2c28d2718fe37345ac905919c135266e385851c652b262bf8587159129a653485831641347e63c8585194131d65338587161d181e63a85850c0d335e6d58db49557347c9298aaa917f2c249298a668dcf1c7444b8f19117e1b9c39887330c163222662c66d1a0130661e28cc4891735146e1848b184d2fce60c858517e50fce1f9971907e64c2c9e6968a87e74e041f99569261639a466b87711a921abc3c095190cda4fe41a380871b8644a48b692e109a64af26a4c73327f239a48948d492db95ac63c78793053555a61f988d526154e061f9930b1b7a4c2c9e6930b0cba55a4b589381288d5c465289311147d3d667ac8c30ae1f160c64d56dd8cda370aa52c12f01a606ba734c66d1c5d335e3368e4a87e70fccab4930b07e61d149e693488c0b155473443f38cba335c302930b07e6151c1f0844e99af5b7498593cd19ad39a63d68e6899af335cb8c82eb0f021dfc336971e99af5c643368dc315b203bc9a28847113e269c6f8460599ae181466e94a4adbf4b4c560532b994e14f463f4cd7a61653c4b8883e12e1e5c6cb8a8c1c8c0b1d149a4930b19ae5c74b8b930b0c0a5c64a9390c32a62039c99553318d7e4cc2b55c0e700ad337635f96aa951f2a3c2998a908bf72eac29e8ba487e717ec98583e30cba57342f496030d7e3374b6f859b07e55c86ab895410d6603bc29e90c3162d5c0e0ef8130a91b32842c38a968bf75c8466e97032a324c2c263859b07c217ecb8d97172e225c3ca468c1cae2314b49979710a91b5234b878b7eae2f5c24b8b571b994e5c6cb8745fb9d6e5c9c2fd956eae533074308c5a5180917ee38e8783109218441759479282617eab93cca72e4b3304b91c5a519191846b848610ae434c2c2638cd6ae3f370c4b08ad8ae3319b46584cdda616131c98597190d823374a52d4a526155c66b8c971d8cda5c22b8dcca70a6e3232b8cccd7261619b4b8b556faade3072b8bcc2719625c5686197138a9e039c1c14cd78cda335ab88d71115a6160c70657118a6e161c560570f8afe161c5658a99150a015c07390c2ae1b3074b85c53718095c2671785371be15b7e98584c7294b52949e696dea94b5294a78d4f11576161c6dc54f18b0a162456954a5a2525294a7856b18cce5ac46e4547da8fa31e2b83cdc30a6637c2b80cc1d0a7a2fdaa78d4f129da1cccb808bb1194e359c54c54f18ee232e46e694f118615a2e3338cb494933384524835118a5034e09880d3025d59ee1758c4aa94b1d147648ccd0c0b181435894471971527e9a28ca6a93b4724486c1ad121951d638b870b00065a2a1f4c3e90086146aa13d06b07af153c28a854f07ae54d294fd427296937b641a9479188d25162f089449b4f369c29e8dec98b70adc0f486910f852cf659e8c5a865b1c0c1964d1da8ea5272537ca6f1a3a51a494f4e39acf6597a1f9c3f3042932966e5853d1c71328ea4f8bf298f7328c29e8c7a98fb32942c28c7c98ef529463b8587151d540ea818b110d622c52a81c6b30d6a32ba537ca6f2a0556d62a7925e9a3b56d45a986b31b812ae655c8d1d1b695c165f8853318015c0e3368d5cae0319b463c530ba6163c2a7dfc3ed1f7d58863a28d5889eb) (q (ReplayFast.packedGroup 6 0x16542a5873307e61d2447a884b11ee21043b882eb210228ec4b7820101ce12e428d8aa928ae419c34583ef281e25246804aa98e661d2447b88411476039c53cc9df2dfa2b624e4c0fd179d1a6618885950a961ccc1f9874911ee21043b886b10bba53844b783c50a36497c07e8601ac1e11be542858318210d5607e833f1dee2724a9a431187e61dc41aa951908de0c442378355003e5be2237c35507e629e41f9801f08dd0d561f98601184e0fcc399874911ee21043a28a3b01ce0c64b3f8683203d0c46717971915b104261aa810906211806399874911ee21043b886b129c21804b9c873322fe0804358874911ee53841e285dd11a61a6253cc7710e661ac48bf961b2c1d28065008af720b22ef2500c7330e9223d442588f7108242045008a19869a5cd2500d52915d511be3b886b108de583a4b7ca3b245250e24b5c7330a5a1ec4a62800d14021b223d8c7b129d637923d8c5391af616946c546c98ee21ac4b07446f8b3a03f4399874911ee1c742ee94e116a20f146d8805709a2582c5dd857f17710f461e2805685eb1b241f98b2d05ea2aa4364874506320fcc237854b0e661d2447b884107a21ec480e8539165d1ec62a58565804a56f49ed951e88df16541f393072b6a28cc07380ff0e261dc4399874911ee210423796e51e3228ec5998a7888df0f9c1948201042250344b7942687a321045e3947904025a021d7c54b2a3d0ea6a45844685eb0ea455486c907e61ccc3a488f7117a21043d883af05ea0f4450c8bc887a311bcb8b43af8ee21ccc3a488f710821ec41d794c50d620f442b284ff0fa11ec65e88ab1268a349217ac26d082e1ccc3a488f711a622f447a87710e3a1ac42ee9311298a4f0c1e2803b075e1ec453c8bcb12d62f240758597098e1b0c29984ff09a60f2424391af0f8a114417a92a30d2a1ee4159958c8f631ccca62874911ee22f49e1803b11a64c442ee86b111ea212c3b8871d05d60814b07948711d22aac27980cf09ba1ec21d7c89b075e29e45e596d31791332e19f89c887532aa436483a8979b1dc42ee860b28121f121d4c3f30e6616542a583a901ce146c1e294c51a890ea6399874911ee21043b8871d075228ec35894c514f222ec1e2858324be2f32599c58317992ab61e28b1c95532ab436483f315522cb45ea87331a321d1c47b884114765cf4a3c4aa98d922ab41f987331a321d1c47b8bd51552166c5a88d44955b1b241f98aad165b2f54399874911ee210455993451a4d2ab63648aad0e8a153c1f3925f0d7e59fca8f80250b3613949ed8319285a56f440ec81d24461712556c73307e61d2447b8aad15522f52556c73307e61d2447b88410ee259fcb3e80e7155a2cb41d44aa995522ccc3b8871d28a92cce69b8d251ace2ac2596c6b11e31272617c825723823d84a0b46c987e61b2459989c910ee074c3998ccb08de1d1c47b8857165a2f3cb4596e50e661dc48758f190b0234ca597cbcb2a522cba596c733165a1d1a665c7330e8a2cdc3a48b2d81ce23dc4208a3b17a9272643b89c9179211bc66585b5165921de43b87932175332e1a388771a4d272639987451b7a2cdc4e48bc896672ccc1f986c903a6348c3a28b370e6613bc237874711ee22f47098cca9a47039c6914a1994322f1a691c7710e660fcc38e874911ee21046918a3b07a22f4429984d30bba05bcb1d88e89a471ccc42088d314762f445e585332bc52cce1f986c916661d1459b8bcf07a2348c695c53917d1348e3998b33179e1d1c47b88bd19972104b8a4bcf83a6384a59bc59903a61554b33934d030e1e4c4154b338e66039c07e93d517912c7635f93c090ef16640e980fd0a96061c9a681288d931b24adb873307e61d143a388f7108221dc2ad8b1d166e2ccca948bce966f167c3a28347010e2cdc0c5934d1b392cde07390c3179d2c761f987330d921dc469392e71a5e1abc26996e5128b0d1c77647eba3361faa43bcccb07e61ccc36495b70e8e23d43b888771a4634ac26993cd1a7217848a78bce90ef332c1f987330d9256dc3a388ff117223dc44d87710e3a4f3443b8d2725ce34b43598b37003e2cbc4a28b1c9a5b502c70984b7036638fa665c6c91a5a0fcc39995b70e8e23dc46988bd0e3a348c6958d371a76134c2ee8a132786582c1e2820119961a640b74d2d8d9256dc6964eed810e5062696c3f30e661dc46968d252c9e4b9a696c7330e8e23dc46988410ee21ac4af192e70ac921de07390c3179226545e546c98d924fe468c46c98d9234f407e83ed11e2015c1009447179a16845e546c987e61ccc3a388f711a6210445e86c91a6e34ec2ee8a1327860f1410086992c711b261f980fd1a8a16743b887330d622d44a6294ed078a15fc36447f1aa5a2e923ded31324be039c1e290e289c31ccc3b88f1887a32f2c59792011a590ea651d8bd0801b1ccc3a488f7108228ec840803711ea212c175948711a61dc438e86b10bba4c44a6282050fe2494cb0788e901d2160c1d487bd001a138443b853907a11fc601b874911ee234c3b8871d0bba4c44a62820511d2033c1d487f11dd9503e83587172b8a095c110940f2d5d58ee175963aa88b0fccb9a952928895cfe3a688f90ee21c74aed8eef291a1774358820b02215cf610080e711e129d6a948a74ae7728bc9548946ae732a14b8c8c1cae6f18844f857358e66) (ReplayFast.packedGroup 6 0xfb4ade848b842656b21e6d3b30716039c60c43a980ce018c15043538d620c1a188c97d0d125432183c74911ee234c45e85dd298a13049e141e78bc21b1ca8d410599ae36ac2c08e0881d74c4434a92a30566079a01cce090b062b3a006c745001a00e429680eb2e1a137408242f585ea14fc29c8bea85eb2f6c2998bd8820b4f1c5fb40eb807214b4006873307e61d2447b884105d6420451d820101d65a0408280a3268a14fc55b41058e661d2447a852d2d021afc47e88cd0ee21c749e683e30c5217643e284f11b46372428e964081d71ccc17a83f30e9223dc4208a3b01ce420410080390a5a0034480886f0ee21d14b40967701d62cdc05184fb0a7e5bc478c40eb8a5a5a04a9495928147368c29c8d6080730bd400680a300720c4439983f30e92240443788f511ee04149e68bf711361dc4399871d130a2a14602898917ca494c2c484d30f9a269c1e683c701d630e48ba86cb0d9a50844c085af0d0e02d43df87c4820b1ccc1f9874911ea45cc7ac40398146003401c83110e660bd41f9874911ee2104082830728d254a4539430787e61ccc3a488f710825cc20d1c555279a0f8cb2484c707510416399874911ee210451d90810402226c3b8810528d2068c18385e321060ca41e283dd07161ccc3a488f7108228ec47a884b15965cd41a5834d1f9e595a183c7330e9223d445188fd119a2b0455b830715b9068e35f87450aaa0f8c18c8600820b1ccc3a488f5109623dc42083531ba9028e01c82f50146055c2d9873307e61d24480886f130a30144c48c3922ea1b2c3669421130216bc05a8efa814700e40e9831105ea0fcc08281a30b021ccc3a488f710822404437967701461ccc3a488f7108228ec073890110de59dc47a884b21d65b741a9c3572e690c4e3a2868083471ccc1f9874911ee210451d80e7120221bcb3b877128ae1a2c35990eb16ce2dcc2d49550820b1d1401c873305ea0fcc3a488f7108228ec073890110de59dc0e9859706221b24399874911ee2104a94856280730c4417a87710e660fcc2458105150200e478c813d8d662bf201cc26d0e661d2447f88b911ee226c4058985150a30746028bf7131206dc4ca96cb2846418c9368e3f0b4212642d3803901d60d4c05c87e503463be409e92a4820b122c188800d0e660bd41f981051b6a1dc4a2b86b32e4229ca082d0810e661d2447b88411476080447a884b0e8a0c64b9a834b069a595c19f81050ab62c741ee83f124824bbc9a682c3215a0c2488141058ef628ec073873305d61c9c9e683e328da0ca411387130e2a1c1c18993e12d5e041466d8a2d024d122e188800d07e61f0424586bf183a30145fb881d89a625123e0c3110e660bd41f98749120221bc47b88412cee007c6da868b8e660fcc3a488f710ae1dc4a2b86b32ae2281c59484d312921a2ca1c46018c5244e42ec84f72871158e0468b1e862300343a2831109bf152c26ec59510ee1afc1f6951f29d2159492f831909ca2074a1643118622003439982f507e61d2447b880b0b360fb426e8a85183a30142d08c1109c6015c073845689bb0fb42cd80fd1116015cb44848b803e5bea22bd5ef1f110c46006873307e61d2447b884121025cf451d420589b6453a046c7330e9223dc42088f510962862006c3f30622023400697050e661dc435894c517ee13e478c400d8e661d2447b88410e8a003451d8d1d01ce03a459b8205268a5172102c7330e9223dc3b88f651c6503a6b748ba2811b0c4439982f507e61d2447b87710c02122c04680e915062fc4764925281d31ccc3a488f70ee21ac45fb9253150902362d983f30e8a02340748781199903a63b883f30b660234175971e811b1ccc3a488f7108228ec840803711ea212c1759487120221bc46988570ee21ac42ee94e12622137c90082052bfe515ca1c80e90b0605942b184dd011a418c3dc8353105a2224931928b08ae4a8a245c48b184e122c1f987c102de5bea3e0c73304da5caa245c15706220bd41f984df0f82122ca8c47c18c021ccc17a83f30e9223dc4208a3b01ce055c26f81d306222404437877128ae59dc6e185812df243ac70a46c98682061c34cd34d2899180618883f30ee2180434c8a810d922a0c60b8ec92e311a6630083110e661dc434c8ab928ae122c53746998e664c0a300c3110e660fcc3b886010d323b2460b92e717e11a6617a86010e660fcc3a4890110de23dc4209677003e2802300c15706221ccc17a83f30ee21ac426f8f190e660fcc3a488f711a623d43b895e3038e1804179905909e62bba300cbb70b0a2eea26fc73322fe538401d874911ee234c98885dd0d6223d4425885710821dc41758a3b040a515ca1c95ff290e1f0426e84df1dbd0c4639983f30e9223e43b8871d06221a644b5860112de3b246008a830a72225c2c18be92cfa30324b7c73307e61d2447b88411476039c6f8967f1a5518061f983110d3225ac29687330ee21ac4a62800d078a497c300496b8b2a14b4399874501fa2cdc28d8be9078a14e4a628df08d3314b439983f30e9223dc42088f90ee21c7434c896b07c256d41c180e714763b24a7a88968d3314b439983f301fa167428d83c5298a5c22188c73307e61d2447b88410ee20c4434c896f2a32583c5548a7901ce28ec6134aa98d320c447b68df11c2a16a4729496f8d320c4417a89c9184e))) (q (ReplayFast.packedGroup 6 0x4f22366c8c711311b2e33989768d934d9c6cb4695ab0256a464c45fb89a63812282c069091113fe410824689bf0e841cd8f2f057e48ea26ecfcb26fe3f22260cdaf0b062aea245c7790b264c2222bc8f1004a0fb42cd86bf1ea250b401f95ad2b7a022404b80bf08d621ca1e8c5e10d8e147c31b4355a0f657ca1a9c35314fe160453d43538b12160c5f6434f828a00b2106c01b07d627c465e81ef00ce011c1d993ff21ca2c1ca0e403b9c9a58c492e400d801a00ec65c41118d8e32d2079c4c7281503ae29f9468807703ac006820d022203ac01d80f3001a0fcc1a78c7f1d6e32341f9874911ee226c420858101e6074c01d800d0a66134c62e86bf19822ec458b89ad19363d246258341028e43ac6bc80e701ea4b8c18293b50a090d3e0e9857d010e384c1a3818901ce03d407d939325c63adc3a488f7108231fc2c0834f174e321492e814718810d3e29984d3263a0f141948201286a2ec2088c00d01d60444106ca9918fe32346ba8bb0822303cc075800d1d6e074c3b883f31e32552470980e718fe33044588c8c81d700ec079874509bd02366418589153500ee0068cb1001a0fcc01d808d11ee22f457493c2807704443c08771001a0fcc106834f00761cc41e88ee718e651a4548403b841a044400683f301e60d3c361826d0bba15f43c087710e9253148c088f711ea0f1401d884111a61fc42c484ff07960f242798a771252497454682f12c5a03aa1a7ceb706a5083675b83f3001a0444079854b0e92531447b88f5078a53a499c925f0e2e13941aa85dd0f022ec49728c4a82230fcc00681110ee208341a786b1175a2a5c63c947d28d50d3e78c83d11ddd08361f9800d01e604443b881d3041a2eb46448c7928fa4f143e880e71c26540a106c7710d623c641a7820c87a31cc43758a8f1dce2584639434f9e321d1459b86cb1dcd0836398871d18c630cc6394111801a0fcc079854b0ee2594478c8731174e4e54073869529d103ce0798457001a0444734852d07da130426e925f152a160c649411188ae00343b880f31cd20fcc006874d11ee21042be87810e3a0fb4088820d060e08041a78bab152a543c2c180e700ae324a1a7c5870afe29dc54996ab2a1d0c1e01288f124c203dc07f92e2841b0fb407e801f11e2015c100820d0afe2eac41a8c44841b2ea441a8c42822300941f688f7108223e4ade86c9091654d407385e724c2080418295da81e7115c3c0800d07e60c1c07986cd1a3e17ec58496f328dd03ce18384570f0200343b883f30e9a23dc47a88f918ea007c10680f31a3e2c242ee96f3022103ce0ab80fd01e61b9a106c7810aba15fca778a5520a903ce277885710820f445d68b11188e50ecac4820d049603348c880f3069e1faa1e8c8bd2ad2284c1e88ba88dcf3164ab48ba0860f115c3c0800d07e60c1c3668d1f1a6217ea366c52d09821374a468bab152a160c3de8c9289bb15042bf858709822a4cb3e8c6689834fe48b143078f025cfc26084dd0e9a240443788f710821e0407e86cd290a0c1c1008bad29de36146f644c18e9a23dc46988bd0f0231dc68f85dd0222130450946cd8e6203f4a428ee719120804a3744dd8e9a23dc46988bd0f02315c62c85870bba044450984c11515115e22b84dd001a1dc41f9932b1dde1b9c3668ca68dcf0034aa446cd97621b343738c731ace2a42373c6cd18fe35d454c46cd8d7e31fc40e8c8c88af003426e877107e6115c29691630aca4f34ac195491e31115e00684dd004a0fb42cd877107e63bbc359845717562c3cade848b01ce03dc07f950f25c657a222bc3f3001a1dc426e8eef2a920fcc006874d11ee202c01283ed0b3656f42b286c90d9a122c07380f701fe115c9718ba725e64982245c48b2575115e39880250b36039c07b80ff0a1a4b8c9308201286a29dc22b85a117511b360068c5c8d930fb42cd80fd17fa27c47a880572ab51376006877107e61b2426e8ca10d62555478c44dd8a6e13743588c888d97039c9ca46c9801a1dc41f996511ddd1a561e286e68c0352ac63c45ab87e6454a26ec71d0ee2225c47c82a99d6e1d22046c7490e622c2c773400d85521a54300800d0e660fcc618874905d64f9c47b80e7108251e410088f109ba02343648dcc811b0fcc04682eb0e664f9c073874911ee2104a3c820111e2074c68590eb1b9a160470f42a98c02003439983f318620bac154908127ce080407388f10b551b269a28ae08b574dbc61844f194e203bc5ab42a9801a30c427886950c021ccc1f986c90e9223dc47a88411096511439983f30e92240443788f5109645cc47b88a905d64f9c0739081040223c435f859903a626fc1a090eb030e4d7ca98813302864b8cb0786292a9e5544ab883c525360d5ca008dad13024fdc2d580ed00c20ddc15682a88d932ce439983f30e925b9c47b46958d2a00342788c310e660fcc3a488f7108223d442594452a522ce234ac00d09e21804618873307e61d2417593e701ce23dc42094790402007ca948b7d14e2359c4788b568d17019c03193ae89e313c4006873307e630c417586010d164dbc9f3468b85d61ccc1f985650a5a4f9cb9e94468c03003461886011c95169e39985a68c031ccc1f985a78e9223dc2b1c84117c113ee379850689e3003439983f309ba1d2447b8901108221bcb3b8c3089bb00346a7449991e2) (q (ReplayFast.packedGroup 6 0x29ae5d492f5174929a654c8a6715490d4e3d685970d761ddc19e95f9241e1c0497b835294cf215447b885712fa5434362824926b529963b7885511ee1c7c2ff88bb10ae21045338a650b1229ac5898a3b2aba039c0b088e313bf2c7c4ef8a6896271dbc42a88f70e3e22ec47a8bf717820c842374a6b90aa23dc3b78bb12aba2c4c45f945b1605299e3d685970d761ddc19e95f9241e1bfc038835394d60d4a532c5f5150a557453245ff8d761ad42cb885511ee210447a872d162e2bf46bc85ff0e5257e45944a6594ce29940bc9080a15b096c9cc86d706d942761e58d22a0cf0bb4b3d4fcb85f23f2a2efc84b0bbd418e47b89011082215c437803a8bff17fc92e5059878a41562a5925e8bff20d407385ff25d613446fb5047a58a47fc0574fff81de0c143048f1c840b176c102472faa4e4b1c3978b12970755745c14b87970e2e6a7fcd3950dca1bc49f34a6baaba29aa7e5c5f32c25231e1f688c684531cf411441498026052259cc729167129e62f88a78948b13945224fc1a39e4cca5eec76f17b93e2639193d29f031ddca664f6d8b3e572a0b4c58302d1297e01e8a5e8c8f163c323427d8f0209f20a4c09902913d963bc951282a31c8c9b5407b80f605427acc0bd2945395e50993bf1cad328e33e8ca28c0318047774f578a7e1ba2007cb27001e2e3a797c6bd015e462c8f8806301023cbc483969f0e2a1a4c0a192fc9ea31cb497d8ae09e931ccc6414edf8e523b7a797c25b2296294c63884b12d093be65d8835d17813bb635e825b252e3d84628881c9dbf1ddc35e88889d2719b45c44ca5aaba2fea651d6471eed2d5658893a31649289672686132686328c652885511ee287c51284fd16a939365bc820904163ffa29dc74517ce287c29d4e3f83a24d8a719d64714712dde38e8fb516ee22ea714d5cf077d385e1a28ace9c1314fc8e5448b868e122a700c20721d137763b987711bba562a5bbc77316ed36f63b787711c0134a66948bd69b6b02a490349bb84a23f6207cc71301f23532098c103026116762ce94bc92cf303cb50443f888210fa066c967106a4b0c8c88037019a066c4dd432785e60c9a6d5c59d065203e495d4da596b24b9c5bf4d9d96b20e2c5b94d8badde2fda6c2c2271b951ba607786e91eae1d1a6c1cee71e3135ee0779411268935e65ac934514e535c651d8301277a31fa6b1cbf7276630426a0cca719fa0c847214d3b98622fdc60e8bb10ee2281a29cc5390a8255da5ffc13518212f7e23285912bca5864053815c8cd70cfc12d866a9497444452583fb167902ce15b80b28a732ffc29c8bde9a7343cc88082392239069e098812d034e044a69bc2eb17c901c623293b92c322aac25680709a6311042ad4d2d8f420634695c1d30f5d2a2e3d68a8a9a4b552465c4d238a7e0e2a68cc65d0db20fca684c777213933fe9198571197933e68d88b7e99cf4b6c2484cd994e22cdc5a6853d1b85335e2cd838306be41aa128c2511fd90d6e2f5835a99935ab46a94c9988be02aa642c3dd163905561d58155276129b67778a6d1e311fc612484512351039638a80e48ceb19d43f84c7b84122a0a63ac0e708ad31cea7e936088af3f0422b4c678d7208cc49396be98c7044c0944ac98cba48441f94039959200e262bc59f2d112cde59b8e2e98ab39743588e5098a713243f24c4387e218a2620c71f18a930ce1e28a3284d31a4c134802c81474f740514c198bb618e25a7d5e1090d130626085890b022b2a535ca6b0b12160c5a74c0d9a4e14cc6974bedae1e2a625f5c6b5162d2d3659b86b516992f6e68086b516512f66b2e8bab22c92f3e66c85330a7a339a536c72f0e6631ea535ca6b0b0229b25e5c58519f12f2667e858519c12f1eac7957295632cec35a8d44949b2ac45268ff89757092409996089747247c9bd4ba187ba00b25c0c35106ae312a5abc6c52d990db6199836d16a30ccc0d691c094e329c45cc4a418a2a1c245204b398b362a3259bc6b516fd175e0d391b6887f10fc2eb4b33a04640ac20d9024965f17acb2d93730d552cb6a9093a0961751042474b098226049a57bc0a928552bbead58e4295d737549a08dcc8c6318c43179106959f1de486c4601ac1e180255cc5f104d309a453c4ab199fe35041a68caa9557025404b86e095531ce43d3964312352a4e1dc84072c312a3e629835106ae30fa131c6bb2432098c3524a8d8eee3322545c7792d4d2a0e38f944894ff19143534a7ba4ce385a53cc463243129de3c8839529a929c635a8e508ccb358c3328e290b42381a537c6bb103929563c487872a2a1242500c6831401286623191a8942b1aec1af8692940f1ccc97347b78322064c73c87b71ce92806a6e8eb0937f167c23e8aa71d2525be15e8002929315ac823442992de2524214842b206926166d293e527ad25be4a49039084a412a4b5c02907e9252681b9049084e413a4a2c6bb114524a63f093751241249e16196052795231eb0b802520d51b263648d9091631eacb6848a38b36123a444c595144d21ce9f5901c8d5b1f84a9d86ac903b577435347f18fc2190c4904263858e098a3f5cff323863f7a3f2c04507e91f46a52839a8f670b343d947cd924e34246b88d828f833e0450a422384460e623dfc0a901911ef67548e9d08323a82379cb81203d1bae35f920e8dcf24743d346958d2a) (ReplayFast.packedGroup 6 0x60a0d8c5f52a320d4c00f8d0d1d6e34ecaae8da4830732945ae406d841630c2007d3c318625574007404b86a6074402585f5042e1aec3bb83530b3e1d1403686ff0bd61a8c1bd8ca280db1aec03689d106b101b61a9834502de012c2fa82170d761ddc2cf82f500da18245a6853b036209a404a807d099200c40c18ce7091a031c3ec83d50d4241bc94c92ef03fe0dfc1be96051e7d06c62fa958326d22892036c3450b3e0d8c09f806d289606c2304c353068a05bc02589170c1209a403e803101ce299a3ecc1bb0fb24d6a304c35300960d1417a86090d76025403e8aab103a060c0dd87d984c200b2304c5f50e8a19f40b78353009622fca398609254e464a304c5f5051f085c51c426998a222fa036d28706c606fa025c35303a201b40b783530b3e0d1402585f30bd6560c3a488f705ea09a407a8187028a0a3c30442f581f64d7a025c04b02de0a3e6d397012af22f3a025c04b00da2ae42fa816f06a60bd49dc86d50c0e119435d807d0fb227d4629828e809705bc2fa95830e9223dc45e804b169a2892025c16f2b061d2447b88570d760d4c2cf82f508ca4ee4abf9619049212b42bb91d102660f14025955d25862ca2351c3450e2a3bdc2f985f129ce4394351804500611a8e2f985f10e2a1aec2cf91fd29ce1a8c2474a678e9a23dc44d8d63170e5574acc8b7e917f1aec9ad86a502fe3262303c6bb08ca4ee45328c512c310bd638f874d11ee181caae8d7317da4e9417a46078e9a23dc45f8af51e5a35945338606917f2eec45f8bc494cb167c23281410aed1826ac18a6511361c7caae8d7305ea416c9d286091b392bd67118af494cb191c67b84f3169122fe2d18bb88097191c0258af9177e2fcc79644f3a95e2fda17acb211646168c595416f86a61d142fa816f03b2384c3d687fd1662131c3418a0112fe048c79f416f86a617d40b7852d23c6131c5f4853f05ea55745ac416f86a622fc3a688f711ea29940b78d0d09e5299645f83530e8a29925ffcbe117d529963d683450b3e2a342fa821701221a0c1058f10917f17d477388bf186229945fb48bf9dce1d1c47b889b117d13cead985f52a321c7c75b906716522d645c984f327492fb62fa8bdb17d6299c5cd48bf86a61eb435d91890bea1ff497b84c7117e2fa25ebc02b25a92f3692e95b126792e0e5c18c20961f2c3c872453b8e8a14ec64f44c189822eca5daccab0a6e32425d4c6b518f52dee542858917ed2d5e5ab88de96db452431a910887af166c2a793db07ad0d4e3368352963728a460845a79116138c8c390a686a70d4c0068b1b16da169c5bd4ba5867e096c057918b14f2018c042929925de2bdc7ac4b7b98721ccc3a4890110de23d48b985f516f62f544c0940105a21b1405796912d265a725bdc7330e9223d48b988f70ede2f5457e9401243a1b14b66846e96db33041a98b1b176255740068b17161a326c2d48c8c96372c6c2d38b1b05522db454c8c4b20c633025b6c35318b92c6e1a9800d1dce1d2447b885717622c6c5b68bc12cba2ffc5424b1b801a2f5c5da965f1636299c099960696db2f645e0483190625a525b0d18b208e021494c4b43810a0fd258dce3917ad2c4e12d836c961f09849774a1f8e5a1ccc2608ee693f3557490e877318290d4e3368352829317ac35d859116261194abe965b2bae55fc12c802d0292314496d96e086a70d4c61c85a71981239e3bb86c30b2e239c51387030dfe2a02443d55d172d08165bd8b0f16c208145b644f1997213c45a146478d6a2bf2260d55d16350d4e42a88f713f2130436186b110820d4c5d288870e52166cafc8a1f2cc6161c5358c1d29be191a50fca1f194d221e42a89f911ee1ac43b7871f110e53c445d488793f21ac42ee872d1752221c5fb4ba993f21cb42fa8a65a8fe29925d2c3530e5a27e4a6283c50982215435888f710ae210447a876f1f6a494c2c38ba5175235045354ba98e520d0c36187ad22fa4ce488d8a8b0a5a039c5f690c308dd2e966708bf718fe238c0b0925c86a727e435883531ea22a1250fc5871f6927e61a98c3110aa23dc4208be1197113062fa83532a32215447b876f0e3e27e450f84c11175287e2fa83532a3227e450f8b170b2e215447b8841117a23d4396871f15fa0bac6bc854b1799287e4fc835310aa23dc4208c3117c22c524fcc3530e5a287c4fc8c30963f215447b8857143e5aec5d84b13810a0f944fa4b0d88ca43fc8a54a8184b64b14b4f9351120d29ae535857f0b062b4a535ce0d0b0e2b2a260cb7f0b0e29ca1a9ca6b09820d4c42a88f710822f844ef4a6b89820d4c64d8a698b46329a4efcc110bff168c60e44c188ca4b7c260835310aa23dc42085ff13be2f8454049df8bfe119442a88f71136210497b87132bca299c8b78bc12cae35c22ffcc7715322ec463f932b0dd113061a992f709c61304a78885511ee21043b7921d1af22bf2260c85511ee1dbc63b921d162d0d4e42a88f70ede1c7c3d6835306863b7c8be92f70bfe130445d45ff86a61eb41a1917d25ee3b7c42a88f7108217d42ff89df14cb02445f449df913621043c088bf1eae2f8463f48bf982242745fb45ff950a2f8454c43538ede215447b871f0bfe22ec4208a650bd60d4c53485830b1222fc5338a6b1476557407389de94d72edc97a8bb8917f215447b876f14d6557445f92f51619)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46ea63bc727177105de39181768707151c1c14c538cc6176c31d4c21aa6646b253dd29f14f52ed6290851f214509465da8c21047209442918f9098433f642918f8e983f2d6416a8d26976b2ed42918f94982b40b45f9cbf320092ffe812841f20512fe6b998d2e97e708fc7ea4bed805617bc0ff928f245d2fae054929c979f1dec1b3800b08a23a64525924e979b08f48064bc585861fb414c48079f4a201a4b5c01312d52efe334866f1c8d2eee15f96ae8a2f145c28d87090f221d8a5dcc6bf22f12ed612890ee973f014480b41019e0a44f2024c10100912e3e1f69508970f164c2ba450d8a1a469c2234b71809e2dc21b5c36b24ca0a7a5c1c6730ec92df616a8b8896ef48cc1f54b7183d20abc3e14b65854228b41514b578052021cb118f6c969f3ba4af58b4da2ae00b4109909e8bd31b042f482110c512d26389907120d52cc63bc859128c52c9e1f68daa902b131c40a4b2388ca2cfa590cc97282e37da58fd48b08220eec2b94af9a91653cc9068cd295eb1afc2f2807095df1ddc35c91d4957b0f1410093609573179440e4a0d941a17a4b6c4a0d9dd254d450648dd91ba48343114aabadca353a53fc5eb0ffe29fa549c59f0d7e38823efc59f0fbd299656d8a651855299e390872317ed29960778dc6944b1c843918bf0943f096c98d4a159c8216146e94a078416356a4fcd169183922fe69e85851a4d228e16a8afc913b0824787488788c62ff23e0c34503a20bd23cdcd6d0b4a365a397c03f2bc110363f0840d091d1b8e60f8ee517f11a8e2cd8b4f114501261f7804884c711948e889f504c60054af046a198a2194a336c5870afe14dc55e460b98a24d6a304d33b186116760338063053d155612b951c8a771ddc5cf43e5810a0f94b51453980ca019c031879b054113ce2cd8a7907b6118c146848e8993356c618440980ce561a0d8c84110ae2f3203bc1b10a5a01dc00783530e8a102407e962f09ce0c640d340838b3e020c8d5440980ee102426380a3036113062cf808322b906c600781b100ee1d142fa8409098e1a0c3368cc688130d4c03b8c9d036301dc00787450bea1554341866d0361101612c919e80ef19b403b43d588c649021b7c4630059060e04383470d76167cb96919f0036384c0c4825504b248cc06a82e5125641bc248407786a6167c00781570e8a17d418c818304da0d1c043836f09de03f49fc818b269a1a0c8579077211e4dc406591a500ed0dbe1a98183001e0dbc26084090e910dbe1a981830e8a003c18c85f506de1a0c1ac901c86df003c3a281b18632407a0c1c745001e0c641a985f5042e060c0d893f90d0614e410590f6830717d410b800f0e8a0c6400683530e3e1d3447b88410992060c9fc86831e8243dc5bc88bb0afe4bd493f8c108307003c3a688f710821324006835306de287c48b818308090dbe3a688f7108213241b783d489932ffc32344c18e664caa204c90110de23dc42095b72e0259dc9954405a9da378c3ba8bc52aba2caa0c1c00f06a6003448b8a1f0f021dfc0c18b57151e4b9c52643d58e9a23dc6f189f916ed0e6e09281231c250dbe6b9955d09e509a62649202801f19b40074031868a00c4a6a80f51bfd081635d845f095a334a0b7d4292411012e913839a801f0d4c02595c706a60744007413b88f611f43fc91d4801f003c3d6804b21760d4a007c353068a012c06686e3040a003c0e38b0f09ca0f6c6d8410788122a4a066c10126bd003e02583530dc60d143a285f5001e1aec55c816f11ee210442b836f006201f41ea85eb02760f8423a95d70d563144a9d87ff14ca033438496c6819b17ac35d86ab04921ca4277815722e23e04296810715de168c2d28d6f019a339209dc00f06a60d141b7804b0bea09a40538ab90e8a4fe409d8aa723761a0c3e043d586a60d142cf836f030e4d7c018804b0e52003c0b788f710ae22f435d86e30e8a1d0c1ea83c508ea10147c09619014e45da202c1330bea1764349860b028a2f6c5f588e315dd0f561a9834506de012c0078ab90bea1014134400f80960d4c1a287450bea05bc47b88bd001e0dbc2608a13078a0f52260cc312b662df45b285a5110d0f569fc87291b6209a4384870f0e261c5c0538a9d2bfa2272007c16f11ee22f402583530dc6167c1a2800f04020dbc9af83d5078a09a4ad680a50a32099c11a9096880b1d149fc813b0cf6104455387c087ab17d4a8c93bf1426395c58f8b8e86df012c07e835286c741ac68442698b3e0d8c0c342059d6e012c1a986e30b3e0d1407e93f90b3a0bd40c3956d00fa08141b781c702862854134436f86a60d142cf804b01fa55b40c3859d06960dbc1ea91771cca146429683c508ea1d1cb2d88f71082215ca708c312b662f34593420586a60d142cf804b01fa061c92a82f527f208140e3814306c22854537420586a60d142cf804b01fa061c92a956d0b3a3adc2fa836f07aa45dc73282cd0a3214b41e284750e8e1aa42b988f711ea5464a708cf3186256cc102872f0afe2dc21eac59f068a03f42ce8187090a0d8e8bb8404836317d499597011c9a4202025c35303a2012a0b7c8550e9a1d243998bb480970d4c025816f0e8a17d48b78e1303621a0c1ac8ead1d564074361859f07220fac00d81ef25010d66220844313e106c680f8123209d012e025816f0361060e2608b83140e) (q (ReplayFast.packedGroup 6 0x3a7473c8051094a11c40cd93d11cd91e6e3a28c848b5f1ea44a8415d8e82552a095c12b1b2a1e6c05185af156e21dc0ae479b8f3619740958d9517d20fcc36c820118da511c5f2479b9b2e04ac6ca8be917ca04ac6ca885511ee21043cd820128f231b23cdc79b1a362f942d78ab70256365442a88f71082276c66a93f101ce07447098d7d168d276e0958d950d7e16bc55b859f0e4e1e6c68d885511fa233447b88d311361cb4afc8d7f13b617642f185e51b1a1b246c8801f0c6e168c2d2919f2566092434d49db8e4e16bc55b812b1b2a167c35f95f91afe49843148d612c420f1495f838b01ce35dc0e890ea929b1fec1298257292e0c74b8d479b8256365442a88f7120221bc47a884b10822f9498c8c6c8b5f16bc5f245fd8f0652c478c45af8b5e17f43cd910b1ac21624077959118d916be0958d9507e616bc6b0858913b516be0958d9507e616bc6c3815708ae039c4a649d9a7ea49724a6c5af1b0e0fb43cd812b1b2a3fe42c185871aee41546bf479b8b5e361c0ab812b1b2a27644a696f107e61e6c1f684572b7a039c5a4951f0a5a543c1008b1c93b7028c374494d8bfa1e6e0958d950f02358407780a3278917f62d78d870bca04ac6ca92612db2080432e908118d917e693096d9040219745b745f78bca420c19f825b252e579450c92ef2532565454090ac8b5f055c09583531b2905763cd8d7e8257365c6d5812b02ba346c2ab8317264e19fc3b5415d8aae31b40ae8d6c8adf165c2e8415d9a6e057225ac7410cfd05762cb8d9715e62adc3d484b50256361c38f872513b2057466a9629168e17dc5ee85890b0635846bb84e32652291492f91bd01ce429c1e28be513b636420aec31b15e62adc3d4812b1b0e365c88585a90ba217347638d770366282c0ae8da91ac211b4238886724a627d42fc44b58256361c6cb872518da0d5c1ae8d1b19aa1eac2c584b51b2204ac6c38d9718da0d5c68d8be50ade2d1c10782eb0e722adc2d78d7f0bfa240c6b045fd8bba1c7c88580ef060620fc3e284d31ad916be0958d8718da2f942b78b47041e17dc175871f2216161c4a644b5825615bc2fb8d9718da0d5c68d8be506ba335419e87ab0e4a442c25a8ab7167250c42cb8f931ac235fc6bb84d511a24e322b7cd9718da0d5c68d8be505d60d7466a877b067a1eac39c812b1b0e1c7c8858be1107e15bc12d8d910bba5bfc59887c51ac213546bb456f896a2adc6cb8c6d06ae346c0958d8717ca082c1ae8cd50ef60cf43d5910b0ade17e4b4796ff1ac115be6cb8c6d06ba33541ab8d1b0696294c09991fd0e2a04ac6c38be517c220fc8f38c8b2bca11442b78d772536166c6b044b59b2e31b41ab8d1b0256361c3d5835d19aa1c942c5412b97ca35b46cb85fd096a33545c18d1b06ce365c636835d05e616bc89985df107e219451d8da901ce06cc095934d0b4a43446bf815915e62ada5c1cd9718da12d466a85af0f562f944eb8d6d1b1a2e0c6d2884d108228ec2d280e72e0635fa5c1cd970bfb155c5c144b5896a0b442fe8d1b0ef636cc5f6833f05aa2d1a5f6cd6d1b2e169463b8d7e8bfb16bc6cb833d0bfa36aa5c1c5a51afd12d663684b5067a35b43d585af1b2e16946bf855703be1f424ebc741170519ae36085e50cd64d8225acbe51b2e1ce468d8357298e44641ba82010d8a219c42084b50d825a34a4786c893a7081ca6345af9ada2fb46c68d9718da1ce45f282eb13ae274c18b8d1b044e2d7c1ab91f5109a1f3c42790271082215c48f8869168e4dec2d283750d8a1b4436786c90b5e0b5cb468efb007633525f6c6732c4e2fb436089151c43178c33987412a7a032405482cb23764e1a5f6c7410ce636cc3b185e30a224fbc1d88bed2a7936ce6cb87a91b5735fc2d28d6c9b27089ca9482d51b25369e44d884124a616247ff4da586ba4c8234bc6b304961a5c92e461385aa184a68bc3f321012fb606480a90869184e10384939a2e124c6be4517941e481204cc4e301321a52262cb7d1a8908b627381a68133026428b85951b661c242a884e303a6072c59091590cba139438b87132c9611b4a0a83c508f60c74262965b045a48bc5f686c5058e080410b83391b4a369c45e884128f23b243098c269b4f369c7298e5f23f630e26d3c919280259646a24da5aca233046588613118a2a645d88c4b1ae631726cec2d516e5145e04c855104ff139438487131f8219cca9e84e70e2e1c3c39487630a2e1e3c491948e8133027404d8099011e01a403387130e1e1ca46ce855324321b7c13f93809b3b004401195d322ce15443ce8cd69ae721bc424885f007535c6109821100590cee94c833a9acb4024820823d1fd9356e5da912a90eb40b4802823d1fd51f5e02f82b31d890f4e20c87d710ea21ec1d28e1d07a618b4b1e4b358f1e40fa576caed17a2081c59a4d418ce654aa69dcd4515b206dc7174b5396a6081c5f84cf7803e099a679c00f0019339e80c856b1f613396332800f14f729ec94f8df497bf0fcc3968f18930b10a491b898480e3164435d8bdf00e1331e97e87152bc913ce10886bf0b3613cca9a84988987020c10d415f87c64d842f293cd0d7e58648d48921012e130c1028489007e057a652c6bf242d328e76e8f5c993f1f84a79920d090d327619f85e52d1a096c8418a7925de4a641668b1299330d9c0054c7bab92) (ReplayFast.packedGroup 6 0x63c0538093014a1c3438784710786002c7528e891d1a39f48c2922b246a127c05a8eb51036316c74240ad874606a400583b908e202b40e587790eee003400086790cc902b60d4800b08a23c940e6924f29823a247468e990f7a3aa491c831f0f764ad204fc0a50c421e2c3c4807b0d820a7c92d8491250a114475a8e6d249e3a74a608e8900a2129401a82b3107639f48ca8e9480f71c9c1a3808700ea01ec709832301aa02b404f963f12fe122c5498dff1ba202940538a5504d62dda04fc07b1c260d1c19180d5015a019403a8087013e036c8cf83eb042608446b892e32e36465c5f58ee907ba588c4f48ecd17fa4d7432d800d01c2589433c83191cb203ce968902081c301d43c280db07d6467c5f5834700f60c8c03291970426384c06a82112e3627a404f92e31ae20f745fe80872c463b349ae865b1dd203cc7ba868081b7027c3c2807b1c260d1c19180d5015a0194043872701b635c41ee962317fa0efc19893ed26b1036e03d8e13068e0c8c06a80ad00ca01d400d80db292e4b8c19483dd005a095c07040db80360aec1a3807b0646384c06a809f0f0a02b403a8727028e33fc8ec409f80f6384c1a3832301aa02b403280750e0e420c04f80db213e0ca43a783dd005a095c92a800d18be0c6480940e38b3e15ca070d1972411036e04f807b1c260d1c19180d5015a01940438d7107ba588c5fe80db27da482206dc07b1c260d1c19180d500ca35c4774874f010e588c04f8075027e25343d7409f8e0e420c385807b1c260d1c19180d500ca01d4043919f07d608446b891972e36588c9198bbb241101ee03d809f01ea02b605685e5210656fc6b88405005902b61ee8886813f01ec3fd8b57068e167c03d80ad0e4e2a3403a809f0f5d02b603d95bf0b3e1c9c1a38a8d0eee01d404386c10b96075c4f6825520f5027e1a3859f010e062c03d95bf0eee1c9c54685e5015a036c07180e10e321d4c0ea407b80ea021c2cf83470d82070c04f8ffb13e224ac96083dd0282062cb9682111ae2050c0a2807b283a02a479d83ea82831b0404f89f107ba167c96080f50159027e0e9809f00ea05040ca814103a6027c8ab816f1699027e2cf809e82df05040d581c300ea021c2cf83470d821c9c07a818b01b6050c071814501c2507c1b58c5708da002c30d87df0e3205bc0eac751025906ae0a081ab02df074c2cf809f00ea021c1a386c1023e062cb968d7102de05140a18c5707c64e84b1280a922860faa0d5c1410356074c2cf809f010e0d1c5a68a0d01ea062c0a280db18ae04b41f1855a835701d40e9859f013e05040cad72d02df021c2cf83470c4235c488b8c568283074c03a80870b3e0d1c39380291dd20f74b118bfd095205bc3ef81411a5505be3bd8cbb023e3a520a0c0750cf24e84b9b972c815b01d46b8972c80eb074403a407b82de588c1a7407582820e347098347064603546b88b4f0c4227c45fe84a9010e167c360872700ea0c5c33c94250f560e441114075810e05041c68e13068e0c8c06a8d712c46084c10881d5169e18845fe8d51026627c425486190b3e1c9c3608075279a03cc1ac810b00f60b6c8fb81ab025e4d5473e8eb51d5a1f242dc894080f7384c1a3832301aa0fac3fc87430e320cc4ae74075ab8e2ff41dc83470646384c06a89f10952167c043815704da0e441f593cf0ff2475420a8aa7015a01ec0df8113073635647ce8f6b20a2016c03a82b90fa61f342538b331f92065443847f98ef64fb4905439185ba000420a4141871a07542cf8727010e0d1c360919f00362c9c0e88e13064603543e092e30c520f8c1ee87f9005a4754a31839104ae050490489bf27da24aa0a0c1410ab617125a7cb4f071b01a4047809d134632f45fe83e3099d0756adf8b4f0bca420cadf834703aa384c19180d5071a467c9b0825917410e36adf8621110e35c20eac7770b3e1b04393838d03aa071400d83eb0c4209545fe8ebb13e12d3e0e88b4e8fe347cc41f91e724924a6c3f892c2971713540778f889707095c13081c681a32e0c073925d107e2104924886701a246425c1c59f010e0d1c709818b03664e225a3c351010e2d1c433884110ae49749fe933c968f36a491881b305a20c8c00d81331f451bbe39086ee89831b0c96d84c12e352ce635e92c504b61c5440e4b1d90922f8227dc89f09f52bbe3938aee95ff1dbca384ab78e4e18a43c387189503317c03b8cc294a727446284a2597fe40aa128c2510fd5286685990b494171c7c51249db997e003c658495183aa02aa482c217002e3c423f1d6db0429005e00b8c2904162bfa3d9cc0b02550e0694392c8802f30a45c540019d2a04ac00b87790eee1dec014802b12a20e0408592930f6653fc54e93530c863a640058e89241627947508deb1cf20b0474e87bd1d1a106c2388ead1cda44340008e7c8703254409580170ef21c343828777005200ac1c081b90fc647146f5924f0cb61ef474e841d12090e064a88e851d6a0adc027812b0eee1dec0158e8d13b6002c75283671bae0e042508e89043e39f492281e90d2224543db826d0f85276e74287790e1a1c143bb8017005200ac22891c51bd6493c32d87bd1d3a08f4482c41b1d62241475649518256005c3bc8777005200ac5e9822f1db2116c7448e8d1e4a3a6400580a50596491c22891c51bd6482c75a924f0f7a))) (q (ReplayFast.packedGroup 6 0xc8e1138fe8857303a40488d1c856713541e6416f8b3e0d1c043816f233d0a362cb9406851704d447142838e4633c2135c3f32b81088e16a83572231084621b920c8083010448941e984122bc20ebc1e903ae08445c48c27040e4204658421183d2075c44e821115fa420458b421183ae07a444e821117aa228c1118ee70e91088e47e8825048d08460eb955d03d3075c10b8e9326920c6403b82e1098a38020ebc2e11992085c00b831921d1075630684c8839b4b2c39d41b9aa8238ea0d5d01120a608fc7f1419d9b0a320a0cdcff3179a413a0cac095058256e20c8c55d08d5063e00982fb25fa02220a2d7010dc5038e17596ed147502de332807714f502ce20d851f1ad902b606e811280eb5afc69a40199cd200640598075049602b416a91f880eb02dc03a8c30816f02cc03a80b6816753c400c826d00ea007c5e4407593f2006413694f1178e038403a80e3179101d600c826d29e22f1c0708e6900ea2f2445f80b317b221648ee947b13f104de48a893509d9038e2f2807500321e041038d7d108a06145e3957f04920a0c16a88be816f02dc03a80190c2622fa056c8bf00eb2f1c0a294f1003209b407080750e8a038c3c7818f08ca04dc5978eb7015a4f34b608d590e8e23dc4208e69003254a44fc40ad978e05140c796870d8a01d40078d1f015a35220c7c07507e6003c0a2801901664f340c78c3118fa357c2da418fa9e22f1c00c826d01c201d45e492f91cd2479442a40e380ea003ca788bc70ef20d1405987270fbd02b6a788bc7003209b4070819506ba01d4ab580ad1232038c42b95f4828b53c45e3801904da03845e492f900ea00640a28e370cce215447b88411afa27e20a2d2f90b0a04162d28da280eb27e403a8a1529e22f1c3bc8727068a1eac3ef407580ea02ca071ce2d0b0a370203ad4f1178e15f41a2877900ea4a0c50a407580322f1c13694f101c21aec5e480b70032092ca788bc704da0384107857d00ea49e4422813311ae1a3203ac019041e20d4a3d8074816f37342c28e3a80eb30fc2c28c44803333e4a7880b70afa01d40a280190e024bda00cc465197a245c00c80e3095a021c4fa81370ef20414abf82592bce063c17e83b6831f1b0c8f88606820b1c5438385f30d3e0edc8cf40e388ca4ee438980e280eb02dca788cf900ea063c6dd800f020905160c780b7028a003c50a4145816e53c467c8075031e051468f83f3032106565e58cde8323063c05b94f119f201d40a281d11c26039c4d48c170b0a2fc20c7ccf9016e2cc45e3416f83160924a0d415584b60f020a2cdc50b0a38c20a0c34d01a102de05b8cf8826f0514275948281c3245c00f40b7978e53c42be8019016e01ec1a3814706465cb44038bd72be24a6206dc6530cae12cc94740b7a9e20d1c2be88bf179202dc2c28e43168e307205bc34717ee2d1c6ea40b39b86161471740ad8e720d743d3891910ae54345d588e2813f080468c407f84ca1794abf825925ee0fc4ac240738e821d8a01ac05100c20552019d03b186d0016386807b13261de43bd86c1000a3ba4a9596d90c4608041e283e3006611d423e8ea91d6204ac2158ecf1b5e33d45659301182100ce3bc870d0e0a1ddc758956508a24714236846b249e3aa425884210ca21b2475a40058f121de43bb877b00f609b40028f7f006608441448621051a375ca7f925b1e4211448e2924f1d863a74a608e8d1cda3ad42528035033a477a019c77b0eee00147bf807b0f161de4388870d0e0a1c3c360826d156e53047408e85009e01cc1518e6d037200cc236926b1d523ad40ce80b280e71dec3bb8f7f1d0a0a2c11c8e8c800b1c343c586c1000a0a849a7845308ea06e2002c78b0f121de438687050eee01ec360862123b6027c002829f24b6124494291c50952031475a8ea1015627a4a608e89057e3a1432d8e990c6a0c7c68340058c4201ec1368f3500e611c40058e9d29823a247529235000a0e9c9b28eb51d0a2234348883080e702b403f807b1e6a1b043c4862123b609b424380b7031e1de43bb91c51d861144a608e891d1a3aa492792391d0a3ad424b81e909624de474c831f033601ca05bc7790eee1e2431086c1090e4714228807b1e6a1b1405b80051d3a53047448e8d1d321ef49279239063e066c07040b78ef21ddc3c486210d82121c8e2845100f63cd436287050e1a196c7618993110a1deca608e8d249e3a1406d92b90c6a04da056c16f00f63cd4360809f00fe09b405680b70ef21ddc3c48621090e47142288141031e3b0c74694c11d123a647548f1b249e3a1418f84972b85063e2b38eb482831de43bb87890c42121c8e284511d3a53047448e990f7a3c6c927831f01c34a843eb40b78ef21ddc3c48621090e471479a8993110a050475a8005255a03847998f371dfa3b5c7988f170c6a02dcb5a40e19d6a03840b7c7b71cf905063bc8777059a2792070c7790eee1e243108487238a3b0c4c9888501b71ef424d8ea8815b3cd4238800b29823a247468e7d1d4a48d40c880b51d6a001434884a116e23a1204fc6c10f1218848ed807b132622143bc8777014a024c053818f013e00a4a168dcf08d63cd491581a9090e48d474e8e891d1a39f473a8ea51d6a5af49568d89016a01347a692b6813f1b043c4862123b6084403d877904da35c404f8f35015a036c2e9869481b7) (q (ReplayFast.packedGroup 6 0x11e4a3146f39bf632dc6e58adf1b1e134c2c4853129211a460ef85970f9519860ef87ab0ba21e7c3e844e195be03bc6e543998d222b42198d6470fda0e6218acc6715c10ae65d680ef152d0abe379812a81ff1984095406f80de03fc481800c800300046e7426b8aca21dc04441b58d6237c2037c2af0a66373403782af0a66260c18a86b104d501be1578533130601bc18a8dc1036a09aa157c06f055e33cc6f742af801a01bc1578dbd00de0c541f98cf32c1e3222157c6b1057106d6358970680df138407f831507e6028c75b84c70122592435f83e3279a4684606845100d61d2419888f711fa202c420889b11a623343988da3158237f47028df901de4b5c2f086c724ae569431b816d1e3a0abc0da806e8e630fcc2998dd51b9a0f446e444e18146235407fd16f19e6138429b80ff1c5a1dc439889e5062a44a207fc52d2d0208042708537194e345c60e40898b36291422b83ed0d7e03fc92f808889c3279418a83f3111a321c2708de6911b279418a852d07e615046b689e9252a37744468d8293d32794679831507e632242708dee93cb33cc29689e90a6e37f44f28df093d333cc29683f3183a329c4d4908101ce0804b40967f0f612796359856516cd277e1038b62937f039c4ccc3050fbd22364469680862b003418a89991206028a4ccc3150cdb024400643158a5a0c544df85410a6e19b44cc8d6c937f0c5453580190a5a0fcc98980e7133230744d4916293334cbc00c43158a5a15f400c80fd0a36266467983149333150429b93f91ad90c561f6831493173ea47d782391f55256e16a8b7e92832c440078b188b5f250471a44b5a68e12d42d7494d9dd22f5a010c027004250544b54939828629e434986bb25de2434353490b85d6242c51d492b8e82288248ec3470a7501fe03d807e813f1ccc8ee88f928f2027c3a449138bb62f8410586631e2923ce2c488e781de13ee1058305274e13ec42348bd917a082c7b748dda2222ccc6b647598e821d6446e86f291bf1794b6c48bf8f1e2d94778488d840217f2444c8f103ad221e3b98b8a90e341f451d47d38e021f4a111c7390445038648b80e080eb581403a483b8db62f12418cedf11cd206e3948888902b551c5eb40d781ae14aa3fcc5e31a811fde3bd94768933009424c47f1804a283229cc3470a711f7e1d18c368f171b54aec44af877212bc95788f2893f264c3c587890f0a37443f1924b093e086a3ebccd722e10f4639a83d08fa71c3c9c047cd8b1235ea083c5f1020d042639f81088f971ea43e4c5570ba109ee2c3827904f6541a313c6730c4d17f638e85fc8f771ccca63835704021eea002c78500091ef641a92eb0402176493047bb9a321f2a3dbc6dd029d1d4600c8f571b711d0e09a895b06490ace44d88a905651cee19f8b128dd30f842638547102a2cd491185ce8dc7497ca888056843b1794abf81ef1646087493989f48d3f081c70c95428d2303bc6dc44998b361262346d0030ec2403a27fc20b05aa56cc27f465b9c424412309ce6306a2354a303c7c70255179e1a1853a8b930f9c56440738ce601ca2dac5972c51161670884548acf0b0c909829a8993008c0088fad0429130607786ee894b1b1c0f3891d280112867078624893f0a44002930889371cd488c44918bce18a2245c31910e511de09a87f088df3b445c68207185511ae3d087030665114e2c486e888370cfc15196b1010a095c016425384a6130220ac5eb261d1016628939887ab5b641f6802501f10f362b887f68783089c5d843a78e8a31ca1d1cc3904c62c6a198cc3906622f041318c1106b22fdc5428135253622b442f88e317610cc61ac8bf7278e1dec1d1834106620f0461886b90e4e30e41e685990f4247545ea85e506b22fdc1318c1113164ba447b8901113622a44378d8b1ac60f140739361074e10140d985c90b960ddc6698ffb172a0d2c1ea440586825b6c0c38133028604fc94d87d914a611441029618879b098c4ef43a386b22fdc9e3826306620d641d18ac91d6e0f149768d8a87470f04618835904c60cc43a688f71136362c1e28c39074630121e0c3c104c635ba1e0c685001a0cc41dfc7270ef60cf43d68bb887231c9cb6b4263aade098c5ea83bf1761098e198839108ca59245f28c0521821794abf82c70b221afc3bc872706b22fdcafc91d5144e098c9b98b7b078a346470443bf872211941df833121821b148ba8c38877f0cc41ac8bf70a7e5c04b24812a87230d645fb93c70b220cc435f872707220034afc956e86c30cf41298361066d038635f87790e4e01ec07091d500190e4661883310d7e1de4393835917ee2f045d8800d072201ec8ea8afd187224e460e439197822ec417983f318620d645bd8c3913f6378c1ae88f7260a237a1b5c09102550d6661c835925ea2c6a1acc35919e6309a1acc39106d630741ac8c390b464bd4608435986b230e21b5c87706d50e9e2659202872355bc1b5c39106d50226a168089287a1a8a1c8cc39180a0fb41d18c31072204f21d1c2650b5230421c8c98b071b56f45a483ae86d730e41b58c1d0a960e344cc846f09c6547c1a98c26871b14b41c6846f1f6a19749988330871b14b4997847686d72a142c3970b13310d6643b807b15fa0fcc42a88f710ae30c400f8bc12bea2ec21a7cc311d9201ec09e433180ee309a194c00f184d) (ReplayFast.packedGroup 6 0x1edc3948809005600a42728a450376118c2f883db07860d8c35184870c9a10e457c480981c220241758813101e01641cb82612a69203e175839700b220dc42e885b20c203543499261101d21761cb805900ba018402f90cb24320354349485b872e11d49b0880f901e05a241bc2eb102705a4478880f80ee2682404c7b7064e05a4070884106e21d1418080e711111fd638b82e90602039c445918725311ede19380e1120221bc420839700b2096c53c8b61072e0cfc58683270fea096c100830505fe039c17492fd258a2d441a583770366384c3db47f58cd60804182818581ce1262070c857072e01640708185101226c43fa85f713c51fd603b8168830b0384454816900ba018494d81850fea01dc50847f5872e2c3442b8169050301dc3fa418581c201ec1cb85e500b217dc14040e1850e03841008533030a202e1008833064e016c02f8d988a6720cc193805b00be36644ab428790660c9c02d8a3f0a660a1c4ab4533947e20cc193805b050e06164a7806100ba22a494d895910ae202c1cb805b114e4b5c4aa8917124903864548857101605a402e806100b60614419832700b6017c0708d9b12e10386530806100ba22a494d839726c20f741f885e510ae0c9c1b88059143627cc97b92990e12038226dc94f28f2254a1cbc169064e0dc400640e182d20384afb8a03128e27ac6ba8262864f05a44e5839702d20c9c4d58eb722da1d243388ac902560f9c4f5853314050c9e4e5832709b5202645389708fef2684a3c897a8feb25ec45389b689b705a41cbc00f147d0c9e47b8841101626244d583272a52257a193c05d00b651e451d820101ce01ec478894725ae27aa140c85700ba017c1408965064e25a2192c5f702150a0642b88a71082202c02e805b131e24b4a3c92d7040249844d84185929e255c45392d72536255449280e112b105a63fa89cb030a05a44af4185830a081c4c4418585aa235c52d805d00b6017c140883710224aa40c281b3072e4b5c192899d132225cc7d34185830a21ac92c439785aa016c02f8281030a21ac4b28d8113190c96175805b00be0b54103839682d7229c44241698fee24dc02e806100b605ac511894b02d227bc94d88ad102620220b4ca5b125e05ac51a87a9126e252c3fb8a2300ba018402d8a0909b605a40d98fa682d724bc517880f14b622ac46b805d00c2016c02f885b0b0616a446d88d9064a1d0c42e84d1102205ac07394db13d5236652d87a90e4a236429d859513b9236e42d805d00c2016c94d88ad10264b5c4c448d9867e26ca455ca5b0f52235c3fb806100be264c46d885f135e22ac46c85831f1523663fb8a5b0e4a1fd402e806100be270c50883251f1a26d42be962891571fdc50d86c114b61ea44c988d91156236c42f87250fea0174030929b13d6165496e89f2935f285c2d489fc93275c445288a5b00c2017c92b8a4712db1d043398f62925f235c3fa87f700ba018402d892f1446273c0db816909b62822497c5a310b7286c3fbc7f714c1202696b898c8fef1fd44e5805d00be216c46b92a91012492419287f7161a26f246bc937128d216e3fb86bd14b61c9449b87f500ba016c42d892f138a1ea42c692dd135e25b4453885d10224b5c97a89c090b71fdc58689bd00ba017c192885d1022262452d893700ba016c4a38a2f25ae27ac99489ab01ce47ba3fbca510fee1fd442d88d7132527ce02e805f137a0c944e5499380ba017c4b4832512d9235e42d87f7114e26f242dc7f700c2017c42d88d72622495c5238989137a28fc52d805d00be1b04a47820124f125ce3d48a2e901f1fd44e547f78fea272c52d8591126e1fdc19f86c3280e25cc27584e9101d25ce52d8591126e1fdc19f86c3280e51842b98461101f296c49b805900c2017c4a38a2f14a25cec2c3880f1f1a235c51f92571ae225ca49bca5b15e624da20cc419025525ce3fc8a46926f28bc53085a514052216b2e896490b301cc26247f58fea1a4452d47f7932622123faca2f0fee296c3fa89f30b4a288a3fac6610aa21fd43d5872500ba016c42c88ad1026217c4b988a7159e16844ee92d7210e24da4b9c5a112e52b3e2d089b290b30174030929b0b4227723fbca5b10b21fd42c887f690b31eac3928acf137a262445382ed10b2477459789eb0b1e322caa1895e965f017402d89890fea229c70b885d128e204496b4acf959e017402f8a2f128e26f45288587131232a43598b3112bd2b3e3d58725068a1fd4567490d84b61af48a58cc7121a1aa2593c74503ad2c8e03380690136027483f4b1b8ef6326258cc087161627c2589ce37044e329a578d27b05452b7e01692992a7d2b4617f87de86df01a41b74a6b8026011ca688d4d029d227644e8b888b7b3fc42de8fbc8aab155400f4a218bb6198c5d44a1598aa01ecaa64661862e1982506c1ed2d39281629490b8885310a409549fb846a02a49ef4985930a04aa4fcc2c30fda0a6a4fac09524f927b6103820b171127a6331949a87830f0461649df846e2814b2396ae9163082c0ea41e9892a07a460044958416277a214c495241a10a23e8c331064519863e887ab0ece1c2c38488b10cc20c8c11b83310466591c3f691fd0f3e0d1401381bf029a077c4c149e58a6204aa330c6612e4d260e2ba8694911b4a5c62547d191621a4471b88b11cb61f2e2d28df88e63)))) (q (q (ReplayFast.packedGroup 6 0x1e9473142e38e4e1c944de42dd8e4e1bfc37d8725250e4a9c1718905032a538a00bc7270e4a024c04b82dd1366005c73f43b98f2a2fac4e080c5017a07744e183b92bf610d43948725138b5a6c75549c38f2e1e5424649c197d6465c39386ff0df61c940558195137b538c4d74911814e025c05486ff0f2a3b3448849b98dfe1bec381870108ce3d924dbc7270e4a02da4dac7270e4a33924d9c727275647dc10b49b1a32e1c9418c8727042e3c345768ae9168211bc1ab8f38921f1bfc3ca890e920b1c9c3928904935f1c9408593d91ea526ae39294e293431c944cec20b0fbd264e72586c71ca5244675d86a4921f384400648a784aa384448845ad86a2243a15bc599114d04261ab82eb09a60c0441f88471082177c44f88670a060ddc2c48357109a219c48c91cd02120dd4a0082b7016a16b44194807915a1e0a3e8c62d0fa1149e59185f6819f089ca638b691296242429380e305a60b5c36780cf100d09ce3bd8273003d229e3bd88a693233bfc87c498fa1025cf44d4409f80321ccca76871d00322f9c04f889689831624260498d9ae62e8a4c4c347168d25ee17090e892e7359c0778ca128ca38aa442c6b90bca1d141d38681110925c63a282ff210221246308e8e92d3595454449679a3a236a4a9c01906a634744a9496580ce01a490c496385f25b224afc06502861a4c1a086b90c5224e41ee8261065e439246cc07711b1256617a888a906f14fc41b4957aa3222ea4aacb5916ce35d453949538e8a33324a7c4d31be1252e0a8877d122524ce3108cda86c724cc1b1906d20e5251e30c883c8f67156c3d9492d925a1d324a2c1b90a7a55c2278c7df11ae081c278493d88a60e2c565493796b204c4539492f8ee65012098c53f08a5034e0698130925b23dc42081698e8a05a2492c65d2d8a3c2a300c01907e6546430043a9a7561b0c1d448db95b20e8c2298dc28a7314e48fb48d9803218020b5c16b074505a60b483a291af1acc6bc95488c631d143ef94471a49014e50c8df90c62014a403c1a1101513862708c2e82b70cfc8cc952102b6201a183c3070ab5230641a8ce2915b0d5c175886f10921f3c98b46f3aa524d2c92c44e189c21bca318c63116d922ae3ae875f209d229e1a0940691170d04587420f841e1932444c5b921bd1f5627287d4910b128493842198f8e0864439486b96521acc68543918b2e00141c8485d906a5b8a42dd273091d1f8e6908a548dcb07641a291d5030e37443f145fd8bfa1b943789242907b1c9c4b348378a8236e2293c9090a4e054201ec03d1e4d20ce01e8efa903300f4ab04813807a5402407c03d20e9202e01e883c8f6b00f43da47e9807a1fa2404c03d24dd1f9e01e87e68f7300f43dc48019b6a002a3fbcc1d22f633f23fac6db13f106fe16482bd037d14e69d585388f6f19f41e1867e8eb35aa46aa473190be54320afc46302bd1bbe33c83e32b9a1c1c3b446c98aa21982351c9d70f1e523a326c6b50c1917c69a280ef276d15b67f48761221d14de6ce8d3280bf0c143c088451182017a299c5331b5e14f4a2345338b92420228cc0ef2cc1136e03b8e1488bf420464d42ab812a025c155441f8aaa43921eac0ef12150f0e2ac8660872f4c9449042798d1a4032139c341182509c6138827304f23c8a138cf0304e23c1a1b1c933273e09cc8744327814a044a14ac41f02550a1e5df812a850b25dc3d58343066230f480f828512ee258c38387050cc20b7416d905f052a2074aee880120421b245df86230e621d62142c3430f5625dc1988f7685030b1403389ff297508166058447025505ae6588e2f1be22e2429b961d288d05a68338ad081c34ea418240cd8e723d9a041c723137101860438c8080bf198ca2f405d957a1bba02dc0e702dd01662f5957e807b29840b48327007a23dc4d583972cde291c2f580591232219ca008d810d8a4a5c4af4059937a017c19389ab02d247e401e88f70e661d24426823d259d00f602c820100b600f41cb832706e22e9201ec857064e017401e888512d100f602c8201007a215c0b488a7131e1ccc3a48d1905010166041806100b621041cb832706e205a402c8c9d06a61fda041c061072e016c42087fb0105018642b8841064e01740b580cc80b700f41cb816900b6018407082870a66202c68c96690409018602d806112ae081c4b84061872e05a410080612cd2346401e8205acea04aa030c28700b7018402d895f1312083c51f405b80c220cc02d805f01c20a1435a8a3e80c320cc1cb85e524c2080403040e19082136a066c96928f2263a041c16900ee1fda030c32700b6017c6cc895e807b262442b88a7137a1edc070803d00c20fb410b406181c22104193803d04020c1407382ff0dee1edc419805b00be015c04180611b322562030c8a910660174030805b00be15b43c08583050a2492041c59b0a32139c38994e911160e5c35d8777064e0dc402c8341042e0f5404195ad0fb2527458740838b361ca401f8083019a030c10c84431615012635d845f040a1a9201ec0e10b360e5c3db884106c60fbc9b09413007a119402488a910660174030805b00be0f0a01ec59b10820fbca0983970d7622a4419805d00c2016c02f95df128a00f402b83c38be220644ac83c3124917c602e8061142224f41e1c5830ad90d8e02c884101c21fd42cd83970d76) (q (ReplayFast.packedGroup 6 0x64c73d410d882e3abc74d959d088211d474f8eab1d460eac1ff810d10f639cc4498119097a39ea017c0111d16005c0d7927303de49dc023802f0e4e085c13680bd00ce1c947538e831cd63a6c0e6924d1d5e1f741e98683112a3a7c20b84bf0c863aca0d7c06702df05140e08e7e817b1c9c39280bc80cf1c9c3928067017b19f4a718eae80cf1c9c3928067017a085c73f89ed0fbd019e03386491d5d02f60a280670c5a005c00887270dfe1e6439287951d5e19143418eb302de02f42208e7f05463aac4d084751ca21a94037416f9d4e105c74f8e9b1c3a21ec44984be828b004474540678022019c74540bd808e2b32033c0110e4e1e643ca823f03ba39fa00bc0671d56005c3928729098e5a6a00bc0170179019e05e87270e4a537403380110f321e5421c814502de0b0c14d416f887205141618439028a05bc16584ad0d8a14b40338795238e088423881ae844302f43cb87270f321bf43c68795044252844ea822f069611aa117c7270e4a2754582800f12820d7459242218e4a2e620d7c01104e23b0475c826f1d7905be21c80bd0cba1c9c37f86fb0e4a1944a714145817a197439386ff0df61c9411740bd828a02f42218eae817b051426380671cfe02f475541458e4e1c943418eae80cf019c1108145069605bc32e8e910402004439386ff0df61e643c687250e521e54a7193490ca60c641ce8e3f0186072452983f318aa39846e9968f1385051600887270f321e540ee8e91035e05120e6c011047a3a2a0a2ce97039a039c0b780070cba051437f86fb0482195c329843927d107360b787270e4a538c748814502de073421c824d049e047c3cb878d0e4a1ca475585d12d35093e32e80111485093639395171cdd073632e81cc848305bc39389aa82df05140b7843b1d5d088600887270f321e540eec1ed05864c6c10b41cd8dfe1beca538ecb0cad06be39386dd023200443cc878d0e4a0c640d7839c82df051420b8e910e4e1c9474f8e9b1d5e0e94221867d1d5618b40868e73022a39bc28f8cce821b1c9c36e821700221e6439487950a46333c2008e6f10fa4a0429591b915e204340ba8e76828b04acad081450e4e12ac5eb91ba80cf011c00887270f321e5410b927708fa2bc2008c06700221c9c39294dd1d5d05167578e9f083a3a6a033c0112b41005e393872529b9004600b801100ce008c0318ebf271d005e00b814504423f9c32e86ff0f2a0b0c12686a702de073416887270e4a1ca438d8e030fbe276c6e98e5d04161cfc17584d30ee21774120882510c1073639287271ca205be3ca86ff002e051412682c30d4e33ac7f3865d0e4e003c04881cd2a32467c0b741cd802e05143948eb70f2a1bfc12682c30d4e01bc7f3809100321c9c0078d5d29d905160a28fe7002e1c9c3db41459d223f9c04880170e4a1ca40a2843d1389051600b8fe706fe18b40a281cd03ba093c2218eaa849f111c08e8ea71cf63e7474f8e971d06125c15a881310fe387474d41dd8e4a1ca46988eaa839b1c94394969a82df1c9c3948966828b051479d82bf0e061e6439283191e7228b479d8333121e317a0a2c38f1d2102f639387250e5205147f2820b1a3a37ca00bc16f039a077405e80170e4e1bfc37d87990e4a1e547cf89b12b3e08be32b94e283bb08bc37f82db03ba05bc39386fb0e4a538c32b82c300b21e5c4da84c70c0908be16d81dd039a05bc20b8797045e24444dc8605136908be482826d1e961bfc3ca8e110d0a1bec3818eed05ba18b432b8ceb058608bc7888f2b03c60b8c1dc8f4705620c7c1278ef5105a4d3443d84031db50ee61bf8f3e85c71c9c3928d0304162f0a16ec7251cb208d48c98f1f0c6a3d4a16dc1dd039a05bc16e890505b60ee417186df294d0ee60e6890505b605bc3cb87250e0212a411a83b9294d12a60e6816f0dfe1bec32b89ae85bb07740e6816f0f2e1c9c392870129c6529c16e83b9895a12c430285730cc90b760b787250e4e538ca5381dd039a0b7416d86de83bb07344e086ff0f2a0ee20e6c1dd02de1bfc3ca81cd012200341dcce1105c9073639380771c5e07341e287291d6e1c9c03b8d1d0e9623fc45c88f71082006437f86fb0e061c042668449096e16fc4db81b31eca12a41dc8c01191251a4a948abf16c631bc29c8fe687731ca475b872700ee34743a588f7113600644d380e70e523adc39380771a3a1d2c47f88b900321e5c37f86fb0e061e6438084b70b7e26dc2d281b31eca2994238818c839b1ca475b872700ee34743a588f711360ee426687290e4e01dc68e8eb70e9623dc44d83b910ae006438081cd071614246008df51912376c0778abf25e22e1c98f8ce8899b1ca4393807713650776393872902de02540498097018a07742268449003214b41e28eb700ee1d2c47b889b077213344d9cd9f0b4a371a266c727039a142460080e701de133455f43b98e5200643938db925a637920b7cfe7012205bc38092f7136905be0b783f31d5d05be1dc89b3012205ba4d9c7270e4a102c4de416f8772005c16e82db02de26ca4e1c72515c905be39387250e52374c9a482e305ba0b6c055801918aa1bfc37d87030f321b7c730865301920b0c5a88d0f05da4fcc4b080e715ca1c6c3928e610e5200643938c5526921e0c42f816e936702ac3cb87010dbe3d4c4d981ad0aea26d24d9c7251e8e) (ReplayFast.packedGroup 6 0x36e404f85a3019e16441888ce11f9e0df41bd856719b509066188dcd1a3214fc2298ae0827b235c09e41eb8b22033a0c6cc1d28f21d4454a415597f651e464140eb819e0e2c6dc85a301d62d741038bfa81d70e2c6dc85a32dd500f603b800f801e35140078b27001e00f4074c11d196100f6658803d01d603a472940eb93921ec2074c0e9120222b41ac403d801e04ac01e811d152e2eb40758c78807b00340c68d27138e31645e88d470a7e0bac07490c311ee23d407680f11082226c425815519864a244ea8c6b03d6068401e41558a7e03a447b8d470ede003438e8155122e033c2c08ab1117500f63628241071616a41e3803c84835b34067418d82ae06344bc8bad18562fc41ab853f290242144ea8901032e129c4378981016a0ab4ad38832831b063459341b5894e20ca0c6c00d0d7a0d1c0c68cc32dd203a447b89011082215c4378ded06ea0804168829b0492464462388ad1a090636b7480e911ee24040aa8c79115a371a0aac00d02aa033c2c082b281d34ba47fe400f836a003c074832904821ccc007818d0e9623dc420824f9b864d1456c4241801e06341948a9718f2019ca29418d831a06d6481800f036a05aa0c6c1b506521d14a6e8a010e8a276c008800f0382215447b88570b3e07441a290811352039c0c3818d0266238c12091d509021ff2120c76f11b218045bc8bdb0b46245c06741c1996611bc84041b5801e394c095826f06520704120824f06860ea43a2800f0b46033c4ed8ad90256150497488f511ee21043b7871d2b7628ec19080e7036a169467485a71bdd06d62d281b484df07040078e2e849f003c3388966848304ac0e087452b8e20dca6e8683203e0e6c82741c183820186008859903b222dc3d683430d860884030897f010e23ec54592e11ba2086ca0f41c18f5a0d0c194800f04820fcc1278cb305d61ccc9f380e703822992127c01104820fcc3d683430652003c12786c3044245f454580cf04de21544d488f71082215c14580e71bee25a2137c0110652090412783430d862a2c0678583001e3574b288bde849f0fcc0078a9715ae0bac42a88f70022215c39687ad06861c74361822115162a8c067897d06ba54343478568848300443d683430b2e14ea115caf1005902f635c8075017907363b78723100d033e34a81cd15e6033a0eec2eb06ae210a0e6c22b03ba38946998c9b039a14dc71387bb182108ae26d8e2483bb38940078c11019e389470a81dd045659a41008aef1c1a14cc64d422b9c2a07345b98e25182204ac103867108bd07766088e251c4e0fcc42a88f71082385411581cd80f6033a0b2c85511ee215c4be81dd2a1905861a081c527f5056635a8b74819f07347128c9b0d2a155c3d48c110e46090406782eb1c4e1dbc1ab8739159625846d7859517ba05640d78a3b02c205948fa41af86ae21044338a3682c30bac98a41599c4e1dbc60882eb019e2b2c4b08daf0d2a155c3d482410e460d5c2ca8bdd148a28741ba886710d22194420884f0b9a3b1c9108a3b1b5a3d14590831d1bbe05848a382bf0bbe433a067c0cf035e14dc6998e271822326c4e98b72819f073434a80cf0f523892067c6950442033a086c22701c5033e0d78d33039a38940ac8c111c4e033c3578e15193633d48338e1b0d62082c1a687391c3e35ac5fa85eb0219033e713877d1c2a326c10580ce82b31a542ab80731c4e304464d8acb19ea419c70d8739069a59e411380e302b247d2126c3cb025507360d78d33049a07346088e27193636743dd424d839a06bc00695bf182209346d78c9b159603bc2fb923f19e909361a98c111c2a1a542ca8eb707da2b241268e2710aa23dc47a884128261ef467a424d8d2a06bc1f680250e8a152c1359415034629142f282610d5a122c0954241835e34ca117cd192d0250cc4784221802216d20eec6c5082907068be8df6835f06bc0e08e25039b0d4c70a41c1835e38946088c9b159607045648d1907da0f8c10096f51b5d0706175898f0a3236ba0d7c6610aae30440d781c11bbe326c13b8aca83831b246d741af8d9200641e1812b183a2b1c6498db90be237620c9c1b72a4905de104839282df1ba41c141458be6009c13082f912c655fca27411d823a0d4c6a2411d86a6394c0bb800d06a605140b781af06ae064c4f080b50d0a1ccc3a294e3098a4e6451e8cc5047a0b4c179811c82ef0d4c1ab816f02ee064c4f081b329a61b144ea8e2f0e8a537429684c70b9d06be4c0819390d223e48b6886506ae1d1495e85df05d64d220bbc35315b105be0a28357001a1ccc3a4836911ea2404425886f06ea0ab425383570d0a27840cb80b50da6013e43188b30fd2203c027830c828b05bc1a983570c5a0034399874529c6131451e874906d24e8c11386bd11fa23d43678d011b6e23348b9884b04b6065c40c8b5f061a415c91e814482df18b4399874529c6431a0a2c2f7052e18ea08ecaa923ea129c369819711661f9a086c2490d4e1b147cd8239155102f6161957a817310940954067857231e2017cdc3002f03bc56c4011805e02f43168067002e004439386ff0f321c94394879502de080410b829f028a399c7538e831d223a1c02781cd1d5e1a0c08680b91d3e190c21e86a71d5601bc3ef8dd318aa13f427c817681730f1475380b907ee125c70e844710f6047409282a71ce6))) (q (ReplayFast.packedGroup 6 0x22f444084b7016214b421840b184163f4c2fa820b025619bc1fc83c5117a22041fb8fbb080219840108821023e04643ae8757019648cc09584331fa2198474083c5096e11e423d846d08fa03b41fa82511a5e0b4c05840cb87f20fdc3ae820b02563eec08c811f0bea19bc1e288bd1102100401088211d0212dc152847908f611b423e80ed0163091c2168f731f1e3f6c7af852301961274058880b245a067c7d48fd502e60cac0a64401878a12dc218812a87eb08d4001845b076a005404c83f487ef0fdc1fc43ff825619bc7f043f9825619bc1058fe087ef17d434143e18c2e02da1e9cafd01de2d621e5cfb30ad640ca1e3c7b510f10ef60678779054d0ee62a495bd118d016e41a925d0402016a008c0110dc908660088218876f004471443ab80220ef21d4c0110bcd0e9600884ae8727004448e438f80223e1a1c5c01118410e0e0088c7a86ff0044549437d80222a2a1bdc0111a590dc60088d0886b3004431e435380222a321a6c01112dd0ca60089474864300448ea431f8022162a0ccc01103310c4e0089610861b0044acd42f7802258a2177c0112c7d0b8e00895fc85bb0044afc42db8022248a15cc011076d0ad600894d88567004464a42b1802254ba153c01112fd05f6008817c852f00449f042758022303a138c0110b8109be008916a8453004484341fb802211620fcc011144d079600881f88007004400141b1802207ea0b7c011235903c600885ca81db00443d040b780221c6201cc0b7007215344298709266a1ea4a4a8930816f00e4b198694807359fc07380ed007259f407887df016e2f8caaa816f0b924f9a0b7c077296902de076967d016e03c4b3e80cf0fbe17244c780f98b423232078c0f901db4fe41f085470706131c07680f10bd205ba078c039098e166c302836706322a0480940e986a603a201cd3f92cfa0f8401c8547070605bc51996a31996139c52f4039acfa033c3b980f10d5e1afc35d80f900ee01bc1f980391ddd03e6b3e866481e359f433280110b360f84b3e807701e228c40068a7b279a4d842e48b01040223dc1d188412e260c12078ceb700ee1c742cd83e123b659f4067877301e201bc1f9874711f203e401c967f07ae332ca8c889681f3153c04440f18f26166c1f091db028a0f5a076ca4501ee54d452f85048117022c80e409f825600f401b862110e65c0c07c800c811701fc01b82010116511c63f408b807a022c006901f01f200f401b901f0c4208043a688f7036203b407880e71082114c09587c7045216cc2e381e5024e0f1c9a6809f226e3ec425183f90b6108a63a2807f0ab507965cf87c701ce20d42e381271f860bfc9a682ef1f621ee4401876c811701fc3a2855b06e2114c01b82010b66077c75b905b286a039c093934d1f8600dc1008eb7286a022c40b88910eda3ec20d8d0e7286904c6adf84f280ff06c401e8cdd0e8a3adc3a488f7108200dc10089bf006e080403f803d0e8a0fb41328cdd1d6e1d2447b884129d253e429681310fbe511c66040898aca02220dcc40d0956555a0d8c03d00fe115c3a280370402039c75b8cdd00de1d1c47b88411331059652687f68263033c6b7947914d101fe01e807b006e01fc43b821d0d2903e633a892880ff00f401b8201025621dc01283ed01f201ec7df801f00fe307467e90810bf232aa03fc07f1a1a0fb43a285411dde15fc06786e30fbd01fe3188541037100de01e80372e3a01fc01e80370b3e01ec68c8745025604c4556871d0032007c41b874d11ee343409d889b0a12039c42b8d0d001a0d143a28eef0fbe18c4aa8886b03a2061c0d8813306ba4b0caa48275162904eeab888ba8263004400686bf23aa076438787050e1a1c4455b813b0ff901fe03f80cf007a4d841e285e524c23464095809f18fe04c401e8d190bca49840959361078a01fc067809f020a23d48b988f710ae210401b81650b4636e20b2c72d0d7e1794621926126c2167c68c8aef1a4e50041ab86c51b6e4f2c49081b3049211b423a85d32a1a3bc43c980e7031228ec4af8bb6826300f468c85e524c204ac9b083c500fe033c04f8dd4820b21547a48748813f14fc4fb8d2280ff00f475b8d190e9200f42f292612afe00dc48b93b90d8a092468c88f710ae01fc04f8aef1b72028e0828dd4813f29241b48c6480ff23dc44d803d0bca4984abf803700f6245c97b84d10ffe4d841e2812b0a7e140400c8aef06ce23dc420874505c20c643ef90672a862c1469c4037825600f468c80370bca49843a287df013e3adc3a488f70146226c42085e524c24d841e295bf1a3204c455d893d00fe09ba098cd1905d621042f292612b7e1afc2298dd5074e059467095430bee2d6204fcc7f02622a6201bc03d013e58ac1898b8e806b560c3a388fd119a23dc46987450fbe5b542298ae115322b74573894305d642044d485e104521b1cad28d15006e03b427a863712fa079426b84d50f723bbc01a882d0d66498c34d409f8256027c29f827105171d143ef9469153109c601e812b013e14fc3a286bf27820f1468c874d11ee226c138801925a604ac29f87450fbe114c56042719a3214fc3a688f7108200343a283910fbe09bea948936848329d4543409f98fe004401e8d1902561e6c3a286bf27820fc412087710e661d2447b8857108200343ef8dd52a522d641c88343000a) (q (ReplayFast.packedGroup 6 0x342f2874521022c0454c88f7108204f418280ef18fd053e00685e5001e1d141d38b9114e604f4100966f07a64c3209ec0390d025b62082cb9105aa352a03fc2d518b9003e03f8077027a01fc03b800f020a1d1404881d6829317ac4b28095014a097c305413d820a05aa09dc59705b9041603f8077001a0414586813b106229ea09dc00d0bd6269408295e508c62c3419f807f00ee003c856929907ca29ea082c07f00ee0034082877702e65a6209ccd0106ba32c209bc6bd0bd6095470886d7059d0416082807f00ee003400787770e8a04dc15387af068e021c04f878b134a1af41f2907b07f20aac70988fb05ca03541154137819e01dc08e8cb30b523222082c00d134a01fc03b8149001d03ae5a980ef02f1027e2f58965012a029412a860a811724543cd407f8e8a4f34095807f0ce2027c41b808b020a003490883c5013e4f34095867100fe20dc3a688f711361ae409e8137043a03aa09bc00d279a027c095867100fe20dc3a688f710821ae409e82012b7e04da082c09f279a04ac338807f106e1d3447b8841001a1ae409e82012b7e041409bc5f702d1041600686b9027a4f3403f8777043a04143e09271042a4f2c320838a820b00343c5809f279a04ac338807f106e1d3447b88410d7204f410095bf0bd604140e481db0c1602ac12f8168820b003435c813d04024f34095807f013e087406781392c2a1e2c49a86210ce220dc3a688f71152210409b9273020a190c4908451027604cc7ad413ba53636e42d18154820b3d6c0a78093020904e633888370e9a23dc42081390b4620dc3a688f71082063209cc241153504de9e6807f001a1ae409e9615043a1e2c49a8621013e04ac338820127961b1432181050126053c09b8f5b025601fc41b892d067a0cdc8e0834b05d20da44b88a86826f1d1439787b2820b1d1426787b2813f027c1c8800d0d7204f49e6807f013e077c57789352c2a04149398597043a0b740a980cf1eb62b042d48ae6820b003435c813d279a01fc04f81052796190435c85eb0eee165c10e82dd126a04dc1c582fd016d04160ef87ad001a48441c88b3f08da165c2e9409fa79a04ac33887450632407c9e6812b001a1ae40f3852d0e8a0c6409e86210272027c9e5864310e5027e03f812b0ce214fc08288f7108214b43a28319040207bc939813b11c2027a09dc00d2d2205a209cc62102561ae41708289027604e48d441e7a79a04ac338874501170c6404587de82771ddc170829104310036216800c806b5b7c55d400d8e8a1f7c127800d006a04ec360813d04020fcc8408c7f265601ec145413dacda00da09dc24f006a003409d93cd006e30c4100801907e610542fe413b801a00641f9877103ce007c09d885511ee2104117812b106e04f4777422f849e4f3401a413baaa200343b8813a83cf1dc4006801907e6079c7da885511ee215c3598b29062255220f3c00d00320fcc75b95511e3104ee00c85aa806b003400c83f3027634340f380351caa29b201ac00d049e0fcc01a41e78276003412783f303ce00d603d803483cf0fcc58088fd11ea2334425822f1726079c58b8da5173508be686958300320fcc1178d0b1e3255449d18cb8845f00643598a6c83cf2cac0f38b028277093c117807b07e6003401acb0111ee210409d83f3074600d429e8292845f00341f98b0111ee21043a2801f00320fcc38e822f117625142788414845f21043b782a8827731fc1f98b0111fa23345758dcd2cd63722037c0970ef61f8a006c66d049e04ec35f806f292e1de4190800c80df04ec2218597049e1afc037800d006e0c8416e8345042a09f47568dd1259904ee216813b0886554438e822f04c623dc42088bb05531bc43b88b972a863b52131c3f3055108be1f9822f11ee1d24399808c845f1dfcaa88ae724a6375209dc00d088610e41f9885511ee21043b7824f0e8a1c741df82631f6a21ac3ef8d7d045e4fc409d80ef14e5098e21c844307e6215447b8841049e10f406782630b120e8c22394b718ea2d62223c2071afa0c1463a8ce0887b1e041f9885511ee210438e8581125e10f41d143bf877e093a221c24f0722003221ecaa5045e2aea21cc8d5049e01ec35f83f310aa23dc42083a30b32003401b82dd00220804833895c84c7093c3bc83f310aa23dc42086bf001a0c841318a732a522a62127c43d087201dc00783f310aa23dc3a28cb10fbe01dc4208039049d110642a88f710ae210402d4439801a01dc007843903b21eb4415443d80ee394a21cc0772d3110c656483e3261508be41a8201045d10b601c807e884b1a043f8441d868257c47704415928a18c2206c6bd05361614150440381ce100602b80ce86f7039c1bd42ab81260aaa129c59b23b656b20a1c6c3091a2d0c243413f827e050c04383470d860fac578825287f3131c2cb84631c9d0fde1688af086a70d142cf835287eb15cc067439d88e6033a1b5cc1f06ea349a195ccad1846350c4568e4885a70d2c9628cc28527527c569403180620d140e880870f121e1c3bb877b283e37440c440318f120d140e882930f0a07443c487790ef60d141ce808700610a4e149849f03110a9603d806084fb074c3d684de84f714c41b5419f833e487ca83419f8f0209f49c1880d10224774436830504f60de20b9c6c30b2e07e2065c50f0fc902c6095866f078a) (ReplayFast.packedGroup 6 0x32042e98481064109fe4a48fb883f717741488c4080eb001c0fd83df07ce197403a87410cba2fbc13f91bb0f7e1fe213fc65d23761f84a9d8bef01524a9cb5c800283f7143c285827e80eb1d0486293870bc60cb403a87870f1e551405b40d587da11a406a9291050e11a43a0865d0e2655143c7843308da194432b82c3095a0b2c8e340d5807210cc32e8469050e1d048ac80d5073a0fbc0fd86c916590fbe2368ece83f70fbc32e8469050e1d048ac80070aa200841968aa7022607ec287812881ab197423482870e82456423d8aa707de11cca61802701aa15443eb44738cba11a4143874122b22a9c64b846d08c911ae2d0822e88d30fb4233c03929b911961d783f488c32674006428787da00e4143445f941e2bdc267445d807a0ebc28a4459996a198c658426388a6111c65641c188a632d20ddc263037616840e0442f883a07ac1fa441783d6107421c4247882e091a1fec41707f904ae217812a88431084095442b885604aa229c6690255111e337812a884f109c09543fb87f604aa221c535025511062ae84ec887b157490440cf8aea033a21cc577019d10c62bc80ce885b15ec067442588ba033a20ec465019d105623380ce880b15c406743f988d2033a1f9c461019d052e0a580ce828f051c06743e589d2033a1dfc4eb019d0ed62c980ce875f163c06743a78b1a033a1d1c779019d0e662cf8988827f019409f409b814a026a1cac4e30a190e4635e88a687171cf48f54387808629aa1c0c9a508090166277805881970ed406540bd817a319a1bec3df0fa90656339865a8137026c0ca41ad835a0e021bdc33f21590dae4b287d886531c441944071ab7e17da02cc057003216041a2837d019d015e02b838b007204ac1b5854b148a0e6406784e32ace497c96f91bb08da382c1c8405786d60dec35d805713a20e2c038826100b20e8a1bdc38b06d6079c2c180cf09c60dec1d7800c86f70e2c0f38583019e138c3ef837b118a21241c38a3b02a50e1e1c596f706d50dee0f38583019e17d41c581df007253741c5836b20b2284a038c54b2829015e02b838b007204ac149857d045e071c2d483fb019e2c7c97a827d02160e9a02bc07107160e54149857d07da053c0da822f038e16a40678af500ae0e1c0ef80e70bc21a5c3ef407187160dec1c5803902560a4c2be807107462c7c13e810b074e0fec117407187460e2c83c85a72ac601c21cac57d071600e43618395193e04ac14981e7045e160c1fd80cf161a09f4085837b074f19ec241915e872b0e541d1c0cf0733160c0f34395836a071c1ca81df07160dac361877910360a4c3c0839908a20aa490d4399a5be0e2a1cad2f507150e461b3826914490e2e0b5858903cd0e1e36290c104f90dee01c842486d7079c2c381da86d3454429190b6865705dc90e882086330e6460e4311a24e15ac86642dd983a33f45bc899a859f1cf4443418d85da0bac0c6429d853a2612155c64919b5094e60e902f19f9063e19f814500d2021423a802d04a603540c7426b8a9609aa0cfc1b7033d00360068e50855300343094033801a00ca149c00d1cb10a460068bae851f003481d428b801a29c2144c00d1a2509f600693d884d3003462f4265801a5532131c00d29f5097e0068c5484ab003452e424f801a295a123c00d0a8909060068542845f0034701422b801a323a10ec00d1a7d08660068d5283cf003457241df801a39720edc00d1c8107260068d56838f003473141c1801a381a0ddc00d1c8906d60068d0e831b00346264179801a2b0a0b5c00d1ba505a6006839118a9057e00681c72a7239420aac00d1429054e0068cbe829f00345cc413d8d7e0f74248411d960e033a03bc9931c8d00f627180ce806f02d415681b4801f0dec182400d801e00dc03d800c801f003401e8037001e01dc3a294e31ca6340422087de801b00340078077023a30acb3881c0823b003400780771c8e04f408e800d007a01dcb3793a311ee5b9c5de413d801a00f40078077175a311c5748cad0cce2dba08ec00d007a003c03b8b8d16aa2e12006c745001a003c2f28925160223dc42083a7040200f43ef883520ce550c594408b94920daa024c227198100f601b800d007a022cb3480490b321fec20e8aef0d7256fc1a083e3098e33ec7fd927312710126006803d01161d1401b95bf0bca1ae4189815f07c6012413487af120e1f04445408b801e022c08e82e1271e4a9c8c980370682003418981bb070e0e544ac411d801e00dc07487450cfa022c14740e9858608ccb23951c8117003412d8037001e1d14a718b0111fa20940458f2f07d60804168824681171d1400794e300ee2c04480867d001a1af401b83410fea0c641958997196100f601e80370682003c00687450d7217943fd808b110a1a0455c93cb09420b349774037801a03a408e9669006e56fc01c83e304ca17942fb96c50cba08041d1800f160223dc420883511820c1461d80ef1541047600787450d02003407488df0db208040958671074600dc35e800f160223dc420852710b903a601b80e9001a1ddc0b9842d12a500de1d1800f00ee1d1409e814f006e199c2418cad15aa36fc08e809112e500de0a98207029e04f410b800f00ee1d1433e81d715b200dc6e188db1e26024466c968e82a725540a7c13d007200de10b8036827b10c4007814f040e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c2cd833d00761abc145826520ca58ac0a2821480c3097402b80f080bb097402b877b0076002c12a81c70fbe053c0a9876f05060a2cb1583ed058a04f40dd803d0332100202dc41d007d01661d782cc807f00f4232403b801600e4340803b0fe2002a01dc1c7043e00fa019d5c7001705ac00581db007604743ef803302a642f4117403b8fbe06d40b5805903ce1dd401d8aae80b306d43ba800b003205ac390803b0f06212442f805900b61f7a02cc00b00b200340da801900761f7c148899a80b300ec0b58721036a002c00c807b0eea1f7c3c18849059d002e030805d0fbe05ac35f813b036a0164117800b24ba211c44f84d304f6140a030c7df0b2e01743d6816b001a01840f3815f036a04ec17b86bb0522077ca3380910499057e0308057045e00343ef84d300164974423889f012209342834061801a1f7c3d6800b00c20d140af81d906a6053c14881b503be092c249881f13b105a63b7872109a61cdc3e240f1838e1dbc138814e80bb1f7c02e80f100ae00ec14793f3001f003c0da405d807603c40b581e70fbe01740ef8771029e081cb47405d83ae03c40f3816b00760174152968e80bb03c4147816b00ae00ec02e40f181e204760bf811c81e309a43ef818d01e20864813814e82c3089c554415581de0ea2066c5a308390216697822b028205e201dc03b001a05ac1458153045e071c26986b103be1ddc3be86af05f207ac20e808503f2003c0da82f3019a49d4354829304921cc437c40cd8d8a03340998438807700ec12c822f02aa05ac0ed81530fbe00cc85e403b84b2077c359822f029e05540b481e7001e06d40e382a90e6e00ec3d3868902c21f7a01dc2191232247c420885710de00ec3ef4259845e05ac12c808505ca0be62d481c685cb165c2f295bf0f021abc20e82e5058e1aac4f283c507ba0fc412492d31132492420b83f502660efc0168261036a4b0c3ef42c7883a24842f286ab058e07ac3148379091e4dcc08e872e85cb179420e86ab03d60f8c42d8ca484b301ecadf86af02d601c40f381b50fbe096423b81ea84b3179484191f308ee20fc20e92490d56092412c92c302660f9421883bf0059057e189815e859f35f40a742cdac0210c2135c6c90f0a1d041c487890ef61c3c33b87610a26093c3f088011e09093e3b08ead0cee3a8414a8ea908da2c6a116c4dd1f8e0a547e2418f8b36518c361874101da0a34345875d0eb6063ca0a81b102de5ac48cf919711ca17120c7c6c30b3603b43ad875d0cee19cc065822c82e74c6c0f696b082971f840dc84868213239409340d7a03e108480d40aba02a106480b40a1810a003c3bd8172810b071c01fc1db0b4a08ba007c085001e0424055807904b61af4591800d067e0284057803f028a29e494c802d25fa0dec0a582930bb61f7c0f38153059e05aa050c085001e02ac79a8ba4810b021450780ab240a5a42042c00f021202ac03c825b067e452c63896af066e1a74042918b2d22035c05080c10d310286b48833f07220b92042c25b2d5e0be417d914b010a0dba03cc25b0d7a2c8c19f824f0e2a0bec35580a1066e09ac0c7809300f2530c1fc929884d71c5417c8717067e462cb48839105ca024c1c3821a8143096c127871501425a7c35e86ab141e3bcc1c0818f232e5a420c7c6bd031d093e12d86bd0e764b147b0809516820b34b4886a9031f118c0c740ab8212097c00780570432071c05581528213093c084816a849f0cfc3bd807103be09ac3d786ea8213071c27787df001e079c147824f0432054ca568109045d0f9e0a380ce86f307ac20e848686ab0bac39c91f48683009c17c91c903de2d44a6143218ad64112162c9352c550a963b781c684d71a1413541618066276208ec77b02c20c8408e427182a60a0c3ef416184321f7c0b081c702a60d5c1759026838b071412ed1b5023b06ec08e406980d210c20e2c17f0ef60c84152417f8f1e003c35d815e827b245409e411d828e04740348378823b0d041da811d02fe07144b183e504ba1c5c1df8335238200b4162835484bb0ed406741c5801e0d040e287130e2a1c1c13841c586f20ed4067811d02fe0ed400783410e2e470447594f704ba2e0c83d800d031211d4314417f8ef60c841a083b5014e033c38b932c823b1dec1a083b501da003c00f817f023a10541bc417f868205fc8e083370e2a568a08ec3b5001e007c1f2834112c60714af9811d005907163d781c512a10f961f283f908610d861ee83f121c90a9600781d682c3003c0a740ab839a1f7a007c0ab054a003a055c3410376051c3618087061a1ebc53b859d0b3e021c0b0814706c22d14055842506f3051c1da8438801f003c0e340f1836a0aa410c80d10fbd003e03d8087068e167c361877b0fbe118407888671082003a078c07b05de1ebc23087df0ef6021c361821901e20de41f382d12502006a1f3d4c702a50de61a3825715e247fca8e40f1810e0d1c03d86c32e5e384c0d980f106f20fdc26143a989a6141a13ec015004e040a10fc7ad0b2e19f4a71821f02e60ea413e810b1ea9087ea718293001a002c14585db043d0f7e4f2865e843f053c22287de835b06341804011a85e57d2005c90300161a44019400b81ce1eb42cc8c8103b20d144d182a5030e174c0d683df0f0e4944238800b063a0afc008821e87bf039c3d681d90b32) (q (ReplayFast.packedGroup 6 0x48c2cd844f01da1d4c004426fa036048c134d01b04cb002c0188beb2c6e113422783b104be1d4c0229197275a32f4018811f01ea2d0447d802d084653240e4809b0dbe10f420e425f801600c45f588ee84b300c428b421984b224fc10c844884bb27ec1ca829684334a341cf40d980161d5c3ae8679056a086406c4259801607b4a8b92690d82186c36d8741107a09d41a384c907b1095e01884c50416228c57642558b521684721424b8c423d3a11dc00b00622162117d397001508ae445855483cf18440f3421f806234ba10ec88b083d0866310918d042d07ee018904283f343247f841e7983a002c2ab800b0f52077e2cb85cc83b7093477141d98d760de20ebc3a70b9905f6242817c83a3002c3aa861704e9071e72184431c0906d62298e5a8297002c1d7803d0022063422e8513237a03dc0a581b50e820f6c13741b5836a052c19f83a32dfe002c0da81bb075e052c01c867f007a06348de80110f52071ca0a81c9805606fa0e3c03108be10a20a5c1bb0072052c0bfc4471ca5052e1d7803d02fe06ec0c6845d0072144c07b805908da10740e3813b02962a6c56d8da115c5071e00590dd023e12d20a5c17f027606ec0c6845d01ce052c01e80f700b2107472185872ca647b20e2c03102960c049d388411a8e330c79441bfa532095cb5741bb8016154401e951e836b002c01e81990aa2547a0d6c0312d6625ea0ccc031042e11bcb5982e11fa106362a8800a82ff002c01e929082f300c410b846f2d660b84784416b8b364834ad7415f87f6381209dcc392e52301402dc00b0a921ea42d496cf007e016ca21412b80622f52090c0311a5e534c5d3411d9b46028c6ea85a51b71028e6ea8bf71b4631fc08e85a9074e028c018800b1a4e16a41d382eb06ae1cdc3d485570b9a174425b81b313c247d4048886910ca089c42788830bbe36fc6d685530a5204aa051c0310016349c1ab87a9014606cc3e4411d98fe368c018800b1a4e1ea45f085a9074e155c0d740eb8062307a070c2951375028e018800b1a4e1bcc5ac86c105d60ddc42188690402213ca47838b1b9100c600583170146323400580a30d2200c465340a3801603ac070811d0d220064051813b0cc214b41918df90062524c6dc40eb80160384051866102be04847bc403181c204740188847113e26540bf40318016038405187ab01d60cf4198816b014600c409d81790b4a33020bcd34502f103ae09d925d1476312a070c00b01d603841a180a300621eac1988a9902f30c8c56e40eb81d604ea0b5c00b014604746e487ab0fa231fa070c13b01c203ae077817881c3002c070869101d6047400c80a3006204ec391816b153229cc55d84d305d60c8c49d831482f3002c08e869102f236e2075c0a300622b72070c00b0d220f0c0518031027604740c68199050a03ac070845304c637e456a8dbf04ee38aa0ccc0a30f6d03ae005813b0d2204741038b79092a2d4c07590bd162103ae09d811d01d5063600583c3014604ec223820b0f6e03860058285042e43da051c00b006204ec08e96350d9625dc32e80a30d2200646dc8ad31c5e093447340a3801605e44bb865d0d9658d4051811d0b66006409d80e11be2061612684fa81c304ec85e80e1041632c2051c11d014505fe2d28dd482f300c40b585a5006204ec08e8dd501de2b9a0b5c11d02762b040778da282bf06fc11a41538b46053e1da83e680630744018414b85da0bac627413d849a4252025d1bb0c0d00c600587ab068a00c41d092870d220c34025403180161eac01882a68277002c348956e8263114c616411d8d92002a083c00b046a000c389937c81e303c42138421206103c681c84192081034613f80d101af0c847db40d1884e0f2a050c1e52a79024639c82eb06ae077411d91f480eb002c03a8510810b002c3a0867313ae2fbca1b4083846a08cc052856080d3002c064845b0d4625d2032cf97202e03cc030c5231bf101768119025016640aa02bc2e114322fe4188403b954e2cb4584403381ae44fa012d017187a589406b400f8216041c7f7400d80161d8c3a084288017009412a81db001a002c1c6800e804b003c006807b001600e42d9800d001e002c01295bd09322d24a8f8307026254d4030846b07e500460328068801f002c019803d001a0fb46d8803300ae003435f800b07da0b1c13281df0ee200f49dd80e72a3e152c0058039001a0c1c04187de801b00340e287df0076003c02e801102ae09a404280d10392169410e405d801600344e4803a801f00340e281b4801b00ec006846700150036007800b00ae00340e387df00ba016c0ef825f1dc64fcc1e2840280bb16a4117400f8022003a01dc01103ad00ce17c822e8023002c48181bb00ba0a2401d800b0066004402b805b03be09943ef818d01220f141f681fb0019024602b800b00b6099414487230f06212420080e706060804b15820b00190046005803d1b620f1402e803307da003402d81df038e06d40a7815305220042019c0910066015a048c00b01220954050805b04bd0286005803d00f61264ade842f00c20fcca9a409180ba1f7c391800b05121e0c4248091001a06140d640918016016c3ef872300ba0a2444b818d001600f41d781df0bba082ca6b40618016166c01c86c306be0fb422b814b06fa54d202ec0a100ba1c1c384825d00c2) (ReplayFast.packedGroup 6 0x8c01380150846003404b8093012a00ac06091bb2a7a194416191c706da0c2a060c3310f261e448eb400d8056025c8dd800c80df02e41e5400d80de030c1028097012a009c0118015001a1e3c06086e10dbe0c0c1a9832d06e2047c210809912e903060138023002a10a4211838c80df030c10280c1012a01bc0ba89750c4208d40704175818608140ba86212d0105d633f806f8186081405d806f0182025418182c512ea05d40b7800301c105d6065809881c306f407087ea81b30c5c1ee846313fe174200dc2e508c228646f4400982ea006c00482e703c5006e0f1800920363e0c091801b001a036480d83151f06047c754850f031e07b42dc90d483db3e0c28780090886087c80d8315023e07b47548fc7201608e41b98ff1056240a20f6cf830a1e0024221821f01fa406c18a811f022a3aa4168834d1f423f1c2de81b7152229f451d83091e79078e80d8f83024641220c7c621056905d6004901b1f06048c03a41118d7e19fa06cd01b062a0814754859b01fa144c3f08717007a0b8c0538c9701ad01fe1fc824d0831010e4688de8803700247c1901b0f1e0864190801b00fe10a42108043071101fe004878f20360864190801b2096111c7178dc300eb2344824404387621f94022842909265ada00dc4292096111c03a969880133e0c00d80430602166c004807f07cd002606c8fa100fe00247e340d9822a406a004c30120923fc427780d90012522c01f8c1b0a4216e41138c8680133fc4754830103da406c154836704be43243c787931fba00241348292821f166c1cf8ed309ca144a06cd049207a113429182a9048e37e445282270fe6043a03fc11f2035010e03f801b1f0604447f8877b063607b480d825f201608e47ee804325022f5c36e93ab042e03642958adf03c607bc81a815702ea40043ed8f688223006c7c1818f09220aa48c9904d0526123400d8ff100fe3e0c80d8115093e3e848148c71061233040888cb8831f3fc40f690c91fba1b7410b826f0a5501fe00d8f8303da406c7f88343022a047c7d08fc705ca40a4184807f031e43247ee86dd042e0994295418f85ca40a4754901b062a0aa42489193082a413431a903d07560e7a03fc2e52052402c1b9829680373e0c0f6901b2a2e3aa47ee801b00fe402c11f904b062a0aa412e407f803607b4a8b82bd0fda0b0c03f8366803707b400d87ed05520c0c15e951705860f6c03fc78f0f260a4c22a82a0806300c403f40578062015a01dc0310075009601880248017063c00544ed80621e8a116c22d00150426018810884d709ac0054079806201e2127c031049e002a037c03100dd0ee61dc800a881b00c4206410580620412169c03105a5022e018808a82cb00c40b244eb8062292a15bc2b7001509ce139800a82b700c40ad44e99156002a273c96d001509e613c800a89c71a8c00544df80621d6226ec6ef0015136e2b6800a80e701cc00544d780622432266c92b001513260188b1a898b00c445f4195832a002a261c031165912fe01896b2897b3d8c00544bb8c4e002a25ac68d001512be01888dc895300c4aea449f80622d02146c28d001512763fc800a8133002c0188098892f00c42624495806234ea249ce21001511560188454892300c45f5448f80622fe2246c031232d05760ae800a891700c4b97448380622f3a240c0312c4911de4eb800a88e700c4555447180622e921bdc03106f511ae018964c830700c40c14469806234a2233c0310d1511960188ab088c700c457b4461806229321b6c03106d9117e018952088af00c48cc405580aa002a222cfc1001510f6b39800a88633dd4005442f8062593a212c031097510869f7800a883f00c4af644198062330a20ac0311679100e0188b04880300c457643f9806229221fbc03129110fcea47800a87e3526400543ef806244421f3d0dd00150f9601893e287bb00c450743db980e002a1ecc031151d0f0e2a9800a877f4a4400543af80624cb21d4d50b00150e86917800a872b50fc0054391a70e002a1c6d37d00150e26288800a870f488400541638062058a1c0c0311e750df6579800a86f34c8c005436f806248ca1b3c82f00150d96477800a86bf1dac0054353900a002a1a4c03111c90d16018834886871564005433d8aae002a19bd19d00150cc63b1800a86431d7400543178f52002a18ac75700150c4e3aa800a86231d4c00543078e9e002a181c74100150c062a6800a85f700c469342f980622732176c03115650b96018836683c300c40f042e180623512167c03106c90b360188d4e858f00c46a542c58ce6002a154c67700150a960188c58852f00c462e429380620b82148c67900150a3e3b0800a85171d9400542898ed2002a142c767001509ee0188b3a84e300c469e425780623552118c75b001508663af800a83f3152400541f38062334200dc00b03da545c7ee900b047e412c33b825725fe002c33b82370532006c7fb41ed801619e47e081f303f207b493486c11d52412c40a8ceb043107e6018800b20963f7411f900b057a0b8422a91570ff208c20f9c00b0cf207cc0fc8fdc83e7002c018867903e60b8412f41f3801607cc33c826f04bf412c7f8823d201507ce005901b1f8219e4b32852b1d52412c7f88559047a113c226900b0c36097c3a982748013002c021928117ae1b749d581f30206))) (q (ReplayFast.packedGroup 6 0x2fc0638f0500a5005606582c3033a0054181815d050a2834b5840158196067416180630466591c36d89fb28e6020c00a96932d62072419b9017203a00340d68609202610541f784eb0d8e14741488139129632e20d6d13503ea42c20cec48d09224ac2065c2c310760c0c0ae82850f1e1e4cacf817281270b840e68cb081132a0cb0685db18590126049901c801b003404481bd0fda3fa40248e5a801b407404481ad038e0c5c1af82850fda1c1c7f480cb20360dbc149867f057e420c11083b9033a003480940cb838e0d7c06581ad86060a1418b81c6811302240bac30306a60aa4142815f862e002a044ce5b01120d7c00584dd01120cdc3c9878f035a1fd40ba408982ea06fc16480a9046600ac04481ed0cfe103c0af911e83db4474890823303ee00ac11b8291035a5abc1cf808321420fba044c1bf059202a4119802b03ee0b2c11b84bf2d265abc41d839f0106022414881ed228244d4858914503eb148c1f741ed80ee30e468896532a090226054867f0bd24074044847d203506fe11a8174835b085c23781ac837b0aa41a9400b8016010e021901b0323032c2144043a03a53cc021809307da0a1c33f901e8087015c0218da280173a5480e830302ba0d4c142878f0f221e4c0de901b0372024c0058190837b0c0c142879306a6057474a80c700a6002c155419188fa0a8c80b90030203147c247400b842e002c7a740bf817e0404063400f801e4dd20afc29102bd05d61918cc082df16a41d38111862e1742081c3170add03f620e84d681a709c41ab8ca68197031c05f8211202d031e80e80b9202903168a087a5226102fe14a901c8143166c2eb4093a02e02cc80a408981720a5480a8e71202d01f6814902b052a4092011c02b00460054115405793ca110c6dc400d93ca0fba004c00d0d7600240068261002a008c01386930142025440e403fa00e06f413c400d801200ac011801507ba06fc02b859b001a00fc13996c30aa900fe01f808900ad00fe050867f007d015e01f80a10cfe00fc050802700460054971805700fa0444314407d8142002401f8057012e00ac207820500fa02fc01580150046002494c81ef004e024c77594e4817f028401f861f004e00540f7802325c6025440e80a1012e015c015840f040a00fc30f800900fa08a40639559001a031405f40c78f3e0d040f540c581260c542e240bf812e00ac0c88015001207bc0119553080a0f7419d407d8bd20054011802725c6025c04980950f1e1e443c98317060e18a4aac91c90dc2554c1b5801f0799015e00a8023004e4b8c01f80570012028400680970056188430e807d099611b405f83210836586400f80d2817f009c00a800900fa132c1868103001a024c631407d80ae00340498027018e01f47fb8c6280af0024011801505260f740e44053852a405a01fc0a1012e025401f86e122ae0054011802725c60024006809326621afc1b582730206318a01fc0a100562614004800d12ea166c21481f5018a02fc236847b007e014c3c98af10056005401192990126025401383af06da530c1308cf680a70284015898512ea10a42368093001a166c0fa803f01aa0024013830d298609fa004c0a10012025c04a86e10852031490a802b081e024c0138113046a014c2758d648013024c04b802b0142103c006802703da015c08981290036039c00485bb02e901f603d807d0526031a02bc0cb03da02fc06280150046009c971802b012e024c04a82cf1b9e0284207800d022604bc09483150642039c07e801902060dfc153859f20ba015c21c841708da343402e84af07f2100c2758d5b07be0b542394057804e024c0898095046a00ac04b82cf1b9e11040d8816f14de47a402b825107dd03f6ade86eb01fa0d120fac4cb07cd07b618b800d09962d2a0f1cef91871032e33f80a1819602840fb86bb0046009c00a8423012e025401581ec8143032c36180a1058a085c06586bb0d8602540f1826701420f941ee8023004e0054211800d03fe19240fa80c7090a08120fac095017e11ec116840300b9078e05080cb07ba1e740118027002a108c04b802b25320ccc0fa81e3074107b636f83a083c70b140158023002a06fc10b81e28197025c01591bb0195038659b82dc8197038405082c5001a024c0f689750196166c8db812883db03840508303001a024c04a8027002a081406280bf03da2bc43c9879f068e0cfc1429069059e12a402e8103007a0fbc2e8825483db081405f80c501c20284162809507ba01740f6841908060824116821713761fac0598fd6845b0b0c064855e83db0f7438b82c50046009c00a8423012e024c04a802b042e078c1ca82c306da0ceca8e87930f3e0f34a72955883c7025c04a86451f961b7a0dec0b3201105d632e822c81c302840118027002a108c181800d012e024c04a802b07ba373c0f280b7036205bc94c91bb02260e8407086df238e0a14254817506de0a4c22a85cf081a11fc82e898282eb0f740ba847508da031a0bac251095d03863c9832109da03061498cda8143008c013801508460c0c01583310f0a028438b830306621e4c049878f018203841d783dd062e009c00a800d012e00ac8dd9069084204a408180cb007a095425740e18046009c00a84230606025c049809500560f348dd953d0ca20b0c8e340c18e2e0c0c19887930f1e) (q (ReplayFast.packedGroup 6 0xeec673842c8077002c1a1800d0052044c246818d0006092c66d40299d2a002c0c680030686021419e800d01ba037c4b586dd06b20122009c00b0686181a001c00d00060b240b1400380160cf40c68343001a018c18180130c7e192474a800320d2029455380690c0d000e00180b7014a02b2009c0630606002c006811b022e0cf41a1934d05161e443c981870026044c01d80a7055e009e3f0843501a210e2009c00d0016018c181828b0f261e140c68343004e004c01480dd01be2d6c05b85e312d6405403f901280c7020c00640618fc2037406f896b085a0d640684053801a002c08b8f45005200ea025c411082600a405381128067002c241833d001a12342488481022641a420980dd055e181c18983e0805f1dbc6028df1191a087c5b386b5100d005e573825718720e147024015890e0acc0a1400d80160d0c006400f8f261e3c1618173057a33ac276400d801a0054007800b002e11dc2f182c5005e02143c7862301520b2c21a8390802f002c0c68db9003230742968ca71c5e01846f4400d802e00ac00a800d001e00cc161804b090227d41f5802f0192006c7e9404b8066002c0c680190a5a014c021804b0526006c87482d5162e2df45ac848f00c2228a029c4e300f63fec4144033810a00cc0294061849a20e45f040538016063402180c10097122c65e89f107661f92021cc69042d00ce00584811d2a336c10b8c3d04620a9a018c65523461b54912402f89c60324042402b843e169412b401580160d0c006800f0016005418680e904623ddc0128c3d129a12442074015801a167c0078e9500160b9400a82370fda08d436d823307d6025405490130056133c20784150806181c2298363090a00cc118817d01da060409340158b3e3a540058015054e021c03d86c304623ddc0128bd72ba100567f482e5001614b41499013116a10542018227006209e2006c00b031a003c0068017002a0c0c23b85e3058a02143c787850c4601a441e802e802b010c007800d002e120c00a81270212130c22f8c3d19b6406c209862101550056005966508220094189804b03a209d4303861509020052025c52b1fea012666d84810c0d010e119827d009100560058c3d19b60c4c4a3400d801e006400a80170096003408e800b0a5a014c1758061217a04f402140619bf2018422981851be9018610f810d1bf1014e005852d183a014cad3824d0a12228443785a5024229f2029cc2f181230ac113873d07f626543668c52801b006408e826300a630745d385a50019014e0c28cb08097005c00a800f01ce01247f4867f009604740338263049a44ec7a78f768097089c6fc83190b4a1382024c00f046a00be22b8126802f0d0c005401580160d0c00580150462005c6138447203d005e005800f002a08c400b8447041600bc87b80e7024e2f5c7a784c308be012a00bc019001614b408e801700910056181800f0032002c296828b0cba0aa400a956f005e0474024c0431be242f465840439942524c6f2402f8032061408e4015801e0c0c14582a92ade00bc005800f003214b408e824d01de00d454c8b1d1141003e19e800a801b04745d98cb3011a0612005c00b002a003c80e800d052210ec10b80430036147c87a401bac3a2272006d01d0036147c029800d0092591c4fd9473018901260248c3c80370124029800f1bf2123c891801b223e27ec61e401b8092014c319862f1fd251cc892400b8092006c0054049801e0a4a00dc00f0526014c00d900300920fec0824049801e123a00dc00f002a0a4c02994f30036123c88f401b802a014ca79913d062e0a14384800d0a4205bc2d490ab0b864d340674015801e0054181835305520a14149815e802b406c031800d002a0d7c148801b0087003c10b829303d2123c874401b862e16a40eb4015a036137400a800f052627ec00d839f122a336a00dc4b308c627ec007829300360a4461e401ba03a003c0068217132216dc5bc4015801e085c80e82930b6e2de487a810121d1003e00a8043001e006c05384910226336c61e82910db9006e00d800f002a014c0248065091a0fdc0898029073e0182032c0490036003c021801500a6336c04b8c3d073e0a4403086dd064e1b82030d01301e61052024c01b001e4d3474a8043002a0cfc19a87170e1603741448113034e0a4424682b519b5006e007934d08c60f74b0f82e505020ce2007c04300a6005400784631de6096480e8097073e0192007c0530092018408586bd001e0fdc006812d025e027400d90130b4a0fba04ecb392d2205ec22b40618092014c08583f7025a039c1f88317050a1c2c962870900860d7c148865d002a014c0068cdb20261b7477c82d3082a14ac61989868093010c029804900c2043c1cf809d06be10ec096822f2cc90276024805300c23b4ca45809d091a17145fe8348813b01240298061073e010c00a8097987a336c1488bd680c30124021809d012e029c24884ab080e0e1c063812d01ea03ec01696930419012600a8fe900a6018402440c783c2171205fc3170441018600687a520410126854939122620184899404380a602fc00680430cfe0c5c14287090092123424f82212a3e404c1ec83ef13ca4072024c05300c6406ca798049017e19fc310801519b502fe1af804280c712dc0c8405386060d4c1548285062e05d424884812036) (ReplayFast.packedGroup 6 0xae6ad8bb514b100766f880b11809005e001803108f2001c19082a9005211ec07682c512ea0a3c010846d078a046400b8a0b0cba0c0c0d9834705ee130c159814d05fa10e41728441016e176400e8a19023a087c686802b0b023dc456285ad153d007621281e307f2007420c40318006047c08c800705520b14190828f0062130c2cb804705ee0b9402e84af00fe10940f183f901de180a023c003000e0aa4190828f0cba4ddc01f823b01d6123c12689e5140a4552018c003000e0aa401480c3058a0c84147865d03a60a9c2678481061a12b4231803f00ba12bc25f807f00ae38f2014c00305520a3c756824f1d3a02cc75040178186001c154878b2742072c35d85eb12ca0c0c18e8c51013e05248f04007800604940034013876a0e4a005cee90329001e18183310f260c5c003800b0692117c22b8013005e1b7c0148016805f5a4412d94512121005e1818331062e001c00780130016115c22f83490f261e3c23387850dbe0ca4329865502b617bc05d80c305461b7415c844f05c5004e1818331062e002c22b845f000e004c36f801700530c0c017401386060cc418b800b0f1e17ac00b84210712004c22f8f04802f005c00582e506060cc418b8349000e003c43a401780060c0c19883170016115c22f8349023e001c3c8842503c600a400b800f148603bc08e80391481005e1818331062e11843c9878f08ce1e448ab83f3042602f4b52801680530c0c36f8029005f455c2f1888e80530c0c198842503c61e4c3c784670f22003c3298a430bda03bc08e400b8006001c18183310f261e3c233811f02320c5c3c8955f0386002c168849104b20e0495582bb013604dc38a85ed0bc65abc00c8029026605c42628201005e10640f18031008e016c62581cd09bd016eb2894c708d5011e4cd835d2ca100c66889653133500beb578a0b06060cc418b8019005e3b245e0918f025500be1818331062e00bc16c8ced0b4a3442017cc1d08c20b6467e402983160204072400b800e021c0054017805e066a005c00303860c0c19887910232047c3c9955f000e1e3c233829f0586002c06d85e30bda000c18183310f261e3c00382a3062e0a7c1618791023e0924100818b24aa005c09f802902c900be1fc852f07dd00a6014802f07f221d2017c52f033500a61f78874802f000c18183310f261e3c00382a315e2086c02387910232047caaf83171631002e18185eb0d41001e011830306620c5c0d980610006001c08c81b30016005c01284be802f0a4c2db900c80170a4c00585a5091e402a005c293097e429489685211922087c60486f316d5001e003830306620c5c0d984b7002e115c9e68a0b042e0a4c1818331062e00643c78a3905860b2c005957b01c25464686895705be219c045852f005e381200bc4b70526001c1818331062e00643c987910f1e00a4205843323b624fc96d8c03042e06a401882c30c96193ca28935b01c254646869699023a06ac00d81d5002e1e945f9403186060cc43c78029086624fc10b8293147100a6181844b00620c0c19887850f1e0b0c22d81070bde489423686aa800f0c0c19883170f0a001c9d089f5095a12ac0838654800f0c0c198831703660a4c02d806301d60184468833105261e143c7819b00ca001c213823f005240dc7ef81f1126a0b6a032c00309d20cc2030c0611839018e149805b097e079c08e807500c32dfc13886f3194d016e806900b0856403a029c8d10a01012604c8df6807717d4b28803b15320a5c5d8820b0092312c1a882d9026604d420b4049976217d4b28803b15321ddc14b86af0ede01e419f825b028a31fc146931b1b4e329c168819280770a5c1f88ca717620e6462585a301f900de58b965108e2312a019c1dd12122da4a638197009a00da015c02b145230e2015c4d50b060cf418b802b1962394c9a28597035d00ae12687cd0096239a004c039031a023c00494148047063401592d9075200f43b9887700460a5c13d8271025615fc14183ed08c9008e01588770066008c5bf8ca7183a081ca638e42804700ac0c692d9007a008c2d08b66804700ac0c692d9007a548c01580330076063496c803d0afe16cc3b983a9040e0bac4f394c71e8605641a58d1114c6394c01183608077063401592d901f200f2015c03b0276012401582d52e4a081c37994c7036e2b9a024c04904e2095c02d821e809301246538cc100b63232025c65d03820c0c25e404980760b5409d8207298e00e40248cdd02fd012616a82eb0d3d00ee0018b67031a166c5cd85a50b522dfc088811f08b900ce16a803310ee2dfa019c18d25b200f42d0848e8053085c24b801b07fd009e00182d5004a2dfc19e8b1706fa29cc247816f0b5206cc08f939b08ba0f4a012c5a5091d004e14896c4801b000c102828f0891002e3c9878f2af605cc00f4003801a002c1a18003004e012c012867f006600a449980128053002c1a18027004a19fc0198313001a120c001833d154e41a408980dd016e186466d4025801a002c1a180270096000c19e8024804f000c005833d031a0d0c0068303010a00a401386550cae17ac54e95970226406c4b580f0804f00340058117060600a41458791269a046c3c981870f0a000c1a18085067a063402980610226029c01340298016003419e8343269a00a408980a7154e00ec00987e12376)))) (q (q (ReplayFast.packedGroup 6 0x3e86d8252801300e43c98791005e00a43c780150046119c00480490bda014c007938b2a790026004802f002a10a2029c78f0f26008c2338791005e00a400a80490bda003c32b40098f1e1e4c01184670f2200bc18b8015090206e49988067148a00240078af1099e11f4256865505390126017878f088a44148df8492808737c401fc20b16d20d5c00682eb17c2082c41f81dd298e129c4258197055a02d48e6804f047a4e74369403bad261af419f825b00ca31c2013c20b2a0a35ac01d8026801b014c32e80430d8e18b4362800d007e012421d8437197232c45d882970ede082c27f8b172d26018c63f81d90076160430640498d8a18b4363804300a600348c1803f85220e5c65c400d801a080402980430d8e00fc14b8cb9124e2ec41038b170cd60b94625835100dd00fe00680430d8e01a40068201008618b4362803f054a2ba4b49804904660b94624806e807f0034100804304162ba431686c52d26012411982e503c601ba006c04300a601b401f82911962176c3638cb9052e1974362800d078a183c462882702ee2c5cb499356801b010c029806d007e0a4465885db0d8e32e44d680170cba1b1400680750b36144c1f4906b2d26085a03ac2970ede131c00c832b162e00ec541403f8d8a18b4363804300a6197414b867f1972186431093cb049207ec0f78075007e084c03cc2d5162d01b6029865d00861b1c31686c500f20a4414b8bb1197232c427f8b172d2608cc03640798c5a19fc65c892700d901de451812a80df409431a8fea80db3f3431a8fd880d301b46574061842e2ba47f04053808601a4037845300c231fc658824d1762082c4c39683194603bc46188c518962a6444f8849063e0bfc18b86f70032014c653406180c2010c36386c500ed01be03080430d8e1b14037807799724f2c35c85e50db209240fe84a100eb08045d8821517ea2232037c0750cc601ba03ac043196101be1c3806900861dbc00c8a21162e2ec401d960c80d3008c02186c7197226b4362969300cf0634a0a4063935a0f5a030c29700870184021812a80c3010c316835700c2018c16a83c108a60dd443488230489018e1a180430d8e30c4030826d06ae18b436282d50782301414987ef0b4a16a46138c1d18ce4f2c1d380d921f9018602186c70d8a0184618835715fa5a4c03186bd06ae18b42fa83c10466198c884825905ca0cfc50f406180861b1c362806106ae30c4031cc272796179457e8249252e2f0499090bf2a19018638f85db00c2018c17982e90bea010c362806900ce2f02034c62d0c11019e57e833f04b64b14b4986bd00cb096498d40638e6a1dbc474884d16bd01862fa83570d9e1cd431686f7044e2d7c8fa8851109e065c466886918a60dd402883ad0a4a206443d83fd0cfd016e780947880af01944744043844e015c021805700c603fc02d85db05d61b1c39a86c5043e0fec31d88cf0f9e0184187406380ae176c17587230e6a1dbc031830f109a23a401c82fb00cb134c10f406380b61b1c362806186960b3413d8c7109bd015e02b805baa5220fc42587a50715015e17586c70d9e1b4431686c5044e015c1ab8b5f06aa213442781971082215c434947906ea080410182d700b6125c0318a3d00c23402031c6c5009201da02dc2d705a20d5c1aa819701c6009c360805b063619ac4ef833f149e0a6c40488910eda3fac197898a80b70b9402d8a4f1a1601863e1950c80b7319c7f5405785c20b3413d93cb00e2092426f81f3232242fc1c54049815e31c494b825b093e1c547b0404385d60d5c39a830f0ac62132001c39b0005010608a800280630494001402f8642000a015c315000500a61888002803b048c0014017851e000a00ac2190005001e08f80028003000c000800705520b141478017002a1c3c3888ead1d5200a405c83a51d3a0104ab24015800600040038321051e077c001801d005e005c000800703660d2422f8457023e107c015811d00060aa4162828f06060054468902b1f0a078c0778424802b1b0c00c8c1d19fa2b4c8f980ef02ce211c0f58811002a05b41db841d00d657ec7a789752c8900be0018017000e0aa416283210cba010c00c834908be115c01582f7067e00bc0f5811d0ee6011c0188ad91ee222c2023cc3103b6309a018c0ef030a32c471788d110e100ae003801905520b1432e8031023a29cc1e9802b171100c600382c50332000c00c82c505520c84147865d0ede047400d8031047609349b640438006001c0008321051e077a018c21705263f42015c18515f900760018001000e0c8400e822f0619007600180070642007400b82a7078a000411781c3039e0064162865d03321dbc00d802b2366024c613402b85520b1418186af2a3229fc529835a803b000c003828f05520004102864906420a9c149859f002e0b143f08043091205c421c80d700de1faa00bc003000e0a3c2cd811f01321452000c003000e0aa4190800104d6008c00b82a70985005e0018001023e0122000c0030186001c15483210606005c2559337003a0bdc172800107050076001800726ee0b1400e821700363f4200ec017000e0aa432184bf018612ac99b8649003a16a4247401d8fc21f4c1fa40178006001c15482c506420a3c0d981190062092c00b9377003a00ac11d80eb008e279420090fb0a52426a023c0b11145) (q (ReplayFast.packedGroup 6 0x7422380410786000cb94801f003a111c02083c30006010c13885a5043d010e00e801f0082111c1e18003007e5c8c65340418cc617d40018459185a00fc163401f803e589c00f8303097a5a6200fc01f000601046138cb11c8e0bac006816080830024533801f00061dbc36c804105f604ac14b82c7059a0bac39c838b0bc2015c4264041803a0104021960302610106020801c8087000c36c801f003a024417581b3204e00dc0e686af0c4a1c1c25e80432a6e08fc5b44043800600342d78b91036e01ec56e4037801215f400c833d0221007e00e801f0086002401b80030ede0a5c17086d900920b1c273849d003200ea024d60308a5010e004801f003a00dc39180030ede17d400a829717c2111c33191dd058e0f0c00c8897085e11c4232401f803a000c1ab801f0bea116418184bd2e46034a00fc00306ae0074658801f0083580c0e0401f8012000c1ab8cb10db231fc00a8037220a12ec273849d0d5e0f14069801f09821694548403782564e140014035897a0c0c001872b185a0f0400686e71831007601b8015003a0c5c1108037006a000c0308fe106ae100201bc01d097a0c0c81682591c66305201ac01d062e0cf435f8378803b007401a8bb1052e00dc65886d900f6007c58b9067002a409a01bc009006a2ec400e801900061dbc503820f1972060c58b4035803a055c01a80370082002c00185a500850106004801d0032000c3b7812b05c25834235818308c900de004801900061dbc36c8037025600ec24e9157058e042c1198227001a445201dc473050609ea01bc0090db200740ab803514ce0064001803718620d3c2528aff185a127403b403786ae073435786250e26054c172902c806b000c60e80d3194e09c41758033204e082c5bf8e2f093a1b6455a8b13155100760048003003a36e460e80d3194e09c456982eb01de409c071804116fe2c4c24e8e2e803b0074018c003004600c42d28ac08063000c2d294d319190076004811d0016299c00c80030ede219c4348841113622ec46586af003a1b641f9862b078a516401a8add15c20f44560401dad2e1ad45f08f5d006d002e30880039872000c3b9877500165b5468880710021002e00e800b04ad0076001877d198212f41818e531226396a005c009000605e43ba877d0ee633046ea8e431ca65b546888be11226211c4208e5b1022219c1bd80490e2e053c573400380123754004800b0032000c66082eb04ae390c7298a6317c2082c0ac88471082533c5cd881110ce594c018804915ce0d1c04381411a22135c01d801d2d2212c41608c028093002400c81b711da03bc1bb816d05a2005403596908063095c66082eb08e2060c00a8ae7036e210a00ecbd70d86384c04382f52502087412c8af0801700246ea84bd0606000c6608e051cb6394c269815080070024660800300161b0400e8317097a0de43828707040210c4a5480a3078a51e4423889f1c0a2b9c2c48154803b3304721801d007a381413b8ae6803b01ec005c0091982000c018800b0032012418185e300e61e3c3c281f1220a0e2405b8201078a1344a3c8847113e375400e8500809306d45cd8283087a5542005ccc109ce000c018800b036900c601884e71982011612b8e5b1b262e6a018c293097e3304001912f003b071c005cee907c64f3414e400386860cf472186bf001606d40018293097e12d2001c00906863ba435f800b082200c400e800322ae1384119822709b6422486b83fb08d206dc562404186ae28ec071883f108245cc4258867280236b41ba8377001a129c15681a1016a08e4027899f0da500f60048dd4805b198c2ed94ca802b00b400a4039801a088a016cb8115f500ae22381848053051c1da81888047002408e821f02560a5c13b82ec80432b0456e83fb1ac9004620e8b3e801f0474004c59b001e002417b8022801f008400880010366003c2d9818d000e117412a821f1bf2168c648909919dd008600785b300220fbc0c6800704aa1172008c039031a00240088331060610a4004801106620c0c0b5859b0e12144c00782e501aa00841f784eb0886456a010c88922a100462cd800f0b660b9400890db004204a455391b6804300a400785b300220b9486d847b0012166c23684c901da00ac159850f07da0efc1a2802108fa0114015818f09020a6420481b10059004601483c5005619742cd800f07de078c2218041074600f4008845d0566063ca9a81e50fd60b4422e80e7001e16940dd814b0dda0712020c041001d00a6015859b001e0b94289870f0e2e00f401480418b420fba014c05321b5003e00784610b2a07e40888039001e1184014800700a900a600380010046126433f400f85ca003c01c8049008213bc2ca81f90142016400081f900510166003845d0a3612e4236805d00b245342b590d280bb06948bb4059848222943f98f991bc23dea024c0410b2a07e408840419bd2003e01c800f05ca01240c680090b360cc438483030a2614540b580d50081012617280170056166c02485130e1e1c5c029c38f00b90126024801704aa00f422e83bf01ee11b402c404985ca16540fc8049022101068a4804106d101260fc800101422864255810e801f003c172818d000200e4014c16b00f9003e01482e5031a003c2d48e42801f00a41ce845d0266039c0074029801252ca00ac4df052d) (ReplayFast.packedGroup 6 0x15f40888008802b000c32e802b1ad25832007c03d002a000c00b8005003e0004006800f0b320442007c20b0ede000c32e8009140e1934007802500471ddc01340138046004a00cc023035d002600480188053008c177402780460a9a012c0091b9900860048dc8801f00245ac400d8012003408e80051962003c4f28df0801f002456c811d268a211c44f80ef0b12253c281400d80061974002800b001e09344798a99007e2b9a005c00505c2002c00180090046082c17d865d0552093447982ed0b3e0c7c0f994bf173a0b341c9846480170b1c003c021000e0b84012807b004e00940058005000e00a4004800d0006005c008822705f618b401789df00e2042c0169112805f0024113873d05f60bb426f83d48053001c12b40278042001c170400b852e001e0148025000e009c0058ae68053009403d8026801701ec001865d00162a6200ac0091b85001e0048003002e047400280ef004a18b40138011005233044d6800d002a0c9400380bf194d0056660800d002a26346254007801204740db88d121c2001c849402980120474077873d044e4d14071890b107e298c00a85f71cbe5b542f085fb229d009e0138021000619740058cb0804f00847294025804a00a41768027000619740028d930052009454c4029801200140138207023a03bc182884110ce211441285890006197401782d522c233043b7819f24b2329c0d98028805f00240028027023a081c07780030cba0a5c17582270485009e013827a805b279410f4027962e0014001865d0c5a002c0224025804a001466080030cba18b40224025804e009403c800d004e126c01680232a722e02016c025004232c2013c297004b0034010800505d6089c61a82e100460014012800d05d6089c61a80030cba009caba85e1002a0b3435c8228804f001400682eb044e30d413d4025801a0bac1138c3507162134420952904f50086010800e804700bc0014021800a008c0778021153200140108003005e0a5c6608027063e312a011c0050042082c4f480250cc6082c32c85db0efa261c015830507920f3c41f8847113e33044648735001a18dc016802309a64cfa016c72305e213643e240258416017a011c8c9001a18dc31c84a300a208941e383fc804300142ed86630416016c4a582270416198c17584f70485002e00682270015007e33f800280170d5c00f40059872002c57e8003000a0b140958bb1007230b2005c0030016001200fd4011552246c37a88ae801730e45d882c50cba04ac61684a5186201c40054005984e30e400f8005052617d410b812b1146000c0178017003643c401084cd184900860048003002e04ac00288a3052617d410b801b21e22bf43b7801f0c8e00bc32e867f185a0224a5c857d003213e40d9843f21d900160048c39000600bc2fa8bf700461b140068c2d00422f040028b7b0b020ef2002c0090d862fdc0018017005e1334126812b0cba3b8c61887772af649d4153824908a210740028a84804300240018017005e003461684cd17ee197401082ef16f6011a011cc390046000400180170c22040c60e40239872008c0f18bc1185a00b45d84023800600bc11082f70bfe07aa010c6c5001a4e64616401f80122fda00ec2a9000500461488002801730e40f18c2d17620f045e0800d05e62aa2002c4d50e85000e00e8bb1000604ac1ab8011000a002c60e84bd006a0c0c020400b801600760048011000a000c00e82fb007e31fa00ec01f0012007400880050bea2f5c0108ca7067a12f418183871e9e2612010c011000a000c3b7803f04e212f410f830309a60544163401f80060044002876f003e00fc10f802309a605441638001280642f200fd7230005004600e821705261afc0108011056e139c17280150db621d2008c009003e007410b803300160064001876f004a00ec2d18010804b00741008003004a531a010c003004200cc308801f003a080401894788067007c00e82010006034c1388c1d12b63d0a010c009003a585408e82170d7e0a4c2cb84e70346327c36d8021148603bc019401f8012007410b829300061dbc5d8829718fe2c5c16a801f153258540778589211a067c65381a30095007e00e82170d7e2ec4100829700062c5c16a8d6b189609cc15b8b3f019a329a002c01d129a007c0028c27150a00cc9e68492806704ac0018bb106ae30b41e0800d26f62aa448d891f0dea232c437951b29a627842298c1d03661752002c009003e00cc08e86c3003a25341008005052e0bb4175947901de162441f9173109600dc1c484e7279a0f1413888d1212900de004829705f20074109915700060b1c119800d044e36949bd81f306960cfc92083251efa422a002c009003e00cc0029157023a1b0c00e8201000600dc0d98001000e07748e982331532312c077833f14860a341a440378012007c019811d003a25341368a670402000c01b8a990086329c18b833d0b2e139c2ea8a2b05ee0d946468cb503820fec17280152291010e004801d040204740778305006321044338030806f1dbc39c82eb16d251e4a63890903ba065c25382ad107e477405a804d006e202444b86b70d0e1f140b484d9101500ce00e8201000632c417081dd03661254014c33d0205007e00e82010006055c1a3807b010e309c65882e1028200cc0ee8d010b4606cc014401d803e))) (q (ReplayFast.packedGroup 2 0x400182c50013001c72d4001801a00043b7877302f2004cb6a40018002003400580051ca6003c5be8008801f00a41cc8d008013394c00580050036531c6584001803e000c00b800100120014005800d001e007c0018001002a1974015820f01ce009401f8023162d00967098b9a802b000c00b80150013) (q (ReplayFast.packedGroup 1 0xe0088001800a001c0008003002e0b1400582c70042396c65a837d15ba4d142cb80188017000400182c5000e002c71b800100060b1400387ca8017) (ReplayFast.packedGroup 0 0x1003a002400382c7000a000c723803f1969)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39535 : (runProg 6 (evenMask 217) (s39535,get4 s39535 0) p39535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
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
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h28 h30 h47 h56 h64 h68 h76 h84 h90 h91 h102 h107 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u111 := (R u47 Z2401 47)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s39535 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3443,(R (R Z6824 u4 4) u68 68),(R u1 Z5 1)⟩,⟨Z864,(R (R (R Z4610 u56 56) u107 107) u120 120),Z864,Z864⟩,⟨Z1789,(R (R Z5384 u90 90) u107 107),Z1789,Z1789⟩,⟨Z2570,(R (R Z5813 u107 107) u127 127),Z2570,Z2570⟩⟩,⟨⟨Z290,Z3653,Z7059,Z290⟩,⟨(R Z1097 u30 30),(R Z4945 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u102 Z1966 102),(R Z5471 u91 91),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z5976 u4 4) u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z484,Z3864,(R Z7588 u28 28),Z484⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5207 u90 90) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2157,(R (R Z5574 u56 56) u120 120),Z2157,Z2157⟩,⟨(R u121 Z2952 121),Z6328,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z695,(R Z4298 u90 90),Z695,Z695⟩,⟨Z1638,Z5296,Z1638,Z1638⟩,⟨(R u62 Z2354 62),Z5691,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u62 Z3191 62),(R (R Z6742 u4 4) u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3509,(R (R (R Z6847 u4 4) u28 28) u68 68),(R u65 Z28 65)⟩,⟨Z917,Z4644,Z917,Z917⟩,⟨Z1824,(R (R Z5402 u90 90) u127 127),Z1824,Z1824⟩,⟨Z2602,Z5833,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z328 71),Z3715,(R Z7238 u28 28),(R u71 Z328 71)⟩,⟨Z1127,Z4971,Z1127,Z1127⟩,⟨(R u7 Z1993 7),(R Z5488 u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2761,(R (R Z6004 u4 4) u68 68),Z2761,Z2761⟩⟩,⟨⟨(R u76 Z585 76),(R Z3939 u107 107),(R Z7693 u28 28),(R u76 Z585 76)⟩,⟨(R Z1469 u30 30),Z5227,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u47 Z2196 47),Z5609,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6448,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R Z4347 u91 91),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨Z1658,(R (R Z5314 u90 90) u91 91),Z1658,Z1658⟩,⟨(R u47 Z2402 47),(R Z5756 u107 107),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R u126 Z3210 126),(R (R Z6759 u4 4) u68 68),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3564,(R (R Z6867 u4 4) u68 68),(R u65 Z68 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z4684 u56 56) u120 120),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1858,(R (R Z5422 u91 91) u107 107),Z1858,Z1858⟩,⟨Z2644,(R (R Z5850 u56 56) u120 120),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z368 71),Z3780,Z7308,(R u71 Z368 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2054 u38 38) u56 56),(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u126 Z2816 126),Z6058,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z629,Z4108,(R Z7753 u28 28),Z629⟩,⟨(R u126 Z1536 126),(R Z5249 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2259,(R Z5637 u127 127),Z2259,Z2259⟩,⟨(R u121 Z3046 121),(R Z6563 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z784 u12 12),Z4431,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u65 Z1704 65),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2491,Z5775,Z2491,Z2491⟩,⟨Z3325,(R (R Z6782 u4 4) u68 68),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3611,Z6920,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1067,(R (R (R Z4727 u56 56) u120 120) u127 127),Z1067,Z1067⟩,⟨(R u102 Z1902 102),(R Z5444 u91 91),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2669,(R Z5871 u127 127),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z430 65),Z3824,Z7485,(R u65 Z430 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5051 u56 56) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2105,(R (R Z5548 u56 56) u120 120),Z2105,Z2105⟩,⟨(R (R Z2876 u120 120) u127 127),Z6240,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z659,(R (R Z4244 u56 56) u120 120),Z659,Z659⟩,⟨Z1581,(R Z5278 u107 107),Z1581,Z1581⟩,⟨(R u47 Z2297 47),(R (R Z5669 u56 56) u120 120),(R u47 Z2297 47),(R u47 Z2297 47)⟩,⟨Z3117,(R (R Z6719 u4 4) u68 68),Z3117,Z3117⟩⟩,⟨⟨Z808,Z4564,Z808,Z808⟩,⟨(R u102 Z1749 102),(R Z5357 u90 90),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u57 Z2518 57),(R Z5794 u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3384,(R (R Z6804 u4 4) u68 68),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3451,(R (R Z6832 u4 4) u68 68),(R u1 Z16 1)⟩,⟨(R u20 Z877 20),(R (R Z4619 u107 107) u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1794,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1794,Z1794⟩,⟨Z2579,Z5817,Z2579,Z2579⟩⟩,⟨⟨Z294,Z3665,Z7105,Z294⟩,⟨Z1103,(R Z4952 u91 91),Z1103,Z1103⟩,⟨(R u102 Z1972 102),(R (R Z5475 u91 91) u107 107),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2723,(R (R Z5984 u4 4) u68 68),Z2723,Z2723⟩⟩,⟨⟨Z512,Z3874,Z7603,Z512⟩,⟨Z1358,(R Z5212 u91 91),Z1358,Z1358⟩,⟨Z2162,(R Z5580 u127 127),Z2162,Z2162⟩,⟨(R u121 Z2956 121),Z6359,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z702,(R (R (R Z4303 u56 56) u90 90) u120 120),Z702,Z702⟩,⟨Z1643,(R (R Z5300 u56 56) u120 120),Z1643,Z1643⟩,⟨(R u62 Z2367 62),Z5696,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 Z3198 126),(R (R Z6747 u4 4) u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3517,(R (R Z6851 u4 4) u68 68),(R u65 Z32 65)⟩,⟨Z935,Z4658,Z935,Z935⟩,⟨Z1832,(R Z5406 u90 90),Z1832,Z1832⟩,⟨Z2611,(R Z5837 u127 127),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z332 71),Z3735,(R Z7248 u28 28),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),Z4981,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),(R Z5492 u91 91),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2769,(R (R Z6012 u4 4) u68 68),Z2769,Z2769⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z4061 u91 91),Z7701,(R u76 (R Z594 u68 68) 76)⟩,⟨Z1473,(R (R Z5232 u56 56) u120 120),Z1473,Z1473⟩,⟨(R u47 Z2207 47),(R Z5616 u127 127),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6472,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4358 u56 56) u91 91) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1668 1),(R (R Z5319 u90 90) u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u47 Z2413 47),Z5761,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨(R u126 Z3302 126),(R (R Z6765 u4 4) u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3570,(R (R Z6874 u4 4) u68 68),(R Z87 u68 68)⟩,⟨Z1023,(R (R Z4700 u56 56) u120 120),Z1023,Z1023⟩,⟨(R Z1867 u68 68),(R Z5426 u91 91),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2649,(R Z5856 u127 127),Z2649,Z2649⟩⟩,⟨⟨Z387,Z3786,(R Z7333 u28 28),Z387⟩,⟨(R u71 Z1172 71),Z5030,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u102 Z2069 102),Z5513,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z2838,Z6124,Z2838,Z2838⟩⟩,⟨⟨Z638,(R (R Z4112 u56 56) u120 120),Z7780,Z638⟩,⟨(R Z1547 u90 90),Z5256,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2280,Z5643,Z2280,Z2280⟩,⟨(R (R Z3093 u28 28) u64 64),Z6600,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z4458 u56 56) u120 120),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1720,(R Z5342 u90 90),Z1720,Z1720⟩,⟨Z2499,(R (R Z5780 u56 56) u120 120),Z2499,Z2499⟩,⟨Z3331,(R (R Z6789 u4 4) u68 68),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3616,Z6934,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1074,Z4923,Z1074,Z1074⟩,⟨Z1914,(R Z5448 u91 91),Z1914,Z1914⟩,⟨(R u20 Z2676 20),Z5918,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z446,Z3835,(R Z7512 u28 28),Z446⟩,⟨Z1235,(R (R Z5193 u90 90) u91 91),Z1235,Z1235⟩,⟨(R u121 Z2126 121),(R Z5553 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2940 57),Z6252,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4259 u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5283 u107 107),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u47 Z2308 47),(R Z5673 u107 107),(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3121,(R (R Z6726 u4 4) u68 68),Z3121,Z3121⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4578 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1753,(R (R Z5362 u90 90) u127 127),Z1753,Z1753⟩,⟨(R u121 Z2542 121),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3390,(R (R (R Z6808 u4 4) u28 28) u68 68),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,(R (R Z6838 u4 4) u68 68),(R u65 Z20 65)⟩,⟨Z897,Z4627,Z897,Z897⟩,⟨(R Z1815 u107 107),(R (R (R Z5394 u56 56) u90 90) u120 120),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2585,(R Z5822 u127 127),Z2585,Z2585⟩⟩,⟨⟨(R u71 Z319 71),Z3689,Z7145,(R u71 Z319 71)⟩,⟨Z1113,(R (R Z4957 u91 91) u107 107),Z1113,Z1113⟩,⟨(R u102 Z1976 102),(R (R (R Z5480 u91 91) u107 107) u127 127),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2735,(R (R (R Z5990 u4 4) u28 28) u68 68),Z2735,Z2735⟩⟩,⟨⟨Z519,Z3878,Z7622,Z519⟩,⟨(R Z1364 u28 28),(R Z5216 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2177,(R (R (R Z5585 u56 56) u120 120) u127 127),Z2177,Z2177⟩,⟨(R u121 Z2960 121),Z6394,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4331 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1650,(R (R Z5304 u56 56) u120 120),Z1650,Z1650⟩,⟨(R u126 (R u102 Z2382 102) 126),(R (R Z5702 u56 56) u120 120),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨(R u126 Z3202 126),(R (R Z6751 u4 4) u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3524,(R (R Z6856 u4 4) u68 68),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R (R Z4664 u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1844 u4 4),(R (R (R Z5412 u56 56) u90 90) u120 120),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2620,Z5841,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z337 7),Z3752,(R Z7256 u28 28),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),Z4985,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),(R (R (R Z5496 u56 56) u91 91) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2777 62),(R (R Z6024 u4 4) u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z4076,(R Z7734 u28 28),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1490,Z5239,Z1490,Z1490⟩,⟨Z2244,Z5625,Z2244,Z2244⟩,⟨(R u57 Z3021 57),Z6504,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z754 u111 111),Z4383,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u65 Z1689 65),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u47 Z2423 47),Z5766,(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3317,(R (R (R Z6769 u4 4) u28 28) u68 68),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3577,(R (R Z6880 u4 4) u68 68),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,(R (R Z4711 u56 56) u120 120),Z1049,Z1049⟩,⟨Z1871,(R Z5431 u91 91),Z1871,Z1871⟩,⟨Z2660,(R (R Z5860 u56 56) u120 120),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z398 1),Z3801,(R Z7353 u28 28),(R u1 Z398 1)⟩,⟨Z1182,Z5037,Z1182,Z1182⟩,⟨Z2083,(R (R Z5518 u56 56) u120 120),Z2083,Z2083⟩,⟨Z2843,Z6180,Z2843,Z2843⟩⟩,⟨⟨Z649,(R Z4192 u90 90),Z7792,Z649⟩,⟨Z1557,Z5270,Z1557,Z1557⟩,⟨(R u76 Z2284 76),(R Z5649 u127 127),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3103,Z6672,Z3103,Z3103⟩⟩,⟨⟨(R u76 Z796 76),Z4500,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1734 u38 38),(R Z5346 u90 90),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2503 u111 111),(R Z5785 u127 127),(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3341,(R (R Z6795 u4 4) u68 68),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),Z3620,(R Z6972 u28 28),(R Z269 u38 38)⟩,⟨Z1079,Z4933,Z1079,Z1079⟩,⟨(R u102 Z1954 102),(R (R Z5453 u91 91) u127 127),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u20 Z2686 20),(R (R Z5960 u4 4) u68 68),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z460,Z3841,Z7518,Z460⟩,⟨(R u57 Z1245 57),(R (R Z5199 u90 90) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2140,Z5559,Z2140,Z2140⟩,⟨(R u57 Z2944 57),Z6272,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z680,(R Z4275 u90 90),Z680,Z680⟩,⟨Z1606,Z5288,Z1606,Z1606⟩,⟨Z2339,(R (R Z5679 u107 107) u127 127),Z2339,Z2339⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6733 u4 4) u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4590 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1757 102),(R Z5376 u90 90),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u121 Z2550 121),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3417,(R (R Z6813 u4 4) u68 68),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3471,(R (R (R Z6842 u4 4) u28 28) u68 68),(R u65 Z24 65)⟩,⟨(R Z913 u84 84),Z4636,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1819,(R Z5398 u90 90),Z1819,Z1819⟩,⟨Z2590,Z5828,Z2590,Z2590⟩⟩,⟨⟨(R u71 Z324 71),Z3707,Z7203,(R u71 Z324 71)⟩,⟨Z1123,(R (R (R Z4963 u56 56) u91 91) u120 120),Z1123,Z1123⟩,⟨(R u47 (R u7 Z1986 7) 47),(R Z5484 u91 91),(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨Z2744,(R (R Z5996 u4 4) u68 68),Z2744,Z2744⟩⟩,⟨⟨(R u76 Z578 76),Z3882,(R Z7643 u28 28),(R u76 Z578 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5220 u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2187,Z5591,Z2187,Z2187⟩,⟨(R u121 Z2964 121),(R Z6412 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4338 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1654,(R (R Z5310 u56 56) u120 120),Z1654,Z1654⟩,⟨(R u126 Z2390 126),(R Z5707 u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3206 126),(R (R Z6755 u4 4) u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3534,(R (R Z6861 u4 4) u68 68),(R u1 Z44 1)⟩,⟨(R u20 Z971 20),Z4676,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1849,(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),Z1849,Z1849⟩,⟨Z2635,(R Z5846 u127 127),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z344 7),Z3762,Z7268,(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),Z5015,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2035,(R (R (R Z5503 u56 56) u91 91) u120 120),Z2035,Z2035⟩,⟨(R u126 Z2803 126),Z6046,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z620,Z4092,(R Z7744 u28 28),Z620⟩,⟨Z1498,Z5243,Z1498,Z1498⟩,⟨Z2250,Z5633,Z2250,Z2250⟩,⟨(R u57 Z3031 57),(R Z6534 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z779 u12 12),Z4404,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1698 65),(R Z5332 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u47 Z2461 47),(R (R Z5771 u56 56) u120 120),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3321,(R (R Z6777 u4 4) u68 68),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z194,Z3593,Z6892,Z194⟩,⟨Z1056,(R (R Z4722 u56 56) u120 120),Z1056,Z1056⟩,⟨(R Z1894 u38 38),(R Z5437 u91 91),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2664,(R (R Z5866 u56 56) u120 120),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z422 65),Z3808,(R Z7424 u28 28),(R u65 Z422 65)⟩,⟨(R Z1206 u56 56),(R (R Z5044 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2093 57),(R Z5542 u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z2872 u120 120) u127 127),Z6212,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z653,Z4223,Z7822,Z653⟩,⟨Z1564,(R (R Z5274 u56 56) u120 120),Z1564,Z1564⟩,⟨(R u76 Z2288 76),(R Z5663 u107 107),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3107,(R (R Z6714 u4 4) u68 68),Z3107,Z3107⟩⟩,⟨⟨Z800,(R (R Z4504 u56 56) u120 120),Z800,Z800⟩,⟨Z1741,(R Z5353 u90 90),Z1741,Z1741⟩,⟨Z2507,(R Z5789 u107 107),Z2507,Z2507⟩,⟨Z3376,(R (R Z6799 u4 4) u68 68),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z285,Z3644,Z7037,Z285⟩,⟨Z1088,(R Z4939 u90 90),Z1088,Z1088⟩,⟨(R u102 Z1961 102),(R Z5467 u91 91),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2706,(R (R Z5968 u4 4) u68 68),Z2706,Z2706⟩⟩,⟨⟨Z473,Z3860,(R Z7530 u28 28),Z473⟩,⟨(R u121 Z1279 121),(R Z5203 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2147,Z5566,Z2147,Z2147⟩,⟨(R u57 Z2948 57),Z6296,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z686,(R Z4289 u90 90),Z686,Z686⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5292,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2346,(R Z5686 u127 127),Z2346,Z2346⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R (R Z6738 u4 4) u28 28) u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z853 65),(R Z4596 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1767,(R Z5380 u90 90),Z1767,Z1767⟩,⟨Z2563,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2563,Z2563⟩,⟨Z3427,(R (R Z6818 u4 4) u68 68),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3445,(R (R (R Z6829 u4 4) u28 28) u68 68),(R u1 Z6 1)⟩,⟨(R u20 Z866 20),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1790,(R (R Z5386 u90 90) u107 107),Z1790,Z1790⟩,⟨Z2572,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2572,Z2572⟩⟩,⟨⟨(R u102 Z291 102),Z3654,Z7070,(R u102 Z291 102)⟩,⟨(R Z1098 u30 30),(R Z4946 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u102 Z1968 102),(R (R Z5472 u91 91) u127 127),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z5978 u4 4) u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R Z491 u90 90),Z3866,(R Z7593 u28 28),(R Z491 u90 90)⟩,⟨(R Z1312 u28 28),(R Z5208 u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2159,Z5575,Z2159,Z2159⟩,⟨(R u121 Z2953 121),Z6354,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z699,(R Z4300 u90 90),Z699,Z699⟩,⟨Z1639,(R Z5297 u127 127),Z1639,Z1639⟩,⟨(R u62 Z2358 62),(R Z5692 u127 127),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z6743 u4 4) u68 68),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3510,(R (R Z6848 u4 4) u68 68),(R u65 Z29 65)⟩,⟨(R u20 Z919 20),(R Z4647 u127 127),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1826,(R Z5403 u90 90),Z1826,Z1826⟩,⟨Z2607,(R Z5834 u127 127),Z2607,Z2607⟩⟩,⟨⟨(R u71 Z329 71),Z3716,Z7241,(R u71 Z329 71)⟩,⟨Z1128,Z4973,Z1128,Z1128⟩,⟨(R u47 (R u7 Z1995 7) 47),(R Z5489 u91 91),(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨Z2764,(R (R Z6006 u4 4) u68 68),Z2764,Z2764⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z3963 u56 56) u120 120),(R Z7695 u28 28),(R u76 Z588 76)⟩,⟨(R Z1470 u30 30),Z5228,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2198,Z5610,Z2198,Z2198⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6450,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R Z4348 u91 91),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨Z1659,(R (R Z5315 u90 90) u91 91),Z1659,Z1659⟩,⟨(R u47 Z2404 47),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R u47 Z3230 47),(R (R Z6760 u4 4) u68 68),(R u47 Z3230 47),(R u47 Z3230 47)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,(R (R Z6868 u4 4) u68 68),(R u65 Z69 65)⟩,⟨(R (R u20 (R Z994 u4 4) 20) u28 28),Z4696,(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨Z1861,(R Z5423 u91 91),Z1861,Z1861⟩,⟨Z2645,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z369 71),Z3782,Z7309,(R u71 Z369 71)⟩,⟨(R u71 Z1167 71),(R Z5027 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z2057 102),(R (R Z5508 u91 91) u127 127),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6060,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z631,(R (R Z4109 u56 56) u120 120),(R Z7764 u28 28),Z631⟩,⟨(R u126 Z1541 126),Z5251,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2265 u12 12),Z5638,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6580,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u76 Z785 76),Z4439,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1706,(R Z5338 u90 90),Z1706,Z1706⟩,⟨Z2495,(R (R Z5776 u56 56) u120 120),Z2495,Z2495⟩,⟨Z3326,(R (R (R Z6783 u4 4) u28 28) u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3613,Z6921,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1070,(R (R (R Z4728 u56 56) u120 120) u127 127),Z1070,Z1070⟩,⟨(R u102 Z1903 102),(R (R Z5445 u91 91) u107 107),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u20 Z2670 20),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u65 Z431 65),Z3825,Z7489,(R u65 Z431 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5053 u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2115 121),(R Z5550 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2877 u127 127),Z6244,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z663,(R Z4252 u127 127),Z663,Z663⟩,⟨Z1582,(R Z5279 u107 107),Z1582,Z1582⟩,⟨Z2300,Z5670,Z2300,Z2300⟩,⟨Z3118,(R (R Z6720 u4 4) u68 68),Z3118,Z3118⟩⟩,⟨⟨Z811,Z4567,Z811,Z811⟩,⟨(R u102 Z1750 102),(R Z5359 u90 90),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u121 Z2535 121),(R (R Z5795 u107 107) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3385,(R (R Z6805 u4 4) u68 68),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3452,(R (R Z6834 u4 4) u68 68),(R u1 Z17 1)⟩,⟨(R u20 Z879 20),(R (R Z4620 u107 107) u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1797,(R Z5390 u90 90),Z1797,Z1797⟩,⟨Z2581,Z5819,Z2581,Z2581⟩⟩,⟨⟨(R u7 Z304 7),Z3666,Z7106,(R u7 Z304 7)⟩,⟨Z1105,(R Z4953 u91 91),Z1105,Z1105⟩,⟨(R u102 Z1973 102),(R (R Z5477 u91 91) u107 107),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2726,(R (R Z5986 u4 4) u68 68),Z2726,Z2726⟩⟩,⟨⟨(R Z514 u12 12),Z3875,Z7604,(R Z514 u12 12)⟩,⟨Z1361,(R (R Z5213 u91 91) u107 107),Z1361,Z1361⟩,⟨Z2164,(R (R Z5581 u56 56) u120 120),Z2164,Z2164⟩,⟨(R u121 Z2957 121),Z6360,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z703,(R (R (R Z4304 u56 56) u90 90) u120 120),Z703,Z703⟩,⟨Z1644,Z5301,Z1644,Z1644⟩,⟨(R Z2370 u38 38),(R Z5697 u127 127),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u126 Z3199 126),(R (R Z6748 u4 4) u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3519,(R (R Z6852 u4 4) u68 68),(R u65 Z33 65)⟩,⟨Z943,Z4660,Z943,Z943⟩,⟨Z1835,(R (R Z5407 u90 90) u127 127),Z1835,Z1835⟩,⟨Z2612,Z5838,Z2612,Z2612⟩⟩,⟨⟨(R u71 Z333 71),Z3739,(R Z7250 u28 28),(R u71 Z333 71)⟩,⟨(R u7 Z1137 7),(R Z4982 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),(R (R Z5493 u91 91) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2770,(R (R Z6014 u4 4) u68 68),Z2770,Z2770⟩⟩,⟨⟨(R u76 Z595 76),(R Z4064 u91 91),Z7714,(R u76 Z595 76)⟩,⟨Z1476,(R Z5234 u127 127),Z1476,Z1476⟩,⟨Z2213,(R Z5618 u107 107),Z2213,Z2213⟩,⟨Z3018,Z6486,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4359 u56 56) u91 91) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),(R (R Z5320 u90 90) u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u47 Z2415 47),Z5762,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨(R u126 Z3303 126),(R (R Z6766 u4 4) u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨Z88,Z3572,(R (R Z6876 u4 4) u68 68),Z88⟩,⟨Z1032,Z4704,Z1032,Z1032⟩,⟨(R Z1868 u68 68),(R (R (R Z5428 u56 56) u91 91) u120 120),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2655,(R (R Z5857 u56 56) u120 120),Z2655,Z2655⟩⟩,⟨⟨(R u1 Z389 1),Z3787,Z7337,(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R (R Z5033 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u102 Z2071 102),Z5514,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2839,Z6156,Z2839,Z2839⟩⟩,⟨⟨Z644,(R Z4119 u127 127),Z7781,Z644⟩,⟨Z1553,(R Z5257 u127 127),Z1553,Z1553⟩,⟨(R u76 Z2281 76),(R (R Z5644 u56 56) u120 120),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6646,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z4459 u56 56) u120 120),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1726,(R (R Z5343 u90 90) u107 107),Z1726,Z1726⟩,⟨Z2500,(R Z5782 u127 127),Z2500,Z2500⟩,⟨Z3333,(R (R Z6791 u4 4) u68 68),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z247,Z3617,Z6937,Z247⟩,⟨Z1075,Z4927,Z1075,Z1075⟩,⟨Z1923,(R Z5450 u91 91),Z1923,Z1923⟩,⟨Z2680,(R (R Z5954 u4 4) u68 68),Z2680,Z2680⟩⟩,⟨⟨Z447,Z3837,Z7513,Z447⟩,⟨(R u57 Z1239 57),(R Z5194 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),(R Z5555 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2941 57),(R Z6256 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z677 u30 30),(R Z4261 u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1603 u127 127),(R (R Z5284 u107 107) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u47 Z2310 47),(R Z5674 u107 107),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3123,(R (R Z6727 u4 4) u68 68),Z3123,Z3123⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4579 u56 56) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1754,(R (R Z5373 u90 90) u107 107),Z1754,Z1754⟩,⟨(R u121 Z2544 121),(R Z5800 u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3412,(R (R Z6809 u4 4) u68 68),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,(R (R (R Z6839 u4 4) u28 28) u68 68),(R u65 Z21 65)⟩,⟨Z909,Z4628,Z909,Z909⟩,⟨(R Z1816 u107 107),(R Z5395 u90 90),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2586,Z5824,Z2586,Z2586⟩⟩,⟨⟨(R u71 Z320 71),Z3691,Z7169,(R u71 Z320 71)⟩,⟨Z1114,(R Z4958 u91 91),Z1114,Z1114⟩,⟨Z1977,(R Z5481 u91 91),Z1977,Z1977⟩,⟨Z2738,(R (R (R Z5991 u4 4) u28 28) u68 68),Z2738,Z2738⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z3879,Z7629,(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1365 u28 28),(R Z5217 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2183,(R Z5586 u127 127),Z2183,Z2183⟩,⟨(R u121 Z2961 121),Z6395,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4332 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1651,(R (R Z5307 u56 56) u120 120),Z1651,Z1651⟩,⟨(R u126 Z2384 126),(R Z5704 u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3203 126),(R (R Z6752 u4 4) u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3528,(R (R Z6857 u4 4) u68 68),(R u1 Z41 1)⟩,⟨(R (R Z967 u84 84) u91 91),Z4666,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1845,(R Z5413 u90 90),Z1845,Z1845⟩,⟨Z2623,(R Z5842 u127 127),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z338 7),Z3756,Z7258,(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),(R (R Z4988 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),(R (R Z5498 u91 91) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2781 62),(R (R Z6026 u4 4) u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z599,Z4084,(R Z7737 u28 28),Z599⟩,⟨Z1495,Z5240,Z1495,Z1495⟩,⟨Z2245,(R (R Z5629 u56 56) u120 120),Z2245,Z2245⟩,⟨(R u57 Z3022 57),Z6508,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z758,(R Z4387 u107 107),Z758,Z758⟩,⟨(R u65 Z1692 65),(R (R (R Z5326 u90 90) u91 91) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,(R Z5767 u127 127),Z2454,Z2454⟩,⟨Z3318,(R (R Z6771 u4 4) u68 68),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3579,(R (R Z6883 u4 4) u68 68),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1051,(R (R Z4712 u56 56) u120 120),Z1051,Z1051⟩,⟨Z1885,(R Z5433 u91 91),Z1885,Z1885⟩,⟨Z2661,(R (R (R Z5861 u56 56) u120 120) u127 127),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z415 65),Z3803,Z7366,(R u65 Z415 65)⟩,⟨(R u20 Z1187 20),(R (R Z5039 u56 56) u120 120),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u57 Z2086 57),Z5519,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2848 u56 56),Z6184,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z650,(R Z4195 u91 91),Z7796,Z650⟩,⟨Z1558,Z5271,Z1558,Z1558⟩,⟨Z2285,(R (R Z5650 u56 56) u120 120),Z2285,Z2285⟩,⟨Z3104,Z6710,Z3104,Z3104⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z4501 u56 56) u120 120),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1735 u38 38),(R Z5348 u90 90),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2504 u111 111),(R (R Z5786 u56 56) u120 120),(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3372,(R (R (R Z6796 u4 4) u28 28) u68 68),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z3632,(R Z6982 u28 28),(R Z270 u38 38)⟩,⟨Z1082,(R (R Z4934 u56 56) u120 120),Z1082,Z1082⟩,⟨(R u102 Z1955 102),(R (R Z5464 u91 91) u107 107),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2694,(R (R Z5962 u4 4) u68 68),Z2694,Z2694⟩⟩,⟨⟨(R Z462 u12 12),Z3854,(R Z7522 u28 28),(R Z462 u12 12)⟩,⟨(R u57 Z1248 57),(R Z5200 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2141,Z5562,Z2141,Z2141⟩,⟨(R u57 Z2945 57),Z6276,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z681,(R (R Z4279 u90 90) u107 107),Z681,Z681⟩,⟨Z1614,(R (R Z5289 u56 56) u120 120),Z1614,Z1614⟩,⟨(R Z2342 u111 111),Z5680,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6734 u4 4) u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z847 65),(R Z4591 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,(R Z5377 u90 90),Z1758,Z1758⟩,⟨(R u121 Z2551 121),(R Z5805 u107 107),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3422,(R (R Z6814 u4 4) u68 68),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,(R (R (R Z6843 u4 4) u28 28) u68 68),(R u65 Z25 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4639 u56 56) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1820,(R Z5399 u90 90),Z1820,Z1820⟩,⟨Z2596,(R (R Z5829 u56 56) u120 120),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z325 71),Z3708,Z7211,(R u71 Z325 71)⟩,⟨Z1124,(R (R Z4965 u91 91) u127 127),Z1124,Z1124⟩,⟨(R u7 Z1987 7),(R (R (R Z5485 u56 56) u91 91) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2745,(R (R Z5998 u4 4) u68 68),Z2745,Z2745⟩⟩,⟨⟨(R u76 Z579 76),Z3883,(R Z7646 u28 28),(R u76 Z579 76)⟩,⟨Z1447,(R (R Z5221 u91 91) u127 127),Z1447,Z1447⟩,⟨Z2188,(R (R Z5595 u56 56) u120 120),Z2188,Z2188⟩,⟨Z2965,Z6416,Z2965,Z2965⟩⟩,⟨⟨(R u7 Z719 7),(R Z4340 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1655,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1655,Z1655⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z5753 u107 107),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨(R u126 Z3207 126),(R (R Z6756 u4 4) u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3545,(R (R Z6863 u4 4) u68 68),(R u1 Z45 1)⟩,⟨(R u20 Z974 20),Z4680,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1850,(R (R Z5417 u90 90) u127 127),Z1850,Z1850⟩,⟨Z2637,(R (R Z5847 u56 56) u120 120),Z2637,Z2637⟩⟩,⟨⟨(R u71 Z362 71),Z3763,Z7294,(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),(R (R Z5018 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2048,(R Z5504 u91 91),Z2048,Z2048⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6048,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨Z621,Z4096,(R Z7746 u28 28),Z621⟩,⟨Z1499,(R (R Z5244 u56 56) u120 120),Z1499,Z1499⟩,⟨Z2253,Z5634,Z2253,Z2253⟩,⟨(R u57 Z3032 57),(R Z6536 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z780 u12 12),Z4408,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1700 65),(R Z5333 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u47 Z2463 47),Z5772,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3322,(R (R Z6779 u4 4) u68 68),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3594,Z6901,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1058,(R (R Z4723 u56 56) u120 120),Z1058,Z1058⟩,⟨(R Z1895 u38 38),(R Z5438 u91 91),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2665,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z424 65),Z3809,Z7456,(R u65 Z424 65)⟩,⟨Z1210,(R Z5046 u127 127),Z1210,Z1210⟩,⟨(R u57 Z2095 57),Z5543,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2873 u120 120) u127 127),Z6226,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z654,Z4236,Z7828,Z654⟩,⟨Z1565,Z5275,Z1565,Z1565⟩,⟨(R Z2289 u107 107),Z5665,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3114,(R (R Z6715 u4 4) u68 68),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z801 76),(R Z4554 u107 107),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u102 Z1743 102),(R (R Z5354 u90 90) u107 107),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u57 Z2509 57),(R Z5790 u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3378,(R (R Z6800 u4 4) u68 68),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z287,Z3645,Z7045,Z287⟩,⟨Z1089,(R Z4942 u90 90),Z1089,Z1089⟩,⟨(R u102 Z1962 102),(R Z5468 u91 91),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2713 u120 120),(R (R Z5970 u4 4) u68 68),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u76 Z477 76),Z3861,Z7548,(R u76 Z477 76)⟩,⟨(R u121 Z1280 121),(R Z5204 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2149,Z5568,Z2149,Z2149⟩,⟨(R u121 Z2949 121),Z6304,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z689,(R Z4291 u90 90),Z689,Z689⟩,⟨Z1633,Z5293,Z1633,Z1633⟩,⟨(R Z2347 u111 111),Z5687,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6739 u4 4) u68 68),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4600 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1773,(R (R Z5381 u90 90) u127 127),Z1773,Z1773⟩,⟨Z2564,(R (R Z5810 u107 107) u127 127),Z2564,Z2564⟩,⟨Z3428,(R (R (R Z6819 u4 4) u28 28) u68 68),Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3446,(R (R Z6830 u4 4) u68 68),(R u1 Z11 1)⟩,⟨Z873,(R Z4614 u107 107),Z873,Z873⟩,⟨Z1791,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z1791,Z1791⟩,⟨Z2573,(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),Z2573,Z2573⟩⟩,⟨⟨(R u102 Z292 102),Z3656,(R Z7072 u28 28),(R u102 Z292 102)⟩,⟨(R Z1101 u30 30),(R (R (R Z4949 u56 56) u90 90) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u102 Z1969 102),(R (R Z5473 u91 91) u107 107),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2719,(R (R Z5980 u4 4) u68 68),Z2719,Z2719⟩⟩,⟨⟨Z493,Z3868,(R Z7595 u28 28),Z493⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5209 u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2160,(R Z5576 u127 127),Z2160,Z2160⟩,⟨(R u121 Z2954 121),Z6356,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z700,(R (R (R Z4301 u56 56) u90 90) u120 120),Z700,Z700⟩,⟨Z1640,Z5298,Z1640,Z1640⟩,⟨(R u62 Z2360 62),Z5693,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3195 126),(R (R Z6744 u4 4) u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3512,(R (R Z6849 u4 4) u68 68),(R u65 Z30 65)⟩,⟨(R u20 Z921 20),(R Z4648 u127 127),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1829,(R Z5404 u90 90),Z1829,Z1829⟩,⟨Z2608,(R (R Z5835 u56 56) u120 120),Z2608,Z2608⟩⟩,⟨⟨(R u71 Z330 71),Z3725,Z7243,(R u71 Z330 71)⟩,⟨Z1129,(R (R Z4976 u56 56) u120 120),Z1129,Z1129⟩,⟨(R u7 Z1996 7),(R Z5490 u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2766,(R (R Z6008 u4 4) u68 68),Z2766,Z2766⟩⟩,⟨⟨(R u76 Z591 76),Z4055,(R Z7696 u28 28),(R u76 Z591 76)⟩,⟨(R Z1471 u30 30),Z5229,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u47 Z2200 47),Z5611,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6452,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4352 u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),(R (R Z5317 u90 90) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u47 Z2407 47),(R Z5759 u107 107),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R u47 Z3231 47),(R (R Z6762 u4 4) u68 68),(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3568,(R (R Z6869 u4 4) u68 68),(R u65 Z70 65)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R Z4698 u56 56) u120 120),(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R u20 (R Z995 u4 4) 20) u28 28)⟩,⟨Z1865,(R Z5424 u91 91),Z1865,Z1865⟩,⟨Z2646,(R Z5852 u127 127),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z370 71),Z3783,(R Z7322 u28 28),(R u71 Z370 71)⟩,⟨(R u71 Z1169 71),(R (R Z5028 u107 107) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u102 Z2058 102),Z5509,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2825,Z6080,Z2825,Z2825⟩⟩,⟨⟨Z632,(R (R Z4110 u56 56) u120 120),(R Z7765 u28 28),Z632⟩,⟨(R u126 Z1542 126),Z5254,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2266 u12 12),(R (R Z5640 u56 56) u120 120),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3071,Z6584,Z3071,Z3071⟩⟩,⟨⟨Z787,Z4443,Z787,Z787⟩,⟨Z1712,(R (R Z5339 u90 90) u127 127),Z1712,Z1712⟩,⟨Z2497,Z5777,Z2497,Z2497⟩,⟨Z3327,(R (R Z6786 u4 4) u68 68),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3614,(R Z6922 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1072,(R Z4921 u90 90),Z1072,Z1072⟩,⟨(R u102 Z1905 102),(R Z5446 u91 91),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2674,(R (R Z5874 u4 4) u68 68),Z2674,Z2674⟩⟩,⟨⟨Z436,Z3830,(R Z7502 u28 28),Z436⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5054 u56 56) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2117 121),(R Z5551 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2938 57),Z6245,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z665,(R (R Z4255 u90 90) u91 91),Z665,Z665⟩,⟨(R Z1600 u91 91),(R Z5281 u107 107),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2302,(R Z5671 u127 127),Z2302,Z2302⟩,⟨Z3119,(R (R (R Z6721 u4 4) u28 28) u68 68),Z3119,Z3119⟩⟩,⟨⟨(R u1 Z814 1),Z4574,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1751 102),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u121 Z2538 121),(R Z5796 u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3386,(R (R Z6806 u4 4) u68 68),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3454,(R (R Z6835 u4 4) u68 68),(R u1 Z18 1)⟩,⟨Z881,Z4622,Z881,Z881⟩,⟨(R Z1813 u107 107),(R Z5391 u90 90),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2582,(R (R Z5820 u56 56) u120 120),Z2582,Z2582⟩⟩,⟨⟨(R u7 Z317 7),Z3668,Z7126,(R u7 Z317 7)⟩,⟨Z1108,(R Z4954 u91 91),Z1108,Z1108⟩,⟨(R u102 Z1974 102),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2729,(R (R Z5988 u4 4) u68 68),Z2729,Z2729⟩⟩,⟨⟨(R Z515 u12 12),Z3876,Z7612,(R Z515 u12 12)⟩,⟨(R Z1362 u28 28),(R Z5214 u91 91),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2166,(R Z5583 u127 127),Z2166,Z2166⟩,⟨(R u121 Z2958 121),(R Z6362 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z704,(R (R Z4311 u90 90) u127 127),Z704,Z704⟩,⟨Z1646,(R Z5302 u127 127),Z1646,Z1646⟩,⟨(R u126 Z2377 126),(R (R Z5699 u56 56) u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3200 126),(R (R Z6749 u4 4) u68 68),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3521,(R (R Z6854 u4 4) u68 68),(R u65 Z34 65)⟩,⟨Z956,(R (R Z4662 u56 56) u120 120),Z956,Z956⟩,⟨(R Z1841 u4 4),(R (R (R Z5409 u56 56) u90 90) u120 120),(R Z1841 u4 4),(R Z1841 u4 4)⟩,⟨Z2613,Z5839,Z2613,Z2613⟩⟩,⟨⟨Z334,Z3741,(R Z7253 u28 28),Z334⟩,⟨(R u7 Z1139 7),Z4983,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),(R Z5494 u91 91),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2771,(R (R Z6016 u4 4) u68 68),Z2771,Z2771⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4067,Z7723,(R u76 (R Z596 u68 68) 76)⟩,⟨Z1481,Z5237,Z1481,Z1481⟩,⟨Z2242,(R Z5619 u107 107),Z2242,Z2242⟩,⟨(R u57 Z3019 57),(R Z6496 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4360 u56 56) u91 91) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1674 1),(R (R Z5321 u90 90) u91 91),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u47 Z2418 47),Z5764,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨(R u126 Z3306 126),(R (R Z6767 u4 4) u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3574,(R (R Z6877 u4 4) u68 68),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,(R Z4708 u127 127),Z1044,Z1044⟩,⟨(R Z1869 u68 68),(R Z5429 u91 91),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2656,Z5858,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z392 1),Z3789,Z7344,(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),(R Z5035 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2074,Z5515,Z2074,Z2074⟩,⟨Z2840,Z6172,Z2840,Z2840⟩⟩,⟨⟨Z646,(R Z4120 u127 127),Z7783,Z646⟩,⟨Z1554,(R Z5268 u107 107),Z1554,Z1554⟩,⟨Z2282,(R Z5646 u127 127),Z2282,Z2282⟩,⟨(R (R Z3097 u28 28) u64 64),Z6652,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z794,(R (R Z4460 u56 56) u120 120),Z794,Z794⟩,⟨Z1727,(R Z5344 u90 90),Z1727,Z1727⟩,⟨(R Z2501 u111 111),(R (R Z5783 u56 56) u120 120),(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3337,(R (R Z6793 u4 4) u68 68),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z261,Z3618,(R Z6949 u28 28),Z261⟩,⟨Z1076,Z4929,Z1076,Z1076⟩,⟨(R u102 Z1951 102),(R (R (R Z5451 u56 56) u91 91) u120 120),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u20 Z2681 20),(R (R Z5956 u4 4) u68 68),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z450,Z3839,Z7514,Z450⟩,⟨(R u57 Z1242 57),(R Z5195 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2131 u107 107),(R (R (R Z5556 u56 56) u107 107) u120 120),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z2942 57),Z6260,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4263 u90 90),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5285,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2320,(R (R (R Z5677 u56 56) u107 107) u120 120),Z2320,Z2320⟩,⟨Z3124,(R (R Z6731 u4 4) u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4580 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1755 102),(R Z5374 u90 90),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u121 Z2547 121),(R (R Z5801 u107 107) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3413,(R (R Z6811 u4 4) u68 68),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3469,(R (R (R Z6840 u4 4) u28 28) u68 68),(R u65 Z22 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4632,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1817 u107 107),(R (R Z5396 u90 90) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2587,(R (R Z5825 u56 56) u120 120),Z2587,Z2587⟩⟩,⟨⟨(R u71 Z321 71),Z3696,Z7173,(R u71 Z321 71)⟩,⟨Z1115,(R Z4959 u91 91),Z1115,Z1115⟩,⟨(R u7 Z1981 7),(R Z5482 u91 91),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2740,(R (R (R Z5992 u4 4) u28 28) u68 68),Z2740,Z2740⟩⟩,⟨⟨(R u76 Z575 76),Z3880,Z7632,(R u76 Z575 76)⟩,⟨(R Z1366 u28 28),(R Z5218 u91 91),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2185,Z5588,Z2185,Z2185⟩,⟨(R u121 Z2962 121),Z6404,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4334 u91 91) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1652,Z5308,Z1652,Z1652⟩,⟨(R u126 Z2386 126),(R (R Z5705 u56 56) u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z3204 126),(R (R Z6753 u4 4) u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3531,(R (R Z6858 u4 4) u68 68),(R u1 Z42 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4671 u127 127),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1846,(R (R Z5414 u90 90) u127 127),Z1846,Z1846⟩,⟨Z2632,Z5843,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z342 7),Z3757,Z7261,(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),(R Z4990 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2024 u111 111),(R (R (R Z5500 u56 56) u91 91) u120 120),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u62 Z2790 62),(R (R Z6028 u4 4) u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z609,(R Z4086 u107 107),(R Z7740 u28 28),Z609⟩,⟨Z1496,Z5241,Z1496,Z1496⟩,⟨Z2247,(R Z5631 u127 127),Z2247,Z2247⟩,⟨(R u57 Z3029 57),Z6512,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z772,Z4391,Z772,Z772⟩,⟨(R u65 Z1694 65),(R Z5327 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u47 Z2458 47),Z5768,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3319,(R (R Z6772 u4 4) u68 68),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3589,Z6889,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1053,(R Z4720 u127 127),Z1053,Z1053⟩,⟨Z1888,(R Z5435 u91 91),Z1888,Z1888⟩,⟨Z2662,(R (R Z5863 u56 56) u120 120),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z418 65),Z3805,Z7406,(R u65 Z418 65)⟩,⟨(R u20 Z1193 20),Z5042,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 Z2089 57),(R (R Z5529 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2863,Z6188,Z2863,Z2863⟩⟩,⟨⟨Z651,Z4199,Z7799,Z651⟩,⟨Z1559,Z5272,Z1559,Z1559⟩,⟨(R u76 Z2286 76),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3105,Z6712,Z3105,Z3105⟩⟩,⟨⟨Z798,(R (R Z4502 u56 56) u120 120),Z798,Z798⟩,⟨(R u102 Z1739 102),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2505 u111 111),(R (R (R Z5787 u56 56) u120 120) u127 127),(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3373,(R (R Z6797 u4 4) u68 68),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z271 u38 38),Z3635,Z6983,(R Z271 u38 38)⟩,⟨Z1083,(R Z4936 u127 127),Z1083,Z1083⟩,⟨(R u102 Z1957 102),(R Z5465 u91 91),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2695,(R (R Z5964 u4 4) u68 68),Z2695,Z2695⟩⟩,⟨⟨(R u76 Z467 76),Z3858,(R Z7524 u28 28),(R u76 Z467 76)⟩,⟨(R u57 Z1250 57),(R Z5201 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2143,(R (R Z5563 u56 56) u120 120),Z2143,Z2143⟩,⟨(R u57 Z2946 57),Z6286,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z683,(R Z4284 u90 90),Z683,Z683⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5290,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2344 u111 111),Z5681,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6735 u4 4) u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4592 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1762,(R Z5378 u90 90),Z1762,Z1762⟩,⟨Z2560,(R (R Z5806 u107 107) u127 127),Z2560,Z2560⟩,⟨Z3424,(R (R Z6816 u4 4) u68 68),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3503,(R (R (R Z6844 u4 4) u28 28) u68 68),(R u65 Z26 65)⟩,⟨(R Z915 u90 90),(R (R Z4640 u56 56) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1821,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1821,Z1821⟩,⟨Z2598,(R Z5831 u127 127),Z2598,Z2598⟩⟩,⟨⟨(R u71 Z326 71),Z3710,Z7216,(R u71 Z326 71)⟩,⟨Z1125,Z4966,Z1125,Z1125⟩,⟨(R u7 Z1990 7),(R Z5486 u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2757,(R (R Z6000 u4 4) u68 68),Z2757,Z2757⟩⟩,⟨⟨(R u76 Z582 76),Z3884,(R Z7688 u28 28),(R u76 Z582 76)⟩,⟨Z1458,Z5222,Z1458,Z1458⟩,⟨Z2191,(R Z5597 u127 127),Z2191,Z2191⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6424,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R Z4343 u91 91),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨Z1656,(R Z5312 u127 127),Z1656,Z1656⟩,⟨(R u126 Z2393 126),(R Z5754 u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 Z3208 126),(R (R Z6757 u4 4) u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3550,(R (R Z6864 u4 4) u68 68),(R u65 Z66 65)⟩,⟨(R u20 Z977 20),(R (R Z4681 u56 56) u120 120),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1852,(R Z5419 u91 91),Z1852,Z1852⟩,⟨Z2642,Z5848,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z363 71),Z3776,Z7295,(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),(R Z5021 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2052 u38 38),(R (R Z5505 u91 91) u127 127),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z2807 126),Z6054,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z625,Z4099,(R Z7750 u28 28),Z625⟩,⟨(R u126 Z1530 126),(R Z5246 u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2254,(R (R Z5635 u56 56) u120 120),Z2254,Z2254⟩,⟨(R u57 Z3033 57),(R Z6548 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z4411 u56 56) u120 120),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u65 Z1701 65),(R Z5334 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2472,(R Z5773 u127 127),Z2472,Z2472⟩,⟨Z3323,(R (R Z6780 u4 4) u68 68),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3595,Z6918,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1060,(R (R Z4724 u56 56) u120 120),Z1060,Z1060⟩,⟨(R u102 Z1899 102),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2666,(R (R Z5869 u56 56) u120 120),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z427 65),Z3811,Z7457,(R u65 Z427 65)⟩,⟨Z1222,(R (R Z5048 u56 56) u120 120),Z1222,Z1222⟩,⟨(R u57 Z2097 57),Z5544,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2874 u120 120),Z6234,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z656,Z4240,Z7829,Z656⟩,⟨Z1566,(R Z5276 u127 127),Z1566,Z1566⟩,⟨Z2295,Z5666,Z2295,Z2295⟩,⟨Z3115,(R (R Z6716 u4 4) u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z802 76),(R Z4555 u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u102 Z1744 102),(R Z5355 u90 90),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u57 Z2512 57),(R Z5792 u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3380,(R (R Z6801 u4 4) u68 68),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u102 Z288 102),Z3647,Z7055,(R u102 Z288 102)⟩,⟨Z1092,(R (R Z4943 u90 90) u107 107),Z1092,Z1092⟩,⟨(R u102 Z1963 102),(R Z5469 u91 91),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z5972 u4 4) u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u76 Z479 76),Z3862,Z7579,(R u76 Z479 76)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5205 u56 56) u90 90) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2151,(R (R Z5569 u56 56) u120 120),Z2151,Z2151⟩,⟨(R u121 Z2950 121),Z6308,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z692,(R Z4292 u90 90),Z692,Z692⟩,⟨Z1634,Z5294,Z1634,Z1634⟩,⟨Z2348,Z5689,Z2348,Z2348⟩,⟨(R u62 Z3181 62),(R (R Z6740 u4 4) u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z856 65),(R Z4607 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1787,(R (R Z5382 u90 90) u107 107),Z1787,Z1787⟩,⟨Z2566,(R (R (R Z5811 u56 56) u107 107) u120 120),Z2566,Z2566⟩,⟨Z3430,(R (R Z6820 u4 4) u68 68),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3447,(R (R Z6831 u4 4) u68 68),(R u1 Z15 1)⟩,⟨(R u20 Z875 20),(R (R Z4618 u107 107) u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1792,(R (R Z5388 u90 90) u107 107),Z1792,Z1792⟩,⟨Z2576,(R (R Z5816 u107 107) u127 127),Z2576,Z2576⟩⟩,⟨⟨(R u102 Z293 102),Z3663,Z7073,(R u102 Z293 102)⟩,⟨(R Z1102 u30 30),(R (R Z4951 u90 90) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u102 Z1971 102),(R (R Z5474 u91 91) u107 107),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2720,(R (R Z5982 u4 4) u68 68),Z2720,Z2720⟩⟩,⟨⟨Z509,Z3873,Z7598,Z509⟩,⟨Z1355,(R Z5210 u91 91),Z1355,Z1355⟩,⟨Z2161,(R (R Z5578 u56 56) u120 120),Z2161,Z2161⟩,⟨(R u121 Z2955 121),Z6358,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z701,(R (R (R Z4302 u56 56) u90 90) u120 120),Z701,Z701⟩,⟨Z1641,Z5299,Z1641,Z1641⟩,⟨(R u62 Z2364 62),(R (R Z5695 u56 56) u120 120),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3197 126),(R (R Z6746 u4 4) u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3515,(R (R Z6850 u4 4) u68 68),(R u65 Z31 65)⟩,⟨(R u20 Z926 20),Z4652,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1830,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1830,Z1830⟩,⟨Z2610,(R (R (R Z5836 u56 56) u120 120) u127 127),Z2610,Z2610⟩⟩,⟨⟨(R u71 Z331 71),Z3733,Z7244,(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),(R Z4978 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u47 (R u7 Z1997 7) 47),(R (R (R Z5491 u56 56) u91 91) u120 120),(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨Z2767,(R (R Z6010 u4 4) u68 68),Z2767,Z2767⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z4060 u90 90),Z7699,(R u76 (R Z593 u68 68) 76)⟩,⟨(R Z1472 u30 30),Z5231,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u47 Z2202 47),(R (R Z5614 u56 56) u120 120),(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6460,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4356 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u47 Z2408 47),(R (R Z5760 u107 107) u127 127),(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨(R Z3233 u64 64),(R (R Z6764 u4 4) u68 68),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3569,(R (R Z6872 u4 4) u68 68),(R u65 Z71 65)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R Z4699 u56 56) u120 120),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨(R Z1866 u68 68),(R Z5425 u91 91),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2647,(R (R Z5854 u56 56) u120 120),Z2647,Z2647⟩⟩,⟨⟨(R Z386 u68 68),Z3784,Z7332,(R Z386 u68 68)⟩,⟨(R u71 Z1171 71),Z5029,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u102 Z2067 102),Z5511,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2836,Z6106,Z2836,Z2836⟩⟩,⟨⟨Z635,(R (R Z4111 u56 56) u120 120),Z7778,Z635⟩,⟨(R u126 Z1546 126),(R (R Z5255 u56 56) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2279,(R Z5642 u127 127),Z2279,Z2279⟩,⟨(R Z3092 u64 64),Z6594,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z788,Z4445,Z788,Z788⟩,⟨Z1714,(R Z5340 u90 90),Z1714,Z1714⟩,⟨Z2498,(R Z5778 u127 127),Z2498,Z2498⟩,⟨Z3328,(R (R Z6788 u4 4) u68 68),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3615,Z6923,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1073,(R Z4922 u91 91),Z1073,Z1073⟩,⟨Z1911,(R Z5447 u91 91),Z1911,Z1911⟩,⟨(R u20 Z2675 20),(R (R Z5875 u4 4) u68 68),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z440,Z3833,Z7503,Z440⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5055 u56 56) u120 120) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2119 121),(R Z5552 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2939 57),Z6248,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4256 u90 90) u91 91),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R (R Z5282 u56 56) u107 107) u120 120),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u47 Z2306 47),(R Z5672 u107 107),(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3120,(R (R Z6724 u4 4) u68 68),Z3120,Z3120⟩⟩,⟨⟨(R u1 Z817 1),Z4576,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1752,(R Z5361 u90 90),Z1752,Z1752⟩,⟨(R u121 Z2541 121),(R Z5798 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3388,(R (R Z6807 u4 4) u68 68),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3455,(R (R Z6837 u4 4) u68 68),(R u65 Z19 65)⟩,⟨Z882,Z4624,Z882,Z882⟩,⟨Z1814,(R Z5393 u90 90),Z1814,Z1814⟩,⟨Z2584,Z5821,Z2584,Z2584⟩⟩,⟨⟨(R u71 Z318 71),Z3670,(R Z7135 u28 28),(R u71 Z318 71)⟩,⟨Z1110,(R Z4956 u91 91),Z1110,Z1110⟩,⟨(R u102 Z1975 102),(R (R Z5479 u91 91) u107 107),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2732,(R (R (R Z5989 u4 4) u28 28) u68 68),Z2732,Z2732⟩⟩,⟨⟨(R Z518 u12 12),Z3877,Z7616,(R Z518 u12 12)⟩,⟨(R Z1363 u28 28),(R Z5215 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2171,(R (R Z5584 u56 56) u120 120),Z2171,Z2171⟩,⟨(R u121 Z2959 121),Z6380,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z705,(R Z4315 u91 91),Z705,Z705⟩,⟨Z1649,Z5303,Z1649,Z1649⟩,⟨(R u126 Z2380 126),(R Z5701 u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z3201 126),(R (R Z6750 u4 4) u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨Z35,Z3522,(R (R Z6855 u4 4) u68 68),Z35⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4663 u56 56) u120 120),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1843 u4 4),(R (R Z5411 u90 90) u127 127),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2619,(R (R Z5840 u56 56) u120 120),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z336 7),Z3742,(R Z7255 u28 28),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),Z4984,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),(R Z5495 u91 91),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2772,(R (R Z6022 u4 4) u68 68),Z2772,Z2772⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z4071,Z7728,(R u76 (R Z597 u68 68) 76)⟩,⟨Z1487,(R Z5238 u107 107),Z1487,Z1487⟩,⟨Z2243,(R (R (R Z5622 u56 56) u107 107) u120 120),Z2243,Z2243⟩,⟨(R u57 Z3020 57),Z6500,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z748 71),Z4371,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1675 1),(R (R Z5323 u90 90) u91 91),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u47 Z2420 47),(R (R Z5765 u56 56) u120 120),(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z6768 u4 4) u68 68),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3575,(R (R Z6879 u4 4) u68 68),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,(R (R Z4709 u56 56) u120 120),Z1046,Z1046⟩,⟨(R Z1870 u68 68),(R (R Z5430 u91 91) u127 127),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2658,(R Z5859 u127 127),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z396 1),Z3792,Z7349,(R u1 Z396 1)⟩,⟨Z1177,Z5036,Z1177,Z1177⟩,⟨(R Z2081 u120 120),Z5516,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z2842,Z6176,Z2842,Z2842⟩⟩,⟨⟨Z647,(R Z4191 u90 90),Z7787,Z647⟩,⟨Z1556,Z5269,Z1556,Z1556⟩,⟨(R u76 Z2283 76),(R (R Z5647 u56 56) u120 120),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3102,Z6656,Z3102,Z3102⟩⟩,⟨⟨(R u76 Z795 76),(R Z4467 u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1732,(R Z5345 u90 90),Z1732,Z1732⟩,⟨(R Z2502 u111 111),Z5784,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3339,(R (R Z6794 u4 4) u68 68),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z268,Z3619,Z6950,Z268⟩,⟨Z1077,Z4931,Z1077,Z1077⟩,⟨(R u102 Z1953 102),(R Z5452 u91 91),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u20 Z2682 20),(R (R Z5958 u4 4) u68 68),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z459,Z3840,Z7515,Z459⟩,⟨(R u57 Z1244 57),(R Z5198 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2136,(R (R Z5558 u107 107) u127 127),Z2136,Z2136⟩,⟨(R u57 Z2943 57),Z6268,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z679,(R Z4264 u90 90),Z679,Z679⟩,⟨(R (R Z1605 u91 91) u127 127),Z5286,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2330,(R Z5678 u107 107),Z2330,Z2330⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6732 u4 4) u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4587 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1756 102),(R Z5375 u90 90),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u121 Z2548 121),(R Z5803 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3415,(R (R Z6812 u4 4) u68 68),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3470,(R (R (R Z6841 u4 4) u28 28) u68 68),(R u65 Z23 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4635,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1818,(R Z5397 u90 90),Z1818,Z1818⟩,⟨Z2589,(R Z5827 u127 127),Z2589,Z2589⟩⟩,⟨⟨(R u71 Z322 71),Z3703,(R Z7178 u28 28),(R u71 Z322 71)⟩,⟨Z1116,(R Z4960 u91 91),Z1116,Z1116⟩,⟨(R u7 Z1984 7),(R Z5483 u91 91),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2741,(R (R Z5994 u4 4) u68 68),Z2741,Z2741⟩⟩,⟨⟨(R u76 Z576 76),Z3881,(R Z7633 u28 28),(R u76 Z576 76)⟩,⟨(R u76 Z1439 76),(R (R (R Z5219 u56 56) u91 91) u120 120),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2186,(R Z5589 u107 107),Z2186,Z2186⟩,⟨(R u121 Z2963 121),Z6408,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R (R Z4336 u91 91) u107 107),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨Z1653,(R Z5309 u127 127),Z1653,Z1653⟩,⟨(R u126 (R u102 Z2388 102) 126),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨(R u126 Z3205 126),(R (R (R Z6754 u4 4) u28 28) u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3533,(R (R Z6859 u4 4) u68 68),(R u1 Z43 1)⟩,⟨(R Z969 u91 91),(R Z4672 u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1847,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1847,Z1847⟩,⟨Z2634,(R (R Z5844 u56 56) u120 120),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z343 7),Z3759,Z7263,(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),(R (R Z4999 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,(R (R Z5502 u91 91) u127 127),Z2030,Z2030⟩,⟨(R (R Z2795 u38 38) u56 56),Z6038,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩⟩,⟨⟨Z615,(R Z4087 u107 107),(R Z7741 u28 28),Z615⟩,⟨Z1497,Z5242,Z1497,Z1497⟩,⟨Z2248,Z5632,Z2248,Z2248⟩,⟨(R u57 Z3030 57),Z6516,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z774,Z4399,Z774,Z774⟩,⟨(R u65 Z1695 65),(R Z5330 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u47 Z2459 47),Z5770,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3320,(R (R Z6774 u4 4) u68 68),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3591,(R Z6891 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1054,(R (R Z4721 u56 56) u120 120),Z1054,Z1054⟩,⟨(R Z1893 u38 38),(R Z5436 u91 91),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2663,(R Z5865 u127 127),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z421 65),Z3806,Z7421,(R u65 Z421 65)⟩,⟨(R u20 Z1199 20),Z5043,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u57 Z2091 57),(R Z5531 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2864,Z6192,Z2864,Z2864⟩⟩,⟨⟨Z652,Z4215,Z7814,Z652⟩,⟨Z1560,Z5273,Z1560,Z1560⟩,⟨(R u76 Z2287 76),(R Z5652 u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3106,(R (R Z6713 u4 4) u68 68),Z3106,Z3106⟩⟩,⟨⟨Z799,(R (R Z4503 u56 56) u120 120),Z799,Z799⟩,⟨Z1740,(R (R Z5351 u90 90) u127 127),Z1740,Z1740⟩,⟨Z2506,(R Z5788 u127 127),Z2506,Z2506⟩,⟨Z3375,(R (R Z6798 u4 4) u68 68),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3641,(R Z6999 u28 28),(R Z272 u38 38)⟩,⟨Z1086,(R (R Z4937 u90 90) u91 91),Z1086,Z1086⟩,⟨(R u102 Z1960 102),(R Z5466 u91 91),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2700,(R (R Z5966 u4 4) u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u76 Z470 76),Z3859,(R Z7529 u28 28),(R u76 Z470 76)⟩,⟨(R u57 Z1251 57),(R Z5202 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2145,(R Z5565 u127 127),Z2145,Z2145⟩,⟨(R u57 Z2947 57),Z6292,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z684,(R Z4288 u90 90),Z684,Z684⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5291 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2345 u111 111),(R (R Z5684 u56 56) u120 120),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z6737 u4 4) u68 68),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4594 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1765,Z1765⟩,⟨Z2561,(R Z5807 u107 107),Z2561,Z2561⟩,⟨Z3425,(R (R Z6817 u4 4) u68 68),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,(R (R (R Z6846 u4 4) u28 28) u68 68),(R u65 Z27 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4642,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1823,(R Z5401 u90 90),Z1823,Z1823⟩,⟨Z2599,(R (R Z5832 u56 56) u120 120),Z2599,Z2599⟩⟩,⟨⟨(R u71 Z327 71),Z3713,(R Z7228 u28 28),(R u71 Z327 71)⟩,⟨Z1126,(R Z4970 u107 107),Z1126,Z1126⟩,⟨(R u47 (R u7 Z1992 7) 47),(R (R Z5487 u91 91) u127 127),(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨Z2758,(R (R Z6002 u4 4) u68 68),Z2758,Z2758⟩⟩,⟨⟨(R u76 Z584 76),Z3886,(R Z7690 u28 28),(R u76 Z584 76)⟩,⟨Z1461,Z5225,Z1461,Z1461⟩,⟨(R u47 Z2194 47),(R Z5608 u107 107),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6442,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4344 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1657,(R (R Z5313 u90 90) u91 91),Z1657,Z1657⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z5755 u107 107),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨(R u126 Z3209 126),(R (R Z6758 u4 4) u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3563,(R (R Z6865 u4 4) u68 68),(R u65 Z67 65)⟩,⟨(R u20 Z983 20),(R (R Z4683 u56 56) u120 120),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1856,(R Z5421 u91 91),Z1856,Z1856⟩,⟨Z2643,(R Z5849 u127 127),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z364 71),Z3778,Z7298,(R u71 Z364 71)⟩,⟨(R u71 Z1163 71),(R Z5023 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R (R Z5506 u56 56) u91 91) u120 120),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6056,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨Z628,Z4100,(R Z7752 u28 28),Z628⟩,⟨(R u126 Z1535 126),Z5248,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2256,Z5636,Z2256,Z2256⟩,⟨(R u57 Z3034 57),(R Z6562 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4412 u56 56) u120 120),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1703 65),(R Z5335 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2480 u64 64),Z5774,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3324,(R (R Z6781 u4 4) u68 68),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3596,Z6919,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1064,(R (R (R Z4726 u56 56) u120 120) u127 127),Z1064,Z1064⟩,⟨(R u102 Z1900 102),(R Z5441 u91 91),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2668,(R (R (R Z5870 u56 56) u120 120) u127 127),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z428 65),Z3823,Z7459,(R u65 Z428 65)⟩,⟨(R Z1229 u84 84),(R Z5050 u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2099 57),Z5545,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z2875 u120 120) u127 127),Z6236,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z657,(R (R Z4243 u56 56) u120 120),Z7832,Z657⟩,⟨Z1579,(R Z5277 u107 107),Z1579,Z1579⟩,⟨(R u47 Z2296 47),Z5668,(R u47 Z2296 47),(R u47 Z2296 47)⟩,⟨Z3116,(R (R Z6717 u4 4) u68 68),Z3116,Z3116⟩⟩,⟨⟨(R u76 Z803 76),(R Z4556 u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1746,(R Z5356 u90 90),Z1746,Z1746⟩,⟨(R u57 Z2516 57),(R (R (R Z5793 u56 56) u107 107) u120 120),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3382,(R (R Z6802 u4 4) u68 68),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u102 Z289 102),Z3651,Z7056,(R u102 Z289 102)⟩,⟨Z1095,(R Z4944 u90 90),Z1095,Z1095⟩,⟨(R u102 Z1965 102),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z5974 u4 4) u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u76 Z481 76),Z3863,Z7581,(R u76 Z481 76)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5206 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2154,(R Z5571 u127 127),Z2154,Z2154⟩,⟨(R u121 Z2951 121),Z6316,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z693,(R Z4296 u90 90),Z693,Z693⟩,⟨Z1637,(R (R Z5295 u56 56) u120 120),Z1637,Z1637⟩,⟨(R u62 Z2351 62),(R (R Z5690 u56 56) u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u62 Z3182 62),(R (R Z6741 u4 4) u68 68),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z859,(R Z4608 u107 107),Z859,Z859⟩,⟨Z1788,(R (R Z5383 u90 90) u107 107),Z1788,Z1788⟩,⟨Z2567,(R Z5812 u107 107),Z2567,Z2567⟩,⟨Z3441,(R (R Z6822 u4 4) u68 68),Z3441,Z3441⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39535 ok39535)
