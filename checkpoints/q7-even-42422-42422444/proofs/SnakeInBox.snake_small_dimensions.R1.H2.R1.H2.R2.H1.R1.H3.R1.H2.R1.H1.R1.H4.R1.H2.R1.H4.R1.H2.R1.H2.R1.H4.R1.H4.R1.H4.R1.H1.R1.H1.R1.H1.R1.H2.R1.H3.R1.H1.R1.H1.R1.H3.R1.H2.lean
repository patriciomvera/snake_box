import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s29741 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 426008) (lf 90117) (lf 90117)) (node (lf 26941189365801) (lf 8265096202707324796972) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569923) (lf 1130493675819008012) (lf 14698569923) (lf 14698569923)) (node (lf 1711434936395595868) (lf 909828290536620064) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 112711552835717) (lf 1144039658134208536) (lf 112711552835717) (lf 112711552835717)) (node (lf 69823350956079) (lf 1117018059967332404) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101305045) (lf 134701181108260) (lf 15101305045) (lf 15101305045)) (node (lf 3195157) (lf 122058139566174) (lf 3195157) (lf 3195157))) (node (node (lf 4228128799) (lf 139650862661696) (lf 4228128799) (lf 4228128799)) (node (lf 125907571876035) (lf 954873079279550536) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003074083391570215076) (lf 138001997561926) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195211)) (node (node (lf 57727649128485) (lf 102261695397928) (lf 57727649128485) (lf 57727649128485)) (node (lf 99740291179273090748661770) (lf 9371981933915436531796) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114718415) (lf 6272559594774731063308) (lf 17114718415) (lf 17114718415)) (lf 3506553))) (node (node (node (lf 1409359877) (lf 116553870016536) (lf 1409359877) (lf 1409359877)) (node (lf 3557187619) (lf 9371954890327439704108) (lf 3557187619) (lf 3557187619)) (node (lf 9003002017000365523092) (lf 1130488178797658132) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089087) (lf 828759099465662500) (lf 2089087) (lf 2089087))) (node (node (lf 1695919) (lf 15435874344) (lf 1695919) (lf 1695919)) (node (lf 1581121) (lf 9150485882748046737466) (lf 1581121) (lf 1581121)) (node (lf 17114603743) (lf 1130500274902138922) (lf 17114603743) (lf 17114603743)) (lf 3211559)) (node (node (lf 123158188531856) (lf 136353133035596) (lf 123158188531856) (lf 123158188531856)) (node (lf 8412634141899923931268) (lf 9150611991234194735176) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130857387475110) (lf 138003608305758) (lf 130857387475110) (lf 130857387475110)) (lf 3211609)) (node (node (lf 102266125508770) (lf 1026937269984591912) (lf 102266125508770) (lf 102266125508770)) (node (lf 42336231399437) (lf 1144034160576118874) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 828753600296828940) (lf 974899) (lf 974899)) (lf 3539327))) (node (node (node (lf 13221666949) (lf 126450682724376) (lf 13221666949) (lf 13221666949)) (node (lf 1564851) (lf 105560230330420) (lf 1564851) (lf 1564851)) (node (lf 66526426767385) (lf 137999044706330) (lf 66526426767385) (lf 66526426767385)) (node (lf 17249018081) (lf 891813892429758502) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805715081) (lf 139649520484396) (lf 10805715081) (lf 10805715081)) (node (lf 7121298999747529801888) (lf 1026922976736215098) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 12986944727638820388896) (lf 1130534360165761072) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3244337)) (node (node (lf 1351717) (lf 126458870415456) (lf 1351717) (lf 1351717)) (node (lf 1035941177416278210) (lf 8412697194487219961932) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 61030211084363) (lf 738665111585325064) (lf 61030211084363) (lf 61030211084363)) (lf 3490145)) (node (node (lf 97318390243469) (lf 1144050653250650152) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 1144050653250650218) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 747678908983590932) (lf 1859763) (lf 1859763)) (lf 868359))) (node (node (node (lf 109960827576452) (lf 954875276826345496) (lf 109960827576452) (lf 109960827576452)) (node (lf 103916399648923) (lf 1026937269984591924) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675210) (lf 134700912672800) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178761) (lf 101166881767472) (lf 3178761) (lf 3178761))) (node (node (lf 48930482233365) (lf 116560715481146) (lf 48930482233365) (lf 48930482233365)) (node (lf 15235342531) (lf 8486484164185122619456) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 138001460625470) (lf 15504007363) (lf 15504007363)) (lf 3350935)) (node (node (lf 125355869642884) (lf 954857684640038952) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933166948361) (lf 8412697198885266473044) (lf 48933166948361) (lf 48933166948361)) (node (lf 13429720636300764741676) (lf 101164197412872) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3342701)) (node (node (lf 4228243499) (lf 8265006130714777223212) (lf 4228243499) (lf 4228243499)) (node (lf 53331750412361) (lf 134699301863432) (lf 53331750412361) (lf 53331750412361)) (node (lf 1693419988264583272) (lf 828755800259641370) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1008916274136809479)))) (node (node (node (node (lf 286731) (lf 14227767320) (lf 286731) (lf 286731)) (node (lf 11215908654132681342992) (lf 9150539918246993887276) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48933972254741) (lf 138001058463756) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056381) (lf 101165808025632) (lf 2056381) (lf 2056381))) (node (node (lf 112161729937549) (lf 136347495776280) (lf 112161729937549) (lf 112161729937549)) (node (lf 11732696719070832476190) (lf 136347495776308) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1826911) (lf 1130496976098770982) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 891820485338775620) (lf 3162395) (lf 3162395))) (node (node (lf 6375858207) (lf 123158724870216) (lf 6375858207) (lf 6375858207)) (node (lf 117111747322053) (lf 8412697192288196706376) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029942616135) (lf 1130534361642156102) (lf 61029942616135) (lf 61029942616135)) (lf 3457357)) (node (node (lf 1400875) (lf 954873077803057192) (lf 1400875) (lf 1400875)) (node (lf 120410416455883) (lf 8412724223781565628506) (lf 120410416455883) (lf 120410416455883)) (node (lf 1144045712428351662) (lf 7231790286609372577804) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3375485))) (node (node (node (lf 2483134469) (lf 94561490010136) (lf 2483134469) (lf 2483134469)) (node (lf 12550824099) (lf 9371972904725949218860) (lf 12550824099) (lf 12550824099)) (node (lf 1728711) (lf 134700107366420) (lf 1728711) (lf 1728711)) (node (lf 14093884496544902398014) (lf 999900283352629284) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2214731789) (lf 11543150636) (lf 2214731789) (lf 2214731789)) (node (lf 175926222913568) (lf 918836585679126586) (lf 175926222913568) (lf 175926222913568)) (node (lf 140202699612367) (lf 1130512369530224682) (lf 140202699612367) (lf 140202699612367)) (lf 3326247)) (node (node (lf 6644080675) (lf 125358553464916) (lf 6644080675) (lf 6644080675)) (node (lf 1630279) (lf 9371981927318366765128) (lf 1630279) (lf 1630279)) (node (lf 57731273498665) (lf 666607517547266056) (lf 57731273498665) (lf 57731273498665)) (lf 3391835)) (node (node (lf 26941055131661) (lf 1144030862041055272) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939107644646129676) (lf 9371972933313251541088) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811091) (lf 882806691430170636) (lf 811091) (lf 811091)) (lf 11543085063))) (node (node (node (lf 319495) (lf 1035930175722176536) (lf 319495) (lf 319495)) (node (lf 16711688377) (lf 1008916274136809524) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 1103472079396962336) (lf 1794139) (lf 1794139)) (node (lf 17248821441) (lf 999900283486847014) (lf 17248821441) (lf 17248821441))) (node (node (lf 1220629) (lf 13690830900) (lf 1220629) (lf 1220629)) (node (lf 9445602264933327044768) (lf 9372062984415078187066) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1153045214564941984) (lf 138002266783818) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3391797)) (node (node (lf 55528894308389) (lf 126459138850916) (lf 55528894308389) (lf 55528894308389)) (node (lf 57729259987013) (lf 9371927886321861476428) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076604459) (lf 828753600028393480) (lf 61030076604459) (lf 61030076604459)) (lf 3424613)) (node (node (lf 6936768500368374268044) (lf 981879282806980652) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302214727) (lf 1130491476527284232) (lf 5302214727) (lf 5302214727)) (node (lf 958565) (lf 101165002588180) (lf 958565) (lf 958565)) (lf 94560953106443))) (node (node (node (lf 106507) (lf 1026937269984591896) (lf 106507) (lf 106507)) (node (lf 102816351084699) (lf 1144030862041055284) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 1103475378200330276) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326217) (lf 909834889216999492) (lf 3326217) (lf 3326217))) (node (node (lf 50031738740763) (lf 12483117114) (lf 50031738740763) (lf 50031738740763)) (node (lf 46734143692867) (lf 7822338331533634011208) (lf 46734143692867) (lf 46734143692867)) (node (lf 59930162520101) (lf 1130534361105285182) (lf 59930162520101) (lf 59930162520101)) (lf 3522881)) (node (node (lf 10847144907794660253702) (lf 1035922479140667432) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 57729796874249) (lf 9371927890719907987540) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676941) (lf 882780300735184904) (lf 15906676941) (lf 15906676941)) (lf 3342703)) (node (node (lf 7449600047) (lf 8412616112101741101100) (lf 7449600047) (lf 7449600047)) (node (lf 12396576851988690042896) (lf 134699302060040) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 140754200461496) (lf 765696604417376282) (lf 140754200461496) (lf 140754200461496)) (lf 116555346771979)))) (node (node (node (node (lf 548899) (lf 15435874328) (lf 548899) (lf 548899)) (node (lf 12953460911) (lf 8486484153190006341676) (lf 12953460911) (lf 12953460911)) (node (lf 102762974708232082422267924) (lf 1103492968776024076) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2105533) (lf 87967910199328) (lf 2105533) (lf 2105533))) (node (node (lf 647185) (lf 12482723880) (lf 647185) (lf 647185)) (node (lf 12953575599) (lf 8486367067296275890234) (lf 12953575599) (lf 12953575599)) (node (lf 69825364451407) (lf 1130511269750145062) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178785) (lf 107759119564868) (lf 3178785) (lf 3178785))) (node (node (lf 53330676293649) (lf 136352864600136) (lf 53330676293649) (lf 53330676293649)) (node (lf 117111478853765) (lf 9371927884122838220872) (lf 117111478853765) (lf 117111478853765)) (node (lf 108203214782563847118798918) (lf 1130534361910591562) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260753)) (node (node (lf 90068884478223274941366282) (lf 1117002666804314152) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119860593524939) (lf 9371954915616207143002) (lf 119860593524939) (lf 119860593524939)) (node (lf 140753462198448) (lf 666609716570521612) (lf 140753462198448) (lf 140753462198448)) (lf 3473789))) (node (node (node (lf 9463472261) (lf 1035922479140667416) (lf 9463472261) (lf 9463472261)) (node (lf 11363716796102272647188) (lf 1144008871808679980) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526963769429) (lf 1103475377529241626) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153061709118554302) (lf 90166933520420) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 3288473609) (lf 112161729380396) (lf 3288473609) (lf 3288473609)) (node (lf 106115691323553) (lf 954865382698156090) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690051161) (lf 1130525563669954602) (lf 53332690051161) (lf 53332690051161)) (lf 3244331)) (node (node (lf 12013838499) (lf 139652204838996) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106405347334) (lf 8043735291414593568844) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500738633) (lf 828750301493461000) (lf 66527500738633) (lf 66527500738633)) (lf 3342685)) (node (node (lf 11068532857727317475340) (lf 1026943867054456872) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130305886822541) (lf 1117015860944126048) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056437) (lf 101164465848332) (lf 2056437) (lf 2056437)) (lf 12885426187))) (node (node (node (lf 40134926082057) (lf 918844280247222296) (lf 40134926082057) (lf 40134926082057)) (node (lf 34638576050203) (lf 1144024264971190324) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357961290) (lf 138001058627616) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3252619) (lf 91266445148198) (lf 3252619) (lf 3252619))) (node (node (lf 10182981044251920580612) (lf 15301640244) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 5033730115) (lf 918839884214009920) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 16845832280) (lf 1859683) (lf 1859683)) (lf 3522869)) (node (node (lf 88255274414894044026257412) (lf 15435907174) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535120453641) (lf 9371954907919625748556) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288176132714901618730) (lf 747672311913824264) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3309929)) (node (node (lf 8707709974640019669132) (lf 94565113954348) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731143) (lf 1130500272620437512) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 909808493958610964) (lf 2007269) (lf 2007269)) (lf 94565113888779))) (node (node (node (lf 1155085) (lf 1144030862041055256) (lf 1155085) (lf 1155085)) (node (lf 9224218816401005428890) (lf 1117012562409111604) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241869901) (lf 1103489671851704356) (lf 6241869901) (lf 6241869901)) (node (lf 3293453) (lf 108863999836230) (lf 3293453) (lf 3293453))) (node (node (lf 10404369013426501148682) (lf 112163071557696) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 55530505183301) (lf 8486421118188385828936) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304280612) (lf 134703328460868) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260741)) (node (node (lf 126455515504802) (lf 116553870114856) (lf 126455515504802) (lf 126455515504802)) (node (lf 110514207752328) (lf 9150593983432754987092) (lf 110514207752328) (lf 110514207752328)) (node (lf 69826438324327) (lf 74772696924168) (lf 69826438324327) (lf 69826438324327)) (lf 3424627)) (node (node (lf 16040468655) (lf 7822338316140471222316) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 1103463281961631756) (lf 1728595) (lf 1728595)) (node (lf 1007723) (lf 882790196339834906) (lf 1007723) (lf 1007723)) (lf 1026943867054456843)))) (node (node (node (node (lf 1597603) (lf 94560953106456) (lf 1597603) (lf 1597603)) (node (lf 12953460881) (lf 8412724198492798189612) (lf 12953460881) (lf 12953460881)) (node (lf 121510330671253) (lf 1130525561656688652) (lf 121510330671253) (lf 121510330671253)) (node (lf 1941725) (lf 747687704002871332) (lf 1941725) (lf 1941725))) (node (node (lf 385055) (lf 14227767336) (lf 385055) (lf 385055)) (node (lf 17114325179) (lf 8265042167208377647162) (lf 17114325179) (lf 17114325179)) (node (lf 12913288357382577569822) (lf 1130525563401519142) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326241) (lf 108858631192646) (lf 3326241) (lf 3326241))) (node (node (lf 123708011454609) (lf 123158993305676) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907840311429) (lf 9150593976835685220424) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143297191) (lf 16845176912) (lf 131407143297191) (lf 131407143297191)) (lf 3424597)) (node (node (lf 102815948431523) (lf 1026932871938015272) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921925) (lf 9371972930014716657754) (lf 44535388921925) (lf 44535388921925)) (node (lf 958547) (lf 6272586616372495335436) (lf 958547) (lf 958547)) (lf 3383707))) (node (node (node (lf 10000375941) (lf 116553870114840) (lf 10000375941) (lf 10000375941)) (node (lf 12819308711) (lf 1116994970222805044) (lf 12819308711) (lf 12819308711)) (node (lf 66526426865689) (lf 1130507970409906202) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105599) (lf 792724799788285990) (lf 2105599) (lf 2105599))) (node (node (lf 5436219409) (lf 125355869110316) (lf 5436219409) (lf 5436219409)) (node (lf 106115557105825) (lf 8486484160886587736122) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332689952801) (lf 1130512369932877872) (lf 53332689952801) (lf 53332689952801)) (lf 3457325)) (node (node (lf 15235080355) (lf 14630600794) (lf 15235080355) (lf 15235080355)) (node (lf 127007486189767) (lf 954875278302806092) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282128667113555558440) (lf 6125057697579801018376) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3277151)) (node (node (lf 97318390292621) (lf 1035953265466703912) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062970472097464460) (lf 1117018059967381604) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056419) (lf 720657311219318804) (lf 2056419) (lf 2056419)) (lf 14630469643))) (node (node (node (lf 79791760605869319544422404) (lf 1035937872303685656) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11585104751532957843482) (lf 1035940071326974004) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122610379350171) (lf 1130514567882424352) (lf 122610379350171) (lf 122610379350171)) (node (lf 3416479) (lf 101166479114282) (lf 3416479) (lf 3416479))) (node (node (lf 1736853) (lf 17046683700) (lf 1736853) (lf 1736853)) (node (lf 14161584323) (lf 8412670166292385923136) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 138004682702958) (lf 7181492323) (lf 7181492323)) (lf 3522875)) (node (node (lf 125355869642914) (lf 17046683754) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933703852101) (lf 1035940071595622476) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742765) (lf 792708308187611144) (lf 7315742765) (lf 7315742765)) (lf 3441003)) (node (node (lf 3288719399) (lf 8043618180232095678508) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 1103489669972656136) (lf 16040714443) (lf 16040714443)) (node (lf 8523800679) (lf 7453223280784909303834) (lf 8523800679) (lf 8523800679)) (lf 139646432870411))) (node (node (node (lf 9887797121270329483274) (lf 1035951066443415576) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12953559213) (lf 1117015860944044084) (lf 12953559213) (lf 12953559213)) (node (lf 12839366271999406669900) (lf 1130514568150859812) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3244303) (lf 111063023288394) (lf 3244303) (lf 3244303))) (node (node (lf 14631256219) (lf 125357211287616) (lf 14631256219) (lf 14631256219)) (node (lf 97926681079912863791333380) (lf 8043735289215570313288) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 125909316706469) (lf 1130534361507938372) (lf 125909316706469) (lf 125909316706469)) (lf 3211591)) (node (node (lf 26940786663433) (lf 126450682724392) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 9150611997831264501844) (lf 1663051) (lf 1663051)) (node (lf 13503584176538181550126) (lf 5682263784414951669772) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3408249)) (node (node (lf 12819226791) (lf 918828889097732140) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 1130488178260787212) (lf 14698586323) (lf 14698586323)) (node (lf 2056411) (lf 738678306798600224) (lf 2056411) (lf 2056411)) (lf 1144039658134208523))))) (node (node (node (node (node (lf 286725) (lf 12482723864) (lf 286725) (lf 286725)) (node (lf 35737416605737) (lf 8412670155297269645356) (lf 35737416605737) (lf 35737416605737)) (node (lf 1744981) (lf 1130494775330652172) (lf 1744981) (lf 1744981)) (node (lf 2105595) (lf 101165807829024) (lf 2105595) (lf 2105595))) (node (node (lf 94567664820356) (lf 126450951569432) (lf 94567664820356) (lf 94567664820356)) (node (lf 69823350956063) (lf 1144039658134208564) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305037) (lf 137999715991588) (lf 15101305037) (lf 15101305037)) (node (lf 3227925) (lf 130854232637544) (lf 3227925) (lf 3227925))) (node (node (lf 6375612447) (lf 112163608428616) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289283) (lf 9150539933640156676168) (lf 117111747289283) (lf 117111747289283)) (node (lf 1099008066820014244) (lf 1130525565549002822) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3244363)) (node (node (lf 57727112224777) (lf 1144016568389681192) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291233317385855918090) (lf 1117009263874359380) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 17114718383) (lf 6493920523659648335884) (lf 17114718383) (lf 17114718383)) (lf 3539321))) (node (node (node (lf 2483101701) (lf 123151745089560) (lf 2483101701) (lf 2483101701)) (node (lf 3557187603) (lf 8486529189186280128556) (lf 3557187603) (lf 3557187603)) (node (lf 1098999269653250196) (lf 1103472078591655956) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69826438225983) (lf 792723700276658212) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 13825851536) (lf 868392) (lf 13825851536) (lf 13825851536)) (node (lf 35738356162593) (lf 9371846811632964010042) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862863) (lf 138001058709546) (lf 140202833862863) (lf 140202833862863)) (lf 3227943)) (node (node (lf 1335331) (lf 139651667968076) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 9371972920119112007752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1071983720075411622) (lf 1130534363252768862) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3227993)) (node (node (lf 102266259726498) (lf 1035944469373550632) (lf 102266259726498) (lf 102266259726498)) (node (lf 59928820162629) (lf 9372063002007264231514) (lf 59928820162629) (lf 59928820162629)) (node (lf 1007715) (lf 828755799320117260) (lf 1007715) (lf 1007715)) (lf 2684551179))) (node (node (node (lf 13221798021) (lf 7113965592) (lf 13221798021) (lf 13221798021)) (node (lf 1466535) (lf 918844280247222324) (lf 1466535) (lf 1466535)) (node (lf 12691792317210304249880) (lf 1130525562596212762) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17249018049) (lf 909828290939273254) (lf 17249018049) (lf 17249018049))) (node (node (lf 11879456905) (lf 12482723892) (lf 11879456905) (lf 11879456905)) (node (lf 9445602264933595545776) (lf 1035930175990972474) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123710025212065) (lf 138001461477438) (lf 123710025212065) (lf 123710025212065)) (lf 3309873)) (node (node (lf 55528894275619) (lf 15033253984) (lf 55528894275619) (lf 55528894275619)) (node (lf 1646665) (lf 8486484170782192386124) (lf 1646665) (lf 1646665)) (node (lf 61030211084331) (lf 8191093033839028895752) (lf 61030211084331) (lf 61030211084331)) (lf 3514795)) (node (node (lf 103915728511117) (lf 900814488306352172) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465223) (lf 137999045009434) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 765693306419363860) (lf 1728691) (lf 1728691)) (lf 868363))) (node (node (node (lf 109960827576452) (lf 1008918473160097816) (lf 109960827576452) (lf 109960827576452)) (node (lf 105015911276715) (lf 1035944469373550644) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956933029675162) (lf 87969185464352) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211529) (lf 104465953390654) (lf 3211529) (lf 3211529))) (node (node (lf 48929945329673) (lf 119859250413626) (lf 48929945329673) (lf 48929945329673)) (node (lf 14161633475) (lf 8412724209487914467392) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 138001460691006) (lf 15504007331) (lf 15504007331)) (lf 3408193)) (node (node (lf 10846892702916925472774) (lf 981879282806915112) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 57729259970569) (lf 8486484175180238897236) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941733) (lf 7305793433487435923464) (lf 1941733) (lf 1941733)) (lf 3211631)) (node (node (lf 7449468971) (lf 9150449846254446313516) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 137997836746760) (lf 53331750395977) (lf 53331750395977)) (node (lf 1693419988264583256) (lf 7231889373497756303386) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1144024264971190283)))) (node (node (node (node (lf 548875) (lf 14630469656) (lf 548875) (lf 548875)) (node (lf 11215908654132681310224) (lf 9371900847131911159852) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51132995510293) (lf 1130507969470382092) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105589) (lf 1071957877122252832) (lf 2105589) (lf 2105589))) (node (node (lf 112161729912964) (lf 139646433312792) (lf 112161729912964) (lf 112161729912964)) (node (lf 12953575611) (lf 139646433312820) (lf 12953575611) (lf 12953575611)) (node (lf 69825498701915) (lf 134702523793446) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195163) (lf 909834883848290372) (lf 3195163) (lf 3195163))) (node (node (lf 1318945) (lf 125357748158536) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 8486484168583169130568) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029942616103) (lf 138002265931850) (lf 61029942616103) (lf 61029942616103)) (lf 3178833)) (node (node (lf 58827831877675) (lf 1008916274136809512) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410282221763) (lf 8486511200076538052698) (lf 120410282221763) (lf 120410282221763)) (node (lf 17181819116) (lf 7305577262904345001996) (lf 17181819116) (lf 17181819116)) (lf 3391869))) (node (node (node (lf 4630618117) (lf 900814488306286616) (lf 4630618117) (lf 4630618117)) (node (lf 29140480991253) (lf 9150620983040286703660) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827015) (lf 1130491477735243802) (lf 1827015) (lf 1827015)) (node (lf 141304358887615) (lf 101166076461092) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 3288473613) (lf 102266124582956) (lf 3288473613) (lf 3288473613)) (node (lf 106115691421873) (lf 9150503897146556252218) (lf 106115691421873) (lf 106115691421873)) (node (lf 17114587343) (lf 1130514568553513002) (lf 17114587343) (lf 17114587343)) (lf 3408169)) (node (node (lf 2886000675) (lf 126458065109076) (lf 2886000675) (lf 2886000675)) (node (lf 12027628456416746422278) (lf 1117002666804592712) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500755017) (lf 666607518621007880) (lf 66527500755017) (lf 66527500755017)) (lf 3440987)) (node (node (lf 24741897609229) (lf 1008926169741606952) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 1035951066711900256) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 891813890684928012) (lf 811059) (lf 811059)) (lf 11543085067))) (node (node (node (lf 581639) (lf 102261695397912) (lf 581639) (lf 581639)) (node (lf 16644571321) (lf 1026930672914726964) (lf 16644571321) (lf 16644571321)) (node (lf 52233044189211) (lf 1130494776672829472) (lf 52233044189211) (lf 52233044189211)) (node (lf 3187075) (lf 101166210678822) (lf 3187075) (lf 3187075))) (node (node (lf 46732801122323) (lf 14227767348) (lf 46732801122323) (lf 46732801122323)) (node (lf 9445602263833815416992) (lf 7822320312737077985344) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1153045214564941984) (lf 16443179088) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3424565)) (node (node (lf 55528894341157) (lf 15301689444) (lf 55528894341157) (lf 55528894341157)) (node (lf 40136939708425) (lf 8412724216084984234060) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261609034) (lf 747672310303211528) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3457381)) (node (node (lf 8707709976289488486564) (lf 1008900880973856812) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989323) (lf 1103472077786349576) (lf 6375989323) (lf 6375989323)) (node (lf 958549) (lf 101165002719252) (lf 958549) (lf 958549)) (lf 123151745089543))) (node (node (node (lf 221195) (lf 1035944469373550616) (lf 221195) (lf 221195)) (node (lf 9224227824150620029098) (lf 1008926169741606964) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810525) (lf 1130496975964553252) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 107764488208452) (lf 3178765) (lf 3178765))) (node (node (lf 50031738707987) (lf 136351925076026) (lf 50031738707987) (lf 50031738707987)) (node (lf 55530236715075) (lf 8043699260418551283784) (lf 55530236715075) (lf 55530236715075)) (node (lf 57731139018789) (lf 1130512371275055172) (lf 57731139018789) (lf 57731139018789)) (lf 3547567)) (node (node (lf 10847144907794593103878) (lf 1116987273641295912) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745161) (lf 8412724220483030745172) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676909) (lf 891787498379329544) (lf 15906676909) (lf 15906676909)) (lf 3482023)) (node (node (lf 11879702699) (lf 900814490588217388) (lf 11879702699) (lf 11879702699)) (node (lf 12396644407632502292496) (lf 137997836943368) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712106168) (lf 7453277323980437848090) (lf 16712106168) (lf 16712106168)) (lf 1144030862041055243)))) (node (node (node (node (lf 77978150488493595035746308) (lf 868376) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106114751766673) (lf 981879283881033772) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762974726246480931749908) (lf 134699570298892) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007277) (lf 6494001601647080685604) (lf 2007277) (lf 2007277))) (node (node (lf 253963) (lf 12885426216) (lf 253963) (lf 253963)) (node (lf 17114341567) (lf 7527172404258653405242) (lf 17114341567) (lf 17114341567)) (node (lf 12913153249393756454942) (lf 1130512369261789222) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211553) (lf 999906876395864132) (lf 3211553) (lf 3211553))) (node (node (lf 10625756950164884619280) (lf 139651399532616) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125907571875973) (lf 8412724213885960978504) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526599) (lf 16442392656) (lf 131407143526599) (lf 131407143526599)) (lf 3293521)) (node (node (lf 90068884532267570048622602) (lf 1144024264971190312) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119860459299010) (lf 8486529214475047567450) (lf 119860459299010) (lf 119860459299010)) (node (lf 17181819056) (lf 8191020978444014092300) (lf 17181819056) (lf 17181819056)) (lf 3506557))) (node (node (node (lf 10000343173) (lf 94565113888792) (lf 10000343173) (lf 10000343173)) (node (lf 1387172460461588500) (lf 981886979388424244) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332287332377) (lf 1130496975293464602) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153061709118423230) (lf 999889284209819684) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 5435957257) (lf 116559775957036) (lf 5435957257) (lf 5435957257)) (node (lf 141300197744817) (lf 9371900854828492554298) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332690051105) (lf 138000118644778) (lf 53332690051105) (lf 53332690051105)) (lf 3309867)) (node (node (lf 15235063971) (lf 123159932829786) (lf 15235063971) (lf 15235063971)) (node (lf 12027736546106338197510) (lf 8265096220299510841420) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500738601) (lf 7305631303900850290696) (lf 66527500738601) (lf 66527500738601)) (lf 3162463)) (node (node (lf 11068532859376786243596) (lf 1035951066443415592) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1062970472097464516) (lf 1144037459111002208) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2007267) (lf 909804097522712588) (lf 2007267) (lf 2007267)) (lf 14227767303))) (node (node (node (lf 79790579942186610048679940) (lf 954873077803057176) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 32439015923739) (lf 981896874993221684) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961242) (lf 1130507970812559392) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3318163) (lf 999890383721447462) (lf 3318163) (lf 3318163))) (node (node (lf 83418980840614172431630340) (lf 15435874356) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 5033746499) (lf 9150503900445091135552) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 138003608961118) (lf 6913040483) (lf 6913040483)) (lf 3359035)) (node (node (lf 125905692565667) (lf 136354877866086) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745223) (lf 1026932872340865100) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941613) (lf 828755799051681800) (lf 1941613) (lf 1941613)) (lf 3342697)) (node (node (lf 8707709976289488437388) (lf 1116987273641361452) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449862223) (lf 134702523547656) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 909808494495481876) (lf 2007253) (lf 2007253)) (lf 102258474123275))) (node (node (node (lf 9887652990688889487364) (lf 1026940568519524376) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9224227823600260169882) (lf 1144034160575987764) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321749) (lf 1103490771363348516) (lf 6510321749) (lf 6510321749)) (node (lf 3326221) (lf 108864000032838) (lf 3326221) (lf 3326221))) (node (node (lf 85232590957989897410068490) (lf 116561118134336) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042054213) (lf 918844282260521032) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678058756990325784612) (lf 138001863344196) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3293509)) (node (node (lf 26940786663461) (lf 119852807651368) (lf 26940786663461) (lf 26940786663461)) (node (lf 110514207752328) (lf 9371954912317672259668) (lf 110514207752328) (lf 110514207752328)) (node (lf 69826438324271) (lf 74773770665992) (lf 69826438324271) (lf 69826438324271)) (lf 3506547)) (node (node (lf 11745452199) (lf 8043699245025388494892) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 666609718919331852) (lf 6107603027) (lf 6107603027)) (node (lf 1007707) (lf 7453376403172240179226) (lf 1007707) (lf 1007707)) (lf 123152416636939)))) (node (node (node (node (lf 13020446852) (lf 3489988632) (lf 13020446852) (lf 13020446852)) (node (lf 864788446912544912) (lf 8486511174787770613804) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1098999269653364932) (lf 137998105378828) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1941693) (lf 8191102056431446442020) (lf 1941693) (lf 1941693))) (node (node (lf 81605370723245044590002182) (lf 14630469672) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 140200551866543) (lf 8412616119798322495546) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101321435) (lf 134701315325990) (lf 15101321435) (lf 15101321435)) (node (lf 3195173) (lf 6980042832) (lf 3195173) (lf 3195173))) (node (node (lf 12886220944) (lf 125358016593996) (lf 12886220944) (lf 12886220944)) (node (lf 125908377182341) (lf 9371954905720602493000) (lf 125908377182341) (lf 125908377182341)) (node (lf 130857387704518) (lf 138004682096720) (lf 130857387704518) (lf 130857387704518)) (lf 3490133)) (node (node (lf 837765199746654370) (lf 112157300195368) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 44535388921869) (lf 1035947768177016922) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007735) (lf 7453178237092054122508) (lf 1007735) (lf 1007735)) (lf 3408255))) (node (node (node (lf 11074117765) (lf 119852807651352) (lf 11074117765) (lf 11074117765)) (node (lf 1564857) (lf 1144016568389681204) (lf 1564857) (lf 1564857)) (node (lf 66526963769417) (lf 1130511268944838682) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249067233) (lf 792724800862027814) (lf 17249067233) (lf 17249067233))) (node (node (lf 9731940489) (lf 126455380754476) (lf 9731940489) (lf 9731940489)) (node (lf 106115288670369) (lf 981886980462428218) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332287299617) (lf 1130514568956166192) (lf 53332287299617) (lf 53332287299617)) (lf 3522861)) (node (node (lf 12013887651) (lf 136354072559706) (lf 12013887651) (lf 12013887651)) (node (lf 15503794375) (lf 9150539935839179931724) (lf 15503794375) (lf 15503794375)) (node (lf 13282196222757367775272) (lf 6493992579054663139336) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3318163)) (node (node (lf 103915460059301) (lf 1117018059967332392) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854107422429315212) (lf 1144039658134257764) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056403) (lf 738671708655091732) (lf 2056403) (lf 2056403)) (lf 15033171975))) (node (node (node (lf 79791760605869320014209030) (lf 109958276907032) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11585104749883086422042) (lf 112157300195380) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610245066955) (lf 134700912476192) (lf 122610245066955) (lf 122610245066955)) (node (lf 3449251) (lf 909820590197129258) (lf 3449251) (lf 3449251))) (node (node (lf 14228299908) (lf 105565599039546) (lf 14228299908) (lf 14228299908)) (node (lf 15235326147) (lf 8486457142587358347328) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 1130511271360757822) (lf 15504023779) (lf 15504023779)) (lf 3162431)) (node (node (lf 1026915284114751620) (lf 139654620758136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874309) (lf 1117004865827848268) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693645) (lf 882806691161735176) (lf 7315693645) (lf 7315693645)) (lf 3457387)) (node (node (lf 4228259887) (lf 837764095804915756) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 1103490769484300296) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 6272640667264605274138) (lf 2039929) (lf 2039929)) (lf 1026922976333217803))) (node (node (node (lf 95117487743109) (lf 1117015860944044056) (lf 95117487743109) (lf 95117487743109)) (node (lf 105565801365676) (lf 1144037459110920244) (lf 105565801365676) (lf 105565801365676)) (node (lf 15101305051) (lf 134701180911652) (lf 15101305051) (lf 15101305051)) (node (lf 3260687) (lf 12348751952) (lf 3260687) (lf 3260687))) (node (node (lf 14631256219) (lf 126456722931776) (lf 14631256219) (lf 14631256219)) (node (lf 97926681115943860034904068) (lf 8265096218100487585864) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1099008066820260036) (lf 1130514570432561222) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3227975)) (node (node (lf 57727649128487) (lf 136347495333928) (lf 57727649128487) (lf 57727649128487)) (node (lf 58829979623499) (lf 9371972926716181774420) (lf 58829979623499) (lf 58829979623499)) (node (lf 17114718439) (lf 5903624713299868942348) (lf 17114718439) (lf 17114718439)) (lf 3424633)) (node (node (lf 16040452263) (lf 9150503889449974857772) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 1103469879031496716) (lf 14295916739) (lf 14295916739)) (node (lf 2056379) (lf 828753601639006240) (lf 2056379) (lf 2056379)) (lf 139646433312779))))) (node (node (node (node (node (lf 548869) (lf 13422362648) (lf 548869) (lf 548869)) (node (lf 91880723694654925561987088) (lf 8486457131592242069548) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48933972369429) (lf 1130496974353940492) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056429) (lf 101165807894560) (lf 2056429) (lf 2056429))) (node (node (lf 112159850864772) (lf 1117019159478976536) (lf 112159850864772) (lf 112159850864772)) (node (lf 69823216705583) (lf 1117019159478976564) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832804045) (lf 1103512761596231716) (lf 14832804045) (lf 14832804045)) (node (lf 3277077) (lf 891820483728162884) (lf 3277077) (lf 3277077))) (node (node (lf 4228112411) (lf 116561655005256) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 9371900862525073948744) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 134703462809670) (lf 1892455) (lf 1892455)) (lf 3293515)) (node (node (lf 57727649128457) (lf 1116998268757737512) (lf 57727649128457) (lf 57727649128457)) (node (lf 99740291233317385788735498) (lf 1144030862041235540) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203773452495) (lf 828743704692031500) (lf 140203773452495) (lf 140203773452495)) (lf 3187075))) (node (node (node (lf 4630585349) (lf 125351036780568) (lf 4630585349) (lf 4630585349)) (node (lf 1532083) (lf 1026915280154820652) (lf 1532083) (lf 1532083)) (node (lf 14967005383) (lf 738671711003901972) (lf 14967005383) (lf 14967005383)) (node (lf 14093884496544902529118) (lf 792723701350400036) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1187857) (lf 16643981352) (lf 1187857) (lf 1187857)) (node (lf 175926223028272) (lf 8043699252721969889338) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070927) (lf 1130507971483648042) (lf 14967070927) (lf 14967070927)) (lf 3260711)) (node (node (lf 2617548835) (lf 119860995244116) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 1035937872572366920) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500755045) (lf 5460866824533992112136) (lf 66527500755045) (lf 66527500755045)) (lf 3277145)) (node (node (lf 1417261) (lf 116555346772008) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 8486529217773582450784) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007699) (lf 765688908372852748) (lf 1007699) (lf 1007699)) (lf 139646432641035))) (node (node (node (lf 7231862348606289805445) (lf 136347495333912) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1564839) (lf 954873077803057204) (lf 1564839) (lf 1564839)) (node (lf 12691900403601361141784) (lf 137999044902938) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 2105569) (lf 101166210482214) (lf 2105569) (lf 2105569))) (node (node (lf 11879587985) (lf 12885426228) (lf 11879587985) (lf 11879587985)) (node (lf 9445602264933595545760) (lf 1116994970223198266) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 140752589668572) (lf 134703329247300) (lf 140752589668572) (lf 140752589668572)) (lf 3326257)) (node (node (lf 29140078370853) (lf 136354475212896) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453701) (lf 981896876067078220) (lf 44535120453701) (lf 44535120453701)) (node (lf 59930565173291) (lf 738665112659066888) (lf 59930565173291) (lf 59930565173291)) (lf 3375461)) (node (node (lf 103915460010125) (lf 918828887084269612) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376005711) (lf 1130480481410842632) (lf 6376005711) (lf 6376005711)) (node (lf 1126034062429536434) (lf 765693307493105684) (lf 1126034062429536434) (lf 1126034062429536434)) (lf 16643981323))) (node (node (node (lf 13422895236) (lf 1117004865827602456) (lf 13422895236) (lf 13422895236)) (node (lf 105015911276699) (lf 116555346772020) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029609626) (lf 137999447556128) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227913) (lf 104465953521726) (lf 3227913) (lf 3227913))) (node (node (lf 48930482233353) (lf 123157785346106) (lf 48930482233353) (lf 48930482233353)) (node (lf 15235375299) (lf 8486511185782886891584) (lf 15235375299) (lf 15235375299)) (node (lf 1035953273856082082) (lf 1130525565012131902) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3440961)) (node (node (lf 88859811084653856798556166) (lf 1008900880973791272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333810761) (lf 981901274113589332) (lf 57730333810761) (lf 57730333810761)) (node (lf 1941709) (lf 882780299124572168) (lf 1941709) (lf 1941709)) (lf 3285391)) (node (node (lf 4228243495) (lf 7527172396562072010796) (lf 4228243495) (lf 4228243495)) (node (lf 53331750363153) (lf 137997836812296) (lf 53331750363153) (lf 53331750363153)) (node (lf 1693419988130267224) (lf 7305676349792728727578) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 1026932871938015243)))) (node (node (node (node (lf 286739) (lf 15033171992) (lf 286739) (lf 286739)) (node (lf 106114751783085) (lf 8265123224305089069100) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762974726248130400632900) (lf 1103489670241091596) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105581) (lf 891800692518862880) (lf 2105581) (lf 2105581))) (node (node (lf 139275) (lf 11543085096) (lf 139275) (lf 139275)) (node (lf 106115691405487) (lf 1144050653250650164) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825498701903) (lf 138001058676774) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277083) (lf 107758045757508) (lf 3277083) (lf 3277083))) (node (node (lf 53330676293663) (lf 126457259802696) (lf 53330676293663) (lf 53330676293663)) (node (lf 112713432342661) (lf 981894677043822664) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731273252903) (lf 1130525565817438282) (lf 57731273252903) (lf 57731273252903)) (lf 3211601)) (node (node (lf 58827831894059) (lf 1026930672914726952) (lf 58827831894059) (lf 58827831894059)) (node (lf 981897982156300482) (lf 1008926170412744794) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 140753462198448) (lf 7453151215494289850380) (lf 140753462198448) (lf 140753462198448)) (lf 3416479))) (node (node (node (lf 4630683653) (lf 954857684640038936) (lf 4630683653) (lf 4630683653)) (node (lf 1387172460461703204) (lf 9371981911925203976236) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14899888326) (lf 1130493676758532122) (lf 14899888326) (lf 14899888326)) (node (lf 140203773386943) (lf 882795693897973796) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5435957261) (lf 105564659515436) (lf 5435957261) (lf 5435957261)) (node (lf 106115691389105) (lf 8265096210403906191418) (lf 106115691389105) (lf 106115691389105)) (node (lf 1144037465621479630) (lf 138000118448170) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3522857)) (node (node (lf 11208532131) (lf 14227947604) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 1144024264971468872) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500754985) (lf 6051252706886319079432) (lf 66527500754985) (lf 66527500754985)) (lf 3473755)) (node (node (lf 26941055082509) (lf 1026940568519524392) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849485) (lf 9150621011627589025888) (lf 121509793849485) (lf 121509793849485)) (node (lf 679987) (lf 909828289194442764) (lf 679987) (lf 679987)) (lf 425995))) (node (node (node (lf 1122313) (lf 900825483422728216) (lf 1122313) (lf 1122313)) (node (lf 1531963) (lf 1035937872303685684) (lf 1531963) (lf 1531963)) (node (lf 52232909905947) (lf 1130496975696117792) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195139) (lf 1071957877524906022) (lf 3195139) (lf 3195139))) (node (node (lf 46732801155093) (lf 14630469684) (lf 46732801155093) (lf 46732801155093)) (node (lf 1597507) (lf 9150485886046581620800) (lf 1597507) (lf 1597507)) (node (lf 140752589668512) (lf 16845832272) (lf 140752589668512) (lf 140752589668512)) (lf 3473717)) (node (node (lf 55528894275589) (lf 136354743648356) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933703852103) (lf 1008918473831350348) (lf 48933703852103) (lf 48933703852103)) (node (lf 109412288176133265261609002) (lf 747672310840082440) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3539301)) (node (node (lf 8707655931444491223180) (lf 1026915279751774252) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731147) (lf 1130493675550572552) (lf 7449731147) (lf 7449731147)) (node (lf 958517) (lf 891794095985967124) (lf 958517) (lf 958517)) (lf 139646432772107))) (node (node (node (lf 352267) (lf 116555346771992) (lf 352267) (lf 352267)) (node (lf 9224227824150620029082) (lf 1026940568519524404) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321755) (lf 134702523777060) (lf 6510321755) (lf 6510321755)) (node (lf 3195149) (lf 107764488273988) (lf 3195149) (lf 3195149))) (node (node (lf 10404224882845061103626) (lf 139650460008506) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 55530505150531) (lf 8265060189303468556360) (lf 55530505150531) (lf 55530505150531)) (node (lf 59930162274341) (lf 134703328395332) (lf 59930162274341) (lf 59930162274341)) (lf 3195205)) (node (node (lf 15503515811) (lf 1144008871808172072) (lf 15503515811) (lf 15503515811)) (node (lf 110514274869385) (lf 8486511196778003169364) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906480301) (lf 891787498916200456) (lf 15906480301) (lf 15906480301)) (lf 3359091)) (node (node (lf 11879702695) (lf 9150485875051465343020) (lf 11879702695) (lf 11879702695)) (node (lf 12396644407632502259728) (lf 1130534357481406472) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140754200461496) (lf 101165405241370) (lf 140754200461496) (lf 140754200461496)) (lf 1026940568519524363)))) (node (node (node (node (lf 1335429) (lf 16643981336) (lf 1335429) (lf 1335429)) (node (lf 12953460909) (lf 9150566939844758159404) (lf 12953460909) (lf 12953460909)) (node (lf 102762974726248130400518164) (lf 137998105182220) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007261) (lf 828753601907441700) (lf 2007261) (lf 2007261))) (node (node (lf 385035) (lf 13422362664) (lf 385035) (lf 385035)) (node (lf 140200686117039) (lf 7822320309438543102010) (lf 140200686117039) (lf 140200686117039)) (node (lf 105785658228184424664121374) (lf 1130514568285077542) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244321) (lf 108857557385286) (lf 3244321) (lf 3244321))) (node (node (lf 10625756967207516225552) (lf 116561923440716) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125908377247941) (lf 8486511190180933402696) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143526567) (lf 138003608223824) (lf 131407143526567) (lf 131407143526567)) (lf 3342673)) (node (node (lf 90068884532267569981440010) (lf 954875276826345512) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119860593516738) (lf 1026940568922259546) (lf 119860593516738) (lf 119860593516738)) (node (lf 17181802672) (lf 666609717644263436) (lf 17181802672) (lf 17181802672)) (lf 3539325))) (node (node (node (lf 11074084997) (lf 102258474123288) (lf 11074084997) (lf 11074084997)) (node (lf 12416606375) (lf 1008908577555300404) (lf 12416606375) (lf 12416606375)) (node (lf 66526426865737) (lf 1130500273828397082) (lf 66526426865737) (lf 66526426865737)) (node (lf 1148555359906676926) (lf 828755801064947750) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 3288604689) (lf 119858310889516) (lf 3288604689) (lf 3288604689)) (node (lf 106115557171377) (lf 8265123232001670463546) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332690018385) (lf 1130534359763107882) (lf 53332690018385) (lf 53332690018385)) (lf 3375405)) (node (node (lf 11476983971) (lf 125358956118106) (lf 11476983971) (lf 11476983971)) (node (lf 13490512067) (lf 8412670172889455689804) (lf 13490512067) (lf 13490512067)) (node (lf 57731139051561) (lf 720650712538939400) (lf 57731139051561) (lf 57731139051561)) (lf 3211615)) (node (node (lf 97318390292645) (lf 1117015860944044072) (lf 97318390292645) (lf 97318390292645)) (node (lf 990904631520952460) (lf 9150621013826612281444) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007251) (lf 76972793987084) (lf 2007251) (lf 2007251)) (lf 14227767307))) (node (node (node (lf 79791760533807327459983364) (lf 1008916274136809496) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11585104751532957909034) (lf 1008918473160097844) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825608357357895706) (lf 1103489671583268896) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326211) (lf 792726998811541546) (lf 3326211) (lf 3326211))) (node (node (lf 1220740) (lf 868404) (lf 1220740) (lf 1220740)) (node (lf 13356277955) (lf 8043735284817523802176) (lf 13356277955) (lf 13356277955)) (node (lf 7181475939) (lf 16443179112) (lf 7181475939) (lf 7181475939)) (lf 3391803)) (node (node (lf 125905692565637) (lf 139653412798566) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964745) (lf 9150611993433217990732) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742821) (lf 828759097586614280) (lf 7315742821) (lf 7315742821)) (lf 3359083)) (node (node (lf 1433647) (lf 1144008871808237612) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 138001058430984) (lf 13893198023) (lf 13893198023)) (node (lf 8523817079) (lf 81370840432660) (lf 8523817079) (lf 8523817079)) (lf 119852807651339))) (node (node (node (lf 9887797105876965343236) (lf 1144034160575987736) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12953559227) (lf 1026943867054456884) (lf 12953559227) (lf 12953559227)) (node (lf 6510321741) (lf 1130512369127571492) (lf 6510321741) (lf 6510321741)) (node (lf 3162383) (lf 1071965575314260038) (lf 3162383) (lf 3162383))) (node (node (lf 1523867) (lf 119859653066816) (lf 1523867) (lf 1523867)) (node (lf 55531042086981) (lf 9150503904843137646664) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076771388835266596) (lf 1130525565414785092) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342661)) (node (node (lf 22542605918217) (lf 123151745187880) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490503816) (lf 8486529211176512684116) (lf 13490503816) (lf 13490503816)) (node (lf 69826438291503) (lf 74773770731528) (lf 69826438291503) (lf 69826438291503)) (lf 3252619)) (node (node (lf 12819226795) (lf 8265060173910305767468) (lf 12819226795) (lf 12819226795)) (node (lf 6107586579) (lf 1130484879725854732) (lf 6107586579) (lf 6107586579)) (node (lf 1007675) (lf 6125057710773940551712) (lf 1007675) (lf 1007675)) (lf 1144037459110920203)))) (node (node (node (node (lf 1089541) (lf 105557411561496) (lf 1089541) (lf 1089541)) (node (lf 1466419) (lf 1008900881645305900) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364884) (lf 1103512759985618956) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1810621) (lf 747687705076613156) (lf 1810621) (lf 1810621))) (node (node (lf 1433745) (lf 15033172008) (lf 1433745) (lf 1433745)) (node (lf 17114325167) (lf 8486403096093294919738) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862875) (lf 137999850209318) (lf 140202833862875) (lf 140202833862875)) (lf 3227941)) (node (node (lf 15033704592) (lf 126457528238156) (lf 15033704592) (lf 15033704592)) (node (lf 8412670172896167502018) (lf 8486529204579442917448) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130857387704486) (lf 138003608223832) (lf 130857387704486) (lf 130857387704486)) (lf 3539285)) (node (node (lf 95669055742114) (lf 1117004865827602472) (lf 95669055742114) (lf 95669055742114)) (node (lf 51132458688581) (lf 9150621008329054142554) (lf 51132458688581) (lf 51132458688581)) (node (lf 974947) (lf 828750301761896460) (lf 974947) (lf 974947)) (lf 3441023))) (node (node (node (lf 13221601413) (lf 123151745187864) (lf 13221601413) (lf 13221601413)) (node (lf 1515687) (lf 954868679756480564) (lf 1515687) (lf 1515687)) (node (lf 53332287234073) (lf 1130512368456482842) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249067201) (lf 855785095410728998) (lf 17249067201) (lf 17249067201))) (node (node (lf 10805715085) (lf 11543593004) (lf 10805715085) (lf 10805715085)) (node (lf 141300197695665) (lf 9371927876426256826426) (lf 141300197695665) (lf 141300197695665)) (node (lf 12986944728738600517712) (lf 138000521101360) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178801)) (node (node (lf 15235113123) (lf 139652607492186) (lf 15235113123) (lf 15235113123)) (node (lf 15503777987) (lf 9371900864724097204300) (lf 15503777987) (lf 15503777987)) (node (lf 13282196222757233557544) (lf 828752500516749320) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3408225)) (node (node (lf 95119232770189) (lf 1144039658134208552) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097415308) (lf 1117019159479009382) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056371) (lf 738671709728833556) (lf 2056371) (lf 2056371)) (lf 15301640203))) (node (node (node (lf 110510650499205) (lf 1117002666804314136) (lf 110510650499205) (lf 110510650499205)) (node (lf 105016045559979) (lf 1117004865827602484) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245066907) (lf 137999447359520) (lf 122610245066907) (lf 122610245066907)) (node (lf 3514795) (lf 93465468403754) (lf 3514795) (lf 3514795))) (node (node (lf 14228299908) (lf 109963645616186) (lf 14228299908) (lf 14228299908)) (node (lf 13624729795) (lf 9371900858127027437632) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 1130512370872401982) (lf 15369789635) (lf 15369789635)) (lf 3244351)) (node (node (lf 125355399856260) (lf 94561490010152) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120437257) (lf 1144026463994724428) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693613) (lf 891813890416492552) (lf 7315693613) (lf 7315693613)) (lf 3539307)) (node (node (lf 7449485359) (lf 9150422824656682041388) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 1130512367248523272) (lf 16040714439) (lf 16040714439)) (node (lf 66528440295513) (lf 828753601236353050) (lf 66528440295513) (lf 66528440295513)) (lf 102261695397895))) (node (node (node (lf 112709673787525) (lf 1144037459110920216) (lf 112709673787525) (lf 112709673787525)) (node (lf 1564735) (lf 1035953265466703924) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 1103503965503078436) (lf 14832853205) (lf 14832853205)) (node (lf 3293455) (lf 12348883024) (lf 3293455) (lf 3293455))) (node (node (lf 14631256219) (lf 12885770304) (lf 14631256219) (lf 14631256219)) (node (lf 112713432342723) (lf 8412670170690432434248) (lf 112713432342723) (lf 112713432342723)) (node (lf 1099008066820260004) (lf 134703462613062) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3293511)) (node (node (lf 57727112241161) (lf 139646432870440) (lf 57727112241161) (lf 57727112241161)) (node (lf 58829979607107) (lf 1035944469642133588) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040911055) (lf 6051198665889813790732) (lf 16040911055) (lf 16040911055)) (lf 3449251)) (node (node (lf 16040583343) (lf 9371864818334892130348) (lf 16040583343) (lf 16040583343)) (node (lf 1794259) (lf 1130491476795719692) (lf 1794259) (lf 1794259)) (node (lf 1007725) (lf 747685506053357600) (lf 1007725) (lf 1007725)) (lf 327704))))) (node (node (node (node (node (lf 155655) (lf 13690830872) (lf 155655) (lf 155655)) (node (lf 11215841098488869093392) (lf 954857686116761644) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51133264076821) (lf 134702523580428) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056413) (lf 999900283084193824) (lf 2056413) (lf 2056413))) (node (node (lf 918828891648401540) (lf 1144040757645852696) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11732417495893935505438) (lf 1144040757645852724) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1008927827197329612) (lf 1130534359360454692) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3326229) (lf 891820484265033796) (lf 3326229) (lf 3326229))) (node (node (lf 6375596059) (lf 119860189937736) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 8265123239698251857992) (lf 125908377182403) (lf 125908377182403)) (node (lf 65428391796839) (lf 138001997692998) (lf 65428391796839) (lf 65428391796839)) (lf 3342667)) (node (node (lf 10920940892388331913224) (lf 918844280247222312) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 113813212455107) (lf 9372062998708729348180) (lf 113813212455107) (lf 113813212455107)) (node (lf 140203773452463) (lf 7010429357724455305228) (lf 140203773452463) (lf 140203773452463)) (lf 3219847))) (node (node (node (lf 1409392645) (lf 126450682626072) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 9150611975841031946284) (lf 1466531) (lf 1466531)) (node (lf 1827027) (lf 134702523645972) (lf 1827027) (lf 1827027)) (node (lf 14093884496544902529086) (lf 101166076264484) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1140957193) (lf 17046683688) (lf 1140957193) (lf 1140957193)) (node (lf 175926223028256) (lf 8265060181606887161914) (lf 175926223028256) (lf 175926223028256)) (node (lf 17114587355) (lf 1130511270018580522) (lf 17114587355) (lf 17114587355)) (lf 3309863)) (node (node (lf 2885984291) (lf 123159530176596) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167501956) (lf 9150620998433449492552) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731273498697) (lf 828739306377019400) (lf 57731273498697) (lf 57731273498697)) (lf 3359067)) (node (node (lf 26941055131685) (lf 1117009263874179112) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947140) (lf 9150612004428334268512) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1007667) (lf 792710506137124876) (lf 1007667) (lf 1007667)) (lf 327687))) (node (node (node (lf 73735) (lf 139646432870424) (lf 73735) (lf 73735)) (node (lf 104465954128038) (lf 981894675969933364) (lf 104465954128038) (lf 104465954128038)) (node (lf 12691900407449987383320) (lf 1130534358689366042) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2105537) (lf 101166210547750) (lf 2105537) (lf 2105537))) (node (node (lf 1812111379) (lf 13422362676) (lf 1812111379) (lf 1812111379)) (node (lf 9445602264933595480224) (lf 1144016568390074426) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123709958095008) (lf 138001998348358) (lf 123709958095008) (lf 123709958095008)) (lf 3375413)) (node (node (lf 55528357437477) (lf 139653010145376) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166964805) (lf 9150566957436944203852) (lf 48933166964805) (lf 48933166964805)) (node (lf 59930564976683) (lf 6494001586253917896712) (lf 59930564976683) (lf 59930564976683)) (lf 3391845)) (node (node (lf 130303739076749) (lf 954857684640104492) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747535) (lf 1130488177992351752) (lf 7449747535) (lf 7449747535)) (node (lf 991349) (lf 792714904183635988) (lf 991349) (lf 991349)) (lf 17046683659))) (node (node (node (lf 13422952585) (lf 1008922871206674456) (lf 13422952585) (lf 13422952585)) (node (lf 105015911211163) (lf 1117009263874179124) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224362949183415074970) (lf 1130534359092019232) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260681) (lf 891820490707484740) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 125356808634426) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 9150593972437638709312) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 138001460822078) (lf 1876069) (lf 1876069)) (lf 3506497)) (node (node (lf 10847144904496058220550) (lf 1026915279751708712) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 48933703852041) (lf 9150566961834990714964) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941677) (lf 882780299661443080) (lf 1941677) (lf 1941677)) (lf 3309935)) (node (node (lf 7449468967) (lf 7822320301741961707564) (lf 7449468967) (lf 7449468967)) (node (lf 101553310987325458780586000) (lf 1130525561388253192) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17181909236) (lf 7453250302382673575962) (lf 17181909236) (lf 17181909236)) (lf 1026937269984591883)))) (node (node (node (node (lf 548883) (lf 15301640216) (lf 548883) (lf 548883)) (node (lf 11879702701) (lf 8412697176895033917484) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726248130400632852) (lf 1130512367516958732) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105565) (lf 891800694129475616) (lf 2105565) (lf 2105565))) (node (node (lf 253969) (lf 426024) (lf 253969) (lf 253969)) (node (lf 140200686117051) (lf 7379562422871689527354) (lf 140200686117051) (lf 140200686117051)) (node (lf 69825498701855) (lf 1130507971215212582) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293467) (lf 107759119499332) (lf 3293467) (lf 3293467))) (node (node (lf 53330676293657) (lf 13422641224) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377215173) (lf 9150566955237920948296) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029808136231) (lf 138002266128458) (lf 61029808136231) (lf 61029808136231)) (lf 3244369)) (node (node (lf 90067113590792198824411146) (lf 1035937872303685672) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 113263389532354) (lf 9150593986731289870426) (lf 113263389532354) (lf 113263389532354)) (node (lf 15973843120) (lf 666609716033650700) (lf 15973843120) (lf 15973843120)) (lf 3441021))) (node (node (node (lf 4630814725) (lf 1026915279751708696) (lf 4630814725) (lf 4630814725)) (node (lf 1387172460461703188) (lf 1116987273641803820) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332287332425) (lf 1130494776270176282) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153061709118554334) (lf 90166933454884) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 2214731785) (lf 109962706092076) (lf 2214731785) (lf 2214731785)) (node (lf 106115691389089) (lf 8486457139288823463994) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843297) (lf 138000118513706) (lf 1843297) (lf 1843297)) (lf 3195179)) (node (node (lf 11476967587) (lf 136353669906516) (lf 11476967587) (lf 11476967587)) (node (lf 12027736542807803314182) (lf 9372062992111659581512) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 57731273269289) (lf 6125039683181291503624) (lf 57731273269289) (lf 57731273269289)) (lf 3490139)) (node (node (lf 11068532859376786292772) (lf 1144034160575987752) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121509793800333) (lf 9371981940512506298464) (lf 121509793800333) (lf 121509793800333)) (node (lf 111830139851395718072385586) (lf 101164465651724) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 12482723851))) (node (node (node (lf 40134926016521) (lf 954868679756480536) (lf 40134926016521) (lf 40134926016521)) (node (lf 34638576115739) (lf 1117002666804314164) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909840411) (lf 134702523744288) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 91266445082662) (lf 3227907) (lf 3227907))) (node (node (lf 46732801122309) (lf 15033172020) (lf 46732801122309) (lf 46732801122309)) (node (lf 4765294659) (lf 9371846814931498893376) (lf 4765294659) (lf 4765294659)) (node (lf 140752589652128) (lf 16443179096) (lf 140752589652128) (lf 140752589652128)) (lf 3506485)) (node (node (lf 88255274378863047984037892) (lf 139653278580836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874311) (lf 9150593979034708475980) (lf 57729796874311) (lf 57729796874311)) (node (lf 109412288167125515646877738) (lf 8191102041038283653128) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3457383)) (node (node (lf 8707709976289488486540) (lf 1035922479140732972) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989319) (lf 1130496974085505032) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 891794097059708948) (lf 2040053) (lf 2040053)) (lf 1026915279751708683))) (node (node (node (lf 614411) (lf 1117009263874179096) (lf 614411) (lf 614411)) (node (lf 9224227824150619963546) (lf 1035947767908483124) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241869909) (lf 1130507971080994852) (lf 6241869909) (lf 6241869909)) (node (lf 3244301) (lf 107764488405060) (lf 3244301) (lf 3244301))) (node (node (lf 10404368998033136959498) (lf 109964048269376) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 46734412161093) (lf 8412634141893413404744) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304280644) (lf 138001863278660) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227973)) (node (node (lf 15503581351) (lf 109955995041832) (lf 15503581351) (lf 15503581351)) (node (lf 13490503876) (lf 1008922871877861460) (lf 13490503876) (lf 13490503876)) (node (lf 1957999) (lf 891787499989942280) (lf 1957999) (lf 1957999)) (lf 3391859)) (node (node (lf 12819243183) (lf 9371846803936382615596) (lf 12819243183) (lf 12819243183)) (node (lf 12396644407632368042000) (lf 666609718516678668) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1040507) (lf 101165405372442) (lf 1040507) (lf 1040507)) (lf 119853881704459)))) (node (node (node (node (lf 1597573) (lf 17046683672) (lf 1597573) (lf 1597573)) (node (lf 11879686289) (lf 9371927868729675431980) (lf 11879686289) (lf 11879686289)) (node (lf 117112149942421) (lf 1103503963892465676) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007229) (lf 747687703466000420) (lf 2007229) (lf 2007229))) (node (node (lf 647179) (lf 13690830888) (lf 647179) (lf 647179)) (node (lf 12819325103) (lf 8043681238323460374586) (lf 12819325103) (lf 12819325103)) (node (lf 12913288357932668928030) (lf 137999850012710) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3277089) (lf 108858631127110) (lf 3277089) (lf 3277089))) (node (node (lf 87046201075363972919787536) (lf 119860458373196) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117111747289221) (lf 1008916274808094792) (lf 117111747289221) (lf 117111747289221)) (node (lf 127008828350631) (lf 16442523728) (lf 127008828350631) (lf 127008828350631)) (lf 3391829)) (node (node (lf 102816082665643) (lf 1008918473160097832) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679437) (lf 9150612001129799385178) (lf 1679437) (lf 1679437)) (node (lf 958563) (lf 8781316788803793485836) (lf 958563) (lf 958563)) (lf 3359103))) (node (node (node (lf 13221568645) (lf 109955995041816) (lf 13221568645) (lf 13221568645)) (node (lf 1515699) (lf 102261695397940) (lf 1515699) (lf 1515699)) (node (lf 48933972287513) (lf 138001058578458) (lf 48933972287513) (lf 48933972287513)) (node (lf 17249067257) (lf 828759099599880230) (lf 17249067257) (lf 17249067257))) (node (node (lf 5436088337) (lf 123156845821996) (lf 5436088337) (lf 5436088337)) (node (lf 106115557171361) (lf 8412697184591615311930) (lf 106115557171361) (lf 106115557171361)) (node (lf 53332690018337) (lf 1130507971886301232) (lf 53332690018337) (lf 53332690018337)) (lf 3391789)) (node (node (lf 12013854883) (lf 126458467762266) (lf 12013854883) (lf 12013854883)) (node (lf 13893181639) (lf 8486457149184428113996) (lf 13893181639) (lf 13893181639)) (node (lf 66527500509225) (lf 720650714149552136) (lf 66527500509225) (lf 66527500509225)) (lf 3244383)) (node (node (lf 103915728511147) (lf 1144037459110920232) (lf 103915728511147) (lf 103915728511147)) (node (lf 1062962225558880396) (lf 9371981942711529554020) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007219) (lf 828750302298767380) (lf 2007219) (lf 2007219)) (lf 14630469639))) (node (node (node (lf 79791760605864921497911300) (lf 1026930672914726936) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11585104751532957909018) (lf 1026932871938015284) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584816600607743361050) (lf 1130512368859136032) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3350935) (lf 101166478983210) (lf 3350935) (lf 3350935))) (node (node (lf 14228299908) (lf 16643981364) (lf 14228299908) (lf 14228299908)) (node (lf 13624713411) (lf 8265096213702441074752) (lf 13624713411) (lf 13624713411)) (node (lf 6778806339) (lf 16845832296) (lf 6778806339) (lf 6778806339)) (lf 3440955)) (node (node (lf 94569074278532) (lf 16643981418) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729259986953) (lf 9371972922318135263308) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742797) (lf 792708307113869320) (lf 7315742797) (lf 7315742797)) (lf 3391851)) (node (node (lf 3288719403) (lf 7527109346167288709164) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 1130507969201946632) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 81370840498196) (lf 8121147495) (lf 8121147495)) (lf 125351036878859))) (node (node (node (lf 81000834017446539126980612) (lf 1026943867054456856) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12685107373) (lf 1035951066443415604) (lf 12685107373) (lf 12685107373)) (node (lf 6241820749) (lf 1103492970386636836) (lf 6241820749) (lf 6241820749)) (node (lf 3211535) (lf 111063023091786) (lf 3211535) (lf 3211535))) (node (node (lf 1786011) (lf 123158187999296) (lf 1786011) (lf 1786011)) (node (lf 97926090784102505085681668) (lf 9371864833728054919240) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304034852) (lf 134703328591940) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3162439)) (node (node (lf 57727112241189) (lf 125351036878888) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490487432) (lf 1026937270387376212) (lf 13490487432) (lf 13490487432)) (node (lf 13503516619794991923246) (lf 999873891047030792) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3375481)) (node (node (lf 16040452267) (lf 8412634126500250615852) (lf 16040452267) (lf 16040452267)) (node (lf 1745107) (lf 1103466580496564236) (lf 1745107) (lf 1745107)) (node (lf 2089211) (lf 828752502127362080) (lf 2089211) (lf 2089211)) (lf 125351439925259)))) (node (node (node (node (lf 872488965) (lf 109955994943512) (lf 872488965) (lf 872488965)) (node (lf 3959857203) (lf 9150593961442522431532) (lf 3959857203) (lf 3959857203)) (node (lf 1098995421161226388) (lf 1130534357749841932) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445858999802391134396) (lf 765702102512386084) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1695889) (lf 15301640232) (lf 1695889) (lf 1695889)) (node (lf 1144019871287689390) (lf 900822187169611834) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 15101321423) (lf 1130534359494672422) (lf 15101321423) (lf 15101321423)) (lf 3162407)) (node (node (lf 15033958561) (lf 13691076684) (lf 15033958561) (lf 15033958561)) (node (lf 7822338331541218279556) (lf 1026930673317609544) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 127008761233574) (lf 16442523736) (lf 127008761233574) (lf 127008761233574)) (lf 3178841)) (node (node (lf 102266259734699) (lf 1008922871206674472) (lf 102266259734699) (lf 102266259734699)) (node (lf 59928551710789) (lf 9371981937213971415130) (lf 59928551710789) (lf 59928551710789)) (node (lf 974931) (lf 738667310608580620) (lf 974931) (lf 974931)) (lf 3506559))) (node (node (node (lf 11074183301) (lf 125351036878872) (lf 11074183301) (lf 11074183301)) (node (lf 12819259559) (lf 981890277923356724) (lf 12819259559) (lf 12819259559)) (node (lf 66526963769369) (lf 1130514567479771162) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105593) (lf 882806693175001126) (lf 2105593) (lf 2105593))) (node (node (lf 11879456909) (lf 136350985551916) (lf 11879456909) (lf 11879456909)) (node (lf 141300197630113) (lf 9150593969139103825978) (lf 141300197630113) (lf 141300197630113)) (node (lf 12986944728738600517664) (lf 1130525564072607792) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3211569)) (node (node (lf 8338730055520019054755) (lf 125359358771296) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503843527) (lf 8265123241897275113548) (lf 15503843527) (lf 15503843527)) (node (lf 61030211084387) (lf 738665111048454152) (lf 61030211084387) (lf 61030211084387)) (lf 3440993)) (node (node (lf 103915728511141) (lf 1117019159478976552) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 1144040757645885542) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 828753600833699860) (lf 1859795) (lf 1859795)) (lf 15435874315))) (node (node (node (lf 9664798852) (lf 1144024264971190296) (lf 9664798852) (lf 9664798852)) (node (lf 105016045559963) (lf 1008922871206674484) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245001371) (lf 1130525562998865952) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 101166881636400) (lf 3383707) (lf 3383707))) (node (node (lf 18143619751945) (lf 112162668904506) (lf 18143619751945) (lf 18143619751945)) (node (lf 14161600707) (lf 8412697187890150195264) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 1130514569895690302) (lf 15369789603) (lf 15369789603)) (lf 3277119)) (node (node (lf 1026915284114751620) (lf 918828887084204072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745221) (lf 8265123246295321624660) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315497005) (lf 101164197216264) (lf 7315497005) (lf 7315497005)) (lf 3309933)) (node (node (lf 3154468903) (lf 7822284272944942678060) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 1130514566271811592) (lf 16040845519) (lf 16040845519)) (node (lf 13872496543863466164312) (lf 7453232287984164061210) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 102261695397899))) (node (node (node (lf 112711552868493) (lf 1035953265466703896) (lf 112711552868493) (lf 112711552868493)) (node (lf 69823350956091) (lf 125351439925300) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853197) (lf 1130525563267301412) (lf 14832853197) (lf 14832853197)) (node (lf 3326223) (lf 12348883032) (lf 3326223) (lf 3326223))) (node (node (lf 2214846491) (lf 136352327729216) (lf 2214846491) (lf 2214846491)) (node (lf 117111478853827) (lf 8486457146985404858440) (lf 117111478853827) (lf 117111478853827)) (node (lf 1099004218327990436) (lf 138001997496390) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342663)) (node (node (lf 26940786647049) (lf 981886979388424232) (lf 26940786647049) (lf 26940786647049)) (node (lf 99739700883462732043010058) (lf 9150621005030519259220) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911023) (lf 6124985642184786214924) (lf 16040911023) (lf 16040911023)) (lf 3473785)) (node (node (lf 1450033) (lf 8043735273822407524396) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 1103472078054785036) (lf 1728707) (lf 1728707)) (node (lf 893021) (lf 882806692772347936) (lf 893021) (lf 893021)) (lf 11543085080))))))
set_option maxRecDepth 524288 in
private def p29741 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dd43774fe18dc21bfa7efc5fb0372067a7eec39701093f6e01d81bd025e055a7ecc67701353b0e04d83ed1d8619d27ebc1f10b153f562fd81b503413f4e02380a700e601547e8cf910cdd3f3e128818e9f9b07bc14f4fcb80da063a7dac5c71f693f262be8f229f8f080c1544fc584fe0a927e1c1eb034530862fd884a94833c9436446d58f1a1b52364cf9b0d92308452080331de529065208bc69f831c547dec6e10ce529065208c449e9f00fc06a46718d661cec3384c2d803e008c5fc8bc3985a29fe05f81c104352906451817d1f8a30da445c0bf03823d3a364c6c9186d210e3bd86e48d93210c36485f70bf628dc5458a4104fe08ec61c48438192181c2d885bb083a3ef2364c8a3186e09243648a89108629fc62246c98d922f1c4518843185a05244458c3503023112445c0c300be3cc44a548438d922f1c61b823b1085222611e8c36909704d40f981a2908718243018fc11d9e3bcc16346c9986e09245e188a30bee17ec7e1888b1096210c44486c90f1a1de47da852d030a060c0be8883186a30b4617816d042a3f040ab46c9843e2f0c45186c9045a05d47e2c23d185d3f0e06f8c2b047a0aec617817918693f0606486070b6216ec02184211f7f23547dec813019a24b27ddc5e11f7318043bc878d0f153ede2dd842c8bc7171c1f9843908de178a7dac5d50bc11ca63c687289f6715bc28e4a7f8b6216e4302853309fa29fa7d8c1ff0ade16323bdc77d0ef53ebe7928c368e2f1e3438b4fad8b9a087c1174fab855a30da7d4c21f0459196632c86009e7b02f479e47978f321e5c78e4fa79866152461f4f3581823cd27d2cebf178d3e8e1ef84ac9f430b4c0094f6b81763daa7cfc12d02ad3e760ff8f9b8c0618142ca4f998322026c7aa86ae9f2f02ec02f4f958bf232ac7788ca88ca319443518f429ed307d42fd81a302463da27b8c09b1ee23d0a7c9c7750d451a5634a8f918eea1992369c7990da53e3e2fc8ef119fd3e362e6822d1e3617827c5cc950a1e33ea336c7870cd93d067a082069d6f16bc3008eb70ed93c9e2e38f271e39197e32f87970c513e2667f842b1a293e1e3c386ae9ee33dc43514f8580923dda7c1c0ff013601d433a87850cd53dbe01e80868d4f22ec469814b1291195e1e683d119f5194e37f809b0cae19fa325c69f0d4e192c32986610dfa3dba7c0c67901353dfe04d86750cf2192c32886610df63dbe7b780569efb026c19686791ef71dd437d4f798092012c6494f77825605927bac50f05a60cca7b9cef11a053dc63ba86788d87194c3614f6f800a0cb27b6c06b00da30ca7b5c03101053cfe04d8f3f0cc11a363b2868c9e67182430185fb0bee02f47994205854208127b4c1d900923d9e04d86790ca21a8c0b14f4d9e9a1a7a102c2051dd2058a7b2c7850d3d3d8e3c3868a9ec307d47ae4f5f83a63d7609781a29eb71e1437b4f598786012c0838f57813619e432886fb06553d563c386769ea717ec2fb81ef05620a7a7a8c69102253cd630486030bf617dc79a4f4f8076020a7a6c7850cc13d2e34986818f0e1a027a4c5fb02c13d1e32986a69e8b1e6c3abc78d0ead19f6353809b0ca619f20b0c1f5033d05660ac801502c13d0e09581629e83026c35e8f3f8f0a19d279ec03901053cee2fc83cf07963ce66848ef11a213cde0f7858c9e6b02740618f3385960a7a798c6050b7216c401a80370a013cbe2ea86271e5b3a9c2ef4f2b802e3ca600c81569e4f1e5c32f87898f121802792c5fb0bf203f2791c6050c06162a754c5d51d513c862fd85f703fa0a7a32ec6390af618c209cc5d30612121420d4137826e04e42e245e3881e1c6c2f1865d0f013c7e2eb852b0bbd3c762ea86289e1b3c343694f1b8ef23c663c686c88cb71dec32d86e50549190e0ff82a48bd3173c32182490bd1179e2e7863f0bcd3c5e76e801a9e2b043c15346298bde18a2365c6cb054e196c3724f13845e3b7e3008edf0d953c462e385e29e1f159430f47718ee216ba38cc77d0e31056e01f815a8e4f1e643934f0d8f321dda785c0c504353c262e785e69e0f17ec136826f04520672782c77d0d953c0e10c821101453c0609e81f703393bfe0fa819a9dfb07cc0ce4efb890a15a418a83b28e7f12f43bd877d0e7d3be6098812f04e13bde0978ef583ea06720ddc12f0376066a779c0c300bd3b0616e8ec09de30f5416e83949ddf265459d853316693bb67768d71069e35b22f6c6410bd93bb66b78d7306a635aa775c2071dd31a7c3c286bc84e317ec13846db8f0a1b6a773c2790c3d3b9604f811c9adf0d941a68d6e9dc7172427b8ee18c021d2476fc77d0f1d3b7609881330b893b6e1eb83949db3030408d4ed78b1616540f88ed587be028a769c48307710fae1e083ea9da3030408e4ecf8182017a399c7850e653b3624183bc9d97173c2f44ec98186018a763c3e71d8b1bdc761c7850e153b061ea838c9d7f2f7c2278be69d7b046c08e86490986187a74ec601054a1e2c3c686e28cb31e3c32d86cb0f1619643bc8e9c9d7711c42f9837b0aae114475cc6010e4e3ade3cc87889d6b07dc0cf4eb38b8e17842788eb18ef21d1e3c687469d5f16ec2da856d1d5b120c30f4eab8be611c41bd84569d5317843138ea78eee3a963cc87969d47171c29b843b0bc93a861fd801a9d3f171c74ec5e30b4208b22efc5c70bbd) (ReplayFast.packedGroup 6 0x17e42fb860307b640842564fef8cea1e14335806b18ea303c0118072980301ac023809b0cea1e143358c0100463fcc023850f02ea19f2600c6750f0a19ac0358fef18013dd60f4806b020a011c04d86790eea1bec6558c891eea409e2158ca89eeb011c7ba4c9f81d2409c6888c9f0782346a64fccb5184209f47fd810500d6011c04d86790eea1bec64f90318856342264fc2d3193e0d4468d4c9f808e0caa643c6790eea1a8c65a8c21193e09f47fd8047190e05d40928162a05f0f0467f502d87920f0c68550279f3617e42fb83df095a181c30181f12043133c80ec0c501452b0e291850f15853f7e0f58fde801b065400680eca02f143c1994f7199c23d9e11c8ccc9eb302bc05880b319c232f47a98c5c9d8b0ab46634cc1808e327c6848cc119f205e4012834b00ad33d600f8076997f0aec66440eb83da1642074cf230bf203ac0748ef107b20e441ca8d03072e0b3416b8cf5004a0d2c68a806b008e02cc1e18ec503aa07c40fd81fd197e32646728179020a406a762c3c3016617dc2c4850507d23b1479940e981d6343403580471a2a02cc1e080e903aa07c40fd81fd03ee32fc64c8ce5196205e40828f7081d303ac68a80b3008e17dc2fd8f5901d232c47b38099020a03fc6728c5f053e3d4c12282a1197e3264774c1791dd13d9e2fb85890a0a03ac68683c1016601ac0238f6f19ca3d9c63f8d031fda326469081df02563e860be867c98ff0f0402382d318fd3dbe2fb85890a0a0f04059806b008e078404d86770cf21e1c3ba868b0d5e1bec351837d1e66340c7f68c99204e3482799c04718ff0d4419640e981d603a42fd8c21034632640978f3318fd3d660758d0d1a2a3d647d04ee99dd23d0a7b3cd0d078202cc03580470df61dd433c809b03be091464c4f5981d60f746818351013e0f0405980e900d6011c082864d1962078404d86750cee1e143c3870b0d5e0fa41cb837b07320e6c0c98cf5183206947b7464d808e17ec61081a3193204bc0f2901d18fd03ae07581fd03aa028422785f90c9a405c66f8ce1072a0b347ac464d81d607ec0f881d50142113c083806b008e17e43268f671de20e441ca8397059a0b5c8108c97197a33fc677817901620f3c012834b2037406c04d5021820e01ac02380b3078a3d6404d8ceb0cea0d7480ac7850e160fa27b3c0471a1632ec64a80b3078a04ac0bc8f668c9b03ac0fb844f020e1932075c6070bf2180c3029021202a17dc81080eb089e17ec66f829f1e063e6a810c0eb089e0f648104f3382ea2242075c0e90c0e17e4301860501d6078479983d9202b0e441ca80a305ae40ac1de4f33889e041c03580470bee342c05983c5013619e43ba86fb0d463ccc2c48505202a33ec7f68c951a1e409e0be8f76a02b0f14023835106613cce035844f1a1602cc0838047078a026c33c87750df619dc3c3868b07ba33ec1a880ed1943003c19540eb889e041c03580eb205219366508f9481d717ec6858cab078a30840d1901f024604bc81340e981d603a4799864d1f43339411d8cd28c9b01ac2fd8251196230840fb9029034632646868123025e079463f81750046345402385f701660f0433e809b0a0a19dc2c4878707ba19347d08d029e6717ec80a902d202e07f42fb829f0476113c30385f90c0a40841ec8391072a028c16b82191e660ef2816c44f202a17e481083d9072a0b3481681d503fa3d64670502d8c0a113c81085f907b20e44303839505ae0ef430180a3205702fc2ca502199be08ec6645015889e03a403585fb04a2408480a8c2103ee068c091812f204e40a62fd81f7034600642fc83d90729409e02385f719f6342c64a8c7907ba02cc1e281e502ea1624282867ca04309440748ca1a0420f3c227806b0c0e17e4302901f07b20e441ca8019059a0b5c1de8ca1017a3d6405181f71959407e02385fb1956342c61081f70166407a812c51f0b1140861e7844f00d6181c2fc86050bf640841ec8391072a006416682d7077a32847ac8cad204707dc0d14f5980d602cc1a88f58994317ec0ea81db0146068c05f8ca0a043011c2fd8c591956342c0578c2103ee407e0d18351192a04bc0f28c79203b026c0ba8023203719e47c88056a0333fb467f4feb8cfe026a674cfeb03c2078c66e8fed19d13fae6108ca519523fb47f550139fd6404a79cc5f91e71405e2fc8cdd19ca3bc42278cdea02b3e542278cb0a02732940f18ce88933188c24c4fa78c460a22520ca411f4e311a1c2c54907093fae0f08feaa02317e438787150eea1b8437d867f065a026c16682d303c20e54655500f9eda30cc62081e1201b12e4761500b9f221c3a7f6c5f71fd90df60f08251001e0044079837d03293dfe0238f7ea013194c19850079de2343232bc6571a120f2468850058cea026a801cf6d186604ac33e50018796342a7ffc35107d93ff61288ab49ff73fec0f381e9191d3fee64f81e519d13dce7b98d0c9ff3188c22784989fef143c64b467d8cfa05927fac00f01dd3ba6774820a8edf1e343b785ae831f04ac12881a5031d014e02381750046014a7f8cff1033d3fce0398c029fe306947f7c01f00e5321e65a8fd5190d2f0e5e18c349fdb14642c44feb83d232d27f4c2a304153f9e25c83ec9e770f4c79d4fe59faa32ca36fc7650dbd3d56009809b1eaa19327f1c1f10b113f560978fd48ddf)) (q (ReplayFast.packedGroup 6 0x284027806b09321934686838519613d6633b87870d160414027806b1fe93b1615d811a98eb013c2fc85f70bf6340c6498d090c462af41288ca91faa31d40ba89ae9a2304141df80a100d617ec1ec83dd19f6324c0f2809b0cea19dc3c287870cd61a2c3578701031e0dfc002837d19d732a47ef819f181e069403b418f83ca027c035839707320e6c6758c0f1fbe00f4654818f010d32e6082806b008e00141be8057195205d47ea8c748dff01ac023832907860d4437f80911ff6344467281071971344619486ff01223fec1a883c300d6011c0828cb9813619e43ba86fb1805319e30186070996013c2fc85fb1a46319c64384b91ff9300e194832b06620b341698f8f1f16344237fc6ff19ca323c0838f230786013c035804707b2337c1698c0318fe14346734c038df21bec3c387750e0219e41bf809b0736077c6058fdf19491bfe1e1806b008e041437f8ffb013619e43ba86fb0cee1e1c345810506a20f0c027806b008e3fd419546ff87b204140508351078601ac02385fb153a026c0f081e5203e32241698fdf033e0cac60181a50dfe0e6c7de8cf4953b011c33b86790f0e1dd434586fb065603a6082804f00d6003c16980f304a2407a027c04f1eb2013c54e8cb901d23c8c2fb86030c0a17ec0fd8fed19ba0a7c762859481d303a47914fef8bf217dc25686070c063d4c2674f7188563372074c0e9153a32ec7cd4cb999723e6a677c1fb19dd32e60278cb91fde3dc27fbc0ff048a314a7f7ccb903da17e407485f7153a12b4257804706a23c8c677c3c30bee16242828cee9f2b3d4c6704cf387a20ca40238cf3059a0b4c7c78f8b1fde0cc27c7c5f9072933ce1e880471fee0cca677cc91066132e61948a9d01223c8a648c6f70f0a1c2c1f64c0186a2011c169832a953b03a40cac3df1e45013e07481950166013c80b43ef87b633fa027c195014e02cc60a80b1197a199412880a5009a17e42dc85fb0652013c561809107de346c2918391192e0eac2878cf306e22a72561c1ed0145013e07483d7009d0fbe19480911a16346c2a483ee8ccb30547ef8cac812316e42fb8f94809f065405980a7016202440748047193e342c65e8c1505a63f7c65682510a9200343c386f9065617ec0278980801b1a2c357800c87df0ca42dc85fb1586325a0cac0e90bf217dc0ca83d7095a324460083ef1ffe3e6a1f7c5f901d20f5c1ca82d71de233ac2fb84ad095e0e441cb8c9319de32ec65c8f8f02f20094023835d00ae19943ba870f07dd33be2fc8ef106f23ce41e38cfe980332442fc80e90bee06541eb84ad1802180c30283d10786346c6778fff0b2933be2fc83d7072a0b5c65d8cee99e70d541a58cf299df07840238c97197a33bc0bc80250696015c33087850d3e3d0a648c5f901d217dc0ca83d7095a12bc1ca82d7059a0e441cb8ef118020784082806b008e026c33a86790f0a1dd438586fb192233ac7c7902186ba0f9a7ffc5f9072a0b5c1c8860503da028c05f8ecc9923011c648832b069633ba0cac0e9032a40b48108ffe9fdb07ec7f6502181d2065481683c1202f10ac67f4cbb8b7217dc0f885891fe6147a34ac05b022f1a5408b41959802078408280e900d6011c04d86770f0e1a2c3578cbb032a00347ff4195997630040f0806b020a011c04d86750f0a1c2c0748cc120623e240ca8fff885633ea7c4c5f90bee12b42578f9b1a0f07b480c8fed07da0da468341958bf203a42fb8cc1095a12bc60081e100d60414023809b0cee1e1c35786750f0a1c2c1288489204204ac0ca837b07d63e227d0c0470bee16242828fa11a3133061ed83df1a1132ee60081e100d60414023809b0cf21dd437d86770f0e1abc3458251197600347f78cc106553fbe1a88d0a99831a2c0358cc0801b09440f0810500d615240064cc1801e03b265dc6030c0a165460081e100d60414023809b0cea1e1438580e90bf217dc66081ed197634441ef84ad1a1612bc7ff4cbb980207840358105008e026c33c87750df619dc3c386af0d1603a41be8c911975330619480e90b7217dc6608d1107be3e560f89024998330040f0806b020a011c04d86790eea1bec33b87870d5e1a2c074837d192232ec0f88d1a9977011c2fb8c9f066614142c48d1a993f0f7c68d4c91808e32ea600c10501d201ac60083791922327c8148cc11e720f1c7c74cc187a20f0c68d4c9f86f23e541e18cac992317e41eb839505ae0b3400c8ef104fa011c2fd8c9f184240a40d18ffb03d6026c33a86790f0a1dd433086fb198232447f78c929923011c19583330696143c6484c9f8bf217dc1eb84ad095e0e5416b82cd07220e5c1bc8f95194e405c1a586f70f0a1c2c1f38cac9803327c60083c7079a342a600cc9f03d20414074806b008e026c33c87750df630046108cab204e30841699017808e32b465dc3510655300664f81e9020a03a47ba8c01197603a4082806b202e40862158c92a02f07a4023809b08563fbe33c87750d4619d43c286bd03d2011c2fd8cb902f23fbc0d281a10246058a7f7c1e9040d32ee0f4806b020a011c04d86790eea1a8c37d83291fde32547c58cbb02f2059400883329fdf01ac023809b0cf21dd437d82d31fde0cac1a88c969fdf0b4c023809b0cf21dd437d9016980301ac023809b01d217ec0f58fd51fbe067c0d181a5024630047f78ff38c0e) (ReplayFast.packedGroup 6 0x17e42fb8d151a163ffc25640f1877e17e42fb83c3078e0f0424a8f39095a3fb47ff8cfa81d303cc07480f1020a3e547fb42fda0323c8a0c7c5f90bee17ec1288623157903c607480f31ece03a40798c21009e011c0358ce101e232b2074c0f303da0df40748105203a3fda074ca9d06fa03cc0f6806b008e03a4674809b0cea1e14385818f1e463fb47c48d02831f01ac023837d01e607b40748ce9013619d43c2870b1e460df407981ed1fda341c25c901d18ad03a61be80e91e460d4419480f303da3084142818f19c90a161a880470bf217dc25684af19dd063e027804d0bf217ec6588f6f04a20bf468640e99e460d441be80f303da3084027806b008e03a40c7901d18a5063e244818f201903a607981ed06fa17dc2c48505184240741a88329009e01ac023804d0bf217ec5708285189a026c12880e905fb2a5c1c8839505fa0dca570d0111fcd0df61be8a9d848a03ca1becf2301e63084027806b008e0f7c1ee86ff06fa337465480f184a2078404d86770f0e1a2c07846ff820a041c672437d80d6011c37f809b06fa2a740f08cc2953b03cc610837d1945063e3038603021612e4265818e8dff0df41ec8351153a330a1bec23d01e50a1662981e11899063e2fc85f70bf62ad45c88b8d031a0a1465240e98cf21dd437d86770f0e1a2c63f8f3301d2337a079c0f3031e0efc37f8f23012210ac1be46ff877e0f0c7f78494831f063c2fd80f303de17dc781829e8d5f17dc0f785fb053e0ab47a98c50831f3c8c2fb80f303de17ec14f82ad199a03cc7a983df0cd60f742fd81ef0bee0a7c156818f198d19ae08380ff18bd063e07985fb03de17dc14f82ad191a0f7c07985fb03de17dc14f82ad031e334a1f7c1df1e85063e07983d90bf607bc2fb829f055a01ac0c781df0cd6332416983ef18fd19ae2fd850d042a067c65943ef8bf607bc2fb829f055a013c03586f90f0e1c041bf839b19463f7c604418f86a2011c04d86750cf21e143ba870b0df61a8c0c78f33002205aa0c7cf530a1a3f9c63240f381e63384079804f031e0efc1f78cbb202e0f4468d43ef877e17e41be8f3b1a460f441e6900719390df61df85f901223bc48008d14831f063c079837d020a01ac0238cbb1ff6026c33c87750df6346c679901687070394089437d809e17e42dc85f70bf602841ed83df07ae327c1f78c971a16148c2878b9b15722e7c2a4827f1eea2b8410a819e831f0414035804701e6063c1c18ffb013619ec3b2873906fa3454082804f09310e0e0f88fbd192e32b40f2812b1f41063e08280f3009e01ac02385f90bee17ec050818f1ff6026c33a87850cd6345468d8623157a09446568ff10cc90df6082806b008e026c33b87870d16013c643819584a203c20c7c10501e601ac02383d907ba342c64b8cff05a6079404d86790eea1bec199850d1a3103ce1be838301e60df42fc85f7032a12b465d84af1ee20d44648818e8c9b1e1c38040f386fa03cc1c1c3bf07860f1c1e08cbb1e7103ce1be80f319763fec2158382870b07ac05143838bf217dc65d806b020a011c04d86790eea1bec0c786770f0e1c04357868b0cea1e143858661095a12bc6498d091a020d9c1f3839707060e4467d4383809e01ac65c839b070a303c7ef8ca8831f011c1a88c0281e704141be806b008e0f6c1ef83d71ff6026c33c87750df603cc6498c01192903ce0358105008e026c33b87870e021abc33a87850cd60f5c1ed80a1009e17ec0798351198233ec0c7838306fe15240028cea81e701ac0828047013619dc3c387010d5e1a2c33a87850cc20f7c1ed83d7009e03cc67d818f19720dfa079c06b020a011c04d86790eea1bec33b87870d16013c3268251194203ca326c06b020a011c04d86790eea1bec6438f750a1e3f547bf8c7f02ea31e21bec06b0bf21bfc326849506fa33946478cdd020e3bc479185f703e216247de850519ce32941b481df190512562fc83c507823dca1bec64d0dfe013c1be8ffb193a01ac0828047013617e477886770f0e1c04027806b0bee17ec7ac849504a22af460f838518e9307e6338d2119b112562fc8ef10cf61d9439c86770f0e1c04082804f00d6321c60f8623092a12d460d8cae9a4303147624c9d8bf217dc2fd8d031a12188c55e82511952306e0f58fbc86fb013c2fc85f70bf602440f885891de214147de837d18363274644836904a20cec54b4c1b820a013c035804703ca026c33b87870e02320c1b48d0f06fe0e6c60d80bf0145320e023809b0cea1e1438583e91a2205f40ba8d0f1a42335c641839b1fce306c63282bb14fd3446023809b0cea1e143308057000619f21bec10500d6011c1be8c99193a0da46448d1103c2026a7dec5fb033e347610b80a29a2319d43c2870b07da3f9c2578c4b19f3031408e437d80220414035804703ca026c33e867702fa05d43c38d0f19061a2c357837d1fc9193637f864d19ba0f747914c758c46343260fcd0d19620dfc7ef839b1831193637f8047009e34441df806b020a3fec04d8c1f18ea19ec3b287390c9a0d9c08283bf0932347260fc6770f0e1abc345810500d63ce4643837d183d19367ac864c983f19dc3c38701077e027c027806b1e720dfc1cb8399073633e460f8f8b807a0212326c5f91de219ec3b287390cee1e1c380804f0bf619346438251066e2a5a326c105077e))) (q (q (ReplayFast.packedGroup 6 0xdec64c8cb1183201240ef80a91f06007402f43bb81220bf611d800c83271e14344418f8bf63f0a048c04f17a9003679280911112003404882fd032632dc0278bd7018230846528cdf0c12181c30280f100be31bc0e58031006e069c605818f19b5064e027865117ad00360068f9a831f0eec1d088b0801b0bf40488c210b62404c32b865104a207b40828c211eda013c5ef8bed031e00347f9878717ba19dc3b182d30ca6013c5f180ad178a2fb42a483cd018a07b433a821b034a064c2bb86b30a0a1cec0b88705002a3f741c0465785fa03140488c21009e2f3c32b809105fa013c6108bcf01e203140f686090c0a19940488c2105fa0aec65145b185fa024402785b10ca22f7a32bc03100bd16c604882fd0cae19442d8466583a2086a328c0c503da3b3c00a81711f92028a2d8c2510ca21a140278bdd0cca0b4c328804f17ba2f8c5f5834f009609440f080c503da30847b685b10bf216e42fb86050bf619d410d8a7f034a2f3427e81271f9e1ac43ba86fb065a14142c483df1f4a25fc2948ab68ceb013c15d8bd48ccb013c5f180c50c0e17e430285fb178a0ee41cd8aa50d5e3e9232bc09105fa308402786070c0a2f3c6568657006a00c4798803718d60ee46028ca7073632cc275891a8caf013c6108bcf018a017a17ecf9b05fa3c8a329c5fb0cae026c02587dd0a92342217ec665012207b42fb83df0ca2162428282fd19be314c33a8ce10ca63374673804b05a60d3c19686f70f0a1c2c1f684bb19c50bf604881ed0bee19941ef85890a0a19446108f6d020a0bf46558d0b0cf233ec68781e100960f0c1a7900885fb041404881ed0bee19941ef85890a0a19446108f6d05fa030c357c3df15851a2e3458c5d015a2ff2345c0b701523052342c3c9205d0bf60278bcf05fa2f8c5ee8beb03c20f0402582d3069e3df233dc09b0cf61d9439c84928ccb3c8c0488fb70ca30f747f643e5806a3bca142c1f70b11081601a8062831f013c5e78fa5031e2f9a0cac6090c0a17ec7af819e81e719ec04d409181223e6a078c0351d9d0246791809101e6306a048c0911e46065461c80f10cc9065637f80f188562902048cf2303e2024406280a30122013c2de80f1178e3b6415d824681e30f7c048804f032a03c45f38ed90576334a0cac04f17be32fc76c40f187ba3de41df8091050a03c47b6844f032a1e1c33b86f90e6a026c1028493095e3b42102c44f07ba3de41df804f17c62f7416983e50925065622783dd077e1c040ca865119c23374169837f0736125460541958d16113c027819517ad02460f8804f012208145e3409183e20a1402780f3012210ac342869f17cd1a1621581f1009e1a1434f8fa48d0b180c303842b099607c4027868504a22f5c34fc0c301451a160f8804f0bf217ec55a80a301862f9425a8be28cf3342c05b8c5887cb0f94195465399c202dc62946518d16113c0ca42fd809e2f2405b8be2850b03c47b6804f179e32ac644804905fa32d41e682850ca2026a142ccab196a0f3464480490cf219ec3ba87650df61ce432982851961194e6558cb5079a194c61946518ca232b2142c42b19520b4c14283328ca73fe46524651815a301424ac0311f2d0bf60f8804f179e081606182fc81e303c40f081df191d03c66288ca481d3113c669404f9e4a03a43578f250ca63c94027408f8eca1a12027c69f0ca2023c04c80e9009e011c2fb85fb185e30d40bc80f11e9207d40d181a5053e048c10240f1809e1944047809901d217dc2fd849501e230ca520c3df0121194679280e90d5e3c9432886538d3e013c6178c3503b2194c79146519e4a03a432886af8472013c61b46519812194479285fb01d217dc0ea829f009e30bc0ec8fab18691946792869f009e30d461f8c2f0ca20f04620465182f2013c61f806f01d2011c04d8f690cf21944619469f81d2013c2fb85fb03de0a7c1568fae8ceb0efc1e48fed19b9194e2fc8ef1009e011c1ec90291f1e0b5c7928c3b186a30f46178c33004a0d2c058817900ae19843c2869f183e3dda074c0e91f3512560278a4081d303a47914285996a143c64440e9809e303c0278c0301d207c414286750122194c7f984948ceb013c7f68ae08ca717dc0f880e90b121414604804f008e02447f98fbd0cca3c946178c4503ca05f4801428598120ca41e1835101220a140278665184230240238ac3018a3c94621900f185503a6027865301d2300a329c3dd173503a602783d90d5e3c9403780e918420d4402783df0cca0efc04f8c0903e207fc0238c3303c2194c04d839707320e6c33a8c3b17f21e1401e80870cc208546228c2d1786060c02b40e987b22a742fc85fb01fa03a2628c1e5191103a602783df0cca0efc6048c2f03ca03a460fc50d1889303e7928c389813013c0598c039e4a3102600cf5b0cc12e6e0278ae18bf217ec07e8c3c953b013c357c5f90bf603f461f466582123c94621465380de0d44023837d8136405433a40e9808e01bc3298c7e809f03a405880b3197a013c07480af0d5d013e02780e90162029c0598a9d0bf216e42fb85fb197a338468d866504a2063c55d8abd1a2a15242b88d0b15723bc41eb837d0a452a7607480b30162029465e81f105fb028c079c3df07ba3eda078c1fd053e0a840238ee881d33e6c07981ed01d20efc07882fd01e20efc1e483cf06fb) (ReplayFast.packedGroup 6 0x1c5c3a384ef0b52103265ec3f90841096613f825899770c542104cb9861e32de1fb841e996b031476b84c4996719142674cb18d721cd42a742d98b7e13f427d804305b20c7a657c3f708391ad637086b4995b0c542804cab84fa09b2654c2e70835329e26f801a994b186c308858a9947122c22a4ca18baa3c4264ccc99045d327e26f8c9d89ba006a64cc5a11e21325e1fc8460992b0ff42314c93841e3472648c2770c3d31362378c4c991f160c0514c8990860a9a0d8c6bb0361321e12f861e99071cd435c4c798c02166c7884c75894e18ca637cfb90bbd31ae10a859098cf087c12d4c65825e067262fc06f00da314262ec77b0eb131667dc8f1098af1cac629c77b1e21314626a854e989b0fcc22b4c4b80921bf47bd8f471f0200240b243cd80de0f343754c45817a028a621c61b0c3a0eca620c391072a0b5c7664c3b865a300402b4c398ba2057261bc47b01ed30d60188084985b1294615c3fd08c1117622e80f6899b14242bb44c7899a183c2634c1f8b8a3b7400d84dd02bd306e1fe847b0936118260cc4e50b893056062811a85bf0b8416f85c4981f3f8419542bf85b60c7a15cc2bf0572187a605c3f7083530262c0862e80a704940298f4d02c530161e286ea98070ad430f4bfd8c7612843194bf99fa201d25f6c36700aa2fae334870507d92f9e23686b297cb121430f4769844a09c20c8c12703221da40a74be387ee04e25efc4bb07cd2f76167832a97af010c18f4bd58a0a0d02349c11300ea19b43494bd182ca00441964bcf83fa3b525e6c6830cdd2f2610f8254978f0e9403a4bc5890a10720e3c4bb022507160e381c50c3d2f0e16a831e9737057c570c01906412a76002832a9483186c3088594911307642858eeb02c91f763758f508f33102406846718ce201ca3cac2531d6d1e4e76e815e8f233d341f7478f9f22015a3c6c3dd05aa0d023c5c03500bd1e1e167832c8f0b134c75941cd87ba028a0e4c1cd0c360722315c1fd0c560a7a3becee109e91dd639384508ee70b5419147718c021ba415342db85b60b642e2476d820e1baa3b5c63b094218ba3b4c69d0d611d9e06086508ecb1b7439c84bc8ec73e4c1f7466b808e19aa33ec0490cf9192e025864a831f01240c74761816640823afc3c51fcd1d6e0ed8fe889330f4c24c47558bde3c9a3a9c0691fa51d462f78ea88e9f01a467a474b807e055a3a4c5ef1e5d1d0e1b38d6e809f013c75f4057808e015a02cc04700b10156023805480b7011c02d45518be215422a7c5f10a9d15362f8854c8a9717c42a544558be61152228c5f308a113ce2e484f289eb172427a40ed80d603b20b1c04902c501de0348076832301b40c840ef80d603ba197c04b065d0cb6025832c80e701a4039438180de0e02195c04b06550cce02583328663012c19841678092059a0b5c04902d50596024816482d301240b4437f80de0dfa03ac06900e901e6034807884631734118422f8b9a08ba119c5cd046510462e58410882b172c20a44138b96104a207c5cb081d08b62e6822c8bc3171c2f046258bde189212ac5f504a9115e2f9845688a717cc229425b8bea096a12cc5f504b1095e2fa82568bcb171c2f2440d8b961032313c5ef0c4d13de2e484f689df172427744f18b9213c23a0c77d0ee11cee3be87488d931e3436446b78f1a1ada327c7750c9d1c8e3ba87228d3b1dd434e46838eea1a0a375c78520091ba637586e88db31bac36c46d18dd61b4235dc6eb0d751ab637586ac8e731d0c3a0472f8e861cba38dc7430e351cd63b5875a8e631dac3a747098ed61c22392c76b0e951abe3cc86ae8dc31e643aa45618dc2158223cc6e108f11c5637087688e0f1b843a947058dc21c5237ac6e10de9195639d86548e031cec3b346ff8e761d4237dc7650e711bde3b287248d2f1d9434b46ed8f0e1bb234dc7870d3518063ca86008dbb1e4c30046c98f16180235cc7910c011ace3c786008b5f1dcc2d746af8eda16ba2b0c7610ac119563af856088f31cc423c40138caa004a327c64f00250fbe02483ee8d4717347d4465d8bee19722f6c5cf0bd913f62e884fc8c6b17dc31a46318bee18c2136c5fb04d918be2fb862e8c6717dc319441d8ba61072231c5f908c511962fc846488cf17e423344618bf2118227dc5d109f5140e2e8850289ff174427f45018ba21402211c5d30845107e2e9841e8837174c20d44218ba610822f5c5cf0bd509ce2fd827284df17ec137426b8bf609aa234c5f908d1026e1bc809a8d2b00d4764468b809e2f92344c04f17bd1a160278bd08cff013c5e64679809e2f1a33bc04f17d519d631d861e8cd712ec1b386948ccb1b343b586b88caf1914262465384f2072a2d8c56d03950b262b683b28583183c30e82c2831f079408282511e860a2435187750db903a616486110581026e79283bb0186026c0c7801500bd026e1dd82fd092a026c07480c30c06181476b40e98d9217e407489388137026c2158a411e45026e303800d1ea6180c302809b1856310c5fc83b91882132c25c839b1231026e0068f530cd60eec06181ef00de028c1df85b11896317c6268bfd0092077c2278f2307ba1a2c62e8c5701360e6c169867f06fe1b8438345b1801a0eec2d882fd077618242fc86050bf6328c471818b116a0f940e846518066017a2d8c1ef0186028c1df806f089e)) (q (ReplayFast.packedGroup 6 0x30846179029188e16e462f4fe78c7a433a0ddc1f503751eae31c8fe6836301a403687c30f5606c43de50dd8b52115a633c06b00da319a86dc09d013e067400c838ea1b30f7c86bc1f70145317e28785230f7d1d7606482328363317c0a581b10eb943561128246a1a7126c26250d187f23382867c2930c61433629481470aba3392069c40901a5432e30c8565195e0c72864c00b065530ee62e8f1082cf30ec0b350c78b82147a325cc3b0c9543161ef862d0959430e1fe84a7085943062538c94a17f18ec31950bb88de42ea85ec2f509e942ee23b8916a1733a7c46c5061818a131a82bc4db0a353bb682b8eec8e87415c6b987431ae9415e8309056a16f0bd41798986a16b02ec5e750b386ce12ec1f650b1824a07940b14c35817630d2857c03301ad42b61fc8462a157171416d90a989c6006a796c5d51e5a1892853c6470b210dfe168839906fd3bf609a8efca14b3bac0d150a3817a046a017c02f06b613ac17c50a18c5e0a7a84fc3d708be12b284ed09d213e22a40a488b8a13f05140a388d0a13b223444f814b111d426e2b3821aa133005c06a509783da05c2761c1db01723b0a84ac1b9212700f404142cf86b20e9401580ad07860b3c80986f91ef61bb438782f708660f9a848cf7b0655423e08e8ee7023542362ad84ee9fdb175c2698fed0bc1422e26985250bc21de43a3876f0bfa13ba844c3f10819421e23783f3081942163128ea71e211a4e0138692a03f049480f508381923de2840cc03049541fe32d85e49a1b3434260425d88be03da0ddc25d037541f60ab8500a0f718e430f50798206044a83bccc3063d41d623f83b8a0e7009c0548074979b009c0548bcca0e316fc210506f8ab23162836c485084541ae0d68076a0d31ba41524c03857a300a833c6d1046541962f08f1b045d417682e8e8706d63a2282ec36120b9418e1a5835706aa3a42830c35506a20d5c74d4f8583be3e12029c17500a5417e3cb8fb4a03f05cc80f468987ee338204dc09b0d113dbe2378f6e9f073e0c7d6505d86ba3a5282dc485181541662d0822ea0af415c1b383691d31415e74a836b1d2d19063208f08a0ab13542aa84f09ab3136c27e4d519ab23542829c6471fd1414678c8232a09f1214657504d869639aa193c5d1064d412e1fb8cbb890a32ea824c5d50c49411e13f8f1ca08b1de4821cf19045941060a486a2a07f3e542f24bcd80ea2f34068503d9cce357261dc011000630ea81dc397064940e62b184faa06f0be437686629f2f15747cb4e6786a20d7473350358cc23d6c19550338ad6187a20ac0cd0829355e0b981751aad40c67be822ca05f0a9437487a09ab305cc6ac4d3b82f634ea816c6371e11385e13a82c69a7f385c0be8d3ea04f05e40ba8e20a04b05d46b9502189b6147a61cc6171871407e0ec867c8c97192c0b250198346067480bc225202b09dc1365013859e0d1c1955011824a079c0b2478f87ce1e3c3874fff80623ffa381c6ef0e05403e1ee8340981318e460450098756401e16b838c9f4f04240f48fa6a00b02f4041500387fe0b942e2459380820dd4190458f8b1e18342c9500188fe0e246164fff8176018a644cc890bc93ff67fc85c49ff704642654ff987b20b941c74ff7894218ec2624ff58d721cd42a54ff38e6a1cb27f8c6e10d8d33a613a8ce89fdf234440780cd12513fb63bc874709dd3fa62fd82750c3d3f9e2bd862e9fcb175c2ef4fdf87ee1712773c6491dcd3f7601980649fab0bcc7e9c4d509dd3da62cf85a11ed13d7e1498f5e9f9f17542ef4cbf85e632fa7e4c4db09f5333627e84fb008633327e1c46d091611427dec7450dc2152a7dbc3010626006a045c03d01153b7e2e68ede9f5f38d472185491c993eae26d8fa98676147a7d2c6b31e0a08b27d0c27d0c613e5e0a384f69edb155c7b645af8b5e1c6c2064f958ef23c647d64f89845e3e0e36887831e213dfe2998eb29efb1c943664f79890232ba76fcedf0d453dde3bc8f190d453dd626a84f09ee70dec2a54f7188663dbe1f9840e9edb13540c5837b0a9d3da62078f67845e1b4438e4f5f8c7a18ca61ccc3903a13d6635c872509dd3d4e39a854c9ea3136c2e24c83990615327a6c5f50d913c8e2fa8f229e930fcc2458eba899312842644f43843e3c4a79dc48b08a53ce61fe84669e67007c02a8fd10e9d3cc613c821505953326664840c83e707cc09a81709e5f07b47714f279342265417889889e4715640c587890da60952775c13b027a1712774c5c5027a09c2771c12d02e10aee06282bb04353b660c28e4a9dab099c07a4ec98bb2189a762c1eb036a3afe097819a9d5336c40138dca9adf149c77147978f2e1dda691ceb10bc113d626a84f49a430e6c1cc8d889a3b0f743174d1b817a363a68cc01f073601d268ac03f01b5343e0f7821a9a1b1ce436e4799805a1e62685c1f501453426021801a9a0f049c0d58fca9a0718ec3174d0189c2171267fc07f039d33ee1e88509065933d6050809f02e200540314cdd87aa3372679c2671dfd33be0c4826a99d73c143724ce98516339e112826a99cb134c2784ce38902187a670c4810835337e1fc841a99bb0b741a04cdb8e761d6266cc5630b290c9e2b1861e863b0c7400b832699a718fc30f4ccd85ae0c7a664c71b0db9331e245846d097d330e23e83f9083933062aa8c5e997f) (ReplayFast.packedGroup 6 0x179c4ab519d8c8e162a8cdc5cb12aa251c2eb912ea3330b8c8b25197a0ce18028cac5590d721cd48c851938c7e162a8afc09f22bd27de2aa89f6a0fb006400b907ca2b3028404f9158a32313642b8854aa31f15642ab89c4a2db44847fa51678216446a5a9c1ff0b29289613a8225051609b24fcca250aba156c4fc4a25944a157c5a949f78ab2155c4fb50eda1da06728afc63f0142456610d9176a0fb0b9416b907ca19f459c1c4838b04ee433c8ac50eba2be163a867d16d22ce11ac13b838b033243ac1c490cea31b463448a8475124d463623b84731231459e8b1916d22ce11ac48a84752317195c493516788ee11cc8b38918a313324c2ca42319efa08c28c3c43122593f962928fe4a25b3da48964b4b8aae15545a551858aae15545aa51838b96180436e86c918b21b4438d87790b3e17542f28e9f081a13ac4a751818aae155448d517f8ae23fd28bec63922e545ee7db84fb0a060b940aa801aa2f31754897517787b216428bac5250bc145ce14c8632a2e3458c8b7c3fd085945b61fe859922d7458c21651698b9a31625bbc55716ed459e322847b192216d421651658bf60894680516385ba0f541c74ec98ae23b228b0c36f006e0dd28afc3d903fa33fa8aec0f70ed1456e2aa86c88b3309dc2cc876901ee16641c48277071645666498cff22a2072c098826b03fa163a8abc5f109aa15548aacee109e1454e0fe8590a2a3324c00d8081039d3fd62f884d50aaa3fd267fcc9319fe028a8a7c395229b0f642c54c918bf632428a5c5f70b8926e629b852b13713c6e78d85e4a29312148a3c315083534362f78d0ca28b4514589844110ed451621d843f10ad450e629841aa2830b5c20d4c5385ae006a36bc6d70baa314a89fc5c70b922a0289ec6370c6544ee0cc8485219e006c03f8317077944de0cb85fb181218cc1ca826305c60b9416b85c50146185403f83bca253005c06d5107819208ba86fc42d0b7e146a2f1c0cd0bc531462aa8c50a1bb092c6364c6b85ca0e524d2cc930b21166686f89a518d61662850c5f109b2175c3b791289e8717d42e68f4298d717340c48379227642848728929227631ac850837903121734872893514ca212c77883f3129e239c10f90dd0a42252286ec5f109b2176488350a1a27631ac532884b1de20624850894b12ae256447490dd0a4a14844a850dda20623f4786c27f1f6a3c345e450a18c7e29942c54ff39f5a3c6c7da4c6b94ca18e431a81f518d64282532c3d903ee44da2ccc9a521be44ec5324597a1ba165c2cc854f1fe6115a86ec78919621c9c86e513ba1e2068c050839522730b9416b84faa1e304f409784fc94cb06241bc90f114c944de0d18019072944d62ea843118af315c5c15109a2121e72899c5bf085944c61858fc8a25f10c462c512d9e22438e3bc8f190e2e438a895c5ad081d411682285e4a20317bc88051298ef21782893c7790bc9416636486b30ef23c1482c85e0a24b0f648018394a23f3ae45c150f580be0dc2870c0cd102d41a62e785fb044a400a5bbc4d91961269686f8b7707b22694776c60f0b152e0e1f98fc2934b0f641c38c090cae163c0dc83bd05ce07fc2fd827719a6445c0cc8ef103120de400d80f706320c3401b8eed0b9a162c30589a51706098c870911f04fa41a4879c2450a4141a62e690e509ca17141f89069174e2ea44d88ba5162615c429b8750a0d343d483449a591fa2e0c13e89a5054a1b8c38b90f307e624e2879c40d21e6250a776c5fb04ee334c0c4910511aa44943a1ceed0e8541a620690690e3944968728a4aa247010c0ae51218ade162a80ccceb05512e0e0cc819720312dde86f8ef116df0e545b2c2e3085926965c28b8316ca2dbc5bb89a5091614cc82f511f8b9a439447c4cd38b9e334a88ec01702b9446e32284caa23318e431951178c8e445610a8594a2270f6485351118676430a86fc47f21be3252883d107221d1e5e3cb8f10a21f13642b88550a21b0c64885c1550a0144263bd8fb4a1d701fc87551078e821d62882c5c70b96299a881c215214d440636487791f6943fe066880c9e5b14347964cb18be232c287ec5ef0d921de47e750fb98ba3f9287cc42f0862244287bc42f08622c8287ac5cb085e10c48728b20a1e710bc2188b2aa1e3172c46a90e511a143be2e490e4a1d343a40d150dfa1be03d2876c1eb0b29437e86f847f07120e2c13b8199219e43ae00d83bd0086085c0e950df871201fc86f50e983ee1642870c5f121c224a2532ca6114ca28dc2e490e0a1cf066400d50e58be243862aa90e0a1c7103c2d6822ea1c3135465850df81ea433e0cb80a2a19717bc2ea8c58a17b3ee42f250b383ee163a51bc5f50be228da84ac42f0862293a835c5ef0be22a2a422c431086621123c7c0b30f1d19ae059866a81a700b406950638ac6432a82ec0b321653fb62928fec8d2702a43494c398c2630e2105c0b904150e0e0578382899b0f44266488982f62222814c55521793f7e014906a9fab418c82e4f7188de3dc2798c5551fa9328e2e98fde978f02b45e34c5f83de4072264c63b0991311e2368ca2987f19142ca4c3d8aca16523afc0b70ebd1d6e05a875a8933042424c4753803e1d4a3a8c5c70ea10dfe1e0837e986702fc84a4c2f8c8e3cc227ac55509e91d3e053874e984301ac2fc806f187e3bc461e806d1866)))) (q (q (q (ReplayFast.packedGroup 6 0x2cfc8b885550f121c9c5c18944967f0fcc23785f10b9617542f1913510ee155426a90e50d663f5c75b84090e762e9a3a0c7410bfe11cc5c78a0d171217540a584d5167d1d0649d85f10b9617545d1855509aa43943598fd7080a1cec3a08409174f08ac27a4ba3941e2e242ac84311fad1a3e8d0868f139a17c42e58ba3223e29e25d1d135119d1a3e8d089cd0be2172c535917914e119661bc88d90cb2256c1f9918b0be2172c126894f0aaa3fd487790e50d661e240f180cb0ef61c9c2288c4d07a6041c076868f0e0245d42bc476981ce06243b44659a31617c42e58b9117462e6450b84310aaa052c32c4b978b4208b2576c46f08e624ca1d3c3a9233e45f41d383a915da16645a5c46f12652cfe7bf89aa95db11cc2cc43a7834a3bc4126837907262cfc16b8aed230a2d2c5d383a7169d2d2e8c281a50be2172c5a5911f074e2d1a5a5c5cb172e3d245aa4aed967e06941268c57169646941b783a721fa2bb28d2cfd706de10d45894c578baa10c462b91a50aaa3f5a8d2cb410aae3f5a8bec3a922fa16648d0c46f08e629aa59fc46f08ee11cc59f519f875245f42cc918b88de11cc5c8517d9de22d965b28392a25b03348964ffba2be3fec1c84671831219c2889d07d22b20e527fdc48322fa446a783c2750c8e120c7fd911b0142444c15880f71e0d45f68af8d07872a341c62051718be2172c5d38a27172e156488f50e58be2172c8d64ffb872a005c2418c411ff6020a683c01720091c2624184c48ce3039c10e82708ae715bc2c7440b828a26821d4c40b0aca45c21d3c2f508ee17c42e58ff50d7243942b987250e1240a41d483a7029a341c056867084930894674828b04923bf412350cf829225b27dec09f0436163a038c3791f7a24a42ac84d50296152c66d80709f7b280c5048a050aaa13548ba8c5d98ba152a12fc61f2182097c319440ba2fa102a7d9c6390c5d27362aa85591399307e2188a76881745c423f838b219e17ec2058fbd183e241449888b3125a232c2ac919f125e3ecc8c5519f8716467a7d9c3790baa10ec78887791e321d5c8c88fb312553ef6205917108fe433c2fd83791196468431f8cd3116624b4494855902963ef28d0c40b125a433c20588cb116615644988929125e052c26a85d51d661494298892b151a24128cfcca70c7e174423f859511160ef418c801b07fa3b72653c50309fa0c6465346438b9a180437486d1045a16ac10e8cb10a9606242b7826b0b1e09f43214b5396a60aa28cdc14912c1460e0a389709f7b13540388fbd194945b62e685ef236d41be2b791a09fc73df41194fd78bde17548b44a8d87fa46aa205d17108fe195c2054a8b9fae1652205c40b151a2a2a612cfe30b292a362fd917108fe334c2e8838b07fa325413085c509be006c18c850300760ef2545ca8b219e45c42058c1f07160de45468c250bfe11cc4848945128610d42ea8f110ef23c643ab919112823ece26d8d5909f6050418c822d003616ac0b68fb30a953096612906f217310d4844c431121130962f785cb071617ec1bc8957117e156435c87352322254c26d84fb0632006c1148c24a0df175489680cd0bde45a48378559102541be89680cd0ffd2a362e588c1128e244c4ad895908e610bc2f885590c021acc8cd86d10ef635640a090b8951745c4205847f20d6236432b90cf22e222a446a8559183e231c2e58379119e11cc2178a8b0dba1ae431f871b0e6a46444698fc905ce10342d491a49517433c46788d70b9610c42ea88a920de235253dca7b151a11cc5454c1f88fe17ec60f4cc98dd23f1a612c5d118492a2e83585d10b9617ec4ea8a7b151629442ac84310dba1acc38d877b044a3c7c54384db09f617141739088983f0c2c27d85c1183d30961fe842d1ea2337260fc5d106160ef427d85030b7e00ec60f440ba2e211fc32b840a8d6b172c664440b8816467c2059171219e1ad423f837922da30940a59183237611cc0a590ff046646d436651bb829615542f885cb237546ce0668804a30715542f885cb08fe0e241bc86110c7e251423990e51fea1ae40c4856f0e4a13d41738225236609aa612c5cb117e309445b516d8b96235c4678c258c7e45b235ac5cb127e22e4239855911a242740ac8fef1849102e8b8847f219e1ad420586571296250c4ac88bd08e610c42f7855d230546ee35c91b58e4a01c2205c6b522e211fc8678657081544be3bc87472369102e897840b087210c4406440b8aaa17c48c18473128e22dc2ea814b1e221de43a38f1909ea102c119512f8be2172c49f894f117211cc89751b78baa41ba35ac6b511a946d684e84f08d6b45c41c490cf06f211fc46888a9236a19148dd91b700e313542aa84f505ce0ef42c5859500e215bc0ff854b0d6a06ca8ddc4d50aaa1d1437091a4a36b22a483585cb236a1844467916d88e645b28dad1b5237311cc46751b58b9646d48dbc147111d46d626a8555044a11fc35c8cb11fea1c940c4856f09ea09ac17391b3852e0ef405191b1817e163a612c2330da2180406c8c24a35f036461151ad8aaa1acc782877b0e3208cc11785ad0b42104c27585e0a1fb172c21a853121f946ae19d842c9e6314c479851a994f615c453b512f8baa15648974fbd8ade3ef28d3c62f0ade152a8bac5d722e94696890854aa34717542f0853312c146860ff858ea33f) (ReplayFast.packedGroup 6 0x11f459b9141071d2cde0508fbc96670b9c064842095bb1cac03883890716159c13b913b1926454411490eb04d52b56112829704d5285649084751289284649f84751235282e4a38475124527fe467847511911cae8b1872b00e11e7623e83f9008600fc210472b87f210b232cc48b0e561e7462382499e3a039c6554071849201c449643a98ac641f2038ca0b13fe1594038863f075228442c58a8b07b20e5400c86589423282c4ff856500e20ea48af90690729282e4ff856500e218fc2e78a11192128165b18471166d28062b1919293ff0ea4038906907251e7e5b484711679196e2e785fb044a1712137c56307220e4c1ec910320f901c6038865b07521e7c4ff83d9072a006432c8275051a07dc07b826e93ff15948ce479f8aca445a32dc07107520e441c980a107b2006414d8659833a33a22ccc14b08150a6e2b3910280e3166431c83a9142a2e342cc82490752196414d86390f5619642b283791f6615bc32d80708e832ccc492465b8b9a11ac7fa89288c87196c2f045998752190c2cc85630c8a1d022ccc3a904922e34321879f0ac60de450089ff16ce2e1c5b88b7f08da122c2cc8b6f0ab22822500c5631de2136c82b84fb07b20c141ca49ff8b9a282c12483a91de20de44ff85ff140211b45b691910eb21dec7da852b16962bea500c5ff0baa2d7c5b18b6f232212c461d49ff8ac617342f8824907523bc41bc859913fe156436e87890e5e1b848c88b6d15aa2d8a4ffca01140a27fc24586250f361ca456acfc307e210b2505c5630be209241d48ef116d22dcc236859920fa282c1ca855907b21b2482b87791702175c56e85e1061614ac582479f8ac644e41c94643849223cc124892f171a2b541d4879f0c8a0924384864506f20e441ec864308d6131256ac24912511e7e1248b8d07522b543cf4b358e7e3f3a56ac4d50aaa17342f88ef106f22b545b38b8716e2122c2368b6f19623fd436e8b7f031215bc3978c4701ce43cc598c22504e52b5649283791de22b545988b3388da249a598c5cd1fea15bc86f4add98b210ec1b78b0495b715546918fd295ab15542e685f115aa2e745c08b6d0baa11b48b48ad7887e21aa56ac55516be2da45b18b830ae22dbc2588ff48f3f0ea41248b8d0f3e15942f88b6116f62de45b5846d15aa17548b4843f10d12b562ac859914051e7e778837907220e4c1ec82e305ca0b5c3cf855516622b5456e8ad709162dbc28d8ada96631e7c2aa8b3516622d9c5c38b7109162dbc28d8b7e966315542f88b311666190e2aa85cd0be21e2435986e10ef6162c65286430ace052c8d18a0a966b15543058b3516ce2e1c5b8848b16de45945bf4b358c16459459a4b3388e211b45994b318b9a2cc45af8b6908ea175462c836f08762be259ac5550b9a17c459a8b9d17022cdc5b685d508ea31641b7843b15fd2e762aa85f10bae14942f087790eae1b248c8846d16e52cd65988b5f16d22d8c23a917e8f3f17c45b08b7b16f22dac59a85d508da155c8b4836f08762bf23a0c79f0e812e3612488ca970715548c8852521f52dbe8c88f450c4928ae2ae86c8942b1d0414d86588e83158c889429b8aca18e41d482771812446414d913719fd09261d482491de230245b7465998120e421d3cee11fa509261d482490aca0e4c1c88567014200640ce861b22b909261d483a70cb21d041248ffa874f19641d383a9171a2e0c50a859914552e0e1d483a706f21d044ac85ef171a172c4a18939117a252c5c1855d1d711d061d486590c7e173c5ce465997460ea43a08658881f033420746598c8a19643228ba70906446c8ac8d06974f19148ac83908e830ea41d38ba3127211bc3a04b978da22e5a5d1c3a9074e0de45d18ba6971b11bc2398b8c974f0e9c4ac4ba3928624e489a8956874f0e9c1d48ba28cb33c1c32c4a15a0fa28541ca4ba38c7e173c2c58a8b07b216248cc8394973b32445088a2b872228561ec9192942311ac2cc479f8ba2191413b8c9109060e441c9917705ca0b5c8ae81b50a011da6322858a8d1f11bc23b8b48874f0e9c32283a90e121a3a3a0c3a90b321a3e32286588ce3042c26343a787520e9c347907d072a0f648ce8ef120fa0e541ec905706f2456430887410ce217fc237847317162e3c8c887590ef63ed429689aa8ce30de42f885cb0ce21da43cf8a1f232a2eb23cfc5f10b962e0c245872f0f3e189451585590db91da62f88a15232a2e72338c3790ed217c42e585d514222e8c2f186710ab21ae439a919110f119c62ea8a1b0ce21de47da852d12c919c626c83f30be2172c39487570ede3134338910e974717c450691951715284689a843122da175450884d90ae23c443bc87770eae3a942a88627031209f467347698b9646843b48ba31706122c89a872f150a1e7c3124ba38be2272c8ca8a768ed317c44e4919514dd1d0683e839522b218443078ef107b20e4c82b874112b6462c7788769086a10c458d8b4b86160dba3b4c37916962e8c2f885cb22d21b743c4859d0e5e1b842a7876918992e8e2ac88c0969717c450b8b9f0ab229ee2eb91688e8329ec18583bd0a06222c2c7468f8d1e0e9a312c5710bb21892347c3a90d1e2d2c3a0468f875211cc2cc868e967f0fcc35a47418b320ea4347c39300320b948bd8ccc8cb345341c843a7874e0ea41bc86590d1e1d0423785f10b96)) (q (ReplayFast.packedGroup 6 0x162a758c5df1d623dd23bac6391e1d1d163ba8744a2af0cec2904997932e11c44d550cf8296433a5d1c1491745433e86789d4a25710cc06686b31e261c648954cd38aca334a8a8c4d50a993ba62fd8ee918dd0e9e2f883a68d771aec3a6481b828e206a8a3c14b206340c47ba51438be617c45ca4f538d7213547a94fa582963e924fcc9f713f140a62e491569dc317c42e58ee12051450601c80daa27713ec89bc04302ad410e2fd90429d4f3c447538626a26b10f458150cb8b8e432a664c10f19921802898c3d7072144be1ff85c49ee30de417383b29ecf03347b38f70a23f3edc27d511380863ca6794831e978317bc2f88bc0a20f0f5c1c751038912469a87ec56f0c5d43ee2c0858a8d630cec1ba464f824e193c3588fcaa1e704bc83450eb887244b2872c4db09fd3dfe19d851a9ea312243194a5b8ac63562503c56309f91cfe39f8f1093e327c42af8557140d27c659c855913e127468c78a5b13a13cee00a8019063d31e62e88f5098b317c47bf4b4d98f21b4411685a70b42316250ec3f31e7527d650e85570ab227d250ecb4d0abe287284ad0950a5614b44c44b199632217274fc40d0e3a1c6c36887811d3d425657f853713452c662198437163129262eb8a8690f7080c152486f8a5a2932217c86f149e29e42178a6690df21bc84a843b148921be524843514bd217643d885d085e21ba85ec5c72179296e2af8a5aa0fb11d42368a52a0f708a400d4f138b9a3c4a63cc78318f141a60f5819ca08709ac78085c4a05f1e243938eaa9ff717442b1907a9fdb0b5c1c74b5d8ba217ec11484df0b8928c651885570ab227f2518ca310abe2d727dec3f10b5a3ef27f1d02f0c4d3f5e0a2822c99df08946774fc38ad244c27ded10708413ece76e81569eff17bc2f98ba09e93089414c826c9e8b089414c826a967f17cc59f4f078d921b8c1544ef58bf6006c11490aa9d7311d448f4e0b85ae0e4a703cfb51adf3acc3bc85ab208533962d09030977b186420d4b65890a106a18bc149114501c603883171de22dea32bc0c9195d0c5e038847d0cae179c18b475d8eba330a599c56719210c5e03883f9062e45aa3d4c5630a050c5e038847d07f2118c2e985650f520c5a4a8cf7d19c90c5e0d8807107f204e41c4838b0bf61cac4a18b33062e0eac00d822916ca235417383f90ba625644a890ab12ae10ec58f8b2513d615747f6495199fe17bc4a88e07177228bc5958bbd0aba052c6b74e079fae337e4a5855d11792d962b28277192644ec0e74b33971e01c24e6c5fb166525462ff8951129622f44ab890f09a617640a589cc84c3382c3118e06836306c403882611de2337c5b24b4188ea11b45a04cdf8ba615942428cdf072a0b8c8a0426180e20fe4130916a99bf18fc8298c9122bd098603881b107f211f423185d30c7e17ec2b2861f04c204e45c7831719bd348e0a5814912c9337e1fc85d321560fe466e842c971f11f466f4b4f971e11c42368b4e971f2e3c23a8b469a0f122c3124cff89c61712673c14b029225aa655c94508da24ea654ca5508e229aa652c53312f1321e2ab88c896df16fc5b74c6f84e23bd41364c57919e11b44664c3b8c32162a5d6c5d30aca12148294ba78b8e31624e6c531087627342784ba38296258a5cec46d11352e0e4a3846d127906c60d88b82971b15645074b8791ea11b447b4b839de201c45bdc3f708592dbe0b6852296c3171c6374b3786ca0d7c1a98e849667089465141b180e20fe423e81b10ba6414c2b2916a95bb14cc45349cd9d62177a12fc5d504bd1cae1fc847d228d06c603883f908fa1cac8a381b08f5317ec31c8c870c651a9e2b18fc884bf175c4aa41b180e20fe423e8add0362235c4a688bf0296106c66182e701922cca0d8cadd0d4e097c2ff807103620fe423e8b37027209341bc8b610f521de45b789cd08762dce21f8804939b45d42f28f110a62175448687ab12251ea626a847d07f21d1c78c8757139a31442a58143029605340f187a9115e3f2c29886b11fa60b9c17584210c9e0324111822e96c311f45b083f90272242c21d8b731e223c7c2ea89490f56253a5b9c5ff0ef242743ab8f1908fa0fe42e985fb06f208cc11680c90b560874210854b062e15bc7d9894f232242ac4a44b6f8cae2b74353825f00e20fe423e85ff166e106c1738cc301922ccc0a58fed062e174c2fd8a1b2286138c11485c4939b11f41fc89cc96c705144d84b3788fa195c508847d07f2106c66182e701924274599cfe309e927363a38f1909ea2ccc119425f8bfe01c41fc847d0ba627342b2813911a2231c298825f11b22cdc21d88d109aa17fc8978fce966f01c41fc847d0272106c18b865707f211f420d82e709aa174c2fd83791492450c29882291fa61d14370854b0ade3ecc85591a8939b195c4ff46a795ba2734353807116be0fe423e81390b8e17c43598f050ef61cec59b841b05ce427427a4b3792162cdc21d8b618cae24fa5afc5550ab222e212fc5fb0c72097a353c07115ba273423e86570b8e27dc2f886b30e761dec782916308fa0fe41bc8b5f1fea45d42b7841b05ce13d486f86a696bf27dc2f8893f166e2d2e21f880e966f3f5c8b48e9f129e175c3d586a6939b171c56e807107f211f42f889cd11a21354359873b166e04e44638531195213ba59bc3790b8e3fd42b7807107f2) (ReplayFast.packedGroup 6 0x16cc30585cf0ba6184c2da85290a6614d45bf92411605490e2e885b30c16173c2e986130b6a26844d385310a4a26244d19241867648fe28d842d07be48f62bf80a30b2a030c1ba523b8ba2174c57e833b16e948e60a49192a46f09a422e904288b717d474e42e385c6116c1ca4fa18ade3e828f0c14b19c93896712843523c12b8600a8ae0a44b489465752358af63dfa919c14919c948c62b584fca3c3106c43351b78c7215ec2b1858a9c770f7c8f04e25886a0fdc4334e1d87fa46da6a8c47f08c1351670e8d511a89387670e817902ea389270ece1d02fe38ea08ac4b9022948be0eb80f29c0f17542ae8e06a45b174c2fc847d0c3d48ae2459048a453173446b470385a20e0438182f8810f00c4043508d9f1e0b5c006474588de0fcc26a82f5211a0dec3a252279ef21204912c0410835488e2b4850282d307940b45037804a0b441d090372443029c02b521f820202dc7f54e219c4238ac73081731c953886710818102ee38da710ce2102f6385290ec9bb12f6052c4b54a81828a051c540521b8046015290cc13702e1485e00f80729bab0f5c22f90069b9f37541a88dcea42b0f5c8035213803e0152908c37908c103a6122823d01d1057e27c815ea41f1bd4339520d806a05740ab920b8ad613ea904c9411022043c47d41c7816e071a903c03301a948165d28b7508622ed2901c50b20221aa43838538a403002c008867ca3ff24044a3810f102d2f7e1a68bdea3fb15642bb465385ae441a2a2c5670ca506462a281909adf11ec24e846299cb35bc2ce8ce49adf35bc2f047858bae1e128fdc3c107d1057e021815e9f3f0cec26d86a714b60c4c7cf851ea3f3138419e851ea3ef16fc231846705ca441a8fac3d707193d4e13c821509e9314e0218c529ce717247a9450f8a1e142c7394b5b9772156c5ad501b808e406a7b1c021018e02bc0778f6300a900be1cc802ea3e70f24169832a870712dc0818382a3e3102417b50ad88fa42b27a8cf51097d47be13e8f5089d302c402b419189d206428f3c473230d3ef60f28286855302e41544f2d8a1e3cb2357cf190bea087c35786c908d63ef28a8c563061e3f22105c1dd0415152e2aa854a9ff715548a84aed8bee3fea3a0caed0e8144362b6910c9fa715547e94cad8ad232b27efc0ab1fbd476631b91e6a3a311ec8e8513f8ad64762563c5ef158d422e2e6913e876f172484543b5876e18641da51ed86ba009402a5019a0323eb2515c5c914550836109820d014547ae23886b2a3d312047fb51e78c5e07f431951e58b0e18c28f1c041063d323e2c08c8e8947128c60451e183e2407214ac29501453096612858aa35300dc0324fd59faa359c8d48d74a0fb0cfc2be851a810f02ec0434ca9a0fa32a28efc4dd060e13ea8eec50309fa137418f4b3f88de2cfa7b1cf630cc5476e1f98412a3b3137c0a984fca1e343c40d151d789be281a8eac1d103a6083c0d151d3831606ba8e8c49b192947367158db1035639627f8c18b23463fc42a64257843e095a841d0831f593e7618a83bc958f17d42f88ac6947717d451d4ab5860e0fec2104aa79f3a2ad42388aa69553157c2ac8aa89f3b11b423a8aa49793069c5e44e5583122f2270fc27f10f5369e89a858e9b4b17e48e64d9f9b3e39546d381ab1c45367e6cf81a7035a36926cfcd9f0352387a12bc27f04ad1a167ce8684898311cc2604ccd871e137466651cf8496091a8e6d1a123970ff42e251c987520e3a10dc0a10435066e0f5819aa38f062c12a51c5a26a16328e1c04309f5469684a8431086a2c5658a852d1315086e04f821a978f00ac5e3513b825e0682098c5c1026244ea556d1a5153210d455651a5886246928e0c21503a546fe89a90a6a37b191c10a81cb058e46ee0fa81a2947328e44e94f8f9f1e00328dbc2e307191b2e365822c889b1b543b7844d04ad44162e6910483f307e40b851b583fa16228d6c27f054d46a61a48d6ca34f26444da83e31339409e8d085c49aab355469e90271c29469621d8a94a34705143514a89813a0a7a51cca3903162a228d0c227003544d604e809f0b1142862e390a09aab46846aa508583f605c2790cf2100192bee8448853087e2bea753c5d51d4d2dc62ea90849633167c206485d9632217489a8b70a34305fc0b98d48a33f358473081791c9546764bc852b12dd466e10f90449cc7170c1234e5f9cc6397c1518e04a33309fc12a4d559c6e409c6aa51958082036a884d1091c6e05f46aa51939eee3ed2524c5e11f6a2922884c17b030a35223cfd10920911a3e347879e905b10041c743879da631041c38eda905720b421a8439105520b64f384411059463e8c784350872216a8c7cb01088221b28c5c37522c2017a703c14b1c0d152e26a854aa3070a6432e517f85322ff28bec5ef0be22e128bbc2f522ed45ee25087aaa2f3052c8cd49c7a306271a35dc6bb0365459e2449166a2ef0bcc57a517185ea0bcc57544f58c8e0b1a118c14b046213d27d2c5c91f4940be2f88471205d339667284f0a2db1714854c4e12151208e21c88229737010c5cd46998e0a1a62124c7790eee1ca4752824908a51e5e2ea8796a1fb122487e4eb18aaa3ac28b5c0430f2545a619d836ea2cb15941de515f8d6e1b8a517c55d0aaa28ba8aec0b907d13c3e31c85651e1d456631c8f0e9eeb18e43184f0f8af6))) (q (q (ReplayFast.packedGroup 6 0x309c08d8cce809b0e3405981d1009a008c2e78215034a092c0e080730cde3e4402b818319a901360e8804d042a03740e0477387b20e3a06ec38d009a30440da8bd9042e083c10a81a513161dcc1d285cf01b91dce0598772931702cc2e885d300860c941cb87738e9e19cc38283e9077e028a3a9c0a71e650e3610a85cf0496332a0e0c5cf0496301a06ec24b198901360e0898b009a03741a1835d0ee631c206ec04d13161d4c0e081b9071a083c06e8081007a31c45bf83dd18892dfe6348c8522c60f1c63b82d114fd03760e08217010a32044c5875303820e3430582150ace03742c583c51c7631f2026c98b0ea607040268217042a31cc1a88c8117b60dcc2e88b7f121614cc44a4bdb86a20f0c0e0803d1f1603762e9839707d203743878c231f2200845ed4a7f8732345c2a483818e1a19341c0498b838231ea3a9c1c1016631ea1c6c20f042a0e3405780a7189229fc5fd438d83a20e342e885d3041e08540d2875318f633b462d8a7f036a010c67e8c1317b240ec7994753871a08540d28bff17ee262c62a87531819262e2e782151316174402185d3036a2f641928397042a069467e8d151e662fc401080550cd21c141f483bf1925304610a8bf6871b0e345ffc21503822fde2e790dc871b085467b802505ce18542e98567077a344c6098bff06ba06d467e8bd900aa19a4382875f182e30741ef8d1718220e34224845f17ee03fc7b18d1517e1345e1cc91fa983b30741e3910707d20e646084d13842a06940e885cf21ba1d4e3a98cfd8ba6037c68a8c2699ef173c4c5c24b189d26264c48431131533c60a487fc984f173c1258c2697db02cc5f64c398236309a5f0c69720f12f6e2e7805703064372203cfc107d1074610b834303a2101c5ed8d1719da33f41ab925317c12f6e3058217041e159c0e6858a97a7173c1258bd297b3006400b8c38880f074468b835f1a2507460e8835b06b2347a0e8c34303a23ffc203877319ee0da45ec4773807a1dca203c407069e0da45ed41d18c16159c2c583430c2a174430b85d3042e33c418e919f077207441ec838499e333dc1b28cf0a33f18542e885d3063a010c1dc82d7064538ae69e8e2b1c9605d46b04d3da33e05f40bb8d3ca33f38540c18d48a1c3204449580cd11a5384e884919e9beb438446c4131826205626a2cd450ff934b66fa817d1a5934be0c181771a5d351e23988989a8b227408788929a7335146a38e131a71351e6a28181030605dc6a352578ab6279292ac0c324a700dc031525186b63a52817c557205d49062e38e9c9ecf087c7b34f078b8e3c1a91fc30f181548ee2b2858aa4670a4c5fe4ff58b923fd2885c01f0a7a48843838668a0e318447844e1382fa06140c18e129c4b3dec8f94d3b9afa13ac6c44d399a7634e2691cf7b065934167f0921e996b183c7844ca787fa11a2630c569194d2dae30e86110c360c2c1de8503111630f25b1c485062a41c4656497591ca11cc4704961925e11cc4a248778bfe21b6299923290d711cc494485b91c611bc47046758bee19d2423c8e308da2392420c47511c920d62b5831b22151e160e880bf01091666253862e88a730ec262440797d2345c1a88d04880b156c67243b788560dc2127c97514ea051c4e542499a462d8c50c422b8b5608b2106c22b0ba2174c1068960845717442e98598841b0524501411b90ee08ac0708c61045621dc1248439087e185c30983b7092a03c4060824f080a490408d80a1080e08340e944078ba24272202c5d10ba62dac4cf814914bd0ede43b822b01c62fa2127c0f11901092665a923e845708ac2e78814845721dc2e885b70c2e173c2e9822b1072211441f883d08121014203843524a220dc42392550baa122424d883b247621047da905f076e1de41248729106a093c229422b90ee495c42d85d31042052430a822b05ce1e14435923b10a610ec5428e248f0b174c3c2855510d908ae2e988210292494c43585d7045616b47c652538ba648ec429843b10ce494443885d515b621b242dc4350812495c43b925924a6175456d885aa4b3495c43b9259080a1024115923b10f14966203840524ae21dc2db861724a24954244849b0ffa205c40592391f6a092440152578ba2174c7f752558c2a182c26252538ba62bec928885e980330048f94fb99f7245d28f0c55d23c1494630a8ff68457134c2eb85e1076e1de4115874709e5490630a860b2482028a65ac5cf087232d2927c66d20e549361e18ec79d8e47ca925c4d31eb147b605991eca49301c423043a78aaa0e9a923c4ab181143de58990f715f9491630586130b162a2c2da8ed701460f7421647738ba2174c3b952438ade4122920c49f09892b5e56b8b6ca47f173c2e9892e90f310c421c8878a47b24bc65ac0cd11ad2a1630a860b0c262a125bace3b0b152a1661f8cb5196521de5ba8877150a10d444a85d1113e149491d88a0950b21dc2e788a490ef2dd443b85290a6614d45bf8a85247716cc19d851b0b6a10b41ef860b0c2648f2542c5cf110a03345424b7f8b9e24422c6c57f0b1921de5ba85d10b9e21dc21a894c90ef17442e7894d16ea1744218843910ee242c5ba84390a5a174419d887e90ef174448586150ba2182c1ba91611d9e133c43b4b758ba216cc30585cf0ba6184c2da924316fe2de4296853716ea2bf491d923e96ff) (ReplayFast.packedGroup 6 0x365406e8d9718720df46c143cd840e365406e8d971872360c0dd809d1dc635fc1bec17b06fa1c4c3618c7a86fb081c6ca80dd1b2e30e46c18d8f01620f740788d7b079a0d041a1875f06f9081e6ca80dd1b2e30e46c18d8f0162141428c8d7f03b205ec10386c10d8a3e4c3828165024604946be803500360f3616a82dd1b1236341ad8d16840f03746cb8c391b06365428c8d7f02f631ea0ddc0dd1b2e0f740dd80a283a33e4c360875a837703c46bd80dd1b2e07f46c381f71b0230e46c18d9503f635fc0bd875b0ec61b0206ecd950376141428585091afe362c0f98d811b1e30341e381d11afa00d40968ee30036027416682d505ba03746c48d8d068629fa0e8cd95037614246c5850b1afe14140e8809d026a05c20e8cd95037614142848d8b1b1e0f1c606850b1afe07cc6c081e301e235ec06e834306da36246c884bb07da074438983d50d862b0c6c18181040d03760318cf501b906ee6c78d910376362c6ca834f181a0f440788d7b099a07020ddcd950376027c1ea8d8f1b1a41bc6c183cd06721a549298d89076a34848728d3b06b62bba1e6c56f0376363c0788d7b07b6364c25c89412236191461d41bb9b2a06ec1e68d8302f606046bf8d7d006a04b400d82d505c248321e6cc1701e235ec06183850d3e2b0c6c081ef1afe01b40958d87009204046c7816b181a3e4c63441bb837635fc8378d8301862b0a0ddcc1701e235ec2158d93020606ec6c385791b0602c41e6875a8af310ac6c981bb1b0e188c1e98c1701860e146c08f850d521c542bc41bb87a636540788d7b0376360c0f7869e879b012436086bd1f260f340b290111b1a048c6be82dd006a006a63dc0f11af61d6c63d4bd183b20f0c1a7850d0dfe1c3c7bd8f9317a1309e1ec8c26999703c46bd84bb1b211e1e1e183450f0d002e0788d7b07860f7c6c9867d09721bfa001cd8b1afe07640258c0d077e002c6cb83d907be36346c9806f05a619f47ab81031af603c469291f30dfa3f847a386690005331601180a5183a015c6bd817f018a360a642c1d91f223e4c274449981620fb20c7c42b1b26188c7d38499031e093422480fd1af1312e0e48333989648041994c7d9b1e0f146c940038006015a274c17909d2000e001816298f7082c6c34c7782f605f46c1869f1a4931ce1ca838f08fe118a638cc0d1b1d315628b85c496ff14542e24549a0161bfa1c0c4b516fd07461e38d8d03a231542a482d107012fbe0818bee891f142c0f3817d02ca1aa43828715091d2dbe1138b6f19fd31a61e381e91f0113a60bc84e8865b0cb47bd870f0ebd316e1f3839718463b0262acc0d1b1a07441e083e698730f74613c1f10d3d308e2248492983b02bc0728054982f07540ee869f1b05304e0be8d94981b02cc05b8c0c97bb0d145ee4c118c321652058c0b5016230366bd80f11a49301e1b58d9497ff03946c8448f83ce05f41df83db07aa15e46c98d8f1b1a0da40598185091e0fb23aac0b32035059e1ab817d0a1a059a09bc3c30e1e3dec80940f18a7635fc6ca80c1026e365c0788d8307ca019c02f8d7d068600dc0bb8bfe81e31d546c58d9502f6030403380f106860db46be8bff9a76480a09bcd950182301c3aa8d8b17fe019c078836d1a761ea409b4c0783e21d546c583dd0d3d00be168802e97ff0f7406090d697f704041228d86840f069c1034bf39b1e0f0c1e2837d1b152fbe1e2900c97b704040ed86ea92cb0b6c68441c98a1a365209bcd811afa360c0e481a712c904d609a81410182030c6c181c9026d25960c08966826f04d46c081a71b22363c6bd84bb17ea2fc409b84c71b2a06044b248898166015a3aac0c106521d541b780668eab00dc76746ff81720fb233ec34d1b2114ee11e8d8486630f4419842e387ae0b8a29cc36d24a5002e0058d94899b2f6c38741bb816a040c285817b037601b403580091b0235e4444826703ea06940cf41bb83b2012433e901f1e82048c0958d7d034a36040dd8cf31dfe098c637437d8856364a105c23b1b09061603783c11a21002e0ee80b90786012c1a78bfb099a082c0c2817b030234946c28d7f1afa03c411c8d7b1b0e040429c8cfb059a002c1698ec306fa363425c8397220e364a29ccbfb099a082c0c08d7d030a34946c280f11af605ec6bf82391b0e040405c81dd041206941e1804b1ef63e040368efd1b011336266818502f606046928d851afe35f407882391af60a8c6c344cd97f614241a781dd01720f0c0258bef17e6081c3aa832d0dfa3dec37f87010e1e14e429d84cd0af247f48ae83ed08ea28ac3c4879b0dc233047c08283091e3c723aac1dd01722fec1038509069e0f0c025800b06621bf47bd86ff0e021c3c7c0853b0af247f48ae83ed0506123c23a875497f714241a783c30d822f6e7bd833086a736441a98d9495f721ec6758fd686970d2c6b383511d190d2e1a2834b1ae10e362f8838c90bb217457d90b910cf110421d886697b320244068431102927f62ae855b13f92b66571843115b104de212813696ff0f145f649e3886223da4efc9df13c210c44f1498b8ffe22cc06688a8871b17cc2fa8aba83a307446e883a11b1d07461d283991b1901ce61c8cce809b01cc10a804d17a501ce10b82150ca2173c125807283830f0c25d834d07d9037600b8340809b08542e7824b009a174c10a914100e7)) (q (ReplayFast.packedGroup 6 0x180439286d109e11b0e2ae814b0e8e3c64278c22b09e112ce13f90cb19421e5c3c184b30d851b1621f8ca08d871ba48d646bd9eee3282118c2e7019208c235dc4730b9a44aa341c43b194118be2e082271f6e40e21f0c43b07c2123459a45858b0a18ba33ec30b244519ae29285d71f19081e1eb82068c97192c4cc8f270c960bbc4c6464ba16e3c9a311c0bd0111168e58c8f108af30ef423f8395076914ee3248fe88a332a640878a8e873f0e641cf87648a0b03840e38f4b0f3113a635985a309dd0a1614291b504d5138613c85672459133607a8f38893302f424bc0390109123e2998b2288b347fc08f8e0487ab3e3c2e243d188622d821e7c03500c90f3635d84f085cb0b941c943bf8aca1914756437d8c8a338a1a9c55b0aaa2d12197c5551ce50cb62e68e9c82ef0cb40bb8d2d065e12e469f432f9c3605f46a141779a5e060c0bb8d4f0972352a196c32d1bf238cc25c8e2e865b0cb419781751bfa12e4729432f9a6e12e46bb432da04a393a180c6470ace4452144c5a31d65084e30783bc83f708fc4d5823f0426175c5c583010512154c11f821303f615745068639248e2692180c23f14d608fc10985d7171621b4144d1b7171108fe10981fb0ed5084e0fd85d50b4216745c88213173229cc4d78533029208b4366872509e2156c322923b169108de7be84f2846b138419e851a842708fc2ea82370bae2e7c26d89af0ba2146c19f833b162214dc1098e7f046a1a9a109c5d50bae2e7c19d8b11067e0cf421a821316d2010c11a83f72342335c62a423f8baa175c52d8b9e846f17542eb8b9f09b61472109c43504260fdc5b44213886a33845b441fb8baa07ec5c885d514e615bc2eb8b9f0afa2e8411b8a5b0d4e010c0a084db0ba219142d0859d042608fc11686cd0e6a08d481091f92342006c0a98a170ab215340c58abd0bf6273477a82bf084a1c2211ac23502da08e48468964847f0cec11e9020842717544d785d7173e2e8411b8a5b0d4e010c2e882130bba14dc588833b0602408466891a102da2592109c5d50bae2e7c5d0823714b61a9c2e88cd7042605b44b28225047e2af481180f51cca39641288dee842717542eb8b9f0426408211bc5d514e62e642ea89af0aaa168429981492061084e2ea85d7173e0cec5888875088239fa105c3bd0772081e16b839483f7175c2bd893683cf033446741d190f22b5a0e4c3d70145069e1a5835d1ad9066e1fb9148830b15ac280417b8d0603420b4c0b51e81048e2e0824681e30f1408486ea81bb0eac70540b1816e3012029c12d1e5e056489b86a6800b04b44b240038162000c6928005018a35ec5ff853b1afe000c6928c130a7635fc0788f650db602c400280c51af6363c05280031a4a011c06e87a31f22048c1508053049a082c6c3810102d2079463482890a0a365c310913480a714ec6bf80f11eca0fbc6c08733016200140628d7b1b1e02940018d251d8a35f402990b117e602640f38d871b2e2a2431686211b26059625c8496824714ec6bf80f11eca0fbc6c080b1000a03146bd8d8f0006349440e821302ca066c09181631b22026433541658a7635fc07886db016200140628d7b049a0a2c6c381011f7903c607886610006349460980dd816200140628d7b1b1e02940018d251b220d9c072805a800b36440018d25180e00146c5842b1b2636440018d251b0614ec6bf80b1014a32143878d8f078a12d41f640059b0614ec6bf81d9000634940bc80050cc23d6c7b2835303920594008832e800b000c6928d830a7635fc0bc80b1014a2fd45f880051b26109c6c88355198a015c6be8025030a3b744b28d88800b07640018d2502f202c41e780dd020635ec68d867d026a13a40028c0f0d51037605880a5189502c66c7817b0162362c29d8d7f01ba000c692842b1b22364c1b384b5190a1c3c24c418f804a0d744444185846e36120bdc0b11b1610ac63e40b19b1e037429d8d7f03b2000c692817901620d441e181c90c95059e22c80f681bb360c06e8d94826b0d44444412b86ce12d45f58888824b300402b40dd81e20374285850d1b2e362c0f881cc81bb000c69280dd02fa03c206ec0f101ba365c0018d2503ce04941c280a31b0231c40f78f851b0e1a9436f86fb031e362c1e88134824b079c0018d25077e31c409a8d8b07b60f546c78d931b1a0da40c2848f020e04240958d791b0e36041338ec5024a35f209ac3570c9503760f880a31b1e000c69283d91b1a0f746c58c7f0dfa3d1c1df8c0d01ba03c629d8d7e81bb000c0b38d24800703746cb80f102f6000c6c181f1001715f405140039b1e05ec0788505026a362c06e8d971b2a0f0c1a7800303f6028c1ec800b1b1a1c3c1698d2282f703c46ca80c31b06363c09a8d8b069e0f0c2828ccb099a1bfa078c1351b1636540d38d7f01e2027404f80c318ee360c6c78ccb17a103c609a8d8b1b2a069c6bf850d01ba365c0788d7b0006360c0f88c271b1e028c6c683c3069e0f7c169832d1b25000e6bf81351b2a05ec0e880a30006363a0e8cd9502f604d46c5850d01ba365c0788d7b03ee07f46c08d8703a23e120ddc03700bd069e06e8d9701e235ec0fd81f3210a3b8c5fd8d81002a35f402f806d026a362c0258d95014a030c6c18d8f03ae069c0c083c31e8104d606e8d970376081c1e68d7d06fa35fc09a908486fb) (ReplayFast.packedGroup 6 0x1a8c0a4892916d606da094cc27192e1d045a989290a6613c4067c555125900be0948c27192e18740648813195e1d0463d861b005e24cc1f9889d04a2033c20482550ef217842ce85d712822d4c49f8149046e1a8a12acc97043e3c643518149127e2d4c4a090a11285033e30d8251019e449a128c52d22b22502067c3f3043e17d42e38f190e2e1b2406786a3210e250429684ec836f24b42ab891483231cf4371810f19ee3c52067c3f3043e17d42e38f190daa1c5c39486c90d46421c0a482e7030100be13b8c27005e03e42188c7b0bb6325c13e8279023e092c72f8ded036e094472b402f819e10c4239812918f6309c30d81a5005e226c1f98cff043e17d42e385d714f63c443bc87831e321b543b786e90d46095415281d7032100be0668c27101603342188473025231ec10f85f507e600bc3518edf208a1b1c36785330a5a1c9c369871b210e0b9c40881818c363f24688402f87e6033c218847310260d0c63d821f0b8e06940a4844b091a060422d82a50dc61b9c36a87170e521ce412a908708a212f41d1802f0a8e1954379448d87e610c423985f50bca42f43bc87810daa1c5c394873904aa421c22884bd0746151c1e08702889710c42ed8c9704f2047c1258e05097239ea094c0c9192e18740948caf089611364a384311261112e064861d195e31ec613827f089610c425b8899089a122c492444d84fe411c82f87a10dd206047e2444b8baa31ec13f8c27192e032430e8caf0e82204c10f85c7113a303449f844b1f6a14b45a98940889717d43bc87770daa1b2475282550c4e150c4a1412998f6087c2fa85c7192e309c0d2848d0f721eec4a3827f0baa21d46258ca11d4e124435e86d701fe1de43c1844b0daa1b2422686e904aa04a429f8fc503ae02d436d47b9984e325c63d848d102633f43dc85e51e22175c4aa8b5315ba253a5a9c61b227e3edc7e447b998f6309c64b848d19fa184430d87830dd22d4c64b827923fd123610f87b70f7224cc49e827f10ea312c650848d0dae043408887790f06031c07786d50dd21a3412a922f1f89344e49a8149113534464a5865d0f5609f424482550a8e1142684c90d0a5a225267fd159114133f62458c4a991317943c087390c22322467bd1ef097d33d639c8f5089db0b9c0a084ed127e06144a184db21422502679c5371139204e06485db192e18744098caf10b9204e4098cf5021e176c64b8279023e33c61258e04902733d463d821f0bea0324613861d0c12202c402846d19e2203c67988091026438426d87fd1d4614dc3bc90450e2e050484382e70309204e1f9852b2142204a679c3f708422ad4825831b100e468463c881119e6204a678c8050a6233c48224cf5992e43fc06489270c3a32ba63dc61d019232bc13b8c7b118533ce2ab8a7a98f709dc63d4ced82de15fc28e49c19352270421a899299d70a7c0f7915290870a9c4218fb499a3334427d4ce39bea24c266ec8ef0a6223e266bcf7917f60352668cc9f02aa140a665d13f223d33161078590992f184430e84cf192e184430d86fc9933244c298894e8dcb0a9c37186e51e321dec64c4c978c3a18442624c95a47a2052648c6c90f3644848244c8598aa09fc4ba4beb843e05245f54c5591e611cc47b4c2798aa18442528c2698ab187413b8c548daf1b5c12b4c7f8936132a43ac875194131f608788e498f72384066880298ef126c3844c7181ea43020f0c1e503c238d258ccb19128531a640288ef021e242262ac0f5192911867fc8460989709fc3cb4c3b837e165261cc0f523a1309e30d9188982f16dc2de85c32149304e2558d1c8273242409c8918822703fc08946c5821e1b120e0c0b70381303e2ac91d2981b14cc91c4c07878e45725eec1791db10ace1b482b289c3191c270423f87862f720afc4af047d04ce099815e980b029c9094545842a15125ffc01f24412e662b38b9897f70fdc9134bf58b723dfa226c5f508992fce2b391bc8b5f172c2d745978be6165a5f8c56723a92fae2aa9030969b17345a64bd18ab63b825d0c559228d2e7e2fc91ca973309e48e04b918906133a5c5c63921f528762378a1c9713089c67f49b98a6226e25bdc64715152dd605e8f8a96d3171c2e68a70969300fc78b41138152044a59ac0d501b201045c748898352485a159c02303062222155c2ab0566187a1aac45f1db50d2e0fb8c64834f069c1a58355069a0d1c6b241a7834e2cd41b083591ad52cd674283671ac5069e0d38e86964740f473847098c8a1c2258cc813021e23f21cfc5c708620e7a397c52516490e7e1f986dd167e1cbc1cf84508d8b46b442186c49623129c23e90c322c6325a56bc4a7047644f2561c1711e5e137c27e4abd8c8e086466c4a998af63f9a254c4a918111e1e7f08786827f05b409f4a8f8e8e13442774a73890619d250bc0f71e91283626d8cac935f0cec5bd49ab8b8e44024d2c56d192125962e8903290f300f4802437d8ba60df243ac84323592076322848309951e8e18a86a68f2701fc1c347658f36490c2c741a7834e3a523b1c79d0f251d6e2e485cb15f91c9627181a28e2b0c2c81c46fd96ea165236dc06d1f311b2e1fc85f90ba6126c8e88c1b244e03d421682252156337232fc5c71f7513c60a484f0896f175410f86a30d7a1b2c36384b70cbd1ae601582f7241e01d2278c5cd0d72))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40bc12985071d6d1cbe2ad8c890bba1cba3a2c2f50ab611c454f874521fa28ba54fcc8924962c92517c37b145d2a6e6448fb88f2b11c454a875b19122bf459083f3163e155c1bd902f1d7612243d58b1d0bae13643ca8b76952b2a6c5508a97152a0bd423b855b153e0dec59f8aad1fe9177626a837b07e60bd423b86b5074e40bc87785dd0f292ab62b7876b155932f62eb865e99673a4c745844f1be1329623d8ff6992f2c0c8bb8b20991317c44874c7d918e052c4854c7b893a340a634c4a72279312e2b28ecc96cb0c0c5b24c3b84ce03e260ac2b11829309e0b6851c9827191c66c4c0d8aca1c0a5f2c0cd1f052ee62ab8f72976b37dc71484b91c4d2e1e23e8cbc96e7183c2c84b5387860caa56ec8d515a3155c32f4ac98be647aa55ac6450b2129ee24084c482ff05fc6a649bf890232ca4c8c991137e2ed429a8b26937f14bc2948b20932326444dd8527137d297e0fa8c16947b174c20b8b48852b323c14a8f74945f3f4c4f1ccdb0a95093e435893e8493092412749d58c26182c2c542c9986a3dac24182c8932f1864776497d92e232bc82786191ab20c824b8c323063e15a46ac495190220f3a1a4c34924a123de7488e99068a3a6a476c06900de366a46dc27704d5224e1e0839b07ce3f0403b48758ace30fa211c48108452116897801a902320440968845107304b441c48478bf21714200c4010035211601a815d09b6483241ec56d1d99204601a812d102120e684b90850b1d204e1e383ec90233edc0ae480b875e3e2a401c03b02b91ee623a889c8edf17bc2fa8ac88edb03dc139473d80d61db2132c26501e91c0e2e98be48de709d413546e78dce229429288a08dcf14a429989528dcb433c4be814702922752371c47712091b6e01b83248a1f3a0c2878e4a8daf24bc23b89208d9f18c471d86328d8b01b40eb8f808d0719142418595077202fc32a46578ad6334489f8fb68cab0ee484983b28c4f189c5aa855f144d189e2ae855b13f516be5178a270ab22ee22a3c149208214a44a845438c22186c61d8a5a8a7f050435144f1893a42fa25ec29d23c909468a485bf195904e613b861d192e00bc12884bd0bce25144758139125e32bc278810f102913c6064901903fe290209cc5e7005e100c64a85e7005e09dc475825102721b3c7d64139992e00bc61385e7195624ec38d89451ede43e4128827711d6087c2fa8f13027213b6490855712ad04e62f3802f16d604e44a644bf900a3d9c46e44bd805e09e483888fe892317cc2fa8a3284a341c4128445b8b920e9a128c02f11ad082e30e861b041504e62aa8956805f325c13c802f04a2116c09c849111ee224c7ca8ea2896f0b54609834089230944017845b1f5a1b443c18139192e309c2488741096e3a8c8c38898896f33cc49384350bc91246128802f08b63eb436887830272325c2488cf30bca1104406449187ee0944017845b1f5a1b443c18f190272309c308861b08761a0c2f28f1f0a62124425b89550322204225bc61b096e45644a744b78c2e182430d91df1ab2136c0aa9026892311b449e9159126d04e6128845b005e325c61382790c3a184409c8491096e12f46058caf0622035225ecfad1e321b8c483846d097a3c5440244bd9f5a1b3c39c827d04fe244c319848916e631a425f44b7805e094409c8c27192e1d048c3845b043e17d47898fad0da21e0c48280cf12522d4c49581b71131124609c8251005e325c6138279170e12448c388ef11e60944017845b192e309c13c8b87043e17d47898be311f2156c2aa8ad08923325c6138279170e04e4128802f0c3a124491f88ee8923461c479413984a200bc22d8fad0da21e0c09c8c9712122d4c4a081b7113904e664b893f0272155464b89428273094422d821f0bea00bc64b8c2709223d0c3a083f720ca07ec2388138892314cc789874112122f8c4cb448d8b8e416222dcc9704ee239413b827911b6309c13b8c9704a200bc308845b087e200a22dc8e3108e116c63e880288b71b9413e845b1f1208bc2ea86cf19ea23b222dc5a11e221e0439c84bf198e122431988ec8897175c5374251992e233c128842f887e2002128cc97119e09e446285db023e116a0f3c0c1040900be1288c97005e176c13c844b085e047c0f385db04f2231422dc801021e33c2225c02f184e112c22d88cc8897325c017825103ce309c62b8c7b04f228f441c810f0d8a10fc5348c8904a200bc30d844b091a25c222dc02f100200bc2ed8c9704a2079c4228c2718ae31ec13c88c5021e33f446c845b1911079e52f81e7107912362968b5314c5116e017888f0c36112c2968b5311a5112e8ac844b0a4a14b44bb444b994a29f211bc5c70a620e9a017c0c90c3a182411b802f07ee0e8e2108ab504ab0c6c0c0d1a1193e328a017c279005e23cc13c8c27005e23d41f98c9713c608dc5c38c7b043e17d430d81810282140c6ac84fd05ce23ec26885d70b5d060613c8c27005e23d41f98c9713c608dc2738b8718f6087c2fa86a31dbe1af436386cf0da2240439386d30e361e0c8438f1105ce175c0c088fa846f00bc63d8c9704f208dc4f188f9112614cc0a4919a846f08dc128c61d0cad08de13c802f11e506de2eb852d0bc104a613f8842805f309c64b861d0192204c657874118f617d42e3802f113204a449585d70a5a17843bc8f190d92) (ReplayFast.packedGroup 6 0x30407491f886130ac4546831c856332dc12186470602330c184820705621594242859504321952158c3090562090c180864713f2122454c8c990bde171c657906308d63242184c2b10486191c1fb842d20c60cfc28d42b1996e0bfc18891a1135e090c66183090a2a26fc08c82b1179e163a28ad0c517ea1452184c3091986485417f83112342003428ac5151945149607b8a248a373c0c2ca45178ba61714303841c891f174c2fc83f90b890c86188832106ed0ce62e98ea1204d0c86019841e84c320441b9424384c2090c2be833919ea123c28d42438a2e090c130833b0a2e0c84298851b02de109c05185250a67030c35845318a2e123c130451784c20cec28f851586764584854448f8a2e14541ba91611de6163a1eac29701450c861ea824307aa05b4130848f0a2a0c82292cf9b16fe144e309860b0b290c8619d91ab0b6a16ec190448f84c20cec86f43d584c20cec899851e8643458442242a786760dd41b78a8522c233cc36d805f23f20ffc0618f9b048645b2130c2610ade0f542bd8c9916e212242ed824b1a3a19d2130c48f07aa33742ed85c7046a0c841308c990c7219748ac85250b320a642a985650a6e14c41c689b1104a2d0454f426187aa32843c186e9091e08d419085130bb6092c66e811f0a660984153432197f61a2432583209313324c2c7448f891e0f542ed824b0ceb047c702853399ba351429985370cea2c4a3cacac91249192e322923a891f33cc1ea831d0bb6092c736864b0a6614dc42b8aef15fa340c52543d58bb6123c3c983d50a2615ec2e987ab04961e523d5c51504862e7c7d1479587ee347c862847d1986147691280d48a27144c0b6823507ee1e5400d4513885614821eac48f0f260fdc2e98cdd0bb61eac216824b19e20cfc19e85ef07aa14742bf85130146273414f8f8f204e489430c860f08d612142ca81ff042e030c0ac89f91a7a351478343d58486091428b83d48a3b0fdc28e90a90f2b265c91247938bb6268487b85331311123e679848f1ef22fec34490990641133e3ca890a891f2684644917b091e33cc32285c71a2215bc2be857f231e3474244849b2092028c3cd8ea50f261bf42ca84cf042e11ac4fb86c88f2732242a987930f11347e123842b218d34762bf857d01462706322906118221312247c9a10bb6123c4e049a18a6e14c421a89a099e719146794d118c8a34440b7858b0b1e18642b38d1b9e16133a68bc64508a5344632285210856114a41bc439086a20da679c5650e121bf4592482d886a20b2678ccf3087e33c239fc5d508da122c39f4b738c322dca681c47721d533fe5fd83210d1133f62df84290a3d33de5a4842099eb15f419c852099e72ea42988b1a99e32204298885e8ec70fe43b14cd185fe006a658cf5f07be3f9a63ec49b22dd31c6237893497cb05b428f47638ba617e43b14ba78622302a560c5f115812bfe8d0884495d30ffc8b647458e8a24123c9caff120d1b8e3c986e315d12cfe1738688964b19145c84b2188722f92283c5071209200e0e78edd10052c7e77581a093db17247ac49e98bce14922d1c28f04ea3d7c2d18fe68a4b1494488498f84321642233c47d08cd168e91b8ce88a4b242c4f682530b460a4c32e890f115e243463e85250bae2c0c75845a385263d7c31c85670dfa3d4a129c911131e2cfc12982770b46263c59f825304ee27a42ac8b1e84a7154c31c82530bee1c0c3ca863904a6154c2fb870315de155c58f498f8c72094c2fb890b167e154c5908b25131d2c862fb86390ab6154c590890296ef0b9c0648cb6967f242c463886d11292c9613d8702964304e43814b1d8a5a2c72585c18b1ff52c261fb916c96072444402843f12112bfe238890295f3410c3184aad921211d44814aa1813a04822c2c58515420e6c1cc8da8954339a41d28dac8b0b36bc73b83a11cd512ae2558584953f1b240c84a9b9dba448a4f6d1e904a50a5692382948eb702fc044425384a62412397c3fd2491094e81689ed0e5e244412989ed0eb6242c3a2872d19121acc3bd8fe52306243254ac56722b127b6816880504a627b448890eb118d27b631c8507093a45ca428c2f510a120b6237847715d5094e129882d08fe0ff425380f508d2458c861482d98e2094a232c49d1ade20b4232498f8aba495a3cac55b0aaa2bca3c9c47712051d1623989088d6b03d42324675821e215a25fc6b50b3e2e9a1d3c4a71ebd094e1d385e9120a094c48388c7097e2422129c3a70b9e094c2b284830cea128c13d874523b22074622820a8e8b159431c8c930b221e4c64743a7874e24122d1c55d115d0e9e2d1890b120e0e9c397d08912210e9e1d3872d8aaa243a0fac1a3204607d431843a788de0e9a38cc4830aca1c242678387017a401432a80171db5168e1f982528a0f11bc48343f389063fda1d3c3f3118e32244888b4d217a13ac35a4253a05a094c481439f8a6614944c742538eb632241298b0915f22c3c8b8855b08ee1acc3bd8719161a0e9c2928b0b22f62c1c21885a284a72a543ad84710f2a156c1298b0116060dec26a8cb10316279c54d856722b22bfa129c75b04a61eac24483f30ab611c4644839f06f61774228872d22b21cd42b38f6d13d90e7e3d5848908e23224595839f22f62c5a129c75b07e618e464487450e5e2cac59384d506f6156c2388cb11fea)) (q (ReplayFast.packedGroup 6 0xafc0178674824b146c005800505620a642be8125146e0a4c13e92470c72158c27d84dd193e184c0aa89d1063e16540ff92411189146e15880050afa18e40058563024a1ea450384df01d608ec8d48e2b23390ac6002857d0c7217dc00585d117fa18cc8d2851b0a560ac429bc4271db914ae00292470016158c09284fb09ba0d041e78fd510de25ba28dc0050afa160c923800b024a176c3d48a07134246a4125800b000a281c7ba84df210a3c0c69c919c862732e491f8619103d0496092800500160b6631c92470b0618bc0518cd901860ddc12ac3130ba2327c8a5816d88520dd204dc4db067640840b68fb70135060e2a18ff90b31049600285f70016158c09291df04aa00142fb800b0ba204941fb857d0f523b742b18639248e477c309814123d2006c16c815508d614dc4138d09169a14ac4504125800a491c2c180a3024a12844e041258afa001431c851b096e42549238583014602940058563234a1a0c79d8ccd0562477400e8041006e14dc0668dd31a5237346dd818306ae0492158c005248e18e402182b102ad1a0e2be91a5000a18e428d82e7212a491c2c180a30016158c2fb85d106320c148d085950b1602fc19e814109f236942e2912507e20ee42358e9e867b158c19e451b801600142be9247207213741a085bf0a361284216451b801615f42b18005248e17442fb86390f5240e426e8613199a0d042df9095234a10b425387650a6e3f540668b490a36479c6e98b0706f62c5a325c62d0b15184e2ca888b0af1160e14e85831ee9014e1838052805f17442b48a73005e09ea2bec005236e002a2a1c4a7185514b660d916318f913fe8c884892421132e23b8896854f006415343398ad6332a19bc4f910890a9e00b8f2b0ad6184a130c17103da072a102c1450d79026e13084fe80a7136c18d8338800b002c04d86570016001404d8053066e14b2029c563187e296c0298faa81370014322800b0ac6081404d85950b16324c24083df0989026e00286450016158c5458595040a120468d85630c8a2a2c2c585950902174410c8765054e2b0c29683d907be026c15c84ca8a5b158c3228c24854f158c2be82a68a37261c2968af085b3477c2e884fb0b7e16e467b42058016001432285630d06146c16c85430b16192c341800b104605541024823800a191400585630b161a0c28d854305b2140c325c78d184a0f7c21642058ac608122a1c00b0c8a136c42c8cd900161a9c16a90570afa324a28dc6450ac617443258c3d0a36150c1ec8c248a8708547698f2103860efa28dc645187a085432585d10d4e15f42a18305077e146c7c7431f863e1b8a341c00b000a158c67986830032208a341c00b0ac600143418cf305b219142c5900f184a127c2164823802e055c8ee468394b63cac52d85630c8a165444586a70086136c83e85d110b236946208682904306740f590b28c273edc102cc9f09f50016102800b0ac6001440f8cb8800b08140028337813e0cdc8c540eb82e242140754005800a20842ed88230c25265e2b1850323ae3eda411c00b000a191c4dc482183a214b44118997087e2082411c431104526e62b18c249343137c0b88122932f2db4296899e800b002c10285631f92296c4c6862f0bb6265c12580910009265e005820506023e7a4c6c36d12a240824b9c9f5086227c24a4c55711a92476041888b1b4d228645d855f123921662b1903917ae13f2413c43f08822c5240fc0d5007e1e4a102c205063e3422408d10700e11eae1fb85168f27140c27e831b193d1d961e791a90a0514de3b2852d0a6e21623b2c81f0a56209a373c305207119d62ed800b03362174309c24b023e03646e48e0521c214b46a245b58af245341da433d8a060c14630431f8a6e14ac45042058bb6002c19e86a714b6010c26d85630ba241f4102831f23be0fdc4e690270c0633ac846420589b641f419e86a714b6010c18a83052342217400285fb211a1a2c54482048a37158c2fd860319d50cf632384db0ac641f428d431f8ba20c7c16c91f9046a0cf43d5842c800b174463c800519f9164e65087830dd21de436a827f0d7a2f247e240878116021c1bb458d8ade3dd228ac55b0aaa2d62266c47b0c3d12b62ac8cc88563159c8c4400b80160ac444f852d1291119e2fa8ac0873f468c4d642b18bb61b9a121d0ad07ae114a074c9b9073e26e458e898c8017002c06c80e88017090c00582b10c8e192c61e857d1e050ac60749099001633fc2408ba701a9002e121800b01d22cd4292400b80160ac2229c47d09990ac607480d907ee090c07482b11532191c07a909908a6441c28a84670959145684c83f71fba027c19f8ed70b262ef2229c0e907ee090c323842d067e03547818c1124490ac607492070d610a9e3238f030b1a028a074c0e900171594121864716f616542c58219001503a612180e9054e0ac424d8524856301c460d8524854f03a4121830113f20ac454c85db0b8e2b1c2da845309121454153849f19323c0c364876488a7191c68e84528b6b30e4074c0e904860c044fc82b1153246348b48c990f26432a298c0f5194d03a6158831d054e03a228ad0bb1dde11c44924309974625ca074c2b1063a090c54c80e906120cec8c584a5813e12b2184c2b1063a0cec358842d07fe1b6a074c2b1063a090c184833b0d6212948c586db1e06) (ReplayFast.packedGroup 6 0x1e1424b809d03451d6e07b9014899b19142664089811244d43ad49f3966e2d144f8908713e6155c5094871946242f242fc871160a10e442f4aa98afa10d44f849d78c9213324ccc435210d259e2ea85ef1f6a197c3bc89671456156c4af491992322aa44eb496792ce157c4cc48419082237a61cc1a706e627a20e8c1d12179309e64f884683a332f40e84c1f8c1e47da5a1cb431cc50cbe2b7832e9833158c61f41799b3e05e44464c1798c642f23bac5f70ee906be0d7915f10f5059e80a81670c65304676e8c1896b746145ad4bd98bee3bac0fa4b0996122f625c5c56719891d6e3ad85908e2b158c31c8b8b0e292dce6478f0316e52d164f8855f0ab2421c5a249b9937224fa27fc4ff0c4930262348c968efb17243be459786f6165a562c5f50be22b125e8cae105b613920b0ceb502c218c25a1c427047618ca1dec3bd0072020c1d9809f18d52cde2e38b610bbe281648e90bb0ef61b2a09ac0230269141e416850693fb27f459b410f821e22da237ca0508de11dc5a14bbd8b3a2f42230c46112610f4e459846f116905a61e9816896f323fc0878944967744d455a4b3796ae157c5144af59b9e34aa42bcb2b15ea0dec58748538abe246a2c4c5890b212146429885110ad23de00b8019108e0e421a4c349166e2cec747834d1d110d2647b83491d1a0d3c7434b3b86b20d1c74b47858f0a072a234c46916762de25aacbbd125d2cee17782f316a911a617882f31675118e23184690c324534639480988e62022442c1d1110913362fc84cc97a317248aa4bb3976634c2413c5ef104d0c8e1ad8bd106451bce21a85070de52f0e24f8f0286a338441a88e0e86bf1d0c5e1835b98120d6c1b5835f06ca3592574cae9003530261ad8c0906c20d646b94c099ad20d9c74746f3935621c21b1c41b0c3214021adc6f306c60d6c1ae8d7486c735c41b18e9a97eb0e448988c0897e7158c26f850097b72f6c6a4475589023b9a285c7552036029c6d745098a12142c2868e748a1339042848e4c97bf39f473783a51b612f6e72083511c892f5e811829a8de73a4474683691acd05fe10882ad033a1bca0bcc17f1aae35040bc8e2282ff38e40bf8e1897672ecc7014bd185aa1d0a591c09d023906d60da90f293c7278c82a434596460d148268d5e979315b48474bbd88de24ea1a2ce67068a356a5d9c35d1bfd20b6296882c8a0f202422085068f2b11d423889328d971e5448a46b58d9614b224ec8df08e2238a232c47b09e2127463d86b507b203d42324ba7919a11bc4654b7b913611bc44c44f1853213c22a5c7470eae3f4c7b8854a96db31c44944b5f870e1c22095c3c502552d664968473128513a62f087790ef61d1c2744671891219c25a6c07107fa35425a0cfff1a911b2e5f186cb0d112cfe3228c770e312cd62ac90bc8f2b155c3ca4b1d8c8a1c62327ccc10a9631440f1864e93af155c4eb4b17919211c4466426584ca1712114c27704512c562f885c722b508a6114819901ee09c2589c5f10cbd2c2621c843f124d2bfe59f8ada95fb3b6c0384af3800a39fa578c567013a085c60b81ca95df324c0e54acb8be242f21e8c55907a11a6e4ff86c8881b157c23b82ef0819053e34d814e93b746cc463499193d22c124c7c5571161246655489da922f246448b48138aca263a074c0e9132102e605c88129113029c44442898b360a220b2c3c502c9292e05b8a4a822b02dc08a4ac389c6309a373c4dd0dcd23b603588ec94bf098c52f46af8b9a1aba560c5cd1f712a7e1339236951b17c464144e98b9213a253fc3c114fd2a2e2e39228879b15741e643d188e60f42095c0b302552a2613c8bf294eb07b4561432f8be20cba144c5fd051102d605a8bda8163040c058416582060592525c3c317bd0456081811493ef17d476f44d788ee2f42175c2eb09ae13ba407cb190aaa23e4407810f127d213e3228b32909b213c21c84351099213e4278441159527ae2b3837c93cb020402083bc8487114c1c780f5048509962e182651add218617982f110c121c621a844110e10c7e2fc831e937f2b1c85e49b988da24d24d7c93908e2247a4d0c5f50be223a24cfc60d0c22072a4c3c489135d25be0648b86925724ac2398940923311b448c4947919611dc464491d925a11dc48f48c5861e1ea2450ca7508622982437cabd052921a62fa85f113011c562b1867d06161c5461e888b09ba15e242ccb810872221a413c5f122fa10c45d94823983e298a40fc03b12391ee6498847712451e4e479847711e11d963dc88968d7b24a423b891a8d0700fc00d45218afe148233acb5f19bd184e75c89428997132c44c451b8a36351c4cf45a5937e3de43b386b0805f11ec017457d8afa27942ab89ea8afb15642af8af284cb127413290be8a57174c58444bf926a11c448d440d897e1694206451b88e62272230c473128d0c7e1fe916c857f191461e42b1888210d4434426185321db2017c5bf093a118463d400b83e60982002c00b000a17dc01783f70ba2158c8ef82551dba0ac42e8831b09f22bfa158c00b0ba200142fb802f04aa158c8ef83f7169232da12ac5630f2504968dc88ca805f00bc002800b0ac618e492385830c5e028c2ca80c304aa002c002802f0ac6160c31c8595248e028c0618376805f00142fb800b0ba215f415882930532146c12081250086))) (q (q (ReplayFast.packedGroup 6 0x1914014917f0ed607d403d4029a3ae021c09c856b0016022401480050bb6092c05590d504fa195c426885f20be19c44214089810e04e42b585d1011203ac31c924715da121c25383fd22e62f6457740eb8052022408f91d7010e04e42b5800b0bb6092c06c80050156435413e84591b9238143a490e10ae22c62044c0870272475c2b585d1099a02242c1876b142e068c03dcbf100f61e12044c5d1010e04e42b584cd23ae002c2ed8029049600140758089015605fc091cfb70f5102ae09c856b17e230d40488123030a02ac09341238272002c09191bb1f9a072a0bfc5d1027215ac2668645000a0894427875b04fa41fc0ff81d31676164461a880b07aa15bc1ee8d55068a1d444c9407b80f6323a09fcc8711a9049e2e88185007a2112055caf11f150226478855711f9021e0438029000a176c584918d011202ac4d5811f23fe305a044c9f113a202248968806815718e40bf408993a2155c2af912d1065021e2b185d1005206748eb80050bb6022460c808720d2092c05540898b8e049c554882b231e09bc2f880eb01122ff48bf85a10bae09f4791853b109243ac5574127824e171c2f28a05027d0676266849b183601c413d417fa17a04fc2fa85f1094e45cc474413fa17a17cc2f88938824f27c42be85e50ef2263c38b8559081a247a075cc5904be022e2e385e1140a197a044c5c70bc2197c3bd891d105a1b2a014c029118a022460982ad05160a440028563186e085487880aa811300a44628a5b10de04fc0448827231a001461b8b9912e60742044c13f231a174404484db1ab2154c04589a1146902260028089186e475c2c18b99033a06aa044c13f231a00142e88563140e30dc8eb80eb0b822e64044817f024d03ae2b18647140e475c0758122827f04fc01440ab81b24734055413fa46619242b18a5b157a1da44e58c248157262c6e5402994b604fc0558fe70bee00a42ed885d02f232dc84c8fdd201e069c581413fa46602ae0558215027d081621d82aa827f0814014813f14b6162423586070ac6082456382af000a17440bc8cb70192090c4db42ab888221f2121c48d102d05e618d8307030105462298b8f05ae090a09fccd7040902ae15580ab14b605e2055c2ab056a08241fb813f0b121864307861d01560544165413f89b604fc1b141518ac6296c32380ab0b1218740a842b599ae0aaa157c9f5087615f2155c2050ad609e40e580290bb6217415591d717ad0aae324856b04f2074c14582c3055e0b1a137c52d0a0d08162ed802910ba00a455480050a5a217c4d586f30dc507de00682ad012100a652d8029042a00a42e88563043207dc2fb82931962281c53a812316e6300a0fbc0290432019c323856303ee00142e8826f040a0224235809105560ae415a4089811226fa15ac005005207dc323826f0b460b12137c6470ac6174415682b5245a09bc62c800d0c3e11ac10482bd0baa21c215ecb6101133c6c044420584ea289491680f683ef00a410a81f68357036472e8e311b6a375c0d5898a83ef1ea420a8f3b057a0b040fb800504090b061498fe7210a048c50342bd882a07dc01491a90d160ad415e8005064e121c1d38204811302244c74205958e46340e8883713a2263c48c8205146107de0148ce920d23cec5f9402994b600a209fd1a909b61744342805303ee089c09f41f783423ad458f842916dd022e1128b9f0a4900a6014808b0ad609e40e581d302f218f41498fe719620b1c0fb8c4482f305e466b856b04f2074c32380ab151200548df808482f315ac2e885fb0eaa15ac13c84f4811700a40bc808b05260b042c4408b805205e4323808b0ac602ac2d182ca8413289407b847d0b1105e6014808b0412168c7af82930b0617dc2b185d1024e177c32382c70c463af41fb80c1243205e2104c0290b4608222efceb5214d168e30e858987ee147465742098ac6191c04580ab02a308ec16341278c8e09d41458a25058e168c055cb231dca1622045ccd7005102264e889190ab2157c8d1899a808b0a2c8dd4029808a0224014856b04f2072c8eb8a891646068a014c0450112158c15091d7034200a404585028053036400284e71b3e262c0018dbb1b86371c014812703ae02ac10486c10d7e1a747c38151207e3f2a044c275011215ac27ac1d319d2066414582250ba21d6c613807b023a3d4a044ca2519d209d414580f707fa2d740ce8b2309e901162b185df0c92174428084df13ae011413c90e9039501162ef86492466036428084dd09be022459d8067008a006a4ebc27513ae14922efc56324662cec7c58b99082b48cc2968c5905ce00144f987b9149a175c2ef87790e2e1052526d0e11702293454349f38baa3f3c3bc871713e531062e88da4906f132c620883696272c4c46a4c37957a3e2c3d44a5585ce1ea2526cf6921c6177a51ac0052179263e4c788bc93970f748c549c38186074a40bca4d1386205c2af85d713fe171c0db865f0ef21dec644843b13fe29547a68ac9146a29ac23e90529387270c21d89ca94ef26ac46c49838ad6074a41bc9ab217a17d44c1453b906e298a157c56b0ba214ec13c8b75055e061461b85c104d9293652a843b1485205e526843b14ed105640b88d9082a24c24dbc765112a26ac21d89b69883225c2af888c968b17cc49e4b3788d63fda17ec2fd0b8926261428988960b) (ReplayFast.packedGroup 6 0xcf2283c0d91bae3a647288ce31e5a438227bc3f90bf2174c3ce8fb289eb172c2e68a4489e713ec27e804310890c161828319234113c62e585cd14c113be13b8f4889d3302418e8e2c899727a4567449d829240a21cec39d116d0c261848ba3028e272220ac41510320524414448da0060e4a022c1cf03a604bc0224467988a073a232ceeb0f09116624283b2882b052c40d439d88e622ca1b1c7251096147a186c56d248e18e48c442f581020c3441e42ed90122032165c5c310890b165a482ad803244720c2c15903090aae17384f2852310d4433428f89ce4272145c545051e2e62132c2790c923abc67042538906159416290a70caa0e247814209973a22720d1c8b508da22da0c6c2f3133105a60178141080900be044802f1236022e0178089011600140c68169041228444d5894f005e02245088b1103450826002802f01123de435a80c906c5068e002893f126a17cc5a590bc831b022401788d08117022c002802f01121af40c681a31fde0b2a0d1c00511aa2284565418d805e0224155408b800a00bc04486bd0b8e05a44d5852d2286022c3c486e10b3a00bc044894b031a253a0b4c02f0112155c4a54151827209ea03dc07b23a900be0a881a3005e0824436876508b100be0178168841300bc46441a38346054401791e91245068e0a8802f000a175457f891e82a300bc0028151231a232448f85f10aaa116c85e886d059610244ca41518346054459b87b882a3068c017815122fe248a0a8c02f000a247c2aa815108b5068e0178005034617fc1488946834726ac0b4c555123d054646f88c9122a17d41658409217900be0d1815102d20a642fd855b041211d401789ff10da2272017c47108ea156c002863b005e057c31889af055a17842b784d5073a3172104c1690ab6001420a82e7034605440b3c299044a302c104860f02cd08262e98299044a0fdc605860f0c3a2be20d1c15102d2068c2388477231a13c449241a388ce251c0a881690532156c002841511aa17c432f85d70cba0a2a0b4c151044a156c002816908ea11c40d1820904a60ab413286b515b6175450542ad935e07ec56d4265800a25647da8779151e123a129c0050ab633940a691e108e211d412682e705da0e74129826514161e5430987bb0baa3ed45c3877901921d5c83282230c9d09962e9846b109d094e45a90d1116d08262ad800511b227fc58b8fb507f21de43a3820909de1344247420985ce33820d1c1a3099505a60028169093a156c53b4169800a0824002855b135621b420a82f5135105462ad825302d217dc24684e908e2099415681510f290ab6002846502be26bc2f08adb09aa0ab2274c48d04a612762ad8458891b05a4246847108ee46342328924891b094c233c0050ab621b420a82f5113106362cf85c7095e18ec23281fb06f6440c75d416984a600140c28169091a11d4238818d09d2119c56d85d503f61ad450544678c261ad44d7418d82a212720b4c55b000a119c436848d23c211dc48e87b911c21ecc3da85d51e1a09fc094818d20be1d44321810302d1119e2ad879313562402129c005030a022446a8a3709ea13dc12989ff08ca2c5a129c55b000a176c2e3845b0cbe42f417382f10b3e094c5c791e908ce141c535843f1075141e4c38eba89ef251c22d82f5119513d62ad820914ee054458b402f8ba600ba132c5d3093a2104017c3f9005e099222cc00508b113a6173868914161e544b78ff2891b156c4368005082a0b2c17380c9196e156c002841505ea26ac4d444678bae234a22cc41516ee0b2a104c55b128e26ac10484158b8e13a42ce859b1eb110364a48a5687f726ac67182ca87bb21844284363897e0b2e246859b0b4e4192121c4e704850b1e3ca891681d7191407542c58c8e204a160c3fb16c90af62f985dc8573184438c42b5816e2fba157c2d114fd0616002830103090a3e14781971ea631142c0829a830b061404482b5055e2a644fc82bd05721d9443482c123c22b044b442c1997a25e215cc9f9153221b44ff8a37057232f44e742bd9ebe3f9c13a8ce9144a323c54f90db01ee18542a142b9828e095215ac18501120abc15a8a99113e28444fc82b908ce171c32f86010b42175c3688fd714450ae658985d714f90ad67af8fe704ea33a45128a9f0ba603647f78c28855f48cc0c242ad8ef21ddc17386ae830b0c040c242aba302252a148c86d099626aa104c2f514d106ae10a8874830b02240d58185041227f400291e110da25b212ac289177a197a104c8d9030b06ac0448209000a381c12a895f13f2061212ace07111a156c7038184841306ac12a8291000a3ed43bc87470bde223c7cb82e704110a464e2855b030a257212ac1ab01120952145ca5905ea298a12ac00504aa0a2c70381850ab622c2145c1a3000a3ed43bc85ef145622a20d5c089129e022445c81ab000a3ed43bc8f190baa17bc429865f113e234425f81450eb906ae0028089035509be8f088d884ab132c4b3424385ea0bc44c84209971e2c5c51541d185ea13da0d5c6bd10a626aa0d1c877128d0676682832a830b21b4454417f8d321d7a093cc81193605d45f441239356253a075c47b21a5014e2e885f907f22e3c5c48052815709045cf408994b600a2043c0ad112501ee01c8b048053095401491d70112176c091885c8053021c8eb81390ad6)) (q (ReplayFast.packedGroup 6 0x75c02e8e4d1c6a1c3c3b98f91031f01fc1d5834b1c7e35540c743359c9239141e283350ce61c1402e43359c92088c1598e4305ba0cd46a480c3018238dc6fd81dd03ae393471a8773072e3f7c8398e151b7e04bc34143358566390c72283c5089e38dc0628334889f0b7421b81dd00ba393438787731f220e5c5ff82010e9d0cd61598e43013239141e28437014a0cd433086690e661c1462d43359bf6007c21b837e856739141e28437066a1c3c3868f910c9a19b41598e37017e03140618da11bf6352400f837f983a391a159ce4503b6075c71e8e35056636841cd8fdf1c2a04bc1bf8e3f008611821bfc37f0892113c61d8ddc88c30b5400d440197ba2ffa159ce351c8a02ec6a48e4b056638540de8ef6866b10dc72280a507ce0e6c6d080bf0dfe38da111ce451c920f1402b8da1017602f402e8d491bf6391421b80a50446099e0728e468447011c387870b1f2202c4000805480bb10dc72280a507d9015e7228e49078a10dc052809f013a01746fd80c1203a352471b801f0446152402b422384463522085cd49003e011c71b80691c8a0f1421b80a5013a0e6c04383e70f1e06940d4870b1aaa38d439e80f11d7e37741338e3c80bb392408180691c8a0f1421b80a500ba1bac33d870b08920f9c1cb839b080101760858437191632340238d490186118402e84c70f96388419a84291e2d118626387e0886f3914723836586ca392a200cec11c850d3e1a78e4a879b0dac725439d885639021afc7531fbe06940d48e1505db0d2c71a407780ee06a476a8e3484472f7471b42038e1641720d9c203028a17fc3bc87830d6e3c6411181b2849f00148f04045808a0b0a0d8d11110b9061e2c180a2824b1d042fc918d08d6061c6698961000a0bb41ce812508c22bb4127412585da0e743a085f9231a11ac0c38cd312c200147da85d50eee3a940d884890c520f346428647024a0c9c1af43cd8e8217e48c6846b030e334c4b0800505da0e741e6824f849e478409243cd836208943a085f9231a11ac0c38cd312c217540028fb50eee3a94244862904fa09b422e8c7916b2189449541b18e8211ac5ac83cd036230aa1e6c7410bf24634235818719a625840028fb50f061ba4176839d12ea0f3462a8e1f0a350f3617684e902490bb68c68741079a093c2fc846b030e334c4b082ed02490f363a085f9231a17445ac83cd12561a9c26d86e7227e0c642009026879b1d042fc918d08d6061c6698961000a2bb42308fb50ef21d5c19386470bfe13642b885430a9a09f46778c8486bf18f412742ed90ee146a0c3c125086e13141af892b231a0e5c28d8203028a061c12784d30a5243341e6874d0da2088e7eb8233044611ca0c3c35f1256131428d8145040646345b587450a5e13ec355818700a20bb227dc35f1256146c262918d16d61d14297814504060e5c3a0846b0bfe1adc78c875703663f5c119822308e61e0c3d081b712c217ac5ac8ad707fa13fc230447384061ba4356887b1f8e061c06f8101179a11cc34944c586be315413c8275024a25d428d821f073a24ac7eb86d10f0606dc262435f86be315413c8275024a13a454c846089d325d41ce85e912c200148c981450a3513162f4896086bf0d7c21bc13907390d7e28d86110bfe04941af824f10da3c244b0435f834a0a8413d82250c2e1d0426d8b9e86b7276c48242319b7a34ac0ba8dc0832b16e4886856b0dce48c427d830b032a222c66c41958c1208c40319255013a06540e742318bf2453c1dd41f59ef208c434441618c8e160c65881f502c204bc7a98c45173106be13f81ae85df174428086050b89079e21b84c70c8a07c438482ef005e079c53d835b00860d7a1adc70903e2131c177802f03ce0d6a21bc645098a07c417787091206243c0028557086e2704647443788d6184a177c64111ae191453d8c950c8a29ec49781f112221c243228a7b098a11ec0f886570cca13a4177864f0e3a3dbc21b88648ccb2d9c5a382ef161d195e32284c508f624ec3228a7b09d2131464a846b0c9e1c748ed892e8c9f050483344e98c9e19044a687090c8a29ec26281f10c9e19044888c0908f615bc274897b14e2297429a8a2f11a913a6384864514f607c432786411222229429a814909d1193e32281f1098a186452d87a909fa1e3489941f183e2027c4e541f18c8a131430c8c3f03e24184051464980422fb2278c45f23e90d5e2e484f086a30d443248357069e34d2324ce0d06d234ca321d21d0c862a0467389d28c8726ec5408a26886741d476984a4845f18045cb865e832311cc066843303223c6438b822e881f15647f8422f845e16b4207463b840618ea31ec0051c0d18ee0a28c0f0cca468a309c9ab1225118e2b1913908c60e4a0a9c15502a6006a1a8c3511a6d118e231863b0c26427c03880f488c7158c23184fd0c7a118e2b191390b7e441c60f84628c7b158c89c90390086310231dc5630c8a162c7fc83d9207203ac803427384f604c413946239dba314a309d119094e44c2306cb27165e15c45954373a2c60dca2efc2db1691084e30682128817280c2058a6084ab001412a45dd800a175432f45cba01e162a2e1c5cd232d168e1e083990ec106be10181ae8afb159c24a89c300cd151607b8c6e80532d8c0144543800a1d42135c56b23a907e60f981f904d514ee89f801b02aa) (ReplayFast.packedGroup 6 0x8c04e84bb023a37ea04ece471c8a0d3402e802b10a901765f1805d1c96391c20180232316008c7c58da1068600ac1b68d49180a199c37b8099800a111202ece471c8a00ac71f8377171e0dbc7608e430732218c25d8ed11bf500ae0158e4480af30d45e48f6a805700ac24a802b00ba37ec02b8dbf1e7a00e424c8d490132008c85180d704ca047202bc0571a910266015805d1bf6008c6458c8d0132015c6df409989323cf41d783b1211d017e1cd8ec68057017c0158dbf00ba37ec67c85ed1ef232540028e4a805700ac71f80678082035202fce4b004600ac71f81bb1a92442402f83691129017e6d08d492212007c6a48e4706ea04ac2158e48806b02b420380748057008c015834306ba019c6a4402b9b4200ac02e8dfb00f20e9405683e90e1a19b45e3402b8056352471b8da1006a0e94337870f0e9e3f7c60381a5035238541768e4c806b38dc0c78d488057368402f8035006638546df8e4b09d60e9401580990dde0bec2048e46813319bc5e34079878e0f147268e3b1c91017e011805e80ef0e9435c405d84ce35240118e4701c219446df4023804602d46fd405781c6391a011c0c1018a015c02e8e4901ee37740838e130046027404f8c451b4201a40608d49003e031471b8e4500ba39241e284370a16076c0eb8e3d14be38d202bc4491c8a01747248079016a37ec06280c10162368402e8e49014a026402b810b1c8201dc72140a5814a391421b805d1c920f1424986fb0e220fb205ac023016a090471e40b580ba392472280b5022a0a8c71b80c31a920e0c72340b580ba3924722843702fd02c6722805d1c920f1401180bf017a38dc6fd84b90206090471e82a3022a1a44399849280bb39140588e3f00ba02d46a491ed0cc23d6c11f839c816b0e740588e3f017636840158e45074a08fc37c866d05b901760588e3f004639142158e410786391c12082cf1c7a01746d040b19c8a02c41e1839c816302c412080228163008c04f809d1c7a01746d080b11bf6030480e8e3703b602d40828ddd044a03d205acd49003e38dc0348437014a2f7480d40b19c7a02c46a48037016235240618e3703b601746d08069004610dc722842b1c82468402582cd033902c6080805d1b4201a401184371c8a0294023801f1c8e12ec0728c1d0cc2199c375869703c2044c6ee826901e9017621b8e45014a02ec05f80bd1a9238dc6fd82a30202391c02e80010169017625d80e5022e3072011ce4500ba03c46d080b11c7e008c6458c8d078e0f0c1e08e4d1c82390c21283ab1ff9008e0788da11c8e08046a480bd1bf6039472284bb17da02c471f82011a9201746458c8d0042008c6df8e15084e177a05ac047016a080a058ce47040235240788da1017a37ec072805d085602c2078ce4700ba391409a8e3f01e20b3c1ce40f18446027c04e80f11bf6407471b82011a9210dc0d641358446027c04e80f11bf6407471b82011a9210dc09a81ad8ea606940d681a91c2a319471a432b8782390a09ac223013e017404e80f11bf640741008d491c8e39146458c8d01c636fc215842705b62d2409a8e4084470174722839707360e9472186531c7d03c61008d49003e391c02e84371c8a12ec60e80e50cc6199c3368697022637741958e3f04460e5c1cd80f0865708046a48e47003e10dc60e86630cda2f1c722420184023904215805c840302ec6d08e4700ba39141008e3f06560e5c1cd86531c850cae72283c3018237ec723843714961c3c3868f7b0cda2a7416ec0bb1b42088e0528074840303046fd80bb1b4239141d28137149504d671b8e15026a3f447ef418f9f2210020b2cddd01e3375472140b1817635247208437014a009402a86611c8a3d6c11f405d80ba3914043ce4900f312d4723405d9c8a39241e28437044639040588da100ba37ec06080c51a9238dc00f80771c860e6c085808704021e3a03bc0c11a92007c0628e3700ee39141e28437014a01e41f3878f0e1a3554336874f034a06a417640799c8a027c1cb83a51fda38fa02ec0690096391421b82b500ee39141e2843701e235240618e3703ae38d402e870f0e1a3dec336807923e6390a03cce45014a02740b28fdf1c2a31940d2807882cb0e5c1d2877305ae38fa078c1031c8a0f1421b80a5013e03c4387873707ce0e5c1cd83a51c8638fc611900681e3007c21b8f9106fd01de72680771c6e03146fd804b086e3914078875f0e1e1c2c0c787330aea05920c7c4371ef60cc2078cdfb00d2391421b82b480ef01a40258e45078a10dc052809f191632340ff81dd01720ad4387870d0e1637ec7c8866d01e21cf406081351c7a37746a4810b003e390c03b8397074a38fc70e86228163088c7208e490162392472182d3017a37ec08180bf1c6e012c72283c5086e02940c78e3521221b120c7ce43017e02ec722809d031e04d4159c1bd18c904d66a48d55026a38520c7c2d31c8a0f1421b9034816302fc71b8e45078a10dc05280b10cc219a47ad8705031e0f9c05c82cd072e1dcc72640b19c8a0f1421b80a501620fb20c7c4371c8a0f1419540b1817a37ec0258e45078a10dc387870b1ef6063c86480b0831f02fc71b809f19160774726818f071e3fe447b418f817e38dc0eb8e3503ba393405d8d49031e3912111ce451c920f1411182b31c860b7419a8da1017602fc6a48e3703ba)))) (q (q (q (ReplayFast.packedGroup 6 0xe5c1cd8b751b41001e011800f1b4200d471f8007072e3e2a003c00f1b42009400380471681001e0038e45097202dc0188e430796040c037802b0fba003c6d080351c7e008c0ea804b00ea073472681dd03c638dc6198e3480eb3914720834f0062390c1698f7b16a63912025c0071c8a12e405b80311c861c3c1f54035804a003c6d080071c8a12e40188e43005601745a04025800e391425c80b70062390c1e5805b1b7e0d0c0128e3f005a0b441cc83e70e1e1bbc8f88e46804b0094720800f1b42001c72284b9004602d47c540258686003c6d080071c8a12e405b80311c86008c16980351c7e2d4c7bd8024806b00c472182d3000e391425c80b707960e641f3870f1ef62d4a012c70f0049001e0188e43000e0f0472240079c92001c726802300ea38f4052804b006a43640f0404b9c92012c1ce403580ea38f472381010062390c03786eb0d2200ac0e38e44800f00d47238007079a01dc6a44007800e38fc03a8e3d03d2391c724842b1c82012c72280311c8601bc01180b70976487c382802581e23e2a003c0751c7a07a40808e470062390c037805b1b7e00ac20480251a92027400380a71b4201dc03c80311c860b4402d8dbf005a00ac17b86f1011e0342053c3a1179902760188e4300de391c03a8e3d020207a40128d4900b636fc04e80771b4202a41d0924f1fb1027672380751c7a0274052c0b71c8902760188e4300de04040f480251a920b4402d8dbf081200b47c086ef01620bda012c04706c202bc79f802480f30e5c61a40759c8e016c6df802b1c8a12ec03a86491a9101d67238e45004639240078da1179e393403b80b7097601d472080311c860b4c7258cfb1ef61c3c0e0407580462f3c72680311c860f6c03a80a31a1607540f78e351c6e02e438982af0e0238fc2bb82d506da2f5203bc3431ffd01d60188023216a342c7d74035801e3682018c00f1b4200d401880771c9201d46ee8e4700b636fc0158023010a0eac7228e3f06b212d4204844300b636fc063802b0e421a043cc403580ee00d4724407780f2003c6d0805b1b7e391c1d58e3f081200b47228359072e01d46ee80c7005601dc70a87990d0e1bd472584eb05f501de0078da11116003c6d08079013a0eac71f802300ee37ec43a83011542072204ec05b1b7e003c6d08079075638fc722906d072e01d46ee80c70046020c02d8dbf1c8e10240168359005600c401d8d491c2a47b433186ed0d020bec8bc80d280f301e400b910680f3003c6d08023010901de02d8dbf1c8e01d46ee80c701fe1414722407580ea09747244075801e368472280351c8e12d4244805b1b7e30d41d58e3f20da1024384892680c7008c29c40359c8e016c6df8d49004200ac1c08e44804f300402a400f9c8a02b402d8dbf004e00ac72380351c7e0d642048bc700ee19bc007817a806b391c722805b1b7e009c0318e4307360f041b2803480c7027416a8e471c8a016c6df8027005601e40318e49096a0f1401a8bed072e3524760803706da41da031c09d00f2391c722802300c637ec25d80750215018e04e807905aa008c085805b1b7e009c0158c0501ae0e5c76084f10892018c6ee409d9c8e391402d8dbf004e39041a683c3006a0e5c1cd8e4305ae441c7228e410786391c01580231c9212d45f681bb1a9101e61a1802324a60382031c05b1b7e031c3308663032619b40778023020e04147248e3d07ae342c62f80e280bf336434a8a0680bb47b480585a280b7016c02e805f0d12016c71f8e47215e35241b0806280bf016c71f8e4700ba12bc01586670dee1a248578d4906c2111c02d805d00be3904344842b1a2a1c24017406380560292012c0251839017e02e805f00b61a2202fc09d1c8a391c02d8e3f068e017425783c3017602b409b83e680b7391402d8e411c8e00ac011834d00be1c3c7c880631c8601e46d08c050ca2352203cc3ab092d017e02d8e4100be44a4723834d0786017425780791a9202cc1f3839706ea478a03cc0230ca1018e723834d1c49017e7208e47069a0f0c02e84af0046018c16b82c11c863e2c6d080ad00bd018e20b84031c82391c1a683c300ba12bc01584430e3e1c8c7ad870f23e6390c216849b07ae47d480483971b4202b41f3405b8082008c02d80631a91016e722805b1b42007c723805d095e00ac03c83970736390c7608bed078a126c72440798056391c1b38c050cd21c1433386970cc619b4053805d095e0f9c1e283c7078239247268e4304ba0d7c6ee8e37022601e46fd405b9c8e00ac72281171a9202cc1b381150e1e3e4490d805b1c2a222c70941178082008c031c36d00c504567228023092e391c02e84af01660d9c07840b580560d0c1b68d491c9602cc078870f1f22016c05a9108821714e46a440f1872e0eac19583e680eb029c0158c0500ea199c5f08e4881c738d44448e3681c339146a483671c8d035e60280a717f102c61cb83a1186a368203ac0b70056007c60286630cce19b434b80751a32044c1cb816480bb01740588e3e80bb391c722802b0046017472484b5078a19446a491ed0cd21c1405d876080bb0b9c02e80230ca20eda05dc023072e0e9424b8da0816b222c715405d9c8e01742f5885c816301748ca40a5980a02768a08da080bb391c72283651c8e391404e8e4100ba00ac2158e49096a215204ece471c8a) (ReplayFast.packedGroup 6 0x68626d9234833b18e466c41998af6163a0cbc0f71df1065615b8ebc83272e3c092418f98be1b3a022c5670c8e085461780450ece12640488702830f17fc672417f9f5a23920becc8f01463cdc31840c1892a03040dd8ecc8227047c0898894821f1ffc08788ac82f718043be86d1045505b635188e482cb0bc43be416391aa001482a416198d20e9c8e7415788ee1b2209dd247030d04de2d08135800a1782096c5410cb104ae2e6832d13ee18040ff81410db239540e540a98ab202a208ec5550bb9045e1288088822b2264066888e822735141a840ad815a2042085c1e71a2d041e2718be4820b172415e410383fa2e2a07fc56516bd03c62fd84db0ba215ac89f8079044a2ba2077c5c7045d038e023890a81c3180c0ca40d7800a3ed2069c4d9177103461e7857c81770a64112904308ba3d22020c0410f5102e65858fa1238d02d6373853a8167018c67240b1807a2fc2057ccad0111022e1cb808a815b017457e40a78be642f203bc6370cb60a645a1407189062692023c04700ee191403840998b0a240a03cd1c309f9011e0238078810708943ad4047893e128404c85630c8a020c8988c250d4e296c04185630c8a3b5c2ca80c3008e1ac48898f7923be28f204cc49f0ac619148c4408f8ae2255a041c0770906132403b881d0906158c2e88645014e296c04184cd0c3e16ec2dc85bd032a0bbc1038098810701dc40e80a714b6191424181390132158c056808f07ae020c00b8071072902b603b8645103a158c0388386814f01dc40e84830ac6191405780ad07720e1c1eb805d057e029c781827a815b158c32280ac815f01dc40e85630ba219142668387015b222c2ca40a9831606ba053c1bf032a259203cc5630c8a079c2c540778ac619142c581e70ac6191437e40758abe1aca038c47b18fd018e0a0802e80bb017403a861100ee00541128c6f00f211fc03185650765018e03a805d0c2201dc00a8017007a018c0388355044a31ba04fc5090a1d021e0b783d5239d01de112847f00ea18e42b2805d0c222d343058077063e4004142808701060ee2043c565236210ca03bc3fd07160d5483d8ee880eb11fc397847f00ea01742b2815900ee336444583b880ef11fc2fc807500ba15940ac83270ba2414c795838906aa0b8c0ac813100ee09cc3258c79184901de09790ec80eb0cf42fc856500ee01d41c5807106aa0b8c043809f044a2cc414b921916fe162a04fc05d213a027a052c6e5137a28a40a28a82813f159423f807700ea01c41c58355010e414c1c48b3107aa165437e80c3172208ec6fb8e2b1a8902763218c6c803b105400e40998aca0ee432a808f817e4712043c6170b6e09c203bc07500ee01e622f807080ef159402e807521da04f409d807105c601dc2b285f90b1618b413686170b8901de02e80750aca0e2c876813d1dfa0e242ca8c251f5204f409d801508fe17e41c280bf194625c48b240758aca41d402e847f0aca40ac32a405d84ee01d402e806300fe01dc56a80a280ef11fc02e8c2c80eb017423f806300fe065c61680a280bb2d3413b856508fe17e422f838900ba01d430f405d84ee16dc026901504e2342c03f805c80eb0e24649838b169a117c23f82770aca01d477c801b18a602048b2407584ee074c4cf808121cd018e2b2907480bb09dc2b281cf03a645940cc8c5280b7027c050909b1dad016608882a90981015e0028ada80ab0a64112876c809718e4024c5650b21011e3538a5b09b60eec4c6805e806b16fc27c842080630b7c216402b84fe150a013c2150ace09e41498cb10b063d4c0b08466803f324c66c401d905e20fc0a288248023120c017400f936a2b9c5d88a1f157e18ec53c4003804e3eac4cb800f0bce17441a18091000e007c0088005054e254c2868035008e25ec0188da31a4e36ac1f7802b1eca006c330801d007e016465c8003019a269a023c011004e001c2f38fab000a254c286800f0122265c2e8817d1aba00ac7db8376806b009c4cb82a702a604bc0d08ef721a900c6013800f0022001400384e7068600c46a983ef0d521c1c29e4031802200142738343221500ae2148edc8023007c0138007001e0d0c6b08031002236c40158e58803f003c04889970ba200ec64f833902ae05b476e40118062003c6b08027132e001c2738343025e3f6c7db8db11cde007c5ff81b5206e19843318e611cf23d9437681d902c6004417c839706e500c60138997001e384c0da8027001e384c6b08091132e001c02485d10686396403681df0c5e091c1898c151a2a222c7048dcb1cfa36c475480df056a035c7408bdf0a6e3eda015c79117fd009e0138997025a3edc35340279072265a012d2472311008e25081e6804304e44c1400f932e003c4a88fab0f16030c66c86392269003e1f2858e800f3914725805b1b7e003c6a48021000e00c4721802b078202cc1b480550cd21c14215808707d9003e00380631c8e39140188e4300b636fc0158e3f005a0b441ac839908120bdc37886f70132392a003ce41000e37ec0188e4300b636fc0158e45001e3b446a48bdb004202cc013400f9c8a001c6fd8e410062390c0118c8b191a12bc00780251b4202b41cd834f2499009661a8057075e0b22007ce450062390c72083c91a922f6c0038dfb0062390c02d8dbf00560084059805d00aa38fc334870507ce)) (q (ReplayFast.packedGroup 6 0x313462387e706fa1fc201dc56509b6296c35380d100f22b0c04c400980de01b488787c6800306a400487bf00021de43ab86d500de01b43fb817f09b20a642c685508013460c00087790daa46dc0bf40018262001409a85e50bae1efc074800923060002004c5db222206c40299144800301ac0368001001203f411e8de0801304c409a85d701fa002404a806b00de01a40368d991bce376c06e8ef102d6378c6f28de90f0e1aa2000c0fb109600ec09881350bae1efc046819f0e4a00047788a650a4500060d2800900020254035806f11da37646ef81b902d637ac3508173029d023609881350bae1efc046809701260254035806f01420a740f585870c6a03e46ec8deb1bbe05cc199842b1be500ee09881350bae1efc01d80b1025e212c89d8f5d204606f405080fd11da03e67788c6b0a4502c631c8131026a175c3df85f700d601bc034806d095603f46188d991bce07147958394807704c409a85d70f7e183c25e8f5d01f2185409881350bae1efc2fb806b00de01a40368d991bce00ec1d680b1091903a60988ca517fa3fdc8bf80f900223d840744133831604c4002819d02661ec40ae80d703221fea0cec1330f6204c406b818b034e1f640c8ca990321062e098813301ae00140c587b10ff22a640ce41a7828205240a581310266035c3d887cd0f920a2c013418b826604c40d6818b035a04cc0988047036e1efc0d387f51d46026c3f141ad826604c40d480d70f9906a6023801e834f035c098419d8bc2175c3df4191a2ea1efa0c5d1b7036e1efa099c7b10ef204cc3ab87bd19821f0a0bfc7d718ce1f6a0b3cc0d005d04ce0b3813282db0ea40564167944a04c4323804702ce0114044805d01ed011667481b5008a31920b3c563222d04ce3d787790daa04ca0b1c8d518ce1f7a0aed05519b63302099cc670f5904c62f387c481d301ac036823b1bc103467928c20814f09342578067117623ec013895480cf01ec033800504dd01ee06b87790e8e18f40d284e700f5021625984b1208d01ee84e816280cf093c002807b00ce157404280a7217a17c446a40a7834a11ac09289ff0ba6017413d8774810b315c05388cc80f710bc030406780c200148f08fe70ade235421785e50ef21d5c7fd8b0b031233a44614061849e233a022c28d1646385a020c17f119d00de09c89ea8063200c0e540218ba612143ba400d87ee021400680210b723d3c28b4021801a174c005802107ee2a6a010cf4f196d0036006803707ee1474006803717c6002c042813907ee174c30c8607090211f420c8ca30042059c114804109ca005c1708031094a43d2020c33b240e0dc201bcbe30016021409c83f70ba632bc0988cb70f56186430383110a5605b2006c301001a32dc0208085001a3de40c583f70ba6011430384851a02047c017897d021e00dc1258e05122238241b58d30808b0fdc006841c808300341fb8bc5001a3de4005818b07ee01142108607008227a4030890a808b0034005818b010a019c074804480cf174c5e88ca280c32e1c0178aad1656215c3068ff4808b04e41fb86050c0e19dc210803702650106006800b010a04e41fb85d319462f4421080410c320b7c0b64041810a328c006800b02720fdc2e98421034e1864099801702d900362b38067001900860ae807a801b1a2409c800b03162e3c07b80d5002a00e4019908b23aa074c80b84ef144a33e413e823b18b200340178b5b058e043c3b88bb31599003624289e48017062c003c0850272174c2b5800d1946137c26e8007001608ec0c0806100724754010808308fa4202005c085001a328c26e8152800f000c042800d1946137426f83f718f215ac0c5813900821204242847d05ca006c0bc8153001603440308039008a001a030c00d02f232da020c3f7001a0e8c06a803f00810036303923f0b7220d407085f9010a0fdc20d8e0b001a0fdc2e9819101223cd403041918b720bf20c5ccb50b1105b62728c1102bb005423240b187220f640b640858b8202149058085044e08942de813907ee174c82d8cb708360b1430c807a810b02c4113815d003616f40bc82ad0606089409c8af1010905762de8179044e089409c8bf102ba02c611382250272010c058416d844e08d400d41339ffe270c030413185fe32da003c02f023e092c08780071bfe37dc6988e011b3a05d41d0899c822732546db410f96f2205204cc5d1060a0cda03bc16d119d007e03b92470c7202647f6801f094e45cc298401fa48e18e400f863919b218e49238f0305b201dc04c810f0ac6162c50385c109be3c04089831b1939044e31c85f7090e0c9c130827a821f491c2fb8043033a324c0bc8f2881331ea42c191b70226158c92385e7013206747818c930262473a04cc63919b20a4c16c8077021e160c2f3813b248e1a7c64980bf2392092c1a28098822705c47718bf2821f46dc923863905b212dc1a084dd207101de3738583248e158c09d819d017e15e418a830d1e0618e40c7869f236e0b641a0811300ee001408788ef05b2201427a818b026640b4527418b991204944938b01095a279a099c63903222422087c52f24120d4203bc583248e067478191b705b21b9c1a0869f0ac604ec05f8579062a036453a8639031e0c3403b874306b501de08982311b72372c57a8c6502662c64087824b100a371403b818b0a31) (ReplayFast.packedGroup 6 0x142f28fb5009100c6018806700a6002402380050bca04d42eb85a11f6a01bc5db8bbf149221640fa806080df08942fd804722d233cc19d916100de14ac192406f950a0b6a033c03100a600242ed807500ce01bc02980050bca3ed4004808310bd01be112805d0e1203fc592849f017a021c6224031801219140378031090615943848c7701fe2c9424f8c450afe05bc2c880f9041e21e41d94031806201d402980051f6a002402385e50a5a24f4041868f01362bdc2678b2d13220414551409b886a2cf45c28243046d020e023800d0d122e6c017407580a6002402380050bca3ed44858441110100c60298009008e001409a859f1f6a171c1a180eb19e6018c085848900622d5c75d8bba806301bc0298009000a04d42cd859d1f6a1694085849f22d20cec041829f211a0d8c3588cf301d6011c36d807507fe154c4fc8a850d3e0544018407585ce1a3c4f6406f80a6097c09a4067826a175c00285e51f6a2ca4524843523c22e04030c00d1459014e0048047000a179409a85d70b361674652917b00d212848f489e90e120ac4220846f07ba14544f64009800a179409a85d70012014c54c801f128210fc21781350bae168400285e50bb62214441887f001a2e844184053800a17947da8053040a201421f8b1a80a701bc00285e5026a175c7da80a70135002600285e5026a166c7da85c700c201bc00680670336045c0a080530876233c5108b511416002403a405380c204d42eb80050bca3ed4029809b975e10fc4434053800a01840378067022e05040cd800d026a166c7da85c70136014c57b8a511706002403a89ee80cf01bc00680050bca04d42eb8fb5016610ec06080a7145a019c5db40c19216019c4f740b39752019c51040a78676041c1fb832119a245a2037c0050bca3ed42264061800a179409a85d7003e018409280a7119e249c21a89e900de2e945d5849d1365029e092801f000a179409a85d71f6a176c218843b132201bc9028823134612745be406f8af61974122915680c3007c2fb80050bca0fdc00680b300c210ec05389e880c3003400f85f7026a0fdc05980610bae1684467806f14322e9432e827d15f626c2037c6390bee019c50d865d053209ec0b34061803e17dc00285e51f6a01bc1fb800d01660304571806113c1030621d84cb014f2f8c017406f803e00142f281350bae3ed42ed8ad900ce277c0378a951522029c5724049808e01240c280a502b215943848b250182046415b867f032a1c0c08d91ae8093034463b8709164a2f0c08c8049179e0ae416140d1808e0612059c5d31dba45ac0ad841e816315a47ce40a18f3a0602004cf050ef6002204cc0ef0b36169c7c6400180023d52009c0010025025e0008fea81270004079408382de1482031c93d00c601e62f3893a80c7018c4378079000a24d414980930106009a049c067034627244b1849d142501e602389e900d31dac25081f080c701e40348063148e27a454b8aeb0112011c0a08b0708ea27dc2ab8b0c80c7024c0318a5314da12448db804714de32a42eb800515b9018e0498063156e2a9402381a1154e2ae42eb8005071a2b4455d406380c61a8c3688783012e07ec09a40978126087c0029045087e0b644394093800a024c51981691549024e00285f5012602561a980b28127294c2ad809302be2c5c32f409394a6156c0338ca91392197c54a844a80d301e404a86390aca00140348a6d0922456453785d722ea1de446a85550cbe11ac890854a80d300142b28093156e456455c85d700d201aa049c21f0aca24d444d9159029219ac49b407980f2024c1cb8097000a0a6432e8099061245fc03389c9030e47848148a12813329b45078adf17262e548a189ad0bae15640db81b30cbd025e04980958e2a241a049c079035202360ac802e80f3176c037c2771e8a089414c8a9503e6473a036c00500d717843bc8f190d46238a034c14912fd00ee12580d9023e043c0894009826e08b2000c7c300120004098800500c60572004c001026200140048cc10eb21dec39d80d70bca3f4c173905b007603a43f584390f4900ee037806d024a43ba004c001026200ec03387d1001204c4000803b00ce1f443f9800500d217943bc87290daa01ac0378c4d0fde01740b14069826210c4004403b826200ec3bc80d701d21fea01dc7290daa120c0008131000a01ac03788d502c6478402e87d10fde213c62685d30fd1002600687e880031f0c0008131000a00243ac877b01ae04d42f287f90bae1efc03481311f86066c3f184350fd500260988133000200243df85f10b8e01ac037806d007601a43fc87e501ae155c3bc854f0daa1ca426885a904b23aac3ed87ed044a123c0ab87e680d304c4002806f00d201b42e884db14b633b404685fb044a01e42468e5b056636ca046c131000a04cc150806f00da3d7472d829f08c501e62fc856309b601e43538a5b0ba204c4002806f00da089416d8847102204bc72d403b8262000400487bf00d601bc036803b09a216742d485ab026a1de478c86d50e5202343d1804714b604940a0845704b608b43ea805d0fa50236099806b00de01b43fc91990fb601743f68c4d139a1f9a01dc131000200243df806f00da153c2a885590ade00ec3fc87cf011a1de406b408d81a21594099806b00de01b436a872904b21f6c13b805d0fda))) (q (q (ReplayFast.packedGroup 6 0x15c0358063174e00a451f8023127a015c00480310eee1e0c2ae855b1d4a1ba44e48a530c8a120c0388a33235a459c823406380ae01b400480050ef2018c017814101162c5c529855b04a9022e78c874720a208b406485ab0556108a031c06300ae12040454063812a01b400280090ef2018c361800d13b1025602b806300121de478c908280c7018c400408b803a213c58e406380c601b6036805680d7011c5364063919a01e4002806b01ae018c5f1809480c7007403c806b00c618f445a8057095e07ec49290eb164211ac427885a80e7011c02b406b8bce015c25788cd127607ec2208f110ef21c5c0358073124a3e242d6841105e601b6023893480d7335c02bc5e7005223d4499893b00ae2da4004877900d6158c471803d02da06a462c806d0d9224e42ac88b480fb00f40b68efa80db0494163831508b101ae02b88e3119a013403585ff00f901ae62c80090ef22da436489350aaa24e202bc8cd00ae0504035405780ae01ae35186d10f06002449d40579276022c0178d1309ce045c33e8a5b000a049401180d7001224f421d83e10f0609fc09484b30b263a9c37487b7126e0a9408681110ae207742b08096805300a4499804700da029446683010bd224ec00b893d0baa00140358031015e1a241738057018a283a036c01d00da17ec13a83be80db233418085e9127600243bc8f19002e24f42ea802f028208b4036821d04ea33a40978544814b233418085e91276005c49e80470149031600487791e3218f41cf8ab6814b284c31e8b9480e30074038409d842a0afa014c8cd095e17a449d8017127a02740188125058e00345d681a3005218f44dc406b8bfe17bc08e8b8c805317a449d8017127a1754002806b028200a4017409d9272156418088b480fb24d4436820880e7033449240558ac619f47e1830b0dce207c10985b4809b008c31c82991eea01340178073139a0034780805480e7007423e8b330ec5013600e82991eea323c2c082250c7217ec2b2805d0e06082c892807d18860c0c4e68055027a006a00ec513003a013403985b30a3e0cfc781404d847a3354002804d0ba2173c0ac809c803b16dc2e7801d03de07b48e7401d809a086c785869f0ba205642e7824b17a62fdc62780db003901ee062812080e701cc061924480e701cc03d85cf009a17440ac8bf717a6092c00e80a5018a313c06dc0e5199d02962db8d0f048d01ee10c82950b9e174402681590422174c03d88150c862f2c63682bb1892037c8d7407b809a17440ac8005190201342e885d3014a036c03d820d138d01ee06d800517d200140398c9b009a174400e84390baa0a840ba80dd0f3e3a9c08481e521621a9403d86df12ba2c8414340dd8ade275206dc04d0ba200742e9840b0baa00140ac8073024e1744026818512ee3c0c2f19001135901ce0f68171002a08f42e980db00e5035e2f3891101ae037407185c7191200243bc872d0d910376463891101d2037448540e9808e035e0758125001a03a448580eb024a244400487791e32231c55688af2096032406b823281d7244407585c7191200243bc86c9121e156445740eb922203a448585c7191200f400487791e321b24487855701d60224549853f148503ae180819b118e244401180090ef23c6448988dd0d46050452d88ef00ea2432074c9110b8e3224004877b01d21cb435940e99222231c06ec8771129035e0a288948047008c06b812501ba17c4059831711a9037601180d709ce00243bc8f19024a171c36485550ab619d448f88d511460524820822d11d2087414c805d0eb5035e0d48023125224fc4688fef23cd03460048779024a03062e386c9016717f42f8806111a902be1e98ba723c22db2011c3f3004502665d384910d91008e6528099174e00bc0a08023000a00243bc917f13a202ba04ccb37005e05040118047000a27e404c40af8b8e1b2404c84908047159c2518c9300462ad204fc1150ff901962ac8fd711a900a62b48a0d015e121401483150779005e0d48016804f18cc1ef8630802f027c03283a70c42005c1a180630be6171c00480270ef23c64053846d0cea1b22053c24900ed027e034801680cb0e9c29240178602061404f801713d20b040328322813f27a404f8cb10682029c8d48348814f27a4658809f06821d0a04fd1590aca15ec14d8184813723a42ac88aa811f23542ac88a8811b0014092898b166a3efa043cf190bea1a8c34d401f808e176c00f8067008e00f42e3800d0105019e276803d001a235c475803d158a011c09283010ad6019c00f895a81070494563800901121de40a08f190d9204fc35188e90aae237a033c8ff007709fc09c812a80070c042f3824b00060c04023824b001a00ec42e8af2807b08940d4803d01e2019c1ef8a01007a0f7c1ed913f04ee011c18081a901e207e4244824b013e254c002800d00062174283406784ee262201ec5fb227e15ac2e8822509e613740a9913f04ee17442b582250bf613cc26d81f909ba06a41808503007a07fc0418319011244cc4cb85cb0c7e473c13e8066810715ac2e8913f044a17ec64f84f2807b15ac28181d3007a327a03ac571005501be80180ac80cf254c4ad85d9011e256c7f188fe80c3001404c40538be62f9a024c05d011900c60048779000a171c36489ab168900260048031035600c402980090c8a) (ReplayFast.packedGroup 6 0x3cac0504009805200243bb8ea50056005c010801f006a00b400487791e321dec2e380230ab2014c03b8145119d00b62928000803f0c0400040038002004400487791e3200ac09280170042000c0168145016608cc1808125003e015406b8291011900b6001801100020c0400487771d4a1dfc39887791e3200ac0928017000a007c45e85f1005e00b4351821f0282296c46088bb0baa136431285712142144424483f1065210b2017c011002e0004180864700121ddc752802b008a017452d8035005100b62e3809b0d91007e323830100121de478c85c70112050402286a3158e2464364400380020c0400487790056049400b85c720d6023c3644001802200bc0008003011d000600b8011005600bc000801f004202d400487791e32026c8d186a3117a050452d88ad118201d445d401f80121de478c85c7003e24644e8809901050006017802b0022005c010803d006200044c785590abe247a000c03d0bfe00243c186e90f021ce43bb8ea50ef21c5c78c800500aa017406b8029086a26647b782e7005a0ba4353808f019600d42ac806511fa1f044ac89430442016443d83e105020a0c0004035917a230445b8d07117500c6008803d005e00c403e88b30ab224b2018c225002200f42fd802f00121de478c808913a227c40a082330192328c26f803509ee18742a2402f80121de401580110b8e00bc044814101a2021c0188841058e17ec0bc8b8e806300240608778805f005c00487790b8e00bc01886c900ba2b1a017c011005600243bc8f190ef6171c092904b00fa03240208053002600a2015c0470021008e45e88d5234623a2009c72b0023004c0088017129e001433a89ab004600ac25f8b3f137100ae0098763005e017447388d1213a464a011c005002e004c0118123002e008c01580130d7a31dc5b6402b800a049400981228047004400988b90ab2252a008c0170022004c4a740118022004c4a54011804606ac2b380230022004c4738645002600ac47c4011804619142b380051f6a1dec0098277012a01c4052846b002200a40a0806b23020182011c013127e00147da87771d4a1dec0098023230200dc4738277044a0174014812d245500de7da87791e32004c4688fad001a3fba011c013000a3ed43bb8ea50046239c4d5801310d626e404284e111f1008e00280131356284402e89b8802f06a401180170bee0134024848100e600bc01b815880e7128c65286390aca025c105827b00fe05f2024c1a9009a012400487791e32008c00680a68093008c00680090ef6171c024802900a606a4011801713f2121406e40498046005c23e84f7005e06a402480da804301cc0d488a700e6008401e80908043024404e80bb013a008404f80930876035c5f188988127027c010848b08da02740398091049a328439f879716e21de43c083c703d21ca439c8cc7016e0404063837908a211541fa80ed0d1a1e9c04940c79df6226204fc0210baa17bc00288a307a2223204ec021095e1d9444688970abe00144d540918026227c447809100121de478c889101331a8c0a081168123024444788910132175404f8f828133008c4534091804210fc3fe4021804201ce009889e8043011c44e4013813201cc00280090ef21d1c010814120aa004c59c8005051200243bc80130b8e156c20280e280e7008400280090ef21d1c0a080df20aa004c48f4021805e004e07485c7000a00243bc87170122035c00985fb04ee008404c802300f201741488029031a033c65f917d0d910086074800d01d2004c23580950249004e074800d0026039400487790e8e024406b8f3111c1004e07280090ef203642ff80e90042001467287471fa60b9c04880d71e62050c0a682eb013a17e422486d51e320e5c7d680c9170e008c092807311e61ecc0098fad018e095c4984013824a12bc23c801281b30364072c02100121de478c88e9062e1a8a06cc009162a1de204ec09900121de478c8021013a1a8c0a487170122035c014818d004626a400487790042027478c80d90d4605241c6811d1145036601080090ef23c6404e86a3029202645bd409d81d2003400487790e2e024406b8029031a0e340118ab11566155442d85dc81330034074409197c6008400487790e8e001407485db0132120c17a8095013a092c06c8fd3057e0b9c77980ef012201e206ccf191f7e41447d6814913010266074830117c6176c01181250042001412583fb023e03642738555101e3efc6db402b80121e0c3748fc51f6200aa010c0f1013200840114099813200243bc874711aa15540028fd305ce03ac02e819301c903ae004877b01d600a204cc0f111aa1554074856d0906029404a809881e304e407440ef9896070c15f409980121de42e3800d013103ae2e38053119d03a607480090ef2001407586c311a903ae45e80e9800a00243bc8747051e4152072c5c70d9226ac51d40e3928e1b2206fc55b03a1037602680db84f6025a066c5f9226207da062c5cd0f1102ee02e802880e715b4241807280df0054040826a803b007403740af803a02ea055c01d0155029600e84cc812f00743ba4095803a213a045c01d14e501e600e83be80e70074773406d803a16fc165406b8b8e295c2068ac880c710f406b40578aba3e92014c07900c6008c49e85ef00e624d401489390aaa04744368b7a8053)) (q (ReplayFast.packedGroup 6 0xa41808003007a44fc3738139004e038400f802304fe46840128c791d920232003c03d00c2001c00a800d006e000400285550026002435d8090802b00b404a4007800e005400f40078bf609dc00c8079000d00560048019002200f400080050aaa005407385fb04ee01e42e480610f121c9c50e80368033006c11288db03120054073803d0002001402085550031005600d90168017004c00a801d0022000c030800b005300142ac80348017173400686dd1e26170c38d85ad0282002c52a8412803b0044044801d00ee170a00ec00300c10056032800d8bce0074014800d061e0c5418391a9002a00ac79286790086013c0668684802b05e4014400d996e0354014802f00520c6c00680150e9632da017c31b0f510076014802f17f6024402380330072047c047803f006200741258087008a34c201fc029005e011c01f88c48063023c08f8030808f00bc014831b196d00c61258e02805f00a406a904b1ef20244017800d0022023c0018031006a010401b801f0abe018c5458d0c8063010403d8036805f00a406a8cb8805316243078f090b121214006806b0002004c01a814b005217cc23585c316ee011a005c031005e051400540478b9205ea022c05101ad010e2248392805311f4014402d88f600a2015c5f90051009e0aa806e804b16ec036401d890a02c200cc4710b2d005e03380828023005c66b8010802f01140088093000a005c0a3803500e201f4008856d0272029200bc01700e201f400884d50aca029402e8021027200d4054802304a615bc2078012802f004403e8ca5003d004600b805900aa049400283f91976032400885ff00ba1e8c0108453011a0de48c887591e0a3eb4009401780aa016402e800100aa0494010804500262f8c06b853517d60012008c003003d003e3518020800740b40078003005217cc00c8043003a18e40468005035200048458555004a004400b88e5005611b402b80c50b5a1b8461e802701a643f475d40178c7200140d48001004a00440248555008602342a380168023000c014801d119e11b40128019010a18e40d48005000215548458043011a13640078a8d21de15bc1bd804b004d003e0d486391e120044007402780a600b4024804c8023085c09d400f8002000c021801d000a022402c80272051000e31c8c750032000c007862d01ea42b2007c6390b31000e25380030aca186431c9119030602aa001c4a70c7200642548595031e011c0d4835703fe007409285831ebe446434f800f0472179c001400f82b23b2c00780891769000e00c81a902b2446413e801d1ebe01fc001800f02ee0042023c6390b2a12a464940198032009631c85670049009e04680470001006631c81a9053245cc31880af0c361874520805b0b0618e414c802722e6028c05f8019015a0ee4061842b18720dd4570405b8532160c112804302e22084598816101ed01260a586a30d9a1b1c39a86d3043e02e2023c5290089010e0cc865d0526010c32e915903de14cc84d40438af618e42cc91b701ae07fc787865d04fa007401485f322b2154c2b392471e0640b4002808900be000484584d502ca012200ec3f3205a01048168ca5005200141bd902d000a011c000806922f61dac06b801d011a15bc29389e2803b001406b84e7194a1dac8bd91e9005215bc0468527003a0fcc03a8a2f009a052c029401d81ae45ec0468527194a00a48f484a117fa139c2b381390036022c07d8bf500ea0c74659401b801a09dc2b3801d0086072c0ff801b00b609f4002803d0106026203dc3e301ad010e0a0801b000a00f402140499d3a0122021c0010082135c004401b80f609dc01e805d055a065c056801b0102010c1da407b800a00f4000855504ee0c0402e80290be6016c00e85b103fe4414092827d012d007604d85670bf601ec0dc805b04c600741dc860f000a00f4000805d00b20624197858a813700f4041807b03fe001402d827d01330c042f8908b00aa025e74e802280f700140c4805b007a0004845855509aa01ec02e8059013101ee002803d000213542aa908b0312016c02a80990009016e02d887480233a74008405b842e1914081807b01460c04322805b098d01ee04b809b060201ec04a84c30215026e04b83011f9a026c2518c9281370c0403d80978602159c04b85950c56163a04bc8750602159c13b8121017a073c0c48005007a000426a85552116025c04cc5731519025e0068124800f001c0028001090a302c02e805917c6035c173845b0a6a0112049c047000300044a640678002019a048c0011029023e000810e801f0004007408d8002254a044c0010c85021e00091a6810b000451c408380022d6a03fc001158901f60008b5480ef00042d74075800211a2039c0010edd01c600086d680d70004313406580023252030c0011781017e0008b4e80b30004655405580022852029c00113f501360008a5c80930004569404580022292020c001124100de0008944806b000445f40318002299a017c001141100b60008aaa805700044ee4023800223fa010c00111d5007e000895a802f00044b540138002235a008c0011309002e00089a68013000449740058002255a001c001035216ba000c00500220004001800909b6191c353915100be19dc0bc40098006004400580030012004400b80130111005e00185f90022) (q (ReplayFast.packedGroup 1 0xc00380730026159c0088001004200ec00f40018052005c00480010aaa0012004c0050052004c01e80090f363c64007814106790026014803d0042) (ReplayFast.packedGroup 0 0x2f380010602002a000c0230016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29741 : (runProg 6 (evenMask 217) (s29741,get4 s29741 0) p29741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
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
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h69 h75 h78 h84 h90 h91 h104 h107 h108 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s29741 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R (R Z4735 u14 14) u76 76) u78 78) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1183,Z5270,Z1183,Z1183⟩,⟨(R u121 Z2126 121),Z6048,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7447 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z292,(R Z4893 u76 76),Z292,Z292⟩,⟨Z1562,(R Z5406 u90 90),Z1562,Z1562⟩,⟨(R u126 Z2386 126),(R Z6394 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3413,(R (R Z7766 u28 28) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4990 u14 14) u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1741,(R Z5668 u117 117),Z1741,Z1741⟩,⟨Z2611,(R Z6640 u108 108),Z2611,Z2611⟩,Z3663⟩,⟨⟨Z983,(R (R Z5111 u84 84) u117 117),Z983,Z983⟩,⟨Z1894,Z5782,Z1894,Z1894⟩,⟨(R u120 Z2859 120),Z6889,(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4758 u76 76) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 Z1244 57),Z5297,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2187,Z6108,Z2187,Z2187⟩,⟨Z3211,(R Z7512 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4916 u14 14) u78 78) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1606,Z5530,Z1606,Z1606⟩,⟨(R u107 Z2433 107),Z6452,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3500⟩,⟨⟨(R (R Z808 u78 78) u79 79),(R (R Z5010 u14 14) u78 78),(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨Z1761,Z5696,Z1761,Z1761⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z6704 u116 116),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z3726⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z5151 u84 84),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1931,(R Z5834 u117 117),Z1931,Z1931⟩,⟨(R u57 Z2941 57),(R Z6961 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4794 u76 76) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 (R u75 Z1379 75) 91),(R (R Z5348 u90 90) u117 117),(R u91 (R u75 Z1379 75) 91),(R u91 (R u75 Z1379 75) 91)⟩,⟨Z2262,(R Z6276 u104 104),Z2262,Z2262⟩,⟨(R u126 Z3302 126),(R Z7590 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4936 u14 14) u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1653,(R Z5573 u117 117),Z1653,Z1653⟩,⟨(R Z2480 u64 64),Z6532,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3547⟩,⟨⟨Z864,(R (R Z5037 u14 14) u78 78),Z864,Z864⟩,⟨(R Z1814 u67 67),Z5726,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2722,(R Z6802 u108 108),Z2722,Z2722⟩,Z3762⟩,⟨⟨Z1114,(R Z5192 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1981 7),(R Z5871 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),(R Z7105 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4105 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z4849 u76 76),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1479,(R Z5376 u90 90),Z1479,Z1479⟩,⟨Z2342,(R Z6342 u116 116),Z2342,Z2342⟩,⟨Z3351,(R (R Z7695 u28 28) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z559,(R (R Z4969 u14 14) u78 78),Z559,Z559⟩,⟨(R u65 Z1701 65),Z5627,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),(R Z6584 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3613⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5063 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1833,Z5762,Z1833,Z1833⟩,⟨(R Z2795 u56 56),(R (R Z6846 u28 28) u116 116),(R Z2795 u56 56),(R Z2795 u56 56)⟩,Z3817⟩,⟨⟨(R u7 Z1143 7),Z5240,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2035,(R Z6010 u104 104),Z2035,Z2035⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7333 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4485⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4741 u14 14) u76 76) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1206 u56 56),Z5275,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2151,(R Z6064 u28 28),Z2151,Z2151⟩,⟨(R u126 Z3199 126),(R (R Z7451 u28 28) u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R (R Z4899 u76 76) u117 117),(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨(R Z1579 u27 27),(R (R Z5413 u90 90) u117 117),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2401,Z6404,Z2401,Z2401⟩,⟨Z3441,(R Z7801 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4995 u14 14) u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1749,Z5681,Z1749,Z1749⟩,⟨Z2619,Z6652,Z2619,Z2619⟩,Z3675⟩,⟨⟨Z1023,(R Z5128 u84 84),Z1023,Z1023⟩,⟨Z1899,Z5817,Z1899,Z1899⟩,⟨(R Z2877 u117 117),Z6893,(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4768 u76 76) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1279 121),Z5302,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 (R u75 Z2230 75) 107),(R Z6162 u116 116),(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨(R Z3234 u64 64),(R Z7528 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4921 u14 14) u78 78) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5538 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2441,Z6468,Z2441,Z2441⟩,Z3506⟩,⟨⟨(R u1 Z821 1),(R (R Z5015 u14 14) u78 78),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1765,Z5701,Z1765,Z1765⟩,⟨Z2670,(R Z6744 u108 108),Z2670,Z2670⟩,Z3735⟩,⟨⟨Z1079,(R Z5156 u84 84),Z1079,Z1079⟩,⟨Z1949,Z5842,Z1949,Z1949⟩,⟨(R u57 Z2945 57),(R Z6993 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4053 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4821 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z1427 91),(R Z5356 u90 90),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2295,Z6294,Z2295,Z2295⟩,⟨(R u126 Z3306 126),(R Z7594 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z440,(R (R (R Z4941 u14 14) u78 78) u90 90),Z440,Z440⟩,⟨Z1657,Z5586,Z1657,Z1657⟩,⟨(R Z2503 u108 108),(R Z6548 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3564⟩,⟨⟨Z879,(R (R Z5042 u14 14) u78 78),Z879,Z879⟩,⟨Z1821,Z5731,Z1821,Z1821⟩,⟨Z2735,(R Z6808 u28 28),Z2735,Z2735⟩,Z3778⟩,⟨⟨Z1123,(R Z5200 u90 90),Z1123,Z1123⟩,⟨(R u7 Z1990 7),Z5972,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7133 u28 28) u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4862 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1490,(R Z5381 u90 90),Z1490,Z1490⟩,⟨Z2347,Z6354,Z2347,Z2347⟩,⟨Z3359,(R Z7742 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z615,(R (R (R Z4975 u14 14) u78 78) u117 117),Z615,Z615⟩,⟨Z1714,Z5653,Z1714,Z1714⟩,⟨Z2567,Z6600,Z2567,Z2567⟩,Z3619⟩,⟨⟨(R Z942 u27 27),(R Z5068 u84 84),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1837,Z5767,Z1837,Z1837⟩,⟨(R u126 Z2815 126),(R Z6861 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3825⟩,⟨⟨(R u7 Z1149 7),Z5252,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2053 u56 56),(R Z6022 u116 116),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z7338 u104 104),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩,(R Z4575 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4746 u14 14) u76 76) u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u120 Z1217 120),Z5287,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2160,Z6078,Z2160,Z2160⟩,⟨(R u126 Z3203 126),(R (R Z7481 u104 104) u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4907 u14 14) u78 78) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u91 Z1584 91),Z5516,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2415,Z6420,Z2415,Z2415⟩,⟨Z3469,(R (R Z7813 u108 108) u116 116),Z3469,Z3469⟩⟩,⟨⟨Z778,(R (R Z5000 u14 14) u78 78),Z778,Z778⟩,⟨Z1753,Z5686,Z1753,Z1753⟩,⟨Z2634,Z6672,Z2634,Z2634⟩,Z3692⟩,⟨⟨Z1046,(R Z5136 u84 84),Z1046,Z1046⟩,⟨(R (R Z1921 u69 69) u117 117),Z5822,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u120 (R Z2928 u104 104) 120),(R Z6897 u108 108),(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4779 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1312 u28 28),(R Z5309 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2254,Z6246,Z2254,Z2254⟩,⟨(R Z3259 u123 123),(R (R Z7562 u108 108) u116 116),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4926 u14 14) u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1640,(R Z5547 u117 117),Z1640,Z1640⟩,⟨Z2455,Z6484,Z2455,Z2455⟩,Z3521⟩,⟨⟨(R u65 Z845 65),(R (R Z5020 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1790 u43 43),Z5709,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2680,(R Z6783 u28 28),Z2680,Z2680⟩,Z3749⟩,⟨⟨(R Z1101 u30 30),(R Z5172 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1969,(R Z5848 u117 117),Z1969,Z1969⟩,⟨(R u121 Z2950 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4071 u14 14) u78 78)⟩⟩,⟨⟨⟨Z161,(R Z4838 u76 76),Z161,Z161⟩,⟨Z1461,(R Z5362 u90 90),Z1461,Z1461⟩,⟨Z2316,(R Z6312 u28 28),Z2316,Z2316⟩,⟨Z3322,(R (R Z7628 u108 108) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4946 u14 14) u78 78) u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u1 Z1666 1),(R Z5604 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,(R (R Z6556 u28 28) u108 108),Z2507,Z2507⟩,Z3570⟩,⟨⟨Z889,(R (R (R Z5047 u14 14) u78 78) u117 117),Z889,Z889⟩,⟨Z1825,Z5737,Z1825,Z1825⟩,⟨Z2745,(R Z6816 u116 116),Z2745,Z2745⟩,Z3799⟩,⟨⟨Z1127,(R (R Z5204 u90 90) u117 117),Z1127,Z1127⟩,⟨(R u7 Z1996 7),Z5988,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7158 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨Z247,(R Z4867 u76 76),Z247,Z247⟩,⟨Z1498,(R Z5395 u90 90),Z1498,Z1498⟩,⟨(R u62 Z2356 62),Z6370,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3378,(R (R Z7749 u28 28) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R Z623 u14 14),(R (R Z4980 u14 14) u78 78),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1724,Z5658,Z1724,Z1724⟩,⟨Z2582,(R Z6614 u108 108),Z2582,Z2582⟩,Z3637⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5078 u84 84) u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5772,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2836,(R (R Z6874 u104 104) u108 108),Z2836,Z2836⟩,Z3837⟩,⟨⟨(R u71 Z1165 71),Z5258,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,Z6030,Z2083,Z2083⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7375 u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4751 u76 76) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u120 Z1228 120),Z5292,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2180,Z6092,Z2180,Z2180⟩,⟨(R u126 Z3207 126),(R Z7497 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u91 Z1592 91),Z5525,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2427 u43 43),Z6440,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3475,(R (R Z7828 u108 108) u116 116),Z3475,Z3475⟩⟩,⟨⟨Z804,(R (R Z5005 u14 14) u78 78),Z804,Z804⟩,⟨Z1757,Z5691,Z1757,Z1757⟩,⟨Z2658,(R (R Z6684 u104 104) u116 116),Z2658,Z2658⟩,Z3710⟩,⟨⟨Z1054,(R Z5142 u84 84),Z1054,Z1054⟩,⟨Z1925,Z5827,Z1925,Z1925⟩,⟨(R u57 Z2936 57),Z6920,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4789 u76 76) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z1372 91),(R Z5338 u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2258,Z6260,Z2258,Z2258⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7584 u108 108),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4931 u14 14) u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1646,Z5561,Z1646,Z1646⟩,⟨Z2463,Z6508,Z2463,Z2463⟩,Z3531⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5032 u14 14) u78 78) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1797,(R Z5713 u117 117),Z1797,Z1797⟩,⟨(R Z2689 u56 56),Z6793,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3754⟩,⟨⟨Z1105,(R Z5178 u84 84),Z1105,Z1105⟩,⟨(R Z1974 u104 104),(R Z5858 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2958 121),(R Z7080 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4091 u14 14) u78 78)⟩⟩,⟨⟨⟨Z165,(R Z4844 u76 76),Z165,Z165⟩,⟨(R Z1471 u30 30),(R Z5368 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2325,Z6328,Z2325,Z2325⟩,⟨Z3331,(R (R Z7650 u28 28) u116 116),Z3331,Z3331⟩⟩,⟨⟨(R (R (R (R Z489 u73 73) u76 76) u78 78) u90 90),(R (R (R Z4951 u14 14) u78 78) u90 90),(R (R (R (R Z489 u73 73) u76 76) u78 78) u90 90),(R (R (R (R Z489 u73 73) u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1694 65),Z5611,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),(R Z6568 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3596⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5053 u14 14) u78 78) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1829,(R Z5743 u117 117),Z1829,Z1829⟩,⟨(R u62 Z2781 62),(R Z6837 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3805⟩,⟨⟨(R u7 Z1135 7),Z5227,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z5998,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3029 57),Z7314,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R Z271 u14 14),(R Z4884 u76 76),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u126 Z1541 126),(R Z5401 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2370 u14 14),Z6380,(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3385,(R (R Z7757 u28 28) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u79 79),(R (R Z4985 u14 14) u78 78),(R (R (R Z649 u69 69) u78 78) u79 79),(R (R (R Z649 u69 69) u78 78) u79 79)⟩,⟨Z1735,Z5664,Z1735,Z1735⟩,⟨Z2596,Z6628,Z2596,Z2596⟩,Z3644⟩,⟨⟨Z976,(R (R Z5083 u84 84) u90 90),Z976,Z976⟩,⟨Z1871,Z5777,Z1871,Z1871⟩,⟨(R Z2850 u56 56),Z6885,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3859⟩,⟨⟨(R u71 Z1172 71),(R Z5264 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),Z6040,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7409 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4737 u14 14) u76 76) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1193,Z5271,Z1193,Z1193⟩,⟨Z2136,Z6052,Z2136,Z2136⟩,⟨(R u126 Z3195 126),(R (R Z7448 u28 28) u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R (R Z4894 u76 76) u117 117),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨Z1563,(R Z5407 u90 90),Z1563,Z1563⟩,⟨(R u126 Z2388 126),(R Z6396 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3415,(R (R Z7768 u28 28) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4991 u14 14) u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1743,Z5670,Z1743,Z1743⟩,⟨(R Z2612 u116 116),Z6644,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3665⟩,⟨⟨Z986,(R Z5114 u84 84),Z986,Z986⟩,⟨Z1895,(R Z5784 u117 117),Z1895,Z1895⟩,⟨(R u120 Z2860 120),Z6890,(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4761 u76 76) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 Z1245 57),Z5298,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2188 u108 108),Z6114,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3231,(R Z7518 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨Z1614,Z5531,Z1614,Z1614⟩,⟨Z2435,(R Z6456 u28 28),Z2435,Z2435⟩,Z3501⟩,⟨⟨Z811,(R (R Z5011 u14 14) u78 78),Z811,Z811⟩,⟨Z1762,Z5697,Z1762,Z1762⟩,⟨(R Z2665 u123 123),Z6708,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3727⟩,⟨⟨(R (R Z1075 u69 69) u117 117),(R Z5152 u84 84),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z1936,Z5837,Z1936,Z1936⟩,⟨(R u57 Z2942 57),(R Z6972 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z3979 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 (R u75 Z1381 75) 91),(R Z5352 u90 90),(R u91 (R u75 Z1381 75) 91),(R u91 (R u75 Z1381 75) 91)⟩,⟨(R Z2264 u43 43),Z6284,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u126 Z3303 126),(R Z7591 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4938 u14 14) u78 78) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1654,(R Z5577 u117 117),Z1654,Z1654⟩,⟨Z2484,(R Z6536 u28 28),Z2484,Z2484⟩,Z3550⟩,⟨⟨Z873,(R (R (R Z5038 u14 14) u78 78) u117 117),Z873,Z873⟩,⟨Z1818,Z5727,Z1818,Z1818⟩,⟨Z2723,Z6803,Z2723,Z2723⟩,Z3763⟩,⟨⟨Z1116,(R Z5196 u90 90),Z1116,Z1116⟩,⟨(R u7 Z1984 7),Z5890,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),(R Z7114 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4107 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4852 u76 76),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1484,(R Z5377 u90 90),Z1484,Z1484⟩,⟨Z2344,(R Z6343 u116 116),Z2344,Z2344⟩,⟨Z3352,(R (R Z7737 u28 28) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z561,(R (R Z4971 u14 14) u78 78),Z561,Z561⟩,⟨(R u65 Z1703 65),Z5632,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),(R Z6588 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3615⟩,⟨⟨(R Z938 u27 27),(R Z5065 u84 84),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1834,Z5763,Z1834,Z1834⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6856,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3820⟩,⟨⟨(R u7 Z1145 7),Z5245,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,(R Z6012 u104 104),Z2041,Z2041⟩,⟨(R (R Z3094 u28 28) u64 64),Z7335,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4511⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4743 u14 14) u76 76) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1207 u56 56),Z5276,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2154,Z6068,Z2154,Z2154⟩,⟨(R u126 Z3200 126),(R Z7452 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R Z4900 u76 76) u117 117),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u91 Z1580 91),(R (R Z5414 u90 90) u117 117),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2404,(R Z6410 u28 28),Z2404,Z2404⟩,⟨Z3443,(R Z7806 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z758,(R (R Z4996 u14 14) u78 78),Z758,Z758⟩,⟨Z1750,Z5682,Z1750,Z1750⟩,⟨Z2620,(R Z6656 u104 104),Z2620,Z2620⟩,Z3689⟩,⟨⟨Z1032,(R Z5131 u84 84),Z1032,Z1032⟩,⟨Z1902,Z5818,Z1902,Z1902⟩,⟨(R u120 (R (R Z2925 u104 104) u116 116) 120),Z6894,(R u120 (R (R Z2925 u104 104) u116 116) 120),(R u120 (R (R Z2925 u104 104) u116 116) 120)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4772 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1296,Z5305,Z1296,Z1296⟩,⟨(R u107 (R u75 Z2233 75) 107),Z6236,(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨Z3246,(R (R Z7529 u28 28) u116 116),Z3246,Z3246⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4923 u14 14) u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1634,Z5540,Z1634,Z1634⟩,⟨(R u107 Z2444 107),Z6472,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3509⟩,⟨⟨(R u1 Z823 1),(R (R Z5016 u14 14) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1787 u43 43),(R Z5703 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2674,(R Z6746 u116 116),Z2674,Z2674⟩,Z3737⟩,⟨⟨Z1082,(R Z5165 u84 84),Z1082,Z1082⟩,⟨Z1957,(R Z5843 u117 117),Z1957,Z1957⟩,⟨(R u57 Z2946 57),(R Z6994 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4055 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4822 u76 76) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5357 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2299,Z6300,Z2299,Z2299⟩,⟨Z3318,(R (R Z7595 u28 28) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z450,(R (R (R Z4942 u14 14) u78 78) u90 90),Z450,Z450⟩,⟨Z1658,Z5588,Z1658,Z1658⟩,⟨(R Z2504 u104 104),(R (R Z6550 u28 28) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3566⟩,⟨⟨Z882,(R (R (R Z5043 u14 14) u78 78) u117 117),Z882,Z882⟩,⟨Z1822,Z5732,Z1822,Z1822⟩,⟨Z2740,(R Z6813 u104 104),Z2740,Z2740⟩,Z3780⟩,⟨⟨Z1124,(R Z5201 u90 90),Z1124,Z1124⟩,⟨(R u7 Z1992 7),Z5974,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7135 u28 28) u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4161 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4863 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1495,(R Z5390 u90 90),Z1495,Z1495⟩,⟨Z2348,Z6356,Z2348,Z2348⟩,⟨Z3372,(R (R Z7743 u28 28) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z618,(R (R Z4977 u14 14) u78 78),Z618,Z618⟩,⟨Z1715,Z5655,Z1715,Z1715⟩,⟨Z2576,Z6604,Z2576,Z2576⟩,Z3620⟩,⟨⟨(R Z943 u27 27),(R Z5071 u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1838,Z5768,Z1838,Z1838⟩,⟨(R u126 Z2816 126),(R Z6864 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3830⟩,⟨⟨(R u71 Z1158 71),(R Z5254 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2054 u56 56),(R Z6024 u116 116),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u123 123),Z7347,(R (R (R Z3121 u108 108) u116 116) u123 123),(R (R (R Z3121 u108 108) u116 116) u123 123)⟩,Z4587⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z4747 u14 14) u76 76) u78 78) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1222,(R Z5288 u117 117),Z1222,Z1222⟩,⟨Z2161,(R Z6082 u104 104),Z2161,Z2161⟩,⟨(R u126 Z3204 126),Z7490,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4908 u14 14) u78 78) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u91 Z1586 91),Z5521,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2423 u43 43),Z6424,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3470,(R Z7815 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z5001 u14 14) u78 78),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1754,Z5687,Z1754,Z1754⟩,⟨Z2651,(R (R Z6674 u104 104) u108 108),Z2651,Z2651⟩,Z3694⟩,⟨⟨Z1047,(R Z5137 u84 84),Z1047,Z1047⟩,⟨(R (R Z1922 u69 69) u117 117),Z5823,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u120 (R (R Z2929 u104 104) u116 116) 120),Z6898,(R u120 (R (R Z2929 u104 104) u116 116) 120),(R u120 (R (R Z2929 u104 104) u116 116) 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4780 u76 76) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5332 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2255,Z6248,Z2255,Z2255⟩,⟨(R Z3260 u123 123),(R Z7564 u116 116),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4927 u14 14) u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1641,Z5550,Z1641,Z1641⟩,⟨Z2458,(R Z6488 u116 116),Z2458,Z2458⟩,Z3524⟩,⟨⟨(R u65 Z847 65),(R (R Z5029 u14 14) u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1791 u43 43),Z5710,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2681,Z6786,Z2681,Z2681⟩,Z3750⟩,⟨⟨(R Z1102 u30 30),(R Z5173 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1971 u104 104),(R Z5849 u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2951 121),(R Z7025 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4081 u14 14) u78 78)⟩⟩,⟨⟨⟨Z162,(R Z4839 u76 76),Z162,Z162⟩,⟨Z1464,(R Z5365 u90 90),Z1464,Z1464⟩,⟨Z2318,Z6316,Z2318,Z2318⟩,⟨Z3326,(R Z7630 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z464,(R (R (R Z4947 u14 14) u78 78) u90 90),Z464,Z464⟩,⟨(R u1 Z1672 1),Z5606,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),(R Z6560 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3589⟩,⟨⟨Z897,(R (R Z5049 u14 14) u78 78),Z897,Z897⟩,⟨Z1826,(R Z5739 u117 117),Z1826,Z1826⟩,⟨Z2772,(R Z6819 u28 28),Z2772,Z2772⟩,Z3800⟩,⟨⟨Z1128,(R Z5206 u90 90),Z1128,Z1128⟩,⟨(R u7 Z1997 7),(R Z5990 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7159 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4877 u76 76),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1499,(R Z5396 u90 90),Z1499,Z1499⟩,⟨(R u62 Z2360 62),Z6374,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3380,(R (R Z7752 u28 28) u116 116),Z3380,Z3380⟩⟩,⟨⟨Z625,(R (R Z4981 u14 14) u78 78),Z625,Z625⟩,⟨Z1726,(R Z5659 u117 117),Z1726,Z1726⟩,⟨Z2584,(R Z6616 u108 108),Z2584,Z2584⟩,Z3639⟩,⟨⟨Z971,(R (R Z5080 u84 84) u90 90),Z971,Z971⟩,⟨(R (R Z1867 u104 104) u116 116),Z5773,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2840,(R (R Z6876 u104 104) u116 116),Z2840,Z2840⟩,Z3840⟩,⟨⟨(R u71 Z1167 71),Z5260,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),Z6031,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7377,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4659 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R Z4752 u76 76) u84 84) u90 90),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,⟨(R Z1229 u84 84),Z5293,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2183 u108 108),(R Z6096 u116 116),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3208 126),Z7498,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4913 u14 14) u78 78) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1594,Z5526,Z1594,Z1594⟩,⟨(R u107 Z2428 107),(R Z6442 u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3489,(R (R (R Z7844 u104 104) u108 108) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u79 79),(R (R Z5006 u14 14) u78 78),(R (R (R Z805 u76 76) u78 78) u79 79),(R (R (R Z805 u76 76) u78 78) u79 79)⟩,⟨Z1758,Z5692,Z1758,Z1758⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z6688 u104 104),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z3713⟩,⟨⟨(R Z1070 u69 69),(R (R Z5144 u84 84) u117 117),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1928,(R Z5828 u117 117),Z1928,Z1928⟩,⟨(R u57 Z2938 57),Z6926,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4791 u76 76) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 (R u75 Z1373 75) 91),(R Z5339 u90 90),(R u91 (R u75 Z1373 75) 91),(R u91 (R u75 Z1373 75) 91)⟩,⟨Z2259,Z6264,Z2259,Z2259⟩,⟨(R u126 Z3293 126),(R Z7586 u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4932 u14 14) u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1649,(R Z5562 u117 117),Z1649,Z1649⟩,⟨Z2472,Z6512,Z2472,Z2472⟩,Z3534⟩,⟨⟨(R u65 Z854 65),(R (R Z5034 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1799 107),Z5715,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2691 u56 56),Z6795,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3756⟩,⟨⟨Z1107,(R Z5181 u84 84),Z1107,Z1107⟩,⟨Z1975,(R Z5859 u117 117),Z1975,Z1975⟩,⟨(R u121 Z2959 121),(R Z7091 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4093 u14 14) u78 78)⟩⟩,⟨⟨⟨Z166,(R (R Z4845 u76 76) u117 117),Z166,Z166⟩,⟨(R Z1472 u30 30),(R (R Z5369 u90 90) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2332,(R Z6330 u104 104),Z2332,Z2332⟩,⟨Z3333,(R Z7676 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z490 u73 73) u76 76) u90 90),(R (R Z4966 u14 14) u78 78),(R (R (R Z490 u73 73) u76 76) u90 90),(R (R (R Z490 u73 73) u76 76) u90 90)⟩,⟨(R u65 Z1695 65),Z5612,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),Z6572,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3606⟩,⟨⟨(R Z913 u84 84),(R (R Z5056 u14 14) u78 78),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1830,(R Z5748 u117 117),Z1830,Z1830⟩,⟨(R u62 Z2789 62),(R Z6840 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3806⟩,⟨⟨(R u7 Z1137 7),(R Z5231 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),Z6002,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3071,Z7320,Z3071,Z3071⟩,Z4399⟩⟩,⟨⟨⟨Z285,(R Z4887 u76 76),Z285,Z285⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5402 u90 90),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u126 Z2377 126),(R Z6382 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3386,(R (R (R Z7759 u28 28) u104 104) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z650 u69 69) u73 73) u78 78),(R (R Z4986 u14 14) u78 78),(R (R (R Z650 u69 69) u73 73) u78 78),(R (R (R Z650 u69 69) u73 73) u78 78)⟩,⟨Z1738,Z5665,Z1738,Z1738⟩,⟨(R Z2607 u116 116),Z6632,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3645⟩,⟨⟨Z977,(R (R Z5086 u84 84) u90 90),Z977,Z977⟩,⟨Z1879,Z5778,Z1879,Z1879⟩,⟨(R u120 Z2856 120),Z6886,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3860⟩,⟨⟨(R u71 Z1174 71),Z5266,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),Z6042,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7413 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4719 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4739 u14 14) u76 76) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1203,Z5272,Z1203,Z1203⟩,⟨Z2140,Z6056,Z2140,Z2140⟩,⟨(R u126 Z3197 126),(R (R Z7449 u28 28) u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R Z4896 u76 76),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨Z1568,(R Z5410 u90 90),Z1568,Z1568⟩,⟨(R u126 Z2391 126),Z6398,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3417,(R Z7798 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4992 u14 14) u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,Z5671,Z1744,Z1744⟩,⟨Z2613,(R Z6646 u116 116),Z2613,Z2613⟩,Z3668⟩,⟨⟨Z989,(R Z5125 u84 84),Z989,Z989⟩,⟨Z1897,(R Z5785 u117 117),Z1897,Z1897⟩,⟨Z2868,(R Z6891 u28 28),Z2868,Z2868⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4762 u76 76) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5299 u117 117),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u107 Z2226 107),Z6115,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3232 u64 64),(R Z7520 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z334,(R (R (R Z4919 u14 14) u78 78) u84 84),Z334,Z334⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5534,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2438 107),Z6460,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3503⟩,⟨⟨(R u1 Z814 1),(R (R Z5013 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,(R Z5698 u117 117),Z1763,Z1763⟩,⟨Z2668,Z6713,Z2668,Z2668⟩,Z3729⟩,⟨⟨Z1076,(R (R Z5153 u84 84) u117 117),Z1076,Z1076⟩,⟨Z1937,Z5838,Z1937,Z1937⟩,⟨(R u57 Z2943 57),(R Z6978 u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4047 u76 76)⟩⟩,⟨⟨⟨Z87,(R (R Z4797 u76 76) u90 90),Z87,Z87⟩,⟨(R u91 (R u75 Z1384 75) 91),(R Z5353 u90 90),(R u91 (R u75 Z1384 75) 91),(R u91 (R u75 Z1384 75) 91)⟩,⟨(R Z2266 u43 43),(R Z6288 u116 116),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z7592 u28 28) u104 104),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4939 u14 14) u78 78) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1655,(R Z5582 u117 117),Z1655,Z1655⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6538 u28 28),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3551⟩,⟨⟨Z875,(R (R Z5040 u14 14) u78 78),Z875,Z875⟩,⟨Z1819,(R Z5728 u117 117),Z1819,Z1819⟩,⟨Z2726,(R Z6804 u116 116),Z2726,Z2726⟩,Z3775⟩,⟨⟨Z1119,(R Z5197 u90 90),Z1119,Z1119⟩,⟨(R u7 Z1986 7),Z5956,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u121 Z2964 121) u123 123),(R Z7116 u116 116),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩,(R (R Z4115 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z4857 u76 76),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1485,(R (R Z5378 u90 90) u117 117),Z1485,Z1485⟩,⟨Z2345,(R Z6344 u116 116),Z2345,Z2345⟩,⟨Z3353,(R (R Z7739 u28 28) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z564,(R (R Z4972 u14 14) u78 78),Z564,Z564⟩,⟨(R u65 Z1704 65),Z5633,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2556 u117 117),Z6592,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3616⟩,⟨⟨Z940,(R Z5066 u84 84),Z940,Z940⟩,⟨Z1835,(R Z5764 u117 117),Z1835,Z1835⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6858 u104 104),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3823⟩,⟨⟨(R u7 Z1146 7),Z5247,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2048,(R Z6016 u108 108),Z2048,Z2048⟩,⟨(R (R Z3097 u28 28) u64 64),Z7336,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,Z4531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4744 u14 14) u76 76) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1210,Z5285,Z1210,Z1210⟩,⟨Z2157,Z6070,Z2157,Z2157⟩,⟨(R u126 Z3201 126),(R Z7469 u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4904 u14 14) u78 78) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1581,(R Z5417 u90 90),Z1581,Z1581⟩,⟨Z2409,(R Z6412 u28 28),Z2409,Z2409⟩,⟨Z3446,(R (R Z7808 u104 104) u108 108),Z3446,Z3446⟩⟩,⟨⟨Z768,(R (R Z4997 u14 14) u78 78),Z768,Z768⟩,⟨Z1751,(R Z5683 u117 117),Z1751,Z1751⟩,⟨Z2623,Z6664,Z2623,Z2623⟩,Z3690⟩,⟨⟨Z1038,(R Z5132 u84 84),Z1038,Z1038⟩,⟨(R Z1919 u69 69),(R Z5819 u117 117),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u120 (R Z2926 u116 116) 120),Z6895,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4774 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5306,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6240,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3257,(R Z7544 u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4924 u14 14) u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1637,Z5544,Z1637,Z1637⟩,⟨(R Z2451 u79 79),(R Z6476 u104 104),(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3515⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5017 u14 14) u78 78) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,(R Z5704 u117 117),Z1788,Z1788⟩,⟨Z2675,Z6779,Z2675,Z2675⟩,Z3738⟩,⟨⟨Z1088,(R Z5166 u84 84),Z1088,Z1088⟩,⟨Z1959,Z5845,Z1959,Z1959⟩,⟨(R u57 Z2947 57),(R Z6995 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4059 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨Z141,(R Z4826 u76 76),Z141,Z141⟩,⟨Z1447,(R Z5358 u90 90),Z1447,Z1447⟩,⟨Z2308,Z6304,Z2308,Z2308⟩,⟨Z3319,(R Z7596 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z456,(R (R (R Z4944 u14 14) u78 78) u90 90),Z456,Z456⟩,⟨Z1659,Z5596,Z1659,Z1659⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6552 u28 28) u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3568⟩,⟨⟨Z884,(R (R Z5045 u14 14) u78 78),Z884,Z884⟩,⟨Z1823,(R Z5734 u117 117),Z1823,Z1823⟩,⟨Z2741,(R Z6814 u108 108),Z2741,Z2741⟩,Z3783⟩,⟨⟨Z1125,(R Z5202 u90 90),Z1125,Z1125⟩,⟨(R u7 Z1993 7),Z5976,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7154 u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4187 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4864 u76 76) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1496,(R Z5391 u90 90),Z1496,Z1496⟩,⟨(R u62 Z2351 62),(R Z6362 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3373,(R (R Z7744 u28 28) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4978 u14 14) u78 78),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1718,Z5656,Z1718,Z1718⟩,⟨Z2579,(R Z6610 u104 104),Z2579,Z2579⟩,Z3633⟩,⟨⟨(R u91 Z958 91),(R Z5072 u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1848,Z5769,Z1848,Z1848⟩,⟨(R u126 Z2818 126),(R Z6865 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3833⟩,⟨⟨(R u71 Z1161 71),Z5256,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2055 u56 56),Z6028,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7358 u28 28) u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩,Z4627⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4749 u14 14) u76 76) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u120 Z1223 120),Z5290,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2162,(R Z6084 u104 104),Z2162,Z2162⟩,⟨(R u126 Z3205 126),(R Z7491 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4909 u14 14) u78 78) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1588,Z5522,Z1588,Z1588⟩,⟨Z2425,Z6428,Z2425,Z2425⟩,⟨Z3471,(R (R Z7823 u104 104) u108 108),Z3471,Z3471⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z5002 u14 14) u78 78),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1755,Z5688,Z1755,Z1755⟩,⟨Z2652,(R Z6680 u104 104),Z2652,Z2652⟩,Z3696⟩,⟨⟨Z1049,(R Z5138 u84 84),Z1049,Z1049⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5824 u117 117),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u120 (R (R Z2930 u104 104) u116 116) 120),(R Z6899 u116 116),(R u120 (R (R Z2930 u104 104) u116 116) 120),(R u120 (R (R Z2930 u104 104) u116 116) 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4785 u76 76) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z1369 91),(R Z5333 u90 90),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2256,Z6252,Z2256,Z2256⟩,⟨(R Z3263 u123 123),(R Z7568 u28 28),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4929 u14 14) u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1643,Z5559,Z1643,Z1643⟩,⟨Z2459,Z6492,Z2459,Z2459⟩,Z3527⟩,⟨⟨(R u65 Z849 65),(R (R Z5030 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1793 107),Z5711,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2682,(R Z6788 u104 104),Z2682,Z2682⟩,Z3752⟩,⟨⟨Z1103,(R Z5176 u84 84),Z1103,Z1103⟩,⟨(R Z1972 u104 104),Z5855,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2952 121),(R (R Z7032 u108 108) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4083 u14 14) u78 78)⟩⟩,⟨⟨⟨Z163,(R Z4842 u76 76),Z163,Z163⟩,⟨(R Z1469 u30 30),(R Z5366 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2319,Z6318,Z2319,Z2319⟩,⟨Z3327,(R Z7639 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R (R (R (R Z487 u73 73) u76 76) u78 78) u90 90),(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),(R (R (R (R Z487 u73 73) u76 76) u78 78) u90 90),(R (R (R (R Z487 u73 73) u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1689 65),Z5609,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2512 57),(R (R Z6562 u28 28) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3591⟩,⟨⟨Z909,(R (R Z5050 u14 14) u78 78),Z909,Z909⟩,⟨Z1827,Z5741,Z1827,Z1827⟩,⟨(R u62 Z2777 62),(R Z6829 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3801⟩,⟨⟨Z1129,(R Z5207 u90 90),Z1129,Z1129⟩,⟨(R u71 Z2016 71),(R Z5992 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3019 57),(R (R Z7165 u104 104) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z4882 u76 76),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u126 Z1530 126),(R Z5397 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2362 62),Z6376,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3382,(R Z7753 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R (R (R Z646 u69 69) u73 73) u78 78) u79 79),(R (R Z4983 u14 14) u78 78),(R (R (R (R Z646 u69 69) u73 73) u78 78) u79 79),(R (R (R (R Z646 u69 69) u73 73) u78 78) u79 79)⟩,⟨Z1729,Z5661,Z1729,Z1729⟩,⟨Z2585,Z6620,Z2585,Z2585⟩,Z3641⟩,⟨⟨Z973,(R (R Z5081 u84 84) u90 90),Z973,Z973⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5774,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2843,(R (R Z6879 u108 108) u116 116),Z2843,Z2843⟩,Z3854⟩,⟨⟨(R u71 Z1169 71),Z5261,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2102 57),Z6032,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7398,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4671⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4755 u76 76) u84 84),Z35,Z35⟩,⟨Z1235,(R Z5294 u117 117),Z1235,Z1235⟩,⟨(R Z2185 u108 108),Z6098,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3209 126),(R Z7499 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1597 91),Z5527,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2430,(R Z6444 u116 116),Z2430,Z2430⟩,Z3491⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u79 79),(R (R Z5007 u14 14) u78 78),(R (R (R Z806 u76 76) u78 78) u79 79),(R (R (R Z806 u76 76) u78 78) u79 79)⟩,⟨Z1759,Z5693,Z1759,Z1759⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z6692 u108 108),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3715⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R Z5146 u84 84),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1929,Z5830,Z1929,Z1929⟩,⟨(R u57 Z2939 57),(R Z6936 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4792 u76 76) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 (R u75 Z1375 75) 91),(R Z5342 u90 90),(R u91 (R u75 Z1375 75) 91),(R u91 (R u75 Z1375 75) 91)⟩,⟨Z2260,Z6268,Z2260,Z2260⟩,⟨(R u126 Z3294 126),(R Z7588 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4933 u14 14) u78 78) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1650,Z5565,Z1650,Z1650⟩,⟨(R Z2475 u64 64),(R Z6516 u104 104),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3545⟩,⟨⟨(R u65 Z856 65),(R (R Z5035 u14 14) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1805 107),Z5716,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2692 u56 56),(R Z6796 u28 28),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3759⟩,⟨⟨Z1108,(R Z5182 u84 84),Z1108,Z1108⟩,⟨(R Z1976 u104 104),(R Z5864 u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2960 121),(R Z7093 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4099 u14 14) u78 78)⟩⟩,⟨⟨⟨Z180,(R Z4847 u76 76),Z180,Z180⟩,⟨Z1475,(R Z5371 u90 90),Z1475,Z1475⟩,⟨Z2334,(R Z6332 u104 104),Z2334,Z2334⟩,⟨Z3337,(R (R Z7683 u108 108) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z491 u73 73) u78 78) u90 90),(R (R Z4967 u14 14) u78 78),(R (R (R Z491 u73 73) u78 78) u90 90),(R (R (R Z491 u73 73) u78 78) u90 90)⟩,⟨(R u65 Z1698 65),Z5616,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),Z6576,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3609⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5057 u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1831,(R Z5749 u117 117),Z1831,Z1831⟩,⟨(R u62 Z2790 62),(R Z6841 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3809⟩,⟨⟨(R u7 Z1139 7),Z5233,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),Z6004,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3079,(R Z7322 u28 28),Z3079,Z3079⟩,(R Z4405 u117 117)⟩⟩,⟨⟨⟨Z286,(R Z4888 u76 76),Z286,Z286⟩,⟨Z1553,(R Z5403 u90 90),Z1553,Z1553⟩,⟨(R u126 Z2380 126),Z6390,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3388,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R (R (R Z4987 u14 14) u78 78) u117 117),(R (R (R Z651 u69 69) u73 73) u79 79),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,⟨Z1739,Z5666,Z1739,Z1739⟩,⟨(R Z2608 u116 116),(R Z6634 u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3649⟩,⟨⟨Z980,(R (R Z5087 u84 84) u90 90),Z980,Z980⟩,⟨Z1888,(R Z5779 u117 117),Z1888,Z1888⟩,⟨(R u120 Z2857 120),Z6887,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3861⟩,⟨⟨(R u71 Z1175 71),Z5267,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6044,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 Z3181 62),(R Z7421 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R (R (R Z4733 u14 14) u76 76) u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4740 u14 14) u76 76) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1205 u56 56),(R Z5273 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2149,(R Z6062 u28 28),Z2149,Z2149⟩,⟨(R u126 Z3198 126),(R Z7450 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4897 u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1574 u27 27),(R Z5411 u90 90),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2396 u78 78),Z6400,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3420,(R Z7799 u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4994 u14 14) u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,Z5680,Z1746,Z1746⟩,⟨Z2618,(R Z6648 u116 116),Z2618,Z2618⟩,Z3670⟩,⟨⟨(R Z996 u28 28),(R Z5127 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1898,Z5788,Z1898,Z1898⟩,⟨Z2869,Z6892,Z2869,Z2869⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4763 u76 76) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5301,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u107 (R u75 Z2228 75) 107),(R Z6130 u28 28),(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨(R Z3233 u64 64),(R (R Z7526 u28 28) u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4920 u14 14) u78 78) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5535,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2439 107),Z6464,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3505⟩,⟨⟨(R u1 Z817 1),(R (R Z5014 u14 14) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1764,Z5700,Z1764,Z1764⟩,⟨Z2669,(R Z6721 u28 28),Z2669,Z2669⟩,Z3733⟩,⟨⟨Z1077,(R Z5155 u84 84),Z1077,Z1077⟩,⟨Z1945,Z5841,Z1945,Z1945⟩,⟨(R u57 Z2944 57),(R Z6988 u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R (R Z4049 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4798 u76 76) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5355 u90 90),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R Z2267 u43 43),Z6292,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R Z7593 u28 28) u108 108),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4940 u14 14) u78 78) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1656,(R Z5583 u117 117),Z1656,Z1656⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6544 u28 28),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3563⟩,⟨⟨Z877,(R (R Z5041 u14 14) u78 78),Z877,Z877⟩,⟨Z1820,Z5730,Z1820,Z1820⟩,⟨Z2729,Z6807,Z2729,Z2729⟩,Z3776⟩,⟨⟨Z1121,(R Z5198 u90 90),Z1121,Z1121⟩,⟨(R u7 Z1987 7),Z5968,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7124 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4119 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z4861 u76 76),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1487,(R Z5380 u90 90),Z1487,Z1487⟩,⟨Z2346,Z6348,Z2346,Z2346⟩,⟨Z3355,(R Z7741 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z599,(R (R Z4973 u14 14) u78 78),Z599,Z599⟩,⟨Z1712,Z5636,Z1712,Z1712⟩,⟨Z2560,(R Z6596 u116 116),Z2560,Z2560⟩,Z3618⟩,⟨⟨(R Z941 u27 27),(R Z5067 u84 84),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1836,Z5766,Z1836,Z1836⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6859 u108 108),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3824⟩,⟨⟨(R u7 Z1148 7),Z5248,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2052,Z6020,Z2052,Z2052⟩,⟨(R (R (R Z3118 u108 108) u116 116) u123 123),Z7337,(R (R (R Z3118 u108 108) u116 116) u123 123),(R (R (R Z3118 u108 108) u116 116) u123 123)⟩,Z4567⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4745 u14 14) u76 76) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u120 Z1212 120),Z5286,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2159,Z6076,Z2159,Z2159⟩,⟨(R u126 Z3202 126),(R Z7472 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1583,Z5509,Z1583,Z1583⟩,⟨Z2411,Z6416,Z2411,Z2411⟩,⟨Z3447,(R (R Z7810 u104 104) u116 116),Z3447,Z3447⟩⟩,⟨⟨Z777,(R (R (R Z4998 u14 14) u78 78) u117 117),Z777,Z777⟩,⟨Z1752,Z5685,Z1752,Z1752⟩,⟨Z2632,(R Z6668 u116 116),Z2632,Z2632⟩,Z3691⟩,⟨⟨Z1044,(R Z5133 u84 84),Z1044,Z1044⟩,⟨(R (R Z1920 u69 69) u117 117),Z5821,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u120 (R (R Z2927 u104 104) u116 116) 120),(R Z6896 u104 104),(R u120 (R (R Z2927 u104 104) u116 116) 120),(R u120 (R (R Z2927 u104 104) u116 116) 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4778 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5308 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2253,Z6244,Z2253,Z2253⟩,⟨(R Z3258 u123 123),(R (R Z7559 u104 104) u116 116),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4925 u14 14) u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1638,Z5546,Z1638,Z1638⟩,⟨Z2454,(R Z6480 u108 108),Z2454,Z2454⟩,Z3519⟩,⟨⟨(R u65 Z843 65),(R (R Z5019 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1789 u43 43),Z5707,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2676,Z6780,Z2676,Z2676⟩,Z3739⟩,⟨⟨(R Z1098 u30 30),(R Z5171 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1968,Z5846,Z1968,Z1968⟩,⟨(R u57 Z2948 57),(R (R Z6996 u28 28) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4067 u14 14) u78 78)⟩⟩,⟨⟨⟨Z160,(R Z4828 u76 76),Z160,Z160⟩,⟨Z1459,(R Z5361 u90 90),Z1459,Z1459⟩,⟨Z2310,(R Z6310 u28 28),Z2310,Z2310⟩,⟨Z3321,(R (R Z7625 u104 104) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z460,(R (R (R Z4945 u14 14) u78 78) u90 90),Z460,Z460⟩,⟨(R u1 Z1663 1),Z5597,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2506 u104 104) u108 108),(R (R Z6554 u28 28) u108 108),(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,Z3569⟩,⟨⟨Z887,(R (R Z5046 u14 14) u78 78),Z887,Z887⟩,⟨Z1824,Z5736,Z1824,Z1824⟩,⟨Z2744,Z6815,Z2744,Z2744⟩,Z3789⟩,⟨⟨Z1126,(R Z5203 u90 90),Z1126,Z1126⟩,⟨(R u7 Z1995 7),Z5984,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7156 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4231⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4866 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1497,(R Z5392 u90 90),Z1497,Z1497⟩,⟨(R u62 Z2354 62),Z6368,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3375,(R (R Z7746 u28 28) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4979 u14 14) u78 78),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1723,Z5657,Z1723,Z1723⟩,⟨Z2581,(R Z6612 u104 104),Z2581,Z2581⟩,Z3635⟩,⟨⟨(R u91 Z961 91),(R (R Z5076 u84 84) u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z5770 u117 117),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨Z2825,(R Z6867 u116 116),Z2825,Z2825⟩,Z3835⟩,⟨⟨(R u71 Z1163 71),Z5257,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2056 u56 56),Z6029,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7360 u28 28) u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4635 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4750 u14 14) u76 76) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u120 Z1224 120),Z5291,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2171,Z6090,Z2171,Z2171⟩,⟨(R u126 Z3206 126),(R Z7496 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4910 u14 14) u78 78) u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u91 Z1590 91),Z5524,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2426 u43 43),(R Z6432 u104 104),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3472,(R (R Z7825 u104 104) u116 116),Z3472,Z3472⟩⟩,⟨⟨Z783,(R (R Z5004 u14 14) u78 78),Z783,Z783⟩,⟨Z1756,(R Z5689 u117 117),Z1756,Z1756⟩,⟨Z2655,(R (R Z6682 u104 104) u116 116),Z2655,Z2655⟩,Z3708⟩,⟨⟨Z1051,(R Z5141 u84 84),Z1051,Z1051⟩,⟨Z1924,Z5826,Z1924,Z1924⟩,⟨(R u57 Z2935 57),Z6900,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4787 u76 76) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 (R u75 Z1370 75) 91),(R (R Z5336 u90 90) u117 117),(R u91 (R u75 Z1370 75) 91),(R u91 (R u75 Z1370 75) 91)⟩,⟨Z2257,(R Z6256 u28 28),Z2257,Z2257⟩,⟨(R u126 Z3291 126),(R Z7578 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4930 u14 14) u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1644,Z5560,Z1644,Z1644⟩,⟨Z2461,Z6500,Z2461,Z2461⟩,Z3528⟩,⟨⟨(R u65 Z851 65),(R (R Z5031 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1796 107),Z5712,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2686,(R Z6791 u116 116),Z2686,Z2686⟩,Z3753⟩,⟨⟨Z1104,(R Z5177 u84 84),Z1104,Z1104⟩,⟨(R Z1973 u104 104),Z5856,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2953 121),(R Z7072 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4089 u14 14) u78 78)⟩⟩,⟨⟨⟨Z164,(R Z4843 u76 76),Z164,Z164⟩,⟨(R Z1470 u30 30),(R Z5367 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2320,Z6324,Z2320,Z2320⟩,⟨Z3328,(R (R Z7648 u28 28) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z488 u73 73) u76 76) u78 78),(R (R (R Z4950 u14 14) u78 78) u90 90),(R (R (R Z488 u73 73) u76 76) u78 78),(R (R (R Z488 u73 73) u76 76) u78 78)⟩,⟨(R u65 Z1692 65),Z5610,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2515 57),(R (R Z6564 u28 28) u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3593⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5052 u14 14) u78 78) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1828,Z5742,Z1828,Z1828⟩,⟨(R u62 Z2780 62),(R Z6835 u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3803⟩,⟨⟨(R u7 Z1132 7),Z5224,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),Z5996,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),(R (R Z7168 u108 108) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨Z270,(R Z4883 u76 76),Z270,Z270⟩,⟨(R u126 Z1535 126),(R Z5398 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2365 62),Z6378,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3384,(R (R Z7754 u28 28) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R (R (R (R Z647 u69 69) u73 73) u78 78) u79 79),(R (R Z4984 u14 14) u78 78),(R (R (R (R Z647 u69 69) u73 73) u78 78) u79 79),(R (R (R (R Z647 u69 69) u73 73) u78 78) u79 79)⟩,⟨Z1734,Z5662,Z1734,Z1734⟩,⟨Z2586,(R Z6622 u116 116),Z2586,Z2586⟩,Z3642⟩,⟨⟨Z974,(R (R Z5082 u84 84) u90 90),Z974,Z974⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z5775 u117 117),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R Z2848 u56 56),(R Z6881 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3858⟩,⟨⟨(R u71 Z1171 71),Z5262,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6038,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7401 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4679 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4756 u76 76) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1242 57),Z5296,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2186 u108 108),Z6100,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3210 126),(R Z7508 u108 108),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4915 u14 14) u78 78) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1603 u79 79),(R Z5528 u117 117),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R u107 Z2432 107),Z6448,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3498⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u79 79),(R (R (R Z5008 u14 14) u78 78) u117 117),(R (R (R Z807 u76 76) u78 78) u79 79),(R (R (R Z807 u76 76) u78 78) u79 79)⟩,⟨Z1760,(R Z5694 u117 117),Z1760,Z1760⟩,⟨(R (R Z2663 u116 116) u123 123),(R (R Z6694 u108 108) u116 116),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z3725⟩,⟨⟨(R (R Z1073 u69 69) u117 117),(R Z5150 u84 84),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z1930,Z5831,Z1930,Z1930⟩,⟨(R u57 Z2940 57),(R Z6955 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4793 u76 76) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z1378 91),(R Z5344 u90 90),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2261,Z6272,Z2261,Z2261⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7589 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4935 u14 14) u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1652,Z5570,Z1652,Z1652⟩,⟨(R Z2477 u64 64),Z6524,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3546⟩,⟨⟨Z859,(R (R Z5036 u14 14) u78 78),Z859,Z859⟩,⟨(R u107 Z1808 107),Z5725,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2720,(R Z6801 u104 104),Z2720,Z2720⟩,Z3760⟩,⟨⟨Z1113,(R Z5185 u84 84),Z1113,Z1113⟩,⟨Z1977,(R Z5865 u117 117),Z1977,Z1977⟩,⟨(R u121 Z2961 121),(R Z7097 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4103 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z4848 u76 76),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1476,(R Z5375 u90 90),Z1476,Z1476⟩,⟨Z2336,Z6340,Z2336,Z2336⟩,⟨Z3341,(R (R Z7693 u28 28) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z557,(R (R Z4968 u14 14) u78 78),Z557,Z557⟩,⟨(R u65 Z1700 65),Z5626,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),Z6580,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3610⟩,⟨⟨(R Z915 u90 90),(R Z5062 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1832,Z5761,Z1832,Z1832⟩,⟨(R u62 Z2792 62),(R (R Z6843 u28 28) u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3816⟩,⟨⟨(R u7 Z1141 7),Z5237,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z6008,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3092 u64 64),Z7326,(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨Z289,(R Z4889 u76 76),Z289,Z289⟩,⟨Z1557,(R (R Z5404 u90 90) u117 117),Z1557,Z1557⟩,⟨(R u126 Z2382 126),Z6392,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3390,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4989 u14 14) u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1740,Z5667,Z1740,Z1740⟩,⟨(R Z2610 u116 116),(R Z6636 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3651⟩,⟨⟨Z982,(R Z5107 u84 84),Z982,Z982⟩,⟨Z1893,Z5781,Z1893,Z1893⟩,⟨(R u120 Z2858 120),Z6888,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3862⟩,⟨⟨Z1182,Z5269,Z1182,Z1182⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6046,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 Z3191 62),(R Z7445 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R (R Z4734 u14 14) u76 76) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29741 ok29741)
