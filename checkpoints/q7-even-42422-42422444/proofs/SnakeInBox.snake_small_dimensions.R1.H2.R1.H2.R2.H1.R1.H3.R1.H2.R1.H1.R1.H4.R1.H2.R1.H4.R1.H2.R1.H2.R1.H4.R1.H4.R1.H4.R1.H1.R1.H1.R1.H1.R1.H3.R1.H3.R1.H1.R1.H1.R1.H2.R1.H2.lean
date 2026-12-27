import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s35449 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136348770959412) (lf 828753600967917590) (lf 90117)) (node (lf 88255274378863047984037892) (lf 1144039658134208552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 981897982089117834) (lf 1080990361923141690) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056437) (lf 1130500273828397082) (lf 2056437) (lf 2056437))) (node (node (lf 13490069641) (lf 1144031962157006934) (lf 104465953325118) (lf 13490069641)) (node (lf 1450033) (lf 9150620983040286703660) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 9371909869724328706120) (lf 121510330671253) (lf 121510330671253)) (node (lf 3252619) (lf 1103500667370799146) (lf 3252619) (lf 3252619))) (node (node (lf 14161191059) (lf 954848888547131420) (lf 14161191059) (lf 14161191059)) (node (lf 69823216705591) (lf 119853881704500) (lf 69823216705591) (lf 69823216705591)) (node (lf 1126020867820241098) (lf 9371954915616207143002) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3178821) (lf 134704670687320) (lf 3178821) (lf 3178821))) (node (node (lf 8043492070650799079562) (lf 918834384642424872) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 56630687899719) (lf 9371954895824997842998) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 1130500272888872972) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424633) (lf 882806691161735176) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1597573) (lf 1144014369970962486) (lf 7305658335394219212826) (lf 1597573)) (node (lf 1035927981061849222) (lf 981879282806980652) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465227) (lf 9150485886046581620800) (lf 5436465227) (lf 5436465227)) (node (lf 2007269) (lf 1130494776941264932) (lf 2007269) (lf 2007269))) (node (node (lf 81000834017453136398098442) (lf 1117018061242564708) (lf 130854232637534) (lf 81000834017453136398098442)) (node (lf 131954281685136) (lf 125351036928052) (lf 131954281685136) (lf 131954281685136)) (node (lf 135804250415303) (lf 9150620998433449492552) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326221) (lf 1130534360165761072) (lf 3326221) (lf 3326221))) (node (node (lf 954848892909928580) (lf 7896107269240841109532) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581121) (lf 131948912394292) (lf 1581121) (lf 1581121)) (node (lf 53332690034775) (lf 9150666050922397696102) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375437) (lf 7969660047360073564168) (lf 3375437) (lf 3375437))) (node (node (lf 2080595991) (lf 139646432919592) (lf 2080595991) (lf 2080595991)) (node (lf 8486430125394151096454) (lf 1026926274868150330) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121016361) (lf 1103512759985618956) (lf 8121016361) (lf 8121016361)) (node (lf 85771235573788) (lf 882780300064096264) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 4630585349) (lf 963875882433953856) (lf 7010528451209908797478) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 1035922479140782124) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192781) (lf 8855401031261475225664) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130743) (lf 137999715794980) (lf 16712130743) (lf 16712130743))) (node (node (lf 647215) (lf 85765396955164) (lf 647215) (lf 647215)) (node (lf 105015642742935) (lf 1116998268757737524) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332425) (lf 9372062994310682837068) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162395) (lf 1130512370872401982) (lf 3162395) (lf 3162395))) (node (node (lf 14563860629) (lf 9371981903129110954012) (lf 14563860629) (lf 14563860629)) (node (lf 13624729795) (lf 7379562420672666271798) (lf 13624729795) (lf 13624729795)) (node (lf 193520556818520) (lf 1103475376321282056) (lf 193520556818520) (lf 193520556818520)) (node (lf 3342681) (lf 7010456377123196321800) (lf 3342681) (lf 3342681))) (node (node (lf 1843359) (lf 109958276907048) (lf 1843359) (lf 1843359)) (node (lf 5436416069) (lf 1144024264971190330) (lf 5436416069) (lf 5436416069)) (node (lf 1957999) (lf 1103490770289606676) (lf 1957999) (lf 1957999)) (node (lf 116557292929064) (lf 828743704692031500) (lf 116557292929064) (lf 116557292929064)))) (node (node (node (lf 73735) (lf 1117002667811340360) (lf 7453340380972290916390) (lf 73735)) (node (lf 97318390243469) (lf 8265096202707324796972) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 9372026958916594040896) (lf 14295916691) (lf 14295916691)) (node (lf 2056411) (lf 134701315129382) (lf 2056411) (lf 2056411))) (node (node (lf 3288473609) (lf 864776894657495068) (lf 3288473609) (lf 3288473609)) (node (lf 34638576050203) (lf 1008922871206674484) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930389) (lf 9371981933915436531796) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260715) (lf 1103500669249847366) (lf 3260715) (lf 3260715))) (node (node (lf 14564139145) (lf 105557411659816) (lf 14564139145) (lf 14564139145)) (node (lf 125908377182403) (lf 8043699250522946633782) (lf 125908377182403) (lf 125908377182403)) (node (lf 125909316706469) (lf 134699301978120) (lf 125909316706469) (lf 125909316706469)) (node (lf 3309929) (lf 7010510420318724866056) (lf 3309929) (lf 3309929))) (node (node (lf 2886000675) (lf 981902372551442472) (lf 2886000675) (lf 2886000675)) (node (lf 118760746303624) (lf 1008926169741606970) (lf 118760746303624) (lf 118760746303624)) (node (lf 139654084813006) (lf 134702523662358) (lf 139654084813006) (lf 139654084813006)) (node (lf 94567328546860) (lf 882806691430170636) (lf 94567328546860) (lf 94567328546860))))) (node (node (node (node (lf 155655) (lf 918834388870463542) (lf 909828289865531414) (lf 155655)) (node (lf 125355869642914) (lf 1144040757645852712) (lf 125355869642914) (lf 125355869642914)) (node (lf 42336231399437) (lf 136347495776314) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056439) (lf 1103489671180615706) (lf 2056439) (lf 2056439))) (node (node (lf 221195) (lf 1035947767908483083) (lf 891820490707484740) (lf 221195)) (node (lf 91880723694654925561987088) (lf 864791188308672564) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9003002017000365523092) (lf 9150566955237920948296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3514795) (lf 134702523875376) (lf 3514795) (lf 3514795))) (node (node (lf 12013756563) (lf 1026906483658801180) (lf 12013756563) (lf 12013756563)) (node (lf 96114251527134608856825886) (lf 1035951066443415604) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1126020317460381850) (lf 1080983764853407834) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3342661) (lf 5460866824533992112136) (lf 3342661) (lf 3342661))) (node (node (lf 1286173) (lf 105557411708968) (lf 1286173) (lf 1286173)) (node (lf 98531217821732469624815622) (lf 8855473083357955145782) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1071983720075411622) (lf 1130507969470382092) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3219847) (lf 972878683709308936) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597575) (lf 109960491499578) (lf 101165405175834) (lf 1597575)) (node (lf 22542605918217) (lf 94565113954348) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214727) (lf 7896161332227578953792) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 1130500274499485732) (lf 8121147495) (lf 8121147495))) (node (node (lf 112711552835717) (lf 1117019160485757030) (lf 8781541996272953114686) (lf 112711552835717)) (node (lf 12282388627) (lf 136347495383092) (lf 12282388627) (lf 12282388627)) (node (lf 972895731106496662) (lf 1144024264971468872) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3260687) (lf 134703463465030) (lf 3260687) (lf 3260687))) (node (node (lf 10256777044239291965446) (lf 8486403079600620503068) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953575609) (lf 1144046255204073524) (lf 12953575609) (lf 12953575609)) (node (lf 53332690001951) (lf 1103458883646619656) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211601) (lf 6272568599774962565128) (lf 3211601) (lf 3211601))) (node (node (lf 6375596055) (lf 1008911876090232872) (lf 6375596055) (lf 6375596055)) (node (lf 1646665) (lf 1116998268757737530) (lf 1646665) (lf 1646665)) (node (lf 7584129065) (lf 1103466581033435156) (lf 7584129065) (lf 7584129065)) (node (lf 1080949681804935196) (lf 891787499318853640) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 4630683653) (lf 1026926277485690944) (lf 7305703377987562766374) (lf 4630683653)) (node (lf 11544125578) (lf 7527136367765052981292) (lf 11544125578) (lf 11544125578)) (node (lf 101553310987325458780586000) (lf 8412724209487914467392) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781975) (lf 1103512761596231716) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302673) (lf 900805692213231644) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651925142) (lf 963880277192015924) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691792317210438565960) (lf 8486466160781729382484) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3293467) (lf 1130522266477199422) (lf 3293467) (lf 3293467))) (node (node (lf 12416376969) (lf 94561892663336) (lf 12416376969) (lf 12416376969)) (node (lf 15235375299) (lf 8265006136212335362102) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 134702523547656) (lf 1859683) (lf 1859683)) (node (lf 3473755) (lf 693629114774667272) (lf 3473755) (lf 3473755))) (node (node (lf 1843357) (lf 954875276826345512) (lf 1843357) (lf 1843357)) (node (lf 4899512329) (lf 1144026463994478650) (lf 4899512329) (lf 4899512329)) (node (lf 69826438324327) (lf 134700107169812) (lf 69826438324327) (lf 69826438324327)) (node (lf 123154362794024) (lf 7453151215494289850380) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 1122439) (lf 1080976070084001868) (lf 891803991993270310) (lf 1122439)) (node (lf 95119165653132) (lf 8855401020266358947884) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698569923) (lf 9371864833728054919240) (lf 14698569923) (lf 14698569923)) (node (lf 2089087) (lf 137999850127398) (lf 2089087) (lf 2089087))) (node (node (lf 1187981) (lf 981870486713958428) (lf 1187981) (lf 1187981)) (node (lf 483357) (lf 1080980466318344244) (lf 483357) (lf 483357)) (node (lf 16711885013) (lf 8855419057754612645974) (lf 16711885013) (lf 16711885013)) (node (lf 3244337) (lf 134703731048522) (lf 3244337) (lf 3244337))) (node (node (lf 50029725442067) (lf 117653515960360) (lf 50029725442067) (lf 50029725442067)) (node (lf 117111478853765) (lf 8855355989767643299894) (lf 117111478853765) (lf 117111478853765)) (node (lf 134155788124324) (lf 1130484879725854732) (lf 134155788124324) (lf 134155788124324)) (node (lf 3162479) (lf 747672310303211528) (lf 3162479) (lf 3162479))) (node (node (lf 15235063971) (lf 1117010363385823272) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 1080983764853276730) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584211025) (lf 1103490770423824406) (lf 7584211025) (lf 7584211025)) (node (lf 1080958477897957420) (lf 828753600833699860) (lf 1080958477897957420) (lf 1080958477897957420))))) (node (node (node (node (lf 286739) (lf 981884783653765174) (lf 7305766419586253045782) (lf 286739)) (node (lf 88858040197222780681601030) (lf 1144046255204073512) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121509793849485) (lf 7527172407557188288576) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056419) (lf 1130514567479771162) (lf 2056419) (lf 2056419))) (node (node (lf 1269899) (lf 1144034161448697946) (lf 108863999950918) (lf 1269899)) (node (lf 91882494649641645356941328) (lf 1080963973643681844) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 52232775720983) (lf 9150593976835685220424) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227913) (lf 1130512369932877872) (lf 3227913) (lf 3227913))) (node (node (lf 46732801187861) (lf 1116978477548388380) (lf 46732801187861) (lf 46732801187861)) (node (lf 140200686117047) (lf 1144037459110920244) (lf 140200686117047) (lf 140200686117047)) (node (lf 14832853149) (lf 8486529217773582450784) (lf 14832853149) (lf 14832853149)) (node (lf 3260743) (lf 7305541231908302716936) (lf 3260743) (lf 3260743))) (node (node (lf 10537361549) (lf 117653516009512) (lf 10537361549) (lf 10537361549)) (node (lf 118211393167559) (lf 9372026953419035902006) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584145509) (lf 1130512367516958732) (lf 7584145509) (lf 7584145509)) (node (lf 3408255) (lf 7453340364479616499720) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1335443) (lf 125353654517818) (lf 6494001601647080685604) (lf 1335443)) (node (lf 2751782921) (lf 7084369473998944649260) (lf 2751782921) (lf 2751782921)) (node (lf 7449731143) (lf 954868681233039424) (lf 7449731143) (lf 7449731143)) (node (lf 8523800663) (lf 1130507971080994852) (lf 8523800663) (lf 8523800663))) (node (node (lf 7527046280383705464964) (lf 1144040758518464614) (lf 972885277557784644) (lf 7527046280383705464964)) (node (lf 11437512784544503578662) (lf 954868679756480564) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108003719927611542) (lf 8043744298613848326220) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195157) (lf 16443179088) (lf 3195157) (lf 3195157))) (node (node (lf 14429642899) (lf 9150539909450900865052) (lf 14429642899) (lf 14429642899)) (node (lf 1597507) (lf 963870381587251254) (lf 1597507) (lf 1597507)) (node (lf 69825364451359) (lf 1103464381204840456) (lf 69825364451359) (lf 69825364451359)) (node (lf 3391829) (lf 7453160220494521352200) (lf 3391829) (lf 3391829))) (node (node (lf 1564831) (lf 1144019866924613672) (lf 1564831) (lf 1564831)) (node (lf 40136939708425) (lf 963880277192015930) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121098313) (lf 1130494775867523092) (lf 8121098313) (lf 8121098313)) (node (lf 9328558120) (lf 972852292611670024) (lf 9328558120) (lf 9328558120)))) (node (node (node (lf 11074084997) (lf 1144019867529101376) (lf 882806693175001126) (lf 11074084997)) (node (lf 26941055131685) (lf 9150449846254446313516) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 8486529200181396406336) (lf 1728595) (lf 1728595)) (node (lf 206716307161176) (lf 1130500274633703462) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1302663) (lf 1116978477548240924) (lf 1302663) (lf 1302663)) (node (lf 12953526455) (lf 1035937872303685684) (lf 12953526455) (lf 12953526455)) (node (lf 14564384981) (lf 9150566961834990714964) (lf 14564384981) (lf 14564384981)) (node (lf 3211559) (lf 134703328395332) (lf 3211559) (lf 3211559))) (node (node (lf 1515669) (lf 1008900880973791272) (lf 1515669) (lf 1515669)) (node (lf 55531042054213) (lf 9371810780636921724982) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 1103490769484300296) (lf 15504023779) (lf 15504023779)) (node (lf 3277151) (lf 6493992579054663139336) (lf 3277151) (lf 3277151))) (node (node (lf 1581201) (lf 1035940071326973992) (lf 1581201) (lf 1581201)) (node (lf 5973286921) (lf 1080980466318344250) (lf 5973286921) (lf 5973286921)) (node (lf 110621361578709332299202606) (lf 1130534358286712852) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 126452897726504) (lf 8781316788803793485836) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 1122313) (lf 1117009265149542484) (lf 855785095679164458) (lf 1122313)) (node (lf 4228259887) (lf 9150566939844758159404) (lf 4228259887) (lf 4228259887)) (node (lf 48933972254741) (lf 8486457146985404858440) (lf 48933972254741) (lf 48933972254741)) (node (lf 1720444884563509310) (lf 134702523826218) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1450129) (lf 85769020932124) (lf 1450129) (lf 1450129)) (node (lf 434221) (lf 1008923970718318644) (lf 434221) (lf 434221)) (node (lf 16711885001) (lf 8486511197877514797142) (lf 16711885001) (lf 16711885001)) (node (lf 3408183) (lf 138002266046538) (lf 3408183) (lf 3408183))) (node (node (lf 50031738707987) (lf 126450682724392) (lf 50031738707987) (lf 50031738707987)) (node (lf 125908377182341) (lf 8043744286519220420662) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449927719) (lf 1130488178260787212) (lf 7449927719) (lf 7449927719)) (node (lf 3482023) (lf 828755799051681800) (lf 3482023) (lf 3482023))) (node (node (lf 12013887651) (lf 1080983764853276712) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385855918090) (lf 123152416636986) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1974510) (lf 137998776270870) (lf 1974510) (lf 1974510)) (node (lf 105562176487476) (lf 891794095449096212) (lf 105562176487476) (lf 105562176487476))))) (node (node (node (node (lf 1106053) (lf 1035927979182309430) (lf 972859989193064470) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 864785690750517292) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120960038027404) (lf 8412616123096857378880) (lf 120960038027404) (lf 120960038027404)) (node (lf 1859763) (lf 1130522264061280282) (lf 1859763) (lf 1859763))) (node (node (lf 42334217805837) (lf 1117015862219309152) (lf 118759604551760) (lf 42334217805837)) (node (lf 105564995944592) (lf 116553870164020) (lf 105564995944592) (lf 105564995944592)) (node (lf 103367511432038939215151174) (lf 8855464086054305038408) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178765) (lf 1103500667773452336) (lf 3178765) (lf 3178765))) (node (node (lf 14295408787) (lf 8486367050803601473564) (lf 14295408787) (lf 14295408787)) (node (lf 139650863194294) (lf 1144039658134208564) (lf 139650863194294) (lf 139650863194294)) (node (lf 14832804045) (lf 8855473108646722584676) (lf 14832804045) (lf 14832804045)) (node (lf 3195211) (lf 828743704423596040) (lf 3195211) (lf 3195211))) (node (node (lf 14832345237) (lf 126450682773544) (lf 14832345237) (lf 14832345237)) (node (lf 127007486173379) (lf 954868679756480570) (lf 127007486173379) (lf 127007486173379)) (node (lf 8121098343) (lf 137998105182220) (lf 8121098343) (lf 8121098343)) (node (lf 774704907143184412) (lf 7305793433487435923464) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1089541) (lf 136348770959418) (lf 792723699739787300) (lf 1089541)) (node (lf 3288670217) (lf 918828887084318764) (lf 3288670217) (lf 3288670217)) (node (lf 16040714439) (lf 8043744292016778559552) (lf 16040714439) (lf 16040714439)) (node (lf 7986667575) (lf 1130512369127571492) (lf 7986667575) (lf 7986667575))) (node (node (lf 253963) (lf 1117024658312331376) (lf 1071965570348073030) (lf 253963)) (node (lf 101717107859607) (lf 1026926274868150324) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882133) (lf 9150611993433217990732) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227927) (lf 16845832286) (lf 3227927) (lf 3227927))) (node (node (lf 118209782145171) (lf 9150611967044938924060) (lf 118209782145171) (lf 118209782145171)) (node (lf 13356277955) (lf 1035927976698921014) (lf 13356277955) (lf 13356277955)) (node (lf 105785658223678075989245982) (lf 1103472077786349576) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3359063) (lf 6051225685288554807304) (lf 3359063) (lf 3359063))) (node (node (lf 1302685) (lf 981894675969933352) (lf 1302685) (lf 1302685)) (node (lf 5973286983) (lf 1035937872303685690) (lf 5973286983) (lf 5973286983)) (node (lf 13282160192310947151912) (lf 134702523645972) (lf 13282160192310947151912) (lf 13282160192310947151912)) (node (lf 9328607272) (lf 6051198665889813790732) (lf 9328607272) (lf 9328607272)))) (node (node (node (lf 13221601413) (lf 1008916276754251848) (lf 972878685722574886) (lf 13221601413)) (node (lf 26941055082509) (lf 8412616112101741101100) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151123) (lf 9371981922920320254016) (lf 5839151123) (lf 5839151123)) (node (lf 1121531563521802424) (lf 1103489671985922086) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1187857) (lf 7895981168451274506268) (lf 1187857) (lf 1187857)) (node (lf 136352328261814) (lf 1144024264971190324) (lf 136352328261814) (lf 136352328261814)) (node (lf 136903762043081) (lf 9150593983432754987092) (lf 136903762043081) (lf 136903762043081)) (node (lf 3326247) (lf 1103492972668338246) (lf 3326247) (lf 3326247))) (node (node (lf 14564139157) (lf 1116987273641295912) (lf 14564139157) (lf 14564139157)) (node (lf 112713432342723) (lf 8486403093894271664182) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504007331) (lf 134699301863432) (lf 15504007331) (lf 15504007331)) (node (lf 3408225) (lf 738665111048454152) (lf 3408225) (lf 3408225))) (node (node (lf 1008911880251736208) (lf 1026937269984591912) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 119310502109321) (lf 1035945568885194810) (lf 119310502109321) (lf 119310502109321)) (node (lf 140203907735759) (lf 1103473178237517846) (lf 140203907735759) (lf 140203907735759)) (node (lf 131950724382760) (lf 7453250294686092181516) (lf 131950724382760) (lf 131950724382760)))) (node (node (node (lf 79791760605864921497911300) (lf 1035945571099918422) (lf 101166881570864) (lf 79791760605864921497911300)) (node (lf 7449468971) (lf 8486529189186280128556) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522401300) (lf 8265105225299742343240) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3162371) (lf 1103490771766001706) (lf 3162371) (lf 3162371))) (node (node (lf 1812127763) (lf 819740897981153308) (lf 1812127763) (lf 1812127763)) (node (lf 35738356244535) (lf 1080981565829988404) (lf 35738356244535) (lf 35738356244535)) (node (lf 1558297154224275530) (lf 9371972927815693402198) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3309887) (lf 16442441808) (lf 3309887) (lf 3309887))) (node (node (lf 85232590957989897410068490) (lf 139646432870440) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8412670170696942895236) (lf 8486484158687564480566) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526567) (lf 1130494775330652172) (lf 131407143526567) (lf 131407143526567)) (node (lf 3506547) (lf 765686709752250376) (lf 3506547) (lf 3506547))) (node (node (lf 55528357437477) (lf 1117015860944044072) (lf 55528357437477) (lf 55528357437477)) (node (lf 8043708269824413548682) (lf 1080989262411497530) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974448) (lf 1103472078994309146) (lf 1974448) (lf 1974448)) (node (lf 119856096297012) (lf 972858889681436692) (lf 119856096297012) (lf 119856096297012)))))) (node (node (node (node (node (lf 155653) (lf 139647037456436) (lf 7010510428015306260502) (lf 155653)) (node (lf 125905692565667) (lf 126450951569448) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 1117019159478976570) (lf 1679437) (lf 1679437)) (node (lf 2007267) (lf 134702523695130) (lf 2007267) (lf 2007267))) (node (node (lf 900799099506311300) (lf 1144031962425442390) (lf 972881985465417790) (lf 900799099506311300)) (node (lf 35737416605737) (lf 1144008871808679980) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834406084) (lf 8265123239698251857992) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3285391) (lf 1130522265135022122) (lf 3285391) (lf 3285391))) (node (node (lf 10403111059) (lf 963856087936090140) (lf 10403111059) (lf 10403111059)) (node (lf 69823216705583) (lf 1080983764853276724) (lf 69823216705583) (lf 69823216705583)) (node (lf 1126020867820241050) (lf 1035947768177016922) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3195205) (lf 138003205570648) (lf 3195205) (lf 3195205))) (node (node (lf 981871590655615114) (lf 954863182198259752) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 56630687883331) (lf 9150611981338590085174) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805189808295) (lf 134702523580428) (lf 135805189808295) (lf 135805189808295)) (node (lf 3449251) (lf 891813890416492552) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1138823) (lf 105562176487482) (lf 7453232287984164061210) (lf 1138823)) (node (lf 126456052375686) (lf 1008900880973856812) (lf 126456052375686) (lf 126456052375686)) (node (lf 5436465223) (lf 9371846814931498893376) (lf 5436465223) (lf 5436465223)) (node (lf 2007253) (lf 1103475378200330276) (lf 2007253) (lf 2007253))) (node (node (lf 95118293082253) (lf 1144039659006836836) (lf 891817185193279550) (lf 95118293082253)) (node (lf 3691421747) (lf 126450682773556) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 9371981927318366765128) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162383) (lf 134702926594110) (lf 3162383) (lf 3162383))) (node (node (lf 1237015) (lf 8043681221830785957916) (lf 1237015) (lf 1237015)) (node (lf 4362592305) (lf 136347495776308) (lf 4362592305) (lf 4362592305)) (node (lf 69825498701915) (lf 9372026979807314968678) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391821) (lf 666607517949919240) (lf 3391821) (lf 3391821))) (node (node (lf 4228112411) (lf 900825483422728232) (lf 4228112411) (lf 4228112411)) (node (lf 8486466154191170060422) (lf 1035933474257109050) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912811049) (lf 1130534357749841932) (lf 6912811049) (lf 6912811049)) (node (lf 900805696441352220) (lf 7453376393276635529224) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 1409392645) (lf 981890281211904064) (lf 7453250308979743342630) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 94565114003500) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192777) (lf 9371909865326282195008) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114783975) (lf 1103500666968145956) (lf 17114783975) (lf 17114783975))) (node (node (lf 81605370723245044590002182) (lf 819740897712603164) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135801968320663) (lf 1144019866924613684) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769429) (lf 8043744303011894837332) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195163) (lf 1130514569895690302) (lf 3195163) (lf 3195163))) (node (node (lf 1237129) (lf 1144000075715657756) (lf 1237129) (lf 1237129)) (node (lf 14161600707) (lf 7527136373262611120182) (lf 14161600707) (lf 14161600707)) (node (lf 193520556769360) (lf 1130496974085505032) (lf 193520556769360) (lf 193520556769360)) (node (lf 3359067) (lf 7231817306008113594376) (lf 3359067) (lf 3359067))) (node (node (lf 15101075615) (lf 1080973869248479272) (lf 15101075615) (lf 15101075615)) (node (lf 44535120437257) (lf 981896874993221690) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856929895) (lf 1130512368053829652) (lf 62129856929895) (lf 62129856929895)) (node (lf 117656804573224) (lf 7010429357724455305228) (lf 117656804573224) (lf 117656804573224)))) (node (node (node (lf 188423) (lf 1117002668079775816) (lf 855775194974240806) (lf 188423)) (node (lf 792728653582860428) (lf 9150539918246993887276) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698602707) (lf 9372062987713613070400) (lf 14698602707) (lf 14698602707)) (node (lf 2056413) (lf 137999850012710) (lf 2056413) (lf 2056413))) (node (node (lf 5435957257) (lf 900805692213329948) (lf 5435957257) (lf 5435957257)) (node (lf 532539) (lf 1026937269984591924) (lf 532539) (lf 532539)) (node (lf 15101272277) (lf 9150666041026793046100) (lf 15101272277) (lf 15101272277)) (node (lf 3309867) (lf 134703462727750) (lf 3309867) (lf 3309867))) (node (node (lf 972878684649324680) (lf 109955995041832) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 117111747322053) (lf 8265060179407863906358) (lf 117111747322053) (lf 117111747322053)) (node (lf 134155788370116) (lf 137997836861448) (lf 134155788370116) (lf 134155788370116)) (node (lf 3359083) (lf 7231871349203642138632) (lf 3359083) (lf 3359083))) (node (node (lf 11208532131) (lf 1008923970718318632) (lf 11208532131) (lf 11208532131)) (node (lf 118760746287240) (lf 1026940568519524410) (lf 118760746287240) (lf 118760746287240)) (node (lf 1144046262788341966) (lf 138001058545686) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 94567328596012) (lf 101164465651724) (lf 94567328596012) (lf 94567328596012))))) (node (node (node (node (lf 286727) (lf 954863185621057590) (lf 101165136740374) (lf 286727)) (node (lf 125355399856260) (lf 131948912394280) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388872717) (lf 139646433312826) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 1130511268944838682) (lf 2023651) (lf 2023651))) (node (node (lf 352267) (lf 1080983766665396314) (lf 107764488208452) (lf 352267)) (node (lf 91882494582086001678942224) (lf 900819985864507444) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9003002018649834291348) (lf 9371927884122838220872) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3383707) (lf 138001058758704) (lf 3383707) (lf 3383707))) (node (node (lf 14161240211) (lf 1035913683047759900) (lf 14161240211) (lf 14161240211)) (node (lf 96114251527134608588390430) (lf 123152416636980) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101305051) (lf 1144034160576118874) (lf 15101305051) (lf 15101305051)) (node (lf 3162439) (lf 5534653800828964536328) (lf 3162439) (lf 3162439))) (node (node (lf 15944730714125) (lf 109955995090984) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768226848774) (lf 9371981917422762115126) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108012517094375590) (lf 1103489670241091596) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3416479) (lf 101164197330952) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1204363) (lf 112159514787898) (lf 972878684917268506) (lf 1204363)) (node (lf 2751782949) (lf 1080958476085526572) (lf 2751782949) (lf 2751782949)) (node (lf 6375989323) (lf 8043735284817523802176) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 134702523777060) (lf 8121147479) (lf 8121147479))) (node (node (lf 112711552966797) (lf 1117019160754192486) (lf 972881979425620030) (lf 112711552966797)) (node (lf 100067571941522) (lf 139646432919604) (lf 100067571941522) (lf 100067571941522)) (node (lf 1108004270019068054) (lf 9150666034429723279432) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3293455) (lf 138001998348358) (lf 3293455) (lf 3293455))) (node (node (lf 84023517546408279781031942) (lf 9150485866255372320796) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953575601) (lf 864791188308705334) (lf 12953575601) (lf 12953575601)) (node (lf 69825498701855) (lf 1130480481410842632) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244369) (lf 7010438362724686807048) (lf 3244369) (lf 3244369))) (node (node (lf 6375858207) (lf 1026926274868150312) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453701) (lf 1144019866924613690) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121000009) (lf 1130488178797658132) (lf 8121000009) (lf 8121000009)) (node (lf 1116978478823964700) (lf 8781541966586139164680) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 4630814725) (lf 1035933476472012864) (lf 792724799251415078) (lf 4630814725)) (node (lf 94569476931722) (lf 7822284272944942678060) (lf 94569476931722) (lf 94569476931722)) (node (lf 101553901283135817486237712) (lf 1008911876761583680) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577781943) (lf 1130534359360454692) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695889) (lf 1026906483658653724) (lf 1695889) (lf 1695889)) (node (lf 9076626847213796245654) (lf 981894675969933364) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691900407449987498056) (lf 8855401042256591503444) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3195173) (lf 138001460740158) (lf 3195173) (lf 3195173))) (node (node (lf 14563860617) (lf 900814488306286632) (lf 14563860617) (lf 14563860617)) (node (lf 1613893) (lf 8412580088802280210486) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 138001058430984) (lf 6913040483) (lf 6913040483)) (node (lf 3162463) (lf 693629115714191368) (lf 3162463) (lf 3162463))) (node (node (lf 12953297041) (lf 981896874993221672) (lf 12953297041) (lf 12953297041)) (node (lf 5973352521) (lf 963886874261880890) (lf 5973352521) (lf 5973352521)) (node (lf 69826438291535) (lf 137998642053140) (lf 69826438291535) (lf 69826438291535)) (node (lf 123154631229480) (lf 666609716033650700) (lf 123154631229480) (lf 123154631229480)))) (node (node (node (lf 1237127) (lf 1117004867103031372) (lf 8781559997477323096102) (lf 1237127)) (node (lf 96768634421388) (lf 9150548925446248644652) (lf 96768634421388) (lf 96768634421388)) (node (lf 14698569875) (lf 7896161336625625464904) (lf 14698569875) (lf 14698569875)) (node (lf 69826438225983) (lf 1130534359494672422) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11879456909) (lf 1008892084880834588) (lf 11879456909) (lf 11879456909)) (node (lf 532533) (lf 1117009263874179124) (lf 532533) (lf 532533)) (node (lf 136904298930377) (lf 9150566962934502342742) (lf 136904298930377) (lf 136904298930377)) (node (lf 3309873) (lf 138002265931850) (lf 3309873) (lf 3309873))) (node (node (lf 50031738724379) (lf 119852807651368) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907571875973) (lf 9371864823832450269238) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 1103464381473275916) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 7969741112153366380552) (lf 3285391) (lf 3285391))) (node (node (lf 11476983971) (lf 1144031961552699432) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 1117012562409111610) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584210993) (lf 1130512368188047382) (lf 7584210993) (lf 7584210993)) (node (lf 1116987274916986924) (lf 891813891221798932) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 548883) (lf 1008906381149601846) (lf 7969849206241004863510) (lf 548883)) (node (lf 88859811084653856798556166) (lf 1144050653250650152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793800333) (lf 7822320312737077985344) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056403) (lf 134700509823002) (lf 2056403) (lf 2056403))) (node (node (lf 1400971) (lf 1035951068658057312) (lf 111063023091786) (lf 1400971)) (node (lf 132504104607917) (lf 105557411708980) (lf 132504104607917) (lf 132504104607917)) (node (lf 48934106488855) (lf 9371954905720602493000) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260681) (lf 1130514568956166192) (lf 3260681) (lf 3260681))) (node (node (lf 10182836931262867980292) (lf 1144000075715264540) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 140200686117023) (lf 1035953265466703924) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305045) (lf 9150612004428334268512) (lf 15101305045) (lf 15101305045)) (node (lf 3293511) (lf 630578719991365640) (lf 3293511) (lf 3293511))) (node (node (lf 14832345243) (lf 119852807700520) (lf 14832345243) (lf 14832345243)) (node (lf 127007486189767) (lf 9372062982216054931510) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121016421) (lf 1103492968776024076) (lf 8121016421) (lf 8121016421)) (node (lf 3441023) (lf 855758701360300040) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1597587) (lf 126453166161978) (lf 828753601907441700) (lf 1597587)) (node (lf 26940786647049) (lf 7379517379178834346028) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449862223) (lf 8855392024062220468288) (lf 7449862223) (lf 7449862223)) (node (lf 8523800631) (lf 1103489671851704356) (lf 8523800631) (lf 8523800631))) (node (node (lf 7527046286980976582794) (lf 131950724382826) (lf 8781560015069509140550) (lf 7527046286980976582794)) (node (lf 101717107957927) (lf 963875879145439284) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 9371927886321861476428) (lf 1777753) (lf 1777753)) (node (lf 3227925) (lf 16845832272) (lf 3227925) (lf 3227925))) (node (node (lf 12282224791) (lf 8265105201110486532124) (lf 12282224791) (lf 12282224791)) (node (lf 4765294659) (lf 981884780365168694) (lf 4765294659) (lf 4765294659)) (node (lf 105784551419033653416149022) (lf 1130485978969063432) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424597) (lf 675614716265152520) (lf 3424597) (lf 3424597))) (node (node (lf 10671579287) (lf 918844280247222312) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852103) (lf 981894675969933370) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121098281) (lf 1103475377126588436) (lf 8121098281) (lf 8121098281)) (node (lf 100064618266664) (lf 1071931485487611912) (lf 100064618266664) (lf 100064618266664)))) (node (node (node (lf 13221568645) (lf 954873081225707592) (lf 891813892429758502) (lf 13221568645)) (node (lf 3288703019) (lf 9371810775139363586092) (lf 3288703019) (lf 3288703019)) (node (lf 5839167571) (lf 9371972915721065496640) (lf 5839167571) (lf 5839167571)) (node (lf 136905775325369) (lf 134702523793446) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695879) (lf 774704901304713244) (lf 1695879) (lf 1695879)) (node (lf 136902151184567) (lf 109958276907060) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709622509769) (lf 8412724220483030745172) (lf 123709622509769) (lf 123709622509769)) (node (lf 3227943) (lf 1103500669115629636) (lf 3227943) (lf 3227943))) (node (node (lf 1777813) (lf 1026915279751708712) (lf 1777813) (lf 1777813)) (node (lf 55531042086981) (lf 8043681236124437119030) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789635) (lf 1130512367248523272) (lf 15369789635) (lf 15369789635)) (node (lf 3318163) (lf 828752500516749320) (lf 3318163) (lf 3318163))) (node (node (lf 1843345) (lf 1117004865827602472) (lf 1843345) (lf 1843345)) (node (lf 119310502125765) (lf 1144030862041055290) (lf 119310502125765) (lf 119310502125765)) (node (lf 110621361574202983892762670) (lf 1130488178931875862) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 126450682626059) (lf 6125012663782550487052) (lf 126450682626059) (lf 126450682626059)))) (node (node (node (lf 40134926016521) (lf 981902375839809622) (lf 972878685991010346) (lf 40134926016521)) (node (lf 7449485359) (lf 8412724198492798189612) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522516036) (lf 8855392028460266979400) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 140204511772910) (lf 138001058709546) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 1204243) (lf 1080949679992504348) (lf 1204243) (lf 1204243)) (node (lf 434205) (lf 1026938369496236084) (lf 434205) (lf 434205)) (node (lf 9150593986187843240136) (lf 8855446079352376918102) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3211583) (lf 1130534361910591562) (lf 3211583) (lf 3211583))) (node (node (lf 85231410240267290920763402) (lf 7113965608) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8412670172896167502018) (lf 8855401025763917086774) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6912794663) (lf 1103472078054785036) (lf 6912794663) (lf 6912794663)) (node (lf 3391859) (lf 7010528434717234380808) (lf 3391859) (lf 3391859))) (node (node (lf 15235113123) (lf 1144034160575987752) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 1117015860944044090) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175186096) (lf 1103500666028621846) (lf 16175186096) (lf 16175186096)) (node (lf 105562444922932) (lf 7969885233938512265236) (lf 105562444922932) (lf 105562444922932))))) (node (node (node (node (lf 1138821) (lf 100064887128118) (lf 6272640667264605274138) (lf 1138821)) (node (lf 127005875298467) (lf 900814488306352172) (lf 127005875298467) (lf 127005875298467)) (node (lf 990904631520952460) (lf 8486403099391829803072) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1728691) (lf 137999044821018) (lf 1728691) (lf 1728691))) (node (node (lf 80999653353768227677749252) (lf 1144037459983581280) (lf 12348801104) (lf 80999653353768227677749252)) (node (lf 131954281685164) (lf 117653516009524) (lf 131954281685164) (lf 131954281685164)) (node (lf 103367511432038939215151126) (lf 9150611991234194735176) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195149) (lf 1130522265537675312) (lf 3195149) (lf 3195149))) (node (node (lf 117108525670547) (lf 864776897476165660) (lf 117108525670547) (lf 117108525670547)) (node (lf 139650863194270) (lf 126450951569460) (lf 139650863194270) (lf 139650863194270)) (node (lf 14832803997) (lf 9150621013826612281444) (lf 14832803997) (lf 14832803997)) (node (lf 3244363) (lf 7231790284410349322248) (lf 3244363) (lf 3244363))) (node (node (lf 14832345229) (lf 7114014760) (lf 14832345229) (lf 14832345229)) (node (lf 127008023044291) (lf 963875879145439290) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584145481) (lf 1103500665357533196) (lf 7584145481) (lf 7584145481)) (node (lf 85770967089180) (lf 7453367386077380771848) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 872488965) (lf 139647305891898) (lf 855785095276511268) (lf 872488965)) (node (lf 1400875) (lf 981879282807029804) (lf 1400875) (lf 1400875)) (node (lf 130855776895174) (lf 8265105220901695832128) (lf 130855776895174) (lf 130855776895174)) (node (lf 17114800375) (lf 1103492970386636836) (lf 17114800375) (lf 17114800375))) (node (node (lf 253959) (lf 1144046256076603504) (lf 972888576495386698) (lf 253959)) (node (lf 135802102669479) (lf 1035933474257109044) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348809) (lf 8855473095452583051340) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277079) (lf 134706147819630) (lf 3277079) (lf 3277079))) (node (node (lf 7896026205551422750854) (lf 1035913683316555804) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 13624713411) (lf 100062672142390) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 1130493675550572552) (lf 1843297) (lf 1843297)) (node (lf 3424599) (lf 6125012661583527231496) (lf 3424599) (lf 3424599))) (node (node (lf 12953313437) (lf 1008916274136809512) (lf 12953313437) (lf 12953313437)) (node (lf 48933166964745) (lf 109958276907066) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076604459) (lf 1103486372243030036) (lf 61030076604459) (lf 61030076604459)) (node (lf 105562444922920) (lf 6124985642184786214924) (lf 105562444922920) (lf 105562444922920)))) (node (node (node (lf 11074183301) (lf 1035937874518523976) (lf 101166210596902) (lf 11074183301)) (node (lf 97318390292645) (lf 8486403088396713525292) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430150867) (lf 1080969471202246720) (lf 14430150867) (lf 14430150867)) (node (lf 1121531563521802424) (lf 1103490771497566246) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1140957193) (lf 8412490002516081475612) (lf 1140957193) (lf 1140957193)) (node (lf 4228341803) (lf 1008918473160097844) (lf 4228341803) (lf 4228341803)) (node (lf 14564384969) (lf 8486529211176512684116) (lf 14564384969) (lf 14564384969)) (node (lf 3162411) (lf 1130514570432561222) (lf 3162411) (lf 3162411))) (node (node (lf 1515657) (lf 1144008871808172072) (lf 1515657) (lf 1515657)) (node (lf 117111478853827) (lf 9150485880549023481910) (lf 117111478853827) (lf 117111478853827)) (node (lf 1035953273856082082) (lf 137997836746760) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440993) (lf 6272640657369000624136) (lf 3440993) (lf 3440993))) (node (node (lf 1335331) (lf 1035944469373550632) (lf 1335331) (lf 1335331)) (node (lf 118760746303684) (lf 117654858416186) (lf 118760746303684) (lf 118760746303684)) (node (lf 140203773452495) (lf 1130494776001740822) (lf 140203773452495) (lf 140203773452495)) (node (lf 136348502523944) (lf 828759097855049740) (lf 136348502523944) (lf 136348502523944)))) (node (node (node (lf 9740205152082650513412) (lf 1035945568885194763) (lf 972878686393663536) (lf 9740205152082650513412)) (node (lf 4228243495) (lf 8855464070661142249516) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530437) (lf 8486466154184659615816) (lf 119311307530437) (lf 119311307530437)) (node (lf 3187075) (lf 1130512369530224682) (lf 3187075) (lf 3187075))) (node (node (lf 10134659219) (lf 8412535038512355262492) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956091) (lf 1117010363385823284) (lf 69823350956091) (lf 69823350956091)) (node (lf 1558297154224275482) (lf 9150621006130030886998) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3350935) (lf 16845094992) (lf 3350935) (lf 3350935))) (node (node (lf 120407060603027) (lf 100059450884136) (lf 120407060603027) (lf 120407060603027)) (node (lf 8412670172895966150788) (lf 9150566945342316298294) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 127008828350631) (lf 1103475376589717516) (lf 127008828350631) (lf 127008828350631)) (node (lf 3252619) (lf 828759097586614280) (lf 3252619) (lf 3252619))) (node (node (lf 55528894308389) (lf 1035953265466703912) (lf 55528894308389) (lf 55528894308389)) (node (lf 927853687049044106) (lf 1117018059967332410) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811091) (lf 1130493676758532122) (lf 811091) (lf 811091)) (node (lf 123154362794036) (lf 6125012669280108625942) (lf 123154362794036) (lf 123154362794036)))))) (node (node (node (node (node (lf 286725) (lf 100064886734902) (lf 747680007824130070) (lf 286725)) (node (lf 125905692565637) (lf 1080990361923141672) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921925) (lf 1144040757645852730) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007251) (lf 138001058578458) (lf 2007251) (lf 2007251))) (node (node (lf 1138699) (lf 1008926172627337306) (lf 104465953439806) (lf 1138699)) (node (lf 62125695672361) (lf 9372026947921477763116) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002018649834406036) (lf 8412697192288196706376) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3318163) (lf 138000118562858) (lf 3318163) (lf 3318163))) (node (node (lf 12013723795) (lf 981870486714007580) (lf 12013723795) (lf 12013723795)) (node (lf 69823216672815) (lf 1144034160575987764) (lf 69823216672815) (lf 69823216672815)) (node (lf 1126020867820175514) (lf 8855473103149164445786) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3227973) (lf 1130534362850115672) (lf 3227973) (lf 3227973))) (node (node (lf 981870491076804746) (lf 1026920777309929512) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 98530627489893313900199942) (lf 9371972910223507357750) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720846534) (lf 138001058463756) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3506553) (lf 909828288926007304) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1204359) (lf 105562444922938) (lf 747682206847385626) (lf 1204359)) (node (lf 1035927981061849222) (lf 1026915279751774252) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6376005711) (lf 7896125303430559924288) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 1130496975964553252) (lf 2023543) (lf 2023543))) (node (node (lf 95118293049477) (lf 126453166194790) (lf 7969885257028256448574) (lf 95118293049477)) (node (lf 3959873587) (lf 7114014772) (lf 3959873587) (lf 3959873587)) (node (lf 118211661586583) (lf 1080973869248757832) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211535) (lf 138001461477438) (lf 3211535) (lf 3211535))) (node (node (lf 10256632915856606773254) (lf 8265042150715703230492) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 175926223028272) (lf 139646433312820) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690034719) (lf 9372063008604333998182) (lf 53332690034719) (lf 53332690034719)) (node (lf 3457357) (lf 5682272789415183171592) (lf 3457357) (lf 3457357))) (node (node (lf 6375596059) (lf 963875879145439272) (lf 6375596059) (lf 6375596059)) (node (lf 8486466157489772093574) (lf 105560230330426) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8121098341) (lf 1103464382010146836) (lf 8121098341) (lf 8121098341)) (node (lf 981870490002604060) (lf 891787498379329544) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 2483134469) (lf 1008911878707740736) (lf 765703202426667046) (lf 2483134469)) (node (lf 90068884532267570048622602) (lf 1080958476085575724) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 53331750363153) (lf 981890278997311552) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114783959) (lf 134701181026340) (lf 17114783959) (lf 17114783959))) (node (node (lf 1187979) (lf 85765799608348) (lf 1187979) (lf 1187979)) (node (lf 7010591510958326464662) (lf 918844280247222324) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426865737) (lf 8265105231896812109908) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244315) (lf 138001460625470) (lf 3244315) (lf 3244315))) (node (node (lf 1515671) (lf 9372026939125384740892) (lf 1515671) (lf 1515671)) (node (lf 15235342531) (lf 7896071254737473241142) (lf 15235342531) (lf 15235342531)) (node (lf 15101305049) (lf 1103478674856214536) (lf 15101305049) (lf 15101305049)) (node (lf 3391835) (lf 7305604282303086018568) (lf 3391835) (lf 3391835))) (node (node (lf 1286289) (lf 1117002666804314152) (lf 1286289) (lf 1286289)) (node (lf 5973286981) (lf 1035940071326974010) (lf 5973286981) (lf 5973286981)) (node (lf 69826572574827) (lf 1103492969312894996) (lf 69826572574827) (lf 69826572574827)) (node (lf 117657073008680) (lf 7231790286609372577804) (lf 117657073008680) (lf 117657073008680)))) (node (node (node (lf 319495) (lf 1144024265575612488) (lf 8781505954281794551846) (lf 319495)) (node (lf 96768634470564) (lf 8265105209906579554348) (lf 96768634470564) (lf 96768634470564)) (node (lf 14430134467) (lf 8265060189303468556360) (lf 14430134467) (lf 14430134467)) (node (lf 2007261) (lf 1103500667102363686) (lf 2007261) (lf 2007261))) (node (node (lf 5436219409) (lf 954848888547082268) (lf 5436219409) (lf 5436219409)) (node (lf 483381) (lf 1035944469373550644) (lf 483381) (lf 483381)) (node (lf 136903762026697) (lf 8486484176279750525014) (lf 136903762026697) (lf 136903762026697)) (node (lf 3178801) (lf 138001997611078) (lf 3178801) (lf 3178801))) (node (node (lf 1269787) (lf 112155286732840) (lf 1269787) (lf 1269787)) (node (lf 125907840344261) (lf 8486421108292781178934) (lf 125907840344261) (lf 125907840344261)) (node (lf 134155788370084) (lf 1130534357481406472) (lf 134155788370084) (lf 134155788370084)) (node (lf 3441003) (lf 7305658325498614562824) (lf 3441003) (lf 3441003))) (node (node (lf 11476967587) (lf 1026938369496236072) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 1035947767908483130) (lf 1663051) (lf 1663051)) (node (lf 139654017630414) (lf 1130507970141470742) (lf 139654017630414) (lf 139654017630414)) (node (lf 900814492534374444) (lf 972878683977744396) (lf 900814492534374444) (lf 900814492534374444))))) (node (node (node (node (lf 155659) (lf 954863185889493046) (lf 972878684648833046) (lf 155659)) (node (lf 125355869642884) (lf 139646433312808) (lf 125355869642884) (lf 125355869642884)) (node (lf 1495239061920104516) (lf 1117024657037197370) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023635) (lf 1103490770692259866) (lf 2023635) (lf 2023635))) (node (node (lf 614411) (lf 1117012563684425818) (lf 108863999836230) (lf 614411)) (node (lf 91882494649641645491191824) (lf 1026920777309929524) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1761367) (lf 8412724213885960978504) (lf 1761367) (lf 1761367)) (node (lf 3178761) (lf 1130507971886301232) (lf 3178761) (lf 3178761))) (node (node (lf 7748434236364146507923) (lf 85769020981276) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96114251522628260181950494) (lf 1080987063388209204) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832853205) (lf 9372026973210245202010) (lf 14832853205) (lf 14832853205)) (node (lf 3211591) (lf 5682227753418909384712) (lf 3211591) (lf 3211591))) (node (node (lf 1946329101) (lf 112155286781992) (lf 1946329101) (lf 1946329101)) (node (lf 98531217821735768159698950) (lf 1080963973644107830) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720617126) (lf 1130511268005314572) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359103) (lf 1071957875511640072) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1335435) (lf 119855827861562) (lf 855768597904474138) (lf 1335435)) (node (lf 26940786663433) (lf 1116987273641361452) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731147) (lf 8265096213702441074752) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 138001058660388) (lf 8121147447) (lf 8121147447))) (node (node (lf 6346382602072256233604) (lf 1144040758250029158) (lf 891820483728162884) (lf 6346382602072256233604)) (node (lf 1499191) (lf 900825483422728244) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 9372026963314640552008) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326223) (lf 134703731900490) (lf 3326223) (lf 3326223))) (node (node (lf 10671546515) (lf 9371846795140289593372) (lf 10671546515) (lf 10671546515)) (node (lf 12953526449) (lf 900819985864540214) (lf 12953526449) (lf 12953526449)) (node (lf 69825364451415) (lf 1103463281693196296) (lf 69825364451415) (lf 69825364451415)) (node (lf 3342673) (lf 7231799291609604079624) (lf 3342673) (lf 3342673))) (node (node (lf 1302683) (lf 1035933474257109032) (lf 1302683) (lf 1302683)) (node (lf 48933166964805) (lf 918844280247222330) (lf 48933166964805) (lf 48933166964805)) (node (lf 8120999977) (lf 1103472078591655956) (lf 8120999977) (lf 8120999977)) (node (lf 94560953106439) (lf 909801897828368392) (lf 94560953106439) (lf 94560953106439)))) (node (node (node (lf 9463472261) (lf 1035933476740448320) (lf 8781442903887011250214) (lf 9463472261)) (node (lf 11476942986) (lf 8265006130714777223212) (lf 11476942986) (lf 11476942986)) (node (lf 101553901350691461298487312) (lf 9150593972437638709312) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16577650871) (lf 1130496976098770982) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302667) (lf 1035913683047612444) (lf 1302667) (lf 1302667)) (node (lf 9076653869361651826838) (lf 1008916274136809524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900407449987481672) (lf 9150548947436481200212) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3309861) (lf 1130534361105285182) (lf 3309861) (lf 3309861))) (node (node (lf 14564139159) (lf 963864884028997672) (lf 14564139159) (lf 14564139159)) (node (lf 46734412161093) (lf 8486367065097252634678) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181475939) (lf 1130507969201946632) (lf 7181475939) (lf 7181475939)) (node (lf 3211615) (lf 6125057697579801018376) (lf 3211615) (lf 3211615))) (node (node (lf 15100780689) (lf 1008918473160097832) (lf 15100780689) (lf 15100780689)) (node (lf 48933703852041) (lf 1008922871206674490) (lf 48933703852041) (lf 48933703852041)) (node (lf 110620845065368920025317422) (lf 1103500665894404116) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 125353386082344) (lf 7969660049559096819724) (lf 125353386082344) (lf 125353386082344)))) (node (node (node (lf 1368199) (lf 963886877550231636) (lf 972868785286086694) (lf 1368199)) (node (lf 3288719403) (lf 9371909854331165917228) (lf 3288719403) (lf 3288719403)) (node (lf 8043744303020015894674) (lf 8265096218100487585864) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1720444884563640414) (lf 1103478677137915946) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1187977) (lf 1026906483658752028) (lf 1187977) (lf 1187977)) (node (lf 532525) (lf 1144030862041055284) (lf 532525) (lf 532525)) (node (lf 15101272265) (lf 9371927891819419615318) (lf 15101272265) (lf 15101272265)) (node (lf 3326257) (lf 1103500669518282826) (lf 3326257) (lf 3326257))) (node (node (lf 50029859659795) (lf 123151745187880) (lf 50029859659795) (lf 50029859659795)) (node (lf 125908377247941) (lf 8412670160794827784246) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986864231) (lf 1130485979237498892) (lf 7986864231) (lf 7986864231)) (node (lf 3309935) (lf 747672311242735624) (lf 3309935) (lf 3309935))) (node (node (lf 12013854883) (lf 1035947767908483112) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 1144034160575987770) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856716849) (lf 1130514567211335702) (lf 62129856716849) (lf 62129856716849)) (node (lf 9060171828) (lf 101165002522644) (lf 9060171828) (lf 9060171828))))) (node (node (node (node (lf 548899) (lf 1008906381418037302) (lf 855766398881218582) (lf 548899)) (node (lf 88859811120682653817520134) (lf 819749693805723692) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120960038027460) (lf 8043681241621995257920) (lf 120960038027460) (lf 120960038027460)) (node (lf 2056371) (lf 137999044706330) (lf 2056371) (lf 2056371))) (node (node (lf 1663115) (lf 1035951068926492768) (lf 972888582535184458) (lf 1663115)) (node (lf 132503030833297) (lf 109955995090996) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641372183) (lf 8486529204579442917448) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293449) (lf 134701986218032) (lf 3293449) (lf 3293449))) (node (node (lf 10182981046450943836164) (lf 7379562406379015110684) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 140200551833759) (lf 1080989262411497524) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101305037) (lf 8855473106447699329120) (lf 15101305037) (lf 15101305037)) (node (lf 3342663) (lf 630578720930889736) (lf 3342663) (lf 3342663))) (node (node (lf 86322065875085) (lf 123151745237032) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023060679) (lf 900825483422728250) (lf 127008023060679) (lf 127008023060679)) (node (lf 6913040457) (lf 1130514566540247052) (lf 6913040457) (lf 6913040457)) (node (lf 3506559) (lf 855758702299824136) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1597603) (lf 9329000506) (lf 6494019616045590200356) (lf 1597603)) (node (lf 3288670245) (lf 864785690750566444) (lf 3288670245) (lf 3288670245)) (node (lf 13893198023) (lf 9150539929242110165056) (lf 13893198023) (lf 13893198023)) (node (lf 7986798679) (lf 1130511269615927332) (lf 7986798679) (lf 7986798679))) (node (node (lf 7527046286980775231620) (lf 136348770959466) (lf 972886377069412422) (lf 7527046286980775231620)) (node (lf 105015777091751) (lf 981890277923356724) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348821) (lf 8486511192379956658252) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162391) (lf 134704671424600) (lf 3162391) (lf 3162391))) (node (node (lf 14429708439) (lf 8855419025868775440412) (lf 14429708439) (lf 14429708439)) (node (lf 5033730115) (lf 1008906378532044854) (lf 5033730115) (lf 5033730115)) (node (lf 105785658228184424664121374) (lf 1103466580228128776) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3473749) (lf 7969669054559328321544) (lf 3473749) (lf 3473749))) (node (node (lf 12819095707) (lf 954873077803057192) (lf 12819095707) (lf 12819095707)) (node (lf 5436416071) (lf 1008916274136809530) (lf 5436416071) (lf 5436416071)) (node (lf 7583899689) (lf 1130496974890811412) (lf 7583899689) (lf 7583899689)) (node (lf 100059182333963) (lf 5534689831825006821388) (lf 100059182333963) (lf 100059182333963)))) (node (node (node (lf 10000375941) (lf 963880280480464968) (lf 909828290939273254) (lf 10000375941)) (node (lf 26941055131661) (lf 7822320301741961707564) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 1035933474525855808) (lf 6107603027) (lf 6107603027)) (node (lf 136905708437720) (lf 138001058676774) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1695903) (lf 7084324429206577840156) (lf 1695903) (lf 1695903)) (node (lf 16711622839) (lf 1080973869248479284) (lf 16711622839) (lf 16711622839)) (node (lf 136904298930391) (lf 8486511196778003169364) (lf 136904298930391) (lf 136904298930391)) (node (lf 3260711) (lf 138001863393348) (lf 3260711) (lf 3260711))) (node (node (lf 12416360585) (lf 1035922479140667432) (lf 12416360585) (lf 12416360585)) (node (lf 97926090784102505085681668) (lf 8265042165009354391606) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789603) (lf 1103492968507588616) (lf 15369789603) (lf 15369789603)) (node (lf 3342687) (lf 7010501413119470108680) (lf 3342687) (lf 3342687))) (node (node (lf 1843393) (lf 963886874261880872) (lf 1843393) (lf 1843393)) (node (lf 110514274869385) (lf 981902372551442490) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203907735783) (lf 1103472078725873686) (lf 140203907735783) (lf 140203907735783)) (node (lf 126453166161960) (lf 6272586616372495335436) (lf 126453166161960) (lf 126453166161960)))) (node (node (node (lf 9740061023700435124228) (lf 1008923973335646294) (lf 101166479032362) (lf 9740061023700435124228)) (node (lf 3154468903) (lf 8855446056262632734764) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522515988) (lf 9150539933640156676168) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1148555360443678910) (lf 1130507971483648042) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1543675923) (lf 1116978477548339228) (lf 1543675923) (lf 1543675923)) (node (lf 368669) (lf 1035945568885194804) (lf 368669) (lf 368669)) (node (lf 1794139) (lf 9150593984532266614870) (lf 1794139) (lf 1794139)) (node (lf 3244351) (lf 134704670638160) (lf 3244351) (lf 3244351))) (node (node (lf 85232590831888008332066826) (lf 131948911951912) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7822338331541218279556) (lf 9371909859828724056118) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029808136231) (lf 1130493675819008012) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424627) (lf 7305676339897124077576) (lf 3424627) (lf 3424627))) (node (node (lf 1351717) (lf 1026943867054456872) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 1144037459110920250) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175186096) (lf 137998776385558) (lf 16175186096) (lf 16175186096)) (node (lf 109960223064116) (lf 909808493958610964) (lf 109960223064116) (lf 109960223064116))))) (node (node (node (node (lf 1204357) (lf 1080963975456096310) (lf 828753601236353050) (lf 1204357)) (node (lf 100066766635142) (lf 954857684640104492) (lf 100066766635142) (lf 100066766635142)) (node (lf 120960037978252) (lf 900825485704495168) (lf 120960037978252) (lf 120960037978252)) (node (lf 9224480056518695862450) (lf 1130534358689366042) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 81000833945388945089052676) (lf 1035953267949748324) (lf 130854232637520) (lf 81000833945388945089052676)) (node (lf 131953275011216) (lf 119852807700532) (lf 131953275011216) (lf 131953275011216)) (node (lf 103367511432038939215052822) (lf 1035937872572366920) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3244301) (lf 138000521216048) (lf 3244301) (lf 3244301))) (node (node (lf 14295474325) (lf 9150449837458353291292) (lf 14295474325) (lf 14295474325)) (node (lf 1144019871287656606) (lf 1080990361923141684) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 14832738461) (lf 9371981942711529554020) (lf 14832738461) (lf 14832738461)) (node (lf 3260747) (lf 7305577260705321746440) (lf 3260747) (lf 3260747))) (node (node (lf 990878240020267148) (lf 131948912001064) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127008023109831) (lf 981890277923356730) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584145449) (lf 134699570413580) (lf 7584145449) (lf 7584145449)) (node (lf 85771235524636) (lf 882780299124572168) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 1409359877) (lf 900825487650652224) (lf 101166076264484) (lf 1409359877)) (node (lf 58827831877675) (lf 1008900880973905964) (lf 58827831877675) (lf 58827831877675)) (node (lf 53331750395977) (lf 8412679173491640680512) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130791) (lf 1130514568150859812) (lf 16712130791) (lf 16712130791))) (node (node (lf 385055) (lf 1144050654123114616) (lf 118753564754000) (lf 385055)) (node (lf 105015642841255) (lf 105560230330420) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769431) (lf 9371981929517390020684) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293463) (lf 138004682702958) (lf 3293463) (lf 3293463))) (node (node (lf 1237141) (lf 8855473069064303984668) (lf 1237141) (lf 1237141)) (node (lf 14161584323) (lf 1116992771199549494) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018385) (lf 1103473177297993736) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178841) (lf 6272586614173472079880) (lf 3178841) (lf 3178841))) (node (node (lf 15100797085) (lf 1026930672914726952) (lf 15100797085) (lf 15100797085)) (node (lf 4899528713) (lf 1080973869248479290) (lf 4899528713) (lf 4899528713)) (node (lf 1630363545429098570) (lf 1130507970007253012) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 109960223064104) (lf 6272559594774731063308) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 13221666949) (lf 1035937874786959432) (lf 1071957877524906022) (lf 13221666949)) (node (lf 97318390292621) (lf 9150485875051465343020) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 1116998268758081600) (lf 14698586323) (lf 14698586323)) (node (lf 136905573990584) (lf 1130512369261789222) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 3288473613) (lf 9371720694350722990108) (lf 3288473613) (lf 3288473613)) (node (lf 4228341787) (lf 112157300195380) (lf 4228341787) (lf 4228341787)) (node (lf 16711885015) (lf 9150611997831264501844) (lf 16711885015) (lf 16711885015)) (node (lf 3195179) (lf 134703462613062) (lf 3195179) (lf 3195179))) (node (node (lf 1777801) (lf 100059182432296) (lf 1777801) (lf 1777801)) (node (lf 125907571876035) (lf 9371846809433940754486) (lf 125907571876035) (lf 125907571876035)) (node (lf 1876069) (lf 1103500665089097736) (lf 1876069) (lf 1876069)) (node (lf 3490145) (lf 6494001586253917896712) (lf 3490145) (lf 3490145))) (node (node (lf 2617548835) (lf 1117009263874179112) (lf 2617548835) (lf 2617548835)) (node (lf 972888033719779464) (lf 1117010363385823290) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 139654084813030) (lf 1130496975025029142) (lf 139654084813030) (lf 139654084813030)) (node (lf 136348770959400) (lf 792710505600253964) (lf 136348770959400) (lf 136348770959400)))) (node (node (node (lf 9740205152083120300038) (lf 1035945571368353878) (lf 891817192172601406) (lf 9740205152083120300038)) (node (lf 7449468967) (lf 9150611975841031946284) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237829) (lf 8855401035659521736776) (lf 121510599237829) (lf 121510599237829)) (node (lf 3195139) (lf 1130514568553513002) (lf 3195139) (lf 3195139))) (node (node (lf 10403094675) (lf 864776894657544220) (lf 10403094675) (lf 10403094675)) (node (lf 69823350956087) (lf 1144031961552699444) (lf 69823350956087) (lf 69823350956087)) (node (lf 1558295504352788506) (lf 9371981935014948159574) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522881) (lf 134706147213392) (lf 3522881) (lf 3522881))) (node (node (lf 120407194820755) (lf 864791188308672552) (lf 120407194820755) (lf 120407194820755)) (node (lf 8412670172896167501956) (lf 9371927874227233570870) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135805726941383) (lf 1130496974353940492) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375481) (lf 7305703361494888349704) (lf 3375481) (lf 3375481))) (node (node (lf 55528894341157) (lf 1080989262411497512) (lf 55528894341157) (lf 55528894341157)) (node (lf 981897982156300426) (lf 1144039658134208570) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1666396739890462770) (lf 1130494776270176282) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 126452897726516) (lf 7010456384819777716246) (lf 126452897726516) (lf 126452897726516)))))) (node (node (node (node (node (lf 548869) (lf 900819990092513334) (lf 855785094336987158) (lf 548869)) (node (lf 94569074278532) (lf 1117019159478976552) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921869) (lf 131948912394298) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007219) (lf 1130507970409906202) (lf 2007219) (lf 2007219))) (node (node (lf 106507) (lf 1035947770123173978) (lf 1071961177267748926) (lf 106507)) (node (lf 62126769446953) (lf 100059450884148) (lf 62126769446953) (lf 62126769446953)) (node (lf 9002984002601856041108) (lf 8486484168583169130568) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3350935) (lf 1130534359763107882) (lf 3350935) (lf 3350935))) (node (node (lf 14161207443) (lf 1008892084880883740) (lf 14161207443) (lf 14161207443)) (node (lf 96111964126363120197550110) (lf 1026943867054456884) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9224362949183415074970) (lf 9371981937213971415130) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260741) (lf 138004682096734) (lf 3260741) (lf 3260741))) (node (node (lf 981871590588432522) (lf 1144014369366392872) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 98531217785703672605851654) (lf 1035927976967716918) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846502) (lf 1103486371706159116) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3187075) (lf 101164197216264) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335431) (lf 109960223064122) (lf 855785094605422618) (lf 1335431)) (node (lf 26940786663461) (lf 1035922479140732972) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449747535) (lf 8412634137495366893632) (lf 7449747535) (lf 7449747535)) (node (lf 8523817079) (lf 1103478676735262756) (lf 8523817079) (lf 8523817079))) (node (node (lf 112710479093893) (lf 1080990363735162982) (lf 891817186132803646) (lf 112710479093893)) (node (lf 12282388643) (lf 131948912001076) (lf 12282388643) (lf 12282388643)) (node (lf 1108004270019068102) (lf 1117002666804592712) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3244303) (lf 134703329247300) (lf 3244303) (lf 3244303))) (node (node (lf 10256777031044682629126) (lf 8412616103305648078876) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115691389105) (lf 1117024657037197364) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825498701911) (lf 1144050653250650218) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178833) (lf 6124994647185017716744) (lf 3178833) (lf 3178833))) (node (node (lf 4228112407) (lf 981890277923356712) (lf 4228112407) (lf 4228112407)) (node (lf 8486466157489704943750) (lf 1080969471201902650) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584129097) (lf 1130485979774369812) (lf 7584129097) (lf 7584129097)) (node (lf 1035913685262712860) (lf 7969885227341442498568) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 4630618117) (lf 1008911878976176192) (lf 828759099599880230) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 1116987273641410604) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553901350691461298487368) (lf 9371927879724791709760) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 17114783927) (lf 137999715909668) (lf 17114783927) (lf 17114783927))) (node (node (lf 1187975) (lf 864776894657396764) (lf 1187975) (lf 1187975)) (node (lf 9076653869361651925158) (lf 954873077803057204) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769417) (lf 8412679184486756958292) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277083) (lf 1103500668712976446) (lf 3277083) (lf 3277083))) (node (node (lf 1777815) (lf 94561490010152) (lf 1777815) (lf 1777815)) (node (lf 14161633475) (lf 8043645207327418089526) (lf 14161633475) (lf 14161633475)) (node (lf 15101296856) (lf 1130500272620437512) (lf 15101296856) (lf 15101296856)) (node (lf 3440987) (lf 7453178234893030866952) (lf 3440987) (lf 3440987))) (node (node (lf 1581213) (lf 1144024264971190312) (lf 1581213) (lf 1581213)) (node (lf 48933166948361) (lf 112157300195386) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574823) (lf 1130514567077117972) (lf 69826572574823) (lf 69826572574823)) (node (lf 119856096297000) (lf 7305577262904345001996) (lf 119856096297000) (lf 119856096297000)))) (node (node (node (lf 581639) (lf 981896878281670732) (lf 7453376409769309945894) (lf 581639)) (node (lf 96768634470540) (lf 8412679162496524402732) (lf 96768634470540) (lf 96768634470540)) (node (lf 14430134419) (lf 9150503904843137646664) (lf 14430134419) (lf 14430134419)) (node (lf 16779215068) (lf 1130522264866586662) (lf 16779215068) (lf 16779215068))) (node (node (lf 9731940489) (lf 963856087936040988) (lf 9731940489) (lf 9731940489)) (node (lf 483373) (lf 116555346772020) (lf 483373) (lf 483373)) (node (lf 14564368585) (lf 981902373625217110) (lf 14564368585) (lf 14564368585)) (node (lf 3211569) (lf 1130534361642156102) (lf 3211569) (lf 3211569))) (node (node (lf 50029859676187) (lf 116553870114856) (lf 50029859676187) (lf 50029859676187)) (node (lf 125908377215173) (lf 918834386655871030) (lf 125908377215173) (lf 125908377215173)) (node (lf 1099004218327990436) (lf 1103463281961631756) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457387) (lf 7453232278088559411208) (lf 3457387) (lf 3457387))) (node (node (lf 12013838499) (lf 1035945568885194792) (lf 12013838499) (lf 12013838499)) (node (lf 50032947060803) (lf 119853881704506) (lf 50032947060803) (lf 50032947060803)) (node (lf 1974385) (lf 1130511268676403222) (lf 1974385) (lf 1974385)) (node (lf 94567328989228) (lf 972854491634925580) (lf 94567328989228) (lf 94567328989228))))) (node (node (node (node (lf 286731) (lf 963870384875814966) (lf 101165136855062) (lf 286731)) (node (lf 56628540153895) (lf 1117024657037197352) (lf 56628540153895) (lf 56628540153895)) (node (lf 112713566560397) (lf 1144046255204073530) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023603) (lf 1130512368456482842) (lf 2023603) (lf 2023603))) (node (node (lf 1155211) (lf 1144034161180262490) (lf 972886383511928902) (lf 1155211)) (node (lf 91882494649641645491159056) (lf 100062672109620) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 52232775721031) (lf 8486511190180933402696) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211529) (lf 1103489672657010736) (lf 3211529) (lf 3211529))) (node (node (lf 1220629) (lf 1080949679992553500) (lf 1220629) (lf 1220629)) (node (lf 106115691372703) (lf 1117015860944044084) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832853197) (lf 9372063002007264231514) (lf 14832853197) (lf 14832853197)) (node (lf 3227975) (lf 6124949611188743929864) (lf 3227975) (lf 3227975))) (node (node (lf 10537361557) (lf 116553870164008) (lf 10537361557) (lf 10537361557)) (node (lf 127007083520195) (lf 1144014369366818870) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870067985174806694) (lf 1103490769752735756) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3383707) (lf 7305766411889671651336) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597579) (lf 119856096297018) (lf 972862188216320026) (lf 1597579)) (node (lf 3288670247) (lf 1144008871808237612) (lf 3288670247) (lf 3288670247)) (node (lf 6375989319) (lf 8486457142587358347328) (lf 6375989319) (lf 6375989319)) (node (lf 8523800679) (lf 1103486373316771876) (lf 8523800679) (lf 8523800679))) (node (node (lf 7526974222789667537028) (lf 1144040757645852683) (lf 7969885260326791331908) (lf 7526974222789667537028)) (node (lf 34638307581975) (lf 918839882200645684) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108004270018969750) (lf 9372062992111659581512) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3178773) (lf 138002266783818) (lf 3178773) (lf 3178773))) (node (node (lf 12282159251) (lf 8265096193911231774748) (lf 12282159251) (lf 12282159251)) (node (lf 106115624272048) (lf 918834384642457654) (lf 106115624272048) (lf 106115624272048)) (node (lf 69825364451407) (lf 1130484879457419272) (lf 69825364451407) (lf 69825364451407)) (node (lf 3375445) (lf 7305586267904576503816) (lf 3375445) (lf 3375445))) (node (node (lf 1302679) (lf 1080969471201902632) (lf 1302679) (lf 1302679)) (node (lf 4899528773) (lf 954873077803057210) (lf 4899528773) (lf 4899528773)) (node (lf 6778593321) (lf 1103473178103300116) (lf 6778593321) (lf 6778593321)) (node (lf 94567328481320) (lf 972852292208951304) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 10000343173) (lf 1116998270033264704) (lf 855785095410728998) (lf 10000343173)) (node (lf 1417261) (lf 864785693569187884) (lf 1417261) (lf 1417261)) (node (lf 101553901350691461298454544) (lf 9371954901322555981888) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2039929) (lf 1103478676869480486) (lf 2039929) (lf 2039929))) (node (node (lf 1695883) (lf 1080949679992406044) (lf 1695883) (lf 1695883)) (node (lf 9076653868811560468630) (lf 1026930672914726964) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043093) (lf 8265123246295321624660) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162407) (lf 1130512371275055172) (lf 3162407) (lf 3162407))) (node (node (lf 1220745) (lf 981879282806915112) (lf 1220745) (lf 1220745)) (node (lf 55530505183301) (lf 864791191127326774) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181492323) (lf 1103489669972656136) (lf 7181492323) (lf 7181492323)) (node (lf 3244383) (lf 6272631650169745866760) (lf 3244383) (lf 3244383))) (node (node (lf 15101075613) (lf 1026932871938015272) (lf 15101075613) (lf 15101075613)) (node (lf 5436416009) (lf 116555346772026) (lf 5436416009) (lf 5436416009)) (node (lf 110621361578709332567638062) (lf 137998642167828) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 125353654517800) (lf 666609716973174796) (lf 125353654517800) (lf 125353654517800)))) (node (node (node (lf 1630343) (lf 1035944471588290644) (lf 1071947978162028582) (lf 1630343)) (node (lf 3288719399) (lf 8855419034664868462636) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 8412670170690432434248) (lf 1744981) (lf 1744981)) (node (lf 1720444884563640382) (lf 1130500274902138922) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 11879456905) (lf 1035913683047710748) (lf 11879456905) (lf 11879456905)) (node (lf 532509) (lf 981902372551442484) (lf 532509) (lf 532509)) (node (lf 16711950553) (lf 8412724221582542372950) (lf 16711950553) (lf 16711950553)) (node (lf 3359031) (lf 1130522267282505802) (lf 3359031) (lf 3359031))) (node (node (lf 50031738740763) (lf 125351036878888) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840311429) (lf 9371900852629469298742) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449927751) (lf 1103466580496564236) (lf 7449927751) (lf 7449927751)) (node (lf 3342703) (lf 8781397851398063046664) (lf 3342703) (lf 3342703))) (node (node (lf 15235080355) (lf 119853881704488) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 1035951066443415610) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7583965233) (lf 134700241387542) (lf 7583965233) (lf 7583965233)) (node (lf 9328607284) (lf 7305793440084505690132) (lf 9328607284) (lf 9328607284))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035927978913873974) (lf 891795195900248086) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 94561892728876) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 112713499443340) (lf 8265042170506912530496) (lf 112713499443340) (lf 112713499443340)) (node (lf 1859795) (lf 1103500666297057306) (lf 1859795) (lf 1859795))) (node (node (lf 1155085) (lf 1117015861950873696) (lf 111063023206474) (lf 1155085)) (node (lf 132504104607889) (lf 112155286782004) (lf 132504104607889) (lf 132504104607889)) (node (lf 65426780905495) (lf 1026930673317609544) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326217) (lf 138000521101360) (lf 3326217) (lf 3326217))) (node (node (lf 10537312403) (lf 7822284264148849655836) (lf 10537312403) (lf 10537312403)) (node (lf 105565935550622) (lf 1117018059967332404) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101304989) (lf 1144037459111002208) (lf 15101304989) (lf 15101304989)) (node (lf 3162443) (lf 5534689829625983565832) (lf 3162443) (lf 3162443))) (node (node (lf 10537312397) (lf 125351036928040) (lf 10537312397) (lf 10537312397)) (node (lf 118211393151171) (lf 918839882200645690) (lf 118211393151171) (lf 118211393151171)) (node (lf 6913040425) (lf 134699570298892) (lf 6913040425) (lf 6913040425)) (node (lf 3539327) (lf 8781505937789120135176) (lf 3539327) (lf 3539327)))) (node (node (node (lf 7158066364012550996100) (lf 131950724382778) (lf 828759099465662500) (lf 7158066364012550996100)) (node (lf 2751766537) (lf 900814488306401324) (lf 2751766537) (lf 2751766537)) (node (lf 16040714443) (lf 9371900858127027437632) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 1103490771363348516) (lf 7986798647) (lf 7986798647))) (node (node (lf 253969) (lf 139647305891946) (lf 972886377472131142) (lf 253969)) (node (lf 105015777091735) (lf 1008911876090232884) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106603593) (lf 9371954907919625748556) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211543) (lf 16443179102) (lf 3211543) (lf 3211543))) (node (node (lf 14429905047) (lf 8486529180390187106332) (lf 14429905047) (lf 14429905047)) (node (lf 5033746499) (lf 1026920777309962294) (lf 5033746499) (lf 5033746499)) (node (lf 105785658228184424395685918) (lf 1130488177992351752) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3490133) (lf 675614717204676616) (lf 3490133) (lf 3490133))) (node (node (lf 12819095703) (lf 963880277192015912) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453641) (lf 1026930672914726970) (lf 44535120453641) (lf 44535120453641)) (node (lf 8120770601) (lf 1130500273425743892) (lf 8120770601) (lf 8120770601)) (node (lf 100064886702120) (lf 5682263784414951669772) (lf 100064886702120) (lf 100064886702120)))) (node (node (node (lf 11074117765) (lf 981894679258415176) (lf 101166210482214) (lf 11074117765)) (node (lf 24741897609229) (lf 8265042159511796252716) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 8855473088855513284672) (lf 6107619411) (lf 6107619411)) (node (lf 136905708437688) (lf 1130507971215212582) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 927828394321723526) (lf 7822194192156302082076) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 16711688377) (lf 1117002666804314164) (lf 16711688377) (lf 16711688377)) (node (lf 15101272279) (lf 8855446078252865290324) (lf 15101272279) (lf 15101272279)) (node (lf 3309863) (lf 1130534361507938372) (lf 3309863) (lf 3309863))) (node (node (lf 14563844233) (lf 1080958476085461032) (lf 14563844233) (lf 14563844233)) (node (lf 97926681079912863791333380) (lf 8412616117599299239990) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007363) (lf 1130514566271811592) (lf 15504007363) (lf 15504007363)) (node (lf 3375457) (lf 7305649318299359805448) (lf 3375457) (lf 3375457))) (node (node (lf 15101075601) (lf 1008922871206674472) (lf 15101075601) (lf 15101075601)) (node (lf 119310502125705) (lf 1026938369496236090) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507192058063) (lf 1130493676490096662) (lf 132507192058063) (lf 132507192058063)) (node (lf 9329000488) (lf 828753600296828940) (lf 9329000488) (lf 9329000488)))) (node (node (node (lf 9740205138888510980100) (lf 1008923973604081750) (lf 972870984309342250) (lf 9740205138888510980100)) (node (lf 4228243499) (lf 9150593961442522431532) (lf 4228243499) (lf 4228243499)) (node (lf 1531270608053633044) (lf 8043744296414825070664) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140204511772862) (lf 1130511270018580522) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 1812111379) (lf 1144000075715215388) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 117654858416180) (lf 1564735) (lf 1564735)) (node (lf 52232909840411) (lf 8486529212276024311894) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277119) (lf 138003205521488) (lf 3277119) (lf 3277119))) (node (node (lf 85232590957989897477251082) (lf 136347495333928) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8412634141899923931268) (lf 8265123229802647207990) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143526599) (lf 1103473177566429196) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473779) (lf 7453250292487068925960) (lf 3473779) (lf 3473779))) (node (node (lf 29140078370853) (lf 1035951066443415592) (lf 29140078370853) (lf 29140078370853)) (node (lf 120410282221763) (lf 1035953265466703930) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175186096) (lf 1130534358420930582) (lf 16175186096) (lf 16175186096)) (node (lf 117656804573236) (lf 972858889278717972) (lf 117656804573236) (lf 117656804573236))))) (node (node (node (node (lf 1335429) (lf 1116992772475125814) (lf 7010510430214329516058) (lf 1335429)) (node (lf 126455045701766) (lf 963864884029063212) (lf 126455045701766) (lf 126455045701766)) (node (lf 1695823) (lf 8855337980866691924032) (lf 1695823) (lf 1695823)) (node (lf 2040053) (lf 1103473179177041956) (lf 2040053) (lf 2040053))) (node (node (lf 81000834017446539126980612) (lf 1080989264223535204) (lf 118759604600920) (lf 81000834017446539126980612)) (node (lf 1080969475564863632) (lf 123151745237044) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 119311441748167) (lf 8855473093253559795784) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293453) (lf 1103512762401538096) (lf 3293453) (lf 3293453))) (node (node (lf 14295408773) (lf 9371810766343270563868) (lf 14295408773) (lf 14295408773)) (node (lf 139650796011678) (lf 1117019159478976564) (lf 139650796011678) (lf 139650796011678)) (node (lf 8265136760400524181660) (lf 9150666049822886068324) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3293515) (lf 666607517010395144) (lf 3293515) (lf 3293515))) (node (node (lf 1302559) (lf 136347495383080) (lf 1302559) (lf 1302559)) (node (lf 7896134315035445444742) (lf 1008911876090232890) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121016393) (lf 137998105296908) (lf 8121016393) (lf 8121016393)) (node (lf 85770967138332) (lf 7969876220142187741192) (lf 85770967138332) (lf 85770967138332)))) (node (node (node (lf 2483101701) (lf 954868683447631936) (lf 828755801064947750) (lf 2483101701)) (node (lf 58827831894059) (lf 1026915279751823404) (lf 58827831894059) (lf 58827831894059)) (node (lf 62127843418185) (lf 963875880487796800) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712130775) (lf 134701180911652) (lf 16712130775) (lf 16712130775))) (node (node (lf 647199) (lf 774704900767809564) (lf 647199) (lf 647199)) (node (lf 100617327796375) (lf 1080969471201902644) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882121) (lf 9150666036628746534988) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326231) (lf 1130511271360757822) (lf 3326231) (lf 3326231))) (node (node (lf 10134659209) (lf 9150620974244193681436) (lf 10134659209) (lf 10134659209)) (node (lf 15235326147) (lf 1144014369366425654) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457315920) (lf 1130494775062216712) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277145) (lf 828747002958528520) (lf 3277145) (lf 3277145))) (node (node (lf 1581215) (lf 1035937872303685672) (lf 1581215) (lf 1581215)) (node (lf 48933703852101) (lf 1117002666804314170) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630361895557480490) (lf 1103489670777962516) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 109960491499560) (lf 6493920523659648335884) (lf 109960491499560) (lf 109960491499560)))) (node (node (node (lf 13221798021) (lf 1080973871060746312) (lf 7305766428382346068006) (lf 13221798021)) (node (lf 95119232770189) (lf 7896161321232462676012) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 1144019866924957760) (lf 14295916739) (lf 14295916739)) (node (lf 2089211) (lf 1130514568285077542) (lf 2089211) (lf 2089211))) (node (node (lf 5435957261) (lf 85765799706652) (lf 5435957261) (lf 5435957261)) (node (lf 3959775259) (lf 1144026463994478644) (lf 3959775259) (lf 3959775259)) (node (lf 123709622493385) (lf 9150621005030519259220) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244331) (lf 138001997496390) (lf 3244331) (lf 3244331))) (node (node (lf 1777849) (lf 3892740136) (lf 1777849) (lf 1777849)) (node (lf 125907840311491) (lf 7896125297933001785398) (lf 125907840311491) (lf 125907840311491)) (node (lf 6778560549) (lf 1130522262853320712) (lf 6778560549) (lf 6778560549)) (node (lf 3514795) (lf 828753600028393480) (lf 3514795) (lf 3514795))) (node (node (lf 2885984291) (lf 1144030862041055272) (lf 2885984291) (lf 2885984291)) (node (lf 110514207752328) (lf 1144031961552699450) (lf 110514207752328) (lf 110514207752328)) (node (lf 131957436235982) (lf 1130500273559961622) (lf 131957436235982) (lf 131957436235982)) (node (lf 139647305891880) (lf 855785093665898508) (lf 139647305891880) (lf 139647305891880)))) (node (node (node (lf 13490004101) (lf 1117010364661170262) (lf 909831590682116158) (lf 13490004101)) (node (lf 7449600047) (lf 9371972904725949218860) (lf 7449600047) (lf 7449600047)) (node (lf 119311307415701) (lf 9150548940839411433544) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227907) (lf 138000118448170) (lf 3227907) (lf 3227907))) (node (node (lf 12013707411) (lf 900805692213379100) (lf 12013707411) (lf 12013707411)) (node (lf 34638576148527) (lf 1008926169741606964) (lf 34638576148527) (lf 34638576148527)) (node (lf 121510733373595) (lf 9372026971011221946454) (lf 121510733373595) (lf 121510733373595)) (node (lf 3547567) (lf 138004682096720) (lf 3547567) (lf 3547567))) (node (node (lf 711654513434574986) (lf 900819985864507432) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1630279) (lf 8855446061760190873654) (lf 1630279) (lf 1630279)) (node (lf 135805726941351) (lf 1103478675124649996) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408249) (lf 855785093397463048) (lf 3408249) (lf 3408249))) (node (node (lf 88253503491431971867082756) (lf 1117018059967332392) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 981896882577490058) (lf 126450951569466) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023669) (lf 1130496975293464602) (lf 2023669) (lf 2023669)) (node (lf 131950724382772) (lf 693636812295585814) (lf 131950724382772) (lf 131950724382772)))))))
set_option maxRecDepth 524288 in
private def p35449 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x471e8e386d2a3ef01948ea51f58b8a341a8f9ce5f1aae475407090f6a3e31a8c3c38698a3df016405851ed811e01340564bff8cbe30142e28bfe927b19846828c0102d624f28f5c663009a013c0ce51e9885a10c476d51c18e2a1a1e06186870d591a1636786d70cf61a1434687132381479e34091e58d4e030a8f1d1bd04e619848df8dff1cf639fc6a184310bda3414600816f23c3030c35186a70cf61a04346870f2383470403c51df81860e1c35391dd8ef61c3a8ecc1b7041a197c18d831f06420ab414786e50cf61a8c36780c3042e47628edc06500ce39728ecc16f1bf9475e0ed824ca3ab078410951d3866e12541c651d1806209328e7c0650422454c0ed824d1cdd4726330842d086246be74990fd1d2146962dd833709ee0fca106c09104193616045825501ba002a36dd0fd1dc9075e36d918922ba45ac0eb8e72950b1ae40924a7581e603e48b48dfe83af46948bb86db22d6462432f81b106360c7c16081d71b091f9e03a800302490a368e480c283af378c03691cf0342018c06e8255064209e404587e703ae035c20f80c30d4619ec37291af051929be24a8eaa83af198432f81d70bea3acc2f68eb9150a29bc2918a748fcf02543f385bb1d5d473e70291ab838e45d2373c7890dcd46968b58e8a8db701b48d281e3235606c436d51cda396030a8dcd1b90185316e3bd86b898af197c6308c5b0b92315a8e5c6b9238f1dec35351b98d061aa236dc0e9234a078c02b808f234201b48bb865f06360c7c06b83210582464c8dc824f237e1b6c10f91c71d16107c03686110c1216141c980831bc6018c11c8273237a356c06185ed23931aac14686eb8d0a1baa8e3cde30342381236dc6db238b470c70d81a91ba5470e0d081a51be91b6e36d8e8aa383001c1c346dba37e107c00580e51cfe039433086db21fa3bac70a91b71df51b6e0f1806d0c2218242c2821e801709cc3308289229e1b94005806300ce19ec6ee8deb0db643f412185bb1bd946fe044808b1bfd46f607280e11ab546e60f18057040d469604791a100da45dc32f81b106360c7c19082b5058203a406b9193234a46e47398de31d16381413c81a10112107c031914f01ca3aca8dcce8b237238b28ddc08f032e451a8dcc2511ce5469e3c386b4a34b197c18f82b5234e01348d251b78b7613dc4f751b580ea46ce061914ba2961a328d8c495025546be2f68eb2a35b01b48d5c2b5043946a63b586c6a34f023c8d082650cbe0c6c07481c7015946967168e8b0466352a71ace351a760ec471c51a38cbe08f44d085c9133146860f5824ca33f15ac1c6519d8cbe0c9c15a8318a3370ab41909190a3331b54341c6830d7604928cbc26f00ca197c061914f0d4e0c8434083190da60ab41085161a2c21b3a8cac1a10249464e0c89174a3230a2487a8210a31f1e1c367518da2f646228c5c7890d854626133826b230f024c0f2824ca30b100c33090fd081e3b9c76b8eff06660eac8c08f06a3071e1c38551818846019c0d280c30d461a9c33d86810e4e1c3c2248521070945fe361917d8f121a928bdc1b10cbe45e6195831aa2ef45ac75e51758cc245ce0488182a2831854304806b00da0b2c8a05171863645be0648298a2db19ec3468074a2d7197c0d88329063545a60da9130a2cf1aec3b586d4a2cb049403a91638d6a45863c3868c8d631e24358515f856a0c7a8aec0930491456e34286d6a2b343f4258515782b635928a4d1491dfd454636b80c30d0a1aaa106c66122a10826104801f0419455632f82b706520c6205dc0bd0176454e0f08210a2a3040c0c3514f8512453606186e522971e1c35151498cc2039414486e50cf61a8c06184210846450a8a3c05501594516330842f0856450e77390fd1de5450632f80d1063d44fe89b8e4aa27b135c255513b81920c7a89cc06d226f078c10e5135804244ce01a8206a2631984897c091030d44b632f85e501aa0c6a0f7c5d50ce907b60f681ef0c3944ae30f84e50ca944a623a91278e6e1944344c6890f091a2e345878ca24b04dc16551238c4e19c2345c68b0efa1942890c6350702126288fc6410c3e0b4c32c511d8c4e194288dd0e9006d446631986708ddf1e3c37751178a7e1cc43c58758a22b188c22d84d10a360474242511388aa11d2888c50f0ccd443e31f910d89ba44223bac7750bf91cce3c187328e871e3c3a1510b81e20a62884c61f0ca91ce63c78738a20f0a5c06b51058f021e0c3ad45638c42158a881c4b72203114c23950ff803a00cc1ba50d58682435287ec095086a0d0420050fb980216844ce50f9a1f23ebc1da8fa6a1f30f2c1dc8fa4a1ef0a2c87ac6cf0f0e1b92879c65f0ccd43c603783a10c920e7a877c71121db1dac35d50eb819e034c01b50e983ce07a430e50e780de10d41cf50e58a2a106232dc63d0cb5438e01981208e971e1c3a5465d8a2a1072275c4eb0cb9438630f865ca1bf187c31d8658a1bb197c60550db80d203bc04150d981e20cb415050d78e161e1c39350d5812a10d41fc44af8c1212ac5ed44a9895e183425450d39aae13dc6b150d18c261814867c51d0ccd433628a866689fb0fa427e50cb8b024302864c66f218f1df4679c78f0f19335e30b860d043a162a665cccb19ae12e46794ccb897a130c66550c58c5a1942861c45f08c200da860c1eb044942fe290845709f1) (ReplayFast.packedGroup 6 0x49fe74682af1bbd29be32f8a6ea4fb03e40d0808b05c20abc0b9925b0d8b316c3624b4f969e2e9293dc7530dc538a671491871cdd49e693c8e1ca4c70794931527985c23a1a93bc4011d251c163bd8704a4eb1bec38a5273811e0974124527185ca23fa937d1f1018549b602b825f24d7079410352698d4a030a8bfc2e1018645fc0b952679cde0b84746526581264682931c09304b6092a930c1e323592fe61728bf8a4bf018406d809b00ee497690f869ca4b703e4092525985c2090292bcad905ca2f0291fc0f1247d495632f9253836a0c6a91fc1ad22620094018820d01221854304917b247e0b3a0fac45508e5060e25786b5030607d492b9252983b0b8c60e5253841a024430a8609035a44c48c98025231a0b2416791a104ce03c4196923f8542035c10f8a438bae17c20fac1830d6a02440d69131232600c492941838d6a07d492a8a71012248fc2578661035a060c8c98e2d038e071492c8e311486468c14c8e28a4b345ec15a8e29045a388292ac6b5095e49541039257841a1854304803103c645a416752558122198400e81ad030d49469288aa483eb48fc0fa81f70d070b9c55241f58d6a02440fa81ad232644c4018868324a70934134525185c62af2925c2e505d62e92906c76b0dc1475e396914b8df61a8234fc7530d3d444e01d803f1ae243766fd8bdb81d6098414c46b58d6a36ac0a88e048d6b12bc156923f021e3814168814502b6057c6e98d371c32018c01e8bdb1c0e069c90686b50f0e1a3411c8e0101e20a641e8807701b635c413082371bf52f6e15a917b17b52436172890c9813023c075826123f92fc68bd8e008d0f1a1c3964bdb9bfa08b47004bcf9bea19ac6fb4a8f8c12184c2588147094d29a61db87318186452c03b44af8e622a3c39884af0cbe0c049254731895e2d3c8eb8731106a29a416b8c09106a198c30086610c2606fc0e381d502be060c5f8848517b63862534c66124a23812398c4af106a2d3c8eb86610e62302416b8a691c091cc62578b3b21ba18cc5a791d70e62444c9298bcea227130c0ea8bf08e63043c3308be70ca21dfc3c5873124a6444c5e75253823a2a94179890c8d131a2439b5105a20a150289ec2331bf512be89e9253248e048c3308be721ba184c2578ecaa4a7197c18c8a6f065238125edc4c3179d12be296852317b612bc26b8bf0951f0b94547524d836245ec8b49193006200748c48206a27b197c929831f24a649340da81b71c36198430486132279494e92686610c12184c92381231d9644f61728b010a5a148c57b913d161549460d681c70305493e3c887458f161d12926c65f24970b9459247818f061e02924c6ab0185491e703820d1bc949166f19243841a3812920c78b0e6148fe4cd82e512e548d61268e74969f0c845a7923521b92a0e2f68c069487197c5218a8305f6293a8ebcb4f1749317e03291530422475c6ff4b8f864e38125a7c65f169e0be41808c5e969f197c5c782fb169d48d617e8b3aa3b3179c2ee51c58c62149c3385141a41e3b0a869cec3085a3b32538c091049129be0da831e94d7076c1254a69835a03f40c3420d836608320cac0910cc206524a7c0910cc200ec01e8d891b7a065607e81950309253607491ba8f1b1e3c3c691228a5f14bc91a48bf9bfe16ec708452f850214bc0eb916b045e3952297d16b0c2a182432f81b1063e2534165852f1caa08b40a18d4a8f5b434c69b452fa2ba06c430486150cbe0c7c8b5894d059608348df91b106360c848a0866112b625244a787af0f5a29a42f285e101ae15ac2f380d90396476445f852f02d6386a534c41f086e14c48a780e51df63bac27b8e148a6305bc2988e1a929b197c0d8831f22d645048ae82c1129a17742f2821f0bce107c0189169237e471432f831f05820c6c1908de300c639cc759826d01ca0a324a6c6090cbe184c2c084b1129a378c75c8a6914de29b2534c2811d72184c30484b10c02195c330923d0bae29a4538852d14d529a675c85b31d561254534523d8cbe48ee2fc85e0929b19844a7865f12b6182430984b1129a14b475c51b184da09bc7264a7580c63a1473d8a75035246c291cc337002d4866217842b243148de1198e20a46b25241728946a28f03240669146a46702b4059802100b2100420a52218cbe17742f285e7083e0a32341ca4305ca28a22e5c6830b95483609280f901ea36aa2e5c0650d521b5406185cb043145f6061917d0db9468e910920d1af9465e218842d084e483c77546818cc239f487e8e7a8cf7019413980c30d4e1a0436986a30cf61b9432f81e123aa454c8cb856b055a468c18c8a0d0642171c147523181260924126824f03b6465a917c1e10aea0862916c0c32457471c8a952298ef61b4a913c1251bb9489607080dd1a55488e113822d1a75488612c82551c49487e3bd8690a43b19846ab90fd1aa5482e032822d2415486e8aa81d724112a163408a84a433397c87e8e5ca42f018c06191cb025548560ad8d3ea4271254734521181ca030a907c66118af43f476f4c558cbe315462b85c718bd1b9e36e86e7051548361288d74971b197c5c78b8d0b8e2e1a905c03d00e9482632f86150c1206c48b582cb063d481e72f85751db548163c4869aa40745341455201855a454a8ffc6611bfa38442ba90fd1c1d47f602b80aca3f71b448fcc7890db9)) (q (ReplayFast.packedGroup 6 0x8960cf914101861a9c3bd870f0cc23b0c11290fd055a3b0490cc495242d47f63358e84a3d347a477384291de545b635180c2a2a34a7c1388e74838706bc0e1514981aa197c2f286610c2218242c58efb21fa10847784e2da37e37fc0f089a69bcf45b43514c5f88563baa622c231134d2dde5bb827d04fe395a5bbce6b04f63b3236dc6db1de12d469478ed493971a3495e469f85ba2fb2146c5bb17cd070e0e181ad033e03340308dd31bb637d4044828d25021a7c6ee824d03ca375c11489cb1bee09f42b889a701c2036c9418dde9397070c0d68dd31bea033406a869f1bba09346ed81e51bae08a4940828d0112067c030865f0bca15ac4bd89a704f648246f249a7a2a2084a34fc1c31bea4a046ed828d035a374c044819f01aa018432f82750d3e37dc2f2856b0462084c36b87530d56030c4bdc0e31be11a7e0e18ddb1bea4a040d68dd30cc21a7c6f684f70deb16ec16f8be68d3f0a340d68dd30112035406680610cc243f42008deb06620cec2ba8de700820ec41c3870d0f1219f400b80f71b4e05446f1428d819a076c0f0824d1bb9070e30a860902460a344e589a705ee0abc167823118be25ec71680db055e1a7c07c82af04f6035406680610cbe311417081c3042e08442b581db03ba17941268e291c4a3a1c6be866b181206ec5a841c3833e198436b86d30ea61dec35e86f502560c2c293852d168e070c5bb4e2d833e3616157827b254d1a7e75c8e9d065a2d1c34f8b2a92f70a344e589a7055e048c30a860905ee0b3c1188c5f04f601840708d851c5a3c1c044827b22923a14170897aa293067c06a80cd0cc209341248035049e10048a7842d1de138b6030827b055e08c40708d8518be02240d6819f019a3114716866b08664a1a716d14924f2093c1244d8581aa197c2f285e10ad6179c958821698bf09ec0d680cd1c36317c36b87530d561a540d6819f00c238540718425079e030c000807898ab39cc9318e2c988b198490c8b32934f0a3411881ad256e381c14681230c2a182416792b313964ad47528d85188a3b3406a865f0bca19843088609134e162a622c1ad1c0e022491a8123033e0184330827d0866315493f91fd04261b5c3a986ab0e26030c95f80db1d86362427b9273188a16ec73a51fd8cc215d476089a7a1fa3b0c27b89a698ab09f403080e101861a8c35387870ef61b94369828f0426179c2e1856b18a936160d68e07011248d40cf80c9019a01840dd832d24fe038413792bb1d9a10cc8a7824f049239d46c282511b1247f471852bb84de035432f85e50bc215ac2f38213256343d414749cb824606b495889cb2412381a4e5c28d0462048c95892b3051a035406686630cc2185430492b7059e4ad495d826f04ea49fc73a824d24e600d46c484011d8a1064761840709ee272a95ec3a1075201e295dd23501f2018495e82130dae1d4c38992bf1d8613dc95d52bf81aa033433090fd08023b041988495085e0e3295ec0d50cbe15ac2f285711d994aee044819f0d924ae617781748ee71e2c3b985fca56b48d40cf806125724ad410852b981aa0334331866104de09d47468e75049a49cc01a8d8908023b1420c8ec3080e260295bc12324114ad636b87530d7a496a959d2091d954ac614681230c2a182417b82af059e08c4957469f811209ec066806105c205ac742824d049249cc0ed824f1b3e084406d803b01361a7c36b52af8cbe261c955c2fb12f54a5e0f082e12513093c12052198cbe2cfc29181c116690a3609181ad01aa033433086150c12197c3098dfd24120b3c72b8e69051a456427b8e5f21fa100472e84b1006a12541268e4d05c22cc417e8bdea2b3198432f928905f20bf45f6428d9cd2486409192091cae185430482cf035a37f4044819f01aa033403086610cbe4a5c73585e10bce4564726824d049200d412784011cbe13dc5a382931ca20384138828c968f198432f8b47188e0c045ce51599cd2048c9048e57035a37f433086090cbe184c17092ab17562e7427b852d1cbe45645cd52ab8246482472b827701aa197c94b8e6b0bc2179c734921903764aac72892ad865a3952955c1ad1bfa02240cf80c9019a0184070828d049e09541288d7923fa388294bce690246482472b81ad1bfa197c33592971c9a0b840df8baaa52f39a409192091cae19ac13f9219035a37f4044819f01aa033403086610cbe0934124803503ca093c2008e211cbe13dc6238e55065a39440709296a5530184114803f00e948d606681db03c248d2953c2310fcd4a9674392631c954a8e2f28ea0a1bb437470052a189ee39a294fc27704da3a3294ec4231df54a6e06a865f085210b47728f07253316042f252978466453a0cac03b007a35e40ca8db0a52b018402083c900ed48663309218a52709fc7434e3581aa033403080710cc238f487e84011c720cc419d84951c6a0e128cfd26525223892112c0d501a203343308ec321fa10047608035066212548cf8224a523034489b513f855a034489f528f87620e1a946c56b043d45960cf80c90cd6174418585e706420a823f3c0610fce1d4c36b8211002200148b247e780c21a5435e87e6a51710cc8a251c7a38e085a944c6610cbe2df417d8b32a50f030c18586a90ed61bda942c321049e0a62941d2731ad94a06330842b085e37b487e8deaa28310ac212842f2281) (ReplayFast.packedGroup 6 0x1b0c36e86f7253a450487e92b725724af407c8172a57b0b8495d8ef10cd60bbc18452bb85c216ec17a8244a57337d427b8deca56f3c1c27b9142a283499418282e10cc23b9c77284f70cd63b6c1868401055a450294ec1ad038649948df80d5001606c494d819f00c24a2406186a30f0e1c9c06686610cbe17848cf85e71dca3b7c1e784f708964b0476d529ba53609dc13c8ec1233e3b3294dd2651cea39ec8cf9292a533108477f467f8ef619fa8d2d29323494a2606a866125124a2c772929b25014a268cf8ee5084a3b7a8a1c661228547263308ec11d9643f427b8ec2860b1a0427b8e84801706b40e19265237e067c03083052392002c70e8dff258609e406151478b763b0a71ac0f91bb9002e8a3800b060a0dfc0e192650cc2182430981b1250639d47668e351bca12c424a8ec30b7613dc67351a59cea09e476651478016472418281ad038649948df819f00c206dc7658e751d9a09e406186a50f121c6471a91a51d8538d60d681c324ca46fc8e4819f00c2002c1828ecd1cea09e406180d501a203343308d8d88024a6419d8ebe8017472418281ad038649948df819f01a2018417b929301861a9435386a90f121dec3b586c30dba1c3c3a892c3035e2f3c0058d8d02e64b1c00880f701f209046d3824f258a25346eb82571ad936360d781c324ca06b406a80cd00c2198493c82e1253a39fc6ee8e851cfa0edc24a840106620e125e7d1bf0cc2197c6c68bed02f203e45e74d8da4f20b846ee8e850cd6125429c400b831206b40e19265237e47240cf8061060a4a4c06192c3035e1aa43b586f70d4e1dec38786a50f121b74361800b01a205ac9638d8d228e4a2495b9233049e090471a81df1bad48ce06a80c9019a198c3309232a56f184c304837f0962197c95b8da3227e35b2944d2652526302489b92b71b460ab4942c66b0619451e309860906fe12c432f809703164adc6e8913f1b4d363606880c9033e070c0d69265237e002c8e483052526018406192c3035e4b1c94286a70ef61c3c35287890dba0bdc06a80cd0cc6198496292c925764a2495e8e35049e451c6c692b9083138d60d681c324ca46fc120824503be392c72385bb1c694b2601d92c907760edc0a98ef6a59306b40e19265237e47240cf8061060a4a4c39852c78c2618241bf84b10cbe3a1c6ee913f1d094b1630a8609226e054416452c3a3920c140e181ad01aa034406686612566100494c833b1c154b0620183fca57f100c22452899bba35b46eb914703be4a2295ec0d50192033433083fd015e365427b8d9ea577070c93283052526472400581ad237e067c06480d100ba01546be92851b194ae619d8400860f088c14c82ad06420c1a942c06101861aa43b586f70d4e1dec38786a50f121b741d88333070e15ac10f822303b60ab41209285060d4ade6fa8dcf1b3e03e40c58172a56b12546f652b3838649940d692b183064a9e45f8e1ca54716ec1f9529d833e06bc6ee8e85092a19ac27b8538a52709dc94952998d4e1dec3878331006a01841d8928d070d4a3e156821ca3930c1421884231dfd0c161828b51885e4a72182d1c901aa197c2f085e70bca15ac0d681c324ca46fc0cf80cd00c219841de928f16a20c141c58387092a0cc419b8401035e37b2182d1bf033e035406686610cbe1c3c388877b0ed61a9c35d80c304ee37fc73f81af0896377420180f9092a0ff40958e7d060a0bfc27b8bec96a3018406a819f038649940d691bf0cbe17942b591c9077a2d44387877b0d4e030c948c2771d092d460308387066e2d42947c6610e561cb43bd86fb0e1e1ab41c380c306620cdc13b9287880239f28e4c00b038606b48e48e07233a38128e4c0d50cbe17942b5819f00c20ef494181b1035e379407c91c8a50706c47655277a33a3ae28f0d21f0e55451603091c88017070c0d6819f01aa018432f800b1c02451474681b703ae377c74e85e5233e03e42b58e91077a10bc8e4c495024e43bc1c551458016035432f9145239248ec7505145838649940058e6f04ee06b470082e1237e067c06a80610cc2030c35287890d861b748a28e9121fa3a4c8cf8ea10b76091c122801105ea05ca8cfc65f2531465e13b82e1002600540bc83eb048d45160d681c324ca46fc0058e6f04ee067c03080c30d4e1dec38780d5019a19841de9145070e0cc419b9276a28b035432f856b0ade4a8a8a0c035043944fe24a866b17bd002e06a865f2476002a89ec239077a089603091e0801706b40e19265237e067c03081d722a2002c7038ecd1cea3b2c0d791971bca030c07c86a5044a1e2427b86c305be05e2005d141038649940eb9151227e465c0e181d724ca45448a0913f035a46fc0cf806101861a8c35487870ed61b9437b800b0cd6386c74282e1060e0ab494892831c8d002e0d681c324ca46fc0eb9151033e018406186a90ed61bdc8a0830b055a0c2435187870d1a06bc89f800b233e00fc1198074801706b40e19265237e067c1708183047a4a4489e800aa27f06b40e19265237e067c0308e8724f23c1c8a280c30d461aa43c3876b0dca1bdc183913f250708cc1288288a28301840d681c303ae49948a8832322812d4606a80cd00c2198477890fd08023b94198833b16a14a0687e8ef0a28349948df819f1c0e3b2c0d791411bca030c07c86a50f121b0c11284f72571))) (q (q (ReplayFast.packedGroup 6 0x38c044800b00c20914765831f25a6059c772919f1cd209d40f08c4482cf1084030833702cd091632f85e50ad61084071808900c209dc06186a50d4e1e243bd86c30dba1c3c369919702de3b948cf92dd1cd105be0308167876e0e1a051c65f0bc2179c0598efb01c605bc044800b00c2024c8d08249049a39a4127802703ca035c723829504523a74135826f2406028c0b388c482db02cc7788efb019e032c21c8ee5066e0edc9678ecb02da3a1412292dba5b6470a96fd1530d9e1a14966c7870ad61b9496685dc848b002c32f831b063e0edc0598ef1066e1084071816f0112018496983870ad617742f3824504da3a7496ac3271d71091621080c30d461a943c387890e4e1b7412252d3855a3bc421080e30112018438787110ef61dac35386bb018609d4734922d8582496c95c416d8016197c18f82ad1df6038c04480612342093473481db03ca391c114803f00f21a343c38679002e05b491652cf816610e477283b7066e032c067842101c605bc04480610cbe068c4bd8e8504ee030c35186a50d4e1e1c3c4877b0e4e1b7438783870ad617742f382458896100c1f48405080e091476a8d9f23df093c8f7497b80c246841268e6903ca09ec4bd8e46a51b038406d8d8084a7094c120518187fa100420183312301070e0e180c2a50f1c9c2254171845a269a059c00b0cc6198432f92870bc202cc04a83fd02e21002059c65f250e178405984f71d8645ec2fc528781664a3427b81a50112002c32f841f087210dc76d8ec325a63bac18f92b901c60ab407c8495242e09b4943528d89ee0694044800b0cc2197c94685e1259e025496884011cea00a418d91070bf14b3e005865f1d863bac73e831b01c6109404991a10492397c1498e93045a48c2946c089019e107c21b8ec31dd639f407191a1049a397c0f28e3d045248c4943d17b1d2502ce00586630cc2197c0598095086e0ff420085e102e300a419d92d501ad02ce0b88277259e13dc0d2816f0112018432f92b91dd603e4071842501861a8c35286a70f0e1e243bd87270d861b7438786d302e602cc2f085e50bce15ac96b8edb233e397c15781e1043102ce775842501c6033c06980cb08723b6c1db928d016609020b8c4f7034a02243308171250e025421b802908014b3e035816f0016198c330865f250e09dc9678095086e0ff420080d70bc20cec96ad2d508394b3e27b81a50112018432f8eeb01c6109406186a30d4e1e1c3bd87270e1e1b4c96785e10bca179c2b592d71db6467c72f92dd8462475296bc42501c601841db844f0a420e2a967c08909ee3bac07181a500c2109406186a70ef61c3c35287890dba1b0c35187870e4e1a3403580cf019610e476d83b7251a090405981732597000c03b528d80c2076c00a81e1070e4a3472f40b38312198c12792cb015a02cc02c8414a5973bac21286630cbe10646ca80991792148c224528789ee0694044817125a24b2c34041719dd639f42128093234209348a381db03ca4b3a0b7c16f02e24a1c91c8ecb22d63ae2966c5e7051d4a1e94380950cc210dc1fe866308020cec20e802925ad45163408e7f1bba10bc1db9144a50f4a1c27b8ec322d63aba943c4f70cc20b849668027004600a4069824d250d4b6e8aa8eb8a45b3bec044842125b63a1413a922ca5b73bec210808924624b668bd8e9ca47302241708e8501264684968824d1cd23bc40ed81e504f6391c114803f1df6018432f80e30842269c061856b0d4a17943c484390cfa48e477252d78016197c2f080d725ab03ac2fc52d39d86455475752cd89ee05bc04482e1259a0c1404991a1049a076c0f292cf25a3024c12680350cc210dc20052cf80c2197c76d8eeb1cbe38f421c80e3084a09ec11485e50ad6269a966c2e102de4b2e21784f70112002c3318661228e025421b83fd08020cec20e92b381d2035a8a3c0611cfa3bac04991a101c6451a907c58b0bc9460604480e3076e46028a3c24d076e397c0f2827b1c7a25ee0618229007e070e353921f00f1002e0d6800b01c6385400580e30386035433081b112f6483c959929b2596451c7658ef11e0e0b841465147a5964acc00580e312f6483c0d886610cbe4b345f38bed259e19ac8a352cf81aa070c00580e312f64a6c77f52cd8362002c07192cb05c23b12965c1c30016038c964d2651cfd4ace4bd800b01c6483c77584f700164a760718efaa537467c76f52899e0e12546fb513f8c2618241bf84b10cc2197c73a8ddd1d0a3a1c24a866b19d938d632f913e92f7184c30481af06fe12c40d8800b01c6070c932897b1cfe38d43308ec51df60b848a0c49517a938d60e192650016038c73f81b11d8a0b840d7800b01aa25ec309860906fe12c407180db019a01c43308efb1b3213dc24a83bd1dd62ec41fe840f07bd002e0e181ad01aa19840058e351c1e43f48cf92b29c6b002c0d681c324ca46fc0cf80d500c245040d781b125364a2406186a50f121b0c36e8719258e467c94e8175258638d294ec661258e43f496592c525924a72962cdf7258a3b32965cddd259303e41748178a58f37ac73d8ec1258b03e41708178a58705d40bb80f905c2379295ec00700ed4a766f28ded232e4a8a356c6ad0185450600581ad038649948df819f01aa034406680610cc206bc0d891c925360c1494482e101861a9435487890ed6) (ReplayFast.packedGroup 6 0xa1c60580e312763b12605c225014602cc4a082871d9a09e494581a50112018406186a30d4e1aac3c3877b0ea61c9c387876d1816075c74691c91d8a24f649e85ed0612173a605c0a3251602240d28225016625041438ecd04f2018406186a70ef61c3c35187870e4e0b7c8ce866121fa197c9698c0b25c20c2604a80610cc20edc95f85c306114afe1db809500c2198495f519d9d8a3b568ce8eb28613113c225852108060e1419883fe850f069404482e10cc243f414380e31dfe19ac18480e301b602540368d990cc243f4038865f0ad6087c4d0803500e60ffc5e0840f07ba057c75943098c22182432f858518090a1e13b823b2516018406186a30d4e1aa43c3877b0ed61c9c38786f71daa4b3c335830925ba197c2fa82871d2d4b7632f8c0b0cc243f404a928b00c217d460785c30bda3a441db92bf82de0e2c1988521257e0ffa967d28b04ee018406186a90ed61bdc353877b0e1e1a8c3c387270cc243f432f8ee71d423bfc49e85f506120a1e607828713413b56945806101861aac3a9876d0d521dac37b806d1daa19ac1868309055a0c84967806d0ba2179c15080eb226e09a414d4ed5a516018406186a90ed61bdc353877b0e1e1a8c3c3872700da198487e8ee71dfe24f41868309055a0c8476a92cf8ad6088a76ac06101861a9c3bd870f0d461e1c39380950cc205bc96b83310bce10044a1c0cb054125064a0894301c2038c762917b1d2d250e11280a312823b3413c86090cc202cc87e86110b1e4a2c0d2808900c2030c35186a70f0e1dec39392cf1daa250c766865f25ba15d416f8c04a5bb395c90dd21b1ca9250e369870f127a250a76acecd1d82397476a8e90a59f028c9458089034a08944a08ecd04f2018406186a70ef61b4c38786a30f0e1c9c3048661016643f4308858f0cbe4b3c96982df180a4b74970d17b1d814b762ba917b1cad4b4e33090fd0016197c49e8ec106360c9c75552cf9dbe250e13c800b00c2197c7318ec503c215d418f82ad0431250605186090cc202cc87e86110b1e08940d280890cbe0b8413b89430cd630144a080e3259d2506335928b00c2030c35186a90f0e1dac39386f712820c328f3c33b01d610724a0c66b0cbe182433090fd0c22163c602928b128215d48f38e629283197c4a08e5ca3cf197c60585c3076e113c2908a8f17bd250e4a180e31dfd250e73582770c12198487e86110b1e4a2c03080c30d461a9c35487870ef61dac393870f0dee198487e8ee72516250c77f893d80c20edc49e49438cbe30141868941841e268249ec0950cc214b4291838508920cc420183fe844b028c4a1822524ca39d449dd17b03ad08968f380a312863b34059800b0cbe35d41128b7704e609f418d8e51064e3952112c661012a093401a83ff08060794124824f0c1243f4308858f25160694044806101861a8c3c386990e4e2514112840f24e602ac2fa89410a4624ec49e844d259f398c2ba8ede927717142e38bff02d624ea766d1771d99479e4a18661016643f4051928b034a02240308e871c9a39d413e8d7523ce1ae4005865f063e0ab453a8ddd22aa39ca4a0c6630cbe10742fa80ab128205ac6058c050b86303a4a0c65f128146060308e6b1dce3a8476b822d00820ec403c49438166028c6ba894324ca0c149329293012a198473f922d01964602916d2651cfe4a2c04481a500c24a4c06186a90ed61bdc743866b0cbe0b748c285f5259e39ba8c2d26525260c241908e4b8be20a826bac0e101b6038c73f8e9724e636624a1c0a305ee2ddc3048661016643f4308858f012a4a2c0d2808900c2197c06186a30f0e1a64725866b230a0924126824f006a07941ff8403128605ac6058c050b86303c2fa9273044a251601d809e9287100c127806101861a8c3c386990c1218442c7865f0142089493980ab0bea25064a289430b862502112cd991af236446ba83b70aea08a411251858cd6028c3048661016643f4308858f0cbe0c14726857505ba3012725c095011219847438249049a093c01a81e507fe392c2019185007e027c6d14ed5845a19ea059c4f71dd6038c0518ef325160694044800b00c2197c05989cb1cfa09e406186a50d4e1aa43c4877b0ed61b7435c86d30dee3b5403692d31d860c7c156922ca5a73bac779865f05c219ac41d80d701e217d474992cf8bda303a76ac2790016197c72f8ed51d860c7c18d82ad21ad3b5672f81e104f2069404482e10cd6090417683089397018404991a1049a397c013803503b6079413e8e3d018608a401f86a3134e1e1c2b589cb240d02ce27b8eeb01c6028c779928b034a022400580610cbe032c21d837f016639f413c80c30d4e1aa43bd876b0da61bdc76a91c9063e0c6c15690d71cbe0ad475750d780c2454c1168eaf064e3a4a76ac4f71de609e477581a505c219ac18483210be2197c60785ed05423a4a6f3c1451d5d02ce06780a309ee3bcc94581a5011201848d0824d1cbe079413e8e3d018608a401f8de68147198405980a3012a43f421b83fd08023b94201833106763b541d88efb0846038c32f85e10bca179c2b5844b21ae05ba0b6c0e1085244f2051c0b31de23bec21080e30016018432f816d0bc2179c0518e85259e02f40d191c31d960c7c18d917b055a0b041908e9d1cd243d6116828f21ea454a967c65f0bca15ac0598ef10842)) (q (ReplayFast.packedGroup 6 0x107c1c180a301120184330865f03461c545bb80c30d4a1aa43c4876b0e321d446d890fd22964a5c96a92e505c24a8c5f692e78cd63bc2972c6630cc2197c971866b0a6a10f41f68cb30d0249cc20c52e39de23a141f69273080e367a96ac38300c2028c38a841f0112068c5bb80c3252e36c435287890d861aa43b5875125aa452c1e683a90d4e1dec36980d30662004c00a817905c24b8c24683a30ad6084c10c8229055a0be462a832d168d4b8e0d1841f02d23b3c6fa81471e054a5e35287890dba1b0c0d18089228628348cb9296a5ab198432f8e691cd61a7e335869ea297198487e86a50f121c64051865f1c724a5c8a5866b1a16322c1c98d070b8617c4686514b8346107c06780a30112452a94bc6a50f121c6436181a3083e032c06780a30112450c50683ed05c2100c202840702ee3b5c6d1818900b202ba8a5c97b1de24a8c7424ecf8cd614e271cc6a30f0e1a346074db18146198432f8ee51cba3b9c3358bed05c239ec9318e39045227ca38ac1a3083e033c044843708723b6c72e827b01861a8c35287870f121a6436186dd0e321c541f68007232e39ec93982491b22093c04f471584f6032c0678089080610142038ecf1b2249cc02c8e7b252e02c21c1c0a30112018433086110c12197c1bf8423076e1c549078b770b1e0e0c7658e571d9a06942ba80c31a0e340c35186a70b8a1e1c3bd87270e1e113c2938db087070dfc38a920f16ee0edc21180890016018433081a301861a9c3bd870f1b6203c41c18095080200a406b43838d4e1dec38786a50f121c64304837f0c22163c21180a301120e0c0b7914b240e15d41f692a3080e48e672692731af1452e353877b0e1e108c051860906fe18442c7838302de15cc73543838cc2197c19b83831de23bcc8a3c66b1a0d36c61bf838507160cc419b92bd240e3bca38ac3b708460dfc051808900c2198430886090cbe1c547658e57034a36c47668b770b1e15d40618d071a061a8c35385c50f0e1dec393870f089e149c1c54db18846028c0448061086e3b0c19b8db10ae6059a6d8c70d0e1e1e243bd87190d4e0fb4061840704ea2f3e6c492731ce91c561db8423011201840d1871516ee030c35186a70f0e1dec346870f228e2f3c09e8077000e00f40b78dd10aea36c25e7c0890346018406186a90ed61d4435287890d86033c0518165179e4a244bd9263049a12546eb81db180e376a8a3c6a70ef61c3c35187870d1a0edc2118e6780c24b5238ac1a3084602240308715228e030c13d8e69092a123c6ed81471ccd451e38a843703460edc211837f0146018403886610cbe1a8c35286a70f0e1e243bd868d0e4e1b0c38792db02de15ac2ee85e7089e4b740a3807707c2000c5d98c8b0a4e48e238ac4370346033c1db84230112018497080c304ee09ec8a38e4d066e49cc12483851af2093c38a840722962512970c0610d4a1a9c3c4877b0d861c3c96d8384a5bb15cc73484951bb54b6e0d180a30112004c19b817905c2451a505c5f50c22182432f8e5d1d22163c11685ed14154b6606191cb024d4b5603b800707094b4e160831ea59f45ec76252bd8cc2478e04a84009417281450585c914212f26139827d1ca12f1e03080711cde3934116857523c52f163318097080e106432f8bc7179217245e252bb80da035a94ecd9924e639fa93bce8724e6368a907c6110c12197c907519d8cbe109c91d9142a27b0f0c2244169834602240b44c4580c2197c2f2856b188935d617a8240981f018495e4c0b8a76113a0ffc1ff05d60a22603c0610aea08a44d34a0d8d461e1c3468e870126468473592a925492506116893b855e1f9a1f3c3e71db619ee2108ede87cf10a42118eea850f09c413d8e50844b018472e8e7b1d22024c126822d03b6084a0b4c0f901670abc90b40a38cc2028c059816921fa3b94112929d06463b2c96d8f0707ce09e4218808900c2078414385750cf6269a191d29d0112068c1708f0704f2198487e8ee508620c8c74e913d1df6197c2f685f5181e172460343238cc243f41918f071dca10c413c806101861a8c3c3868d0d4e1dec387893b00da1aa43b586f70d4a1e2436e87271df625040b7856b043e088c0ed82ad048e1724186494184f202543308331002a10041ff82470196100c8c285c5089524ee7838ee50862018473485750a634af41c34225814602cc783866102d243f4772843101123a146ba82251d96068c298467b845a3a72191c66121fa0c8c77245318cc243f4772809512f60c8e1db8efa82d302cc94e80a301663c1c778842d02d23b2c1128e850b760c8c1f3ce6924ee075a191c0a301663c1c1128e850112059432f82871d3a08b4506867b0a62266a143c00b0cbe4b5418d42258016018432f809323424574734824d063e0c6c127827d03b6079415683211c8e08a410886cf0f0e1b9414492d882d3028c0598f07085a022403081a304fe030c35287890d861b740b492651d0a16ec17092bb048e00440b94169814602cc783842d0112068c030827f01861a943c486dd1cd205a474285bb05c207841234169816639a40518f07085a02240d1806104fe030c0b48e9d045a17ac13f80c30d461e1c3728323051d05a604986a50f1219f435187870d3202cc044806124e609241268d9f049e076c01d894501360f9c0b480168167028c05982251282) (q (ReplayFast.packedGroup 6 0x179c03c828b007600f41278d7d237636d2122c383048a107c62f8b51253638e2183c42f1df50916122830703464b3a37ac6610cbe0b843358bec86b33bfc191c4391dbd0c1e12283831daa09141c19265014601840448ec51aea39fa122c24522f6471a122d17b060e0e0c122832306b23b2c93280a3051b19847728e851e0e43f4170828d1de10d668cf8ee486470e0c12292650146198419192a30de90c8e183838324ca01b4051800b0cc2467c7608e7b05c220bc62a4245860e0e0c932808900c2363412291a501863b2c35287890e320e0c93280a301123c1c742832325223bc2122c3b706fe0e0c9328ecb014601c43308e85048a0b841ac8ef09b1b0c1c1c1926500da028c04480610cc24a5c8d280c30d4a1e2438c92a31cea3b349488ec3012a3632951c3070706499403680a302ca002c330865f01e2035c41788910cd649e294bc307070601b4051800b0cc6198494b80f101ae023c04a8d8908323b0c433c40710cd4a5e1c183070cbe17942b5806d0146022400580610cc203c406b8095105e2244767830301850d664178bb307fa10041ac83de860f45ec1834eab88723aaa948c33725454a061c28013066e04ac6f6522d8cc2197c5f68be10a4e2f52712c495024d0c1e8e383070706499471280a30cc248b437ace751d823b3487e86f51d8548b61c192651c4a4694044806101860c1c05186610cbe4a5c34f8e8505c22f9c5f685c50be22fa234fc6610cbe1a7a183d1c70706499471291a5245a3b2c1c192651c4a4694044806101861aa43b586f70d4e1dec38786a50f121b74361922d019601b4051928105c205e4009801102de09042b5824f060d4a069328e84a45b0edc712838301460224005806101861a9c3bd870f245a3b3494892811d494a461bf86610c12197c30984b11bca1254673838b0b9233b2916c08900c2030c35287890d861a8c3c3868d076e032c05192cb245a0e0a940c06d0572087411180310ad604ec246838a9c4b0e0c93280a30112018421c91c71c4a3b0473d8d7585c209dc06186a50f121b0c36e817702f200446ba51c7834606947654e25811201848e380c31c4a4a0413b8ea4a5030e0c9328e251ce5471e71283b7086e0e0c932865f0d463b3c3c3856b0e4e17742f3844f1d7210dc1db8e731d4a452e05186610cbe4b84170852717d9389621c843701960e0c932806d0146022403086090c26471c061832d0542175c111821f0572078c258914b0cc2389413b8de5250238c2712c6611bba3894940c495046e27828e3c383076e499403680a30112002c030865f0d461a943538ecf0f0e1e243bd856b0e4e1b0c35c85dd0446179c15682b9089e14ec19681d90312496c9618ddca2974a447654ecf8d4e1dec38786a50f121b0c0b3816f25b63b0a71cd28b1df5317e2118e76870745ec1c1488fa38e030a443c27522a50e0e1c18ec50706028c0058887083e198462f928b1e0e10c42169281111d317e20f8661241e311687e8c5f1df528361498248910f0e0c73181a3011201841c18ecf188a2ddc06188871dfe3bec03780a30016198432f8e38910f2ddc051800b0cc21844304865f0b1e223c5068575110e340c5f28d0705c219ac2e28e8525d23412506c6a50f121b7436181a3014602245064c458016197c90785e100de4ba47318e7f04f607846224ecf83460e0c051808900c2198432f8ecf16ee030c35187870d1a3bec7318eff0cd62fb41708e7f24c64aa47204a0d941a0b840f08ef79aea05da767c1a307060224030843708723bac77d8e631dbe0cdc13d80c30d4e1dec387857323a60e1c6f883bb028e3bda764c7890e3136c604980d6939702541fe471585c220ba1c1c0a30112018433083830e2a39dc4e58ecb1cae3b040d2806f21fa3b0c7678b771d9a030c35186a50d4e1e1c3c4877b0d1a1c6435c914b0662004c6d883a9079a0e7c764848d0946049c6f24ecf8016197c2f085e525d215ac73a83cf04ea4bb273bc661084a108436d49cb8e2a0e0c051800b0cc2197c9788b77111e01bc4e58e691cd638e6335889118ab03c406b49cb8cc243f404481a300c2030c35287890e32028c32f89cb079a315471c82e117da39dc0d1808901461a943c486c3258a051c7824e398d521dac3a886a50f121c640d180a301124b945064c55875201bc04481a300c2030c354876b0ea21a943c486c301460cc4009801507420e7c0bc856b091a0b844d38169141a08a47678c551e0605346fa49cb8d4a1e2436186a30f0e1a340d180a30112018471c89cb25970b84741d2cb02f139de95192e69397198487e806f0d521dac3a886a50f121c640d180a30112002c32f8a0d25c619ac29a8c8b0a7a39dc4e592e907da11046864e778d023a0c1f683d3080a39da447c6610c22182432f8ee51dce163c3358d0717da342c44785c305c234349748e7aa5e3068c051808900160184330865f241e17842f2806f0bce15ac97492f11cd239341e7827705c2030c5f68bb30d460e543c38bd50e4e149c22752f18346022413d92ef879e4bb611892eb80c2030c35187870d1a01e400289a6a5d3024c12492d5852a035a38ac383014602240308661083e1c547658ec1034a43f421c8ec316ee3b3406186a50f121b0c38c914b002605e41748174a2974a8c1f68e75080e49cc6c44db180c2001c11880788e2b) (ReplayFast.packedGroup 6 0x91411285f50282028c0b28661051a1a7c8a18e8724f2465c29a8284978f471c33080a30282089412285f504a60e0c87e8b77019e02240308bc71d9a395c76185ed045a342490185bb049e092473a4bc78146089412285f5019e08fc126824903b6093c4458e6b07e639a2445c08900c2030c353877b0da6028c116914f04220ab48ac423f8112018406186a50f121c6436e86c30d461e1c3468245044a17d40a080a302ca198414683f322863a1c93c9197047e14d65f4843f07d90fce330865f0bda19ac68643838c221824773858f1a09094e12282250bea050405186610cbe3a347488ea121fa3a4c74e866b04a6068c044806104fe030c35587530eda1aa43b587510d4a1e2438c86a30f0e1a34051866b0a6a17442218441181e0fb2129cd0b0b863432112c141048a002c32f8225063e094c91e82b51d55094e1228383247a002c32f831f055a022403084391cba3b94116826f034a48c4061922b1cf508960a082450146022403083f3044a499491e91510872471c7608e7b01860b8435287890d861b740bc801104a5089612285f90cbe05041f985e1048a028c04480610cbe033c21c91c71cba3b0413d822d01861a8c35387870ef61b9436982250ad617742f39203051e093c8ac8249055a454c73d42259cba01848ea822487e709141c1ce91087248f20a0c2450146198430886090cbe0dfc5f285f50282075c8bb858f1a0a1c2c728857523ea340a0a0d1c717ca0fcc93291a5014609142fa8bc702820edc04480610cc2030c35186a50f0e1e24393871907063b3473a85ed2522222c22592c11d850e0e5f283f324ca4694044806101861a943c486dd0d861a8c3c3868d014609142fa8bc7076e0e0c17082848707198432f838287e709145f285f506fe028c04480610c2218245bb858f07e6030c0d18ecd1a0a3a321f9c37f0c1218442c785f5076e1a8c3c3868d19ce0fcc682c5ed0e150fce03083f31cd5339e1bf86090c22163c330865f1d1a39447508e9d180f19ac2ba8d0697cb09140a0923c87e708b403e423f814602240308e82828309140a0823f03ae471c1f94bc99d8616ec68443f3814609140a09265047e075c2fa8bc7234a0edc044806101861a8c35287870f121a3436186dd07e60b7c142c0a301120184330817917d2000c0088079050a09025e3c6610cbe499c7508be717da25ee2e28be887e717d4330865f1cea39bc1c1ce870bda47f4686423f8282002c32f823f238e4b4c8e1423f886e050493283b706fe0914051800b00c21984304865f0c260e0c18d831f06420ab415a82c1096225ec1f9826d14ea339c11f8bd487e70edc122808900c2030c353877b0e1e1ae49408a751d720fcc95a4a759d3a12546ef497b86fe3a1473e8ddd066e29d424a86bf24ea0e121c1c437048a0224030865f07064a7c6ba4383886e050493282450112018432f8e751cde09c46ba414186fe091405186110c1205042fa858f0706068c0d28ecd0e1617b474e470b8cc2197c6868d090b9234121c1c24502821a44044800b00c2197c06183830d4e1dec369870b063e45dc156922f24351c2e12281410d220e0c11d83b701461c2c5e3897b1cd12f1e1bf86090c22163c3308e5124ce3a842ba8be48e1708ec122869101461c2c4bd8e570dea39aa4bdc08900c2030c35287890d861a8c3c3868d0146059411692eb00f215d40018ecd24f205e2385ce8d0dea3a82348cb77179245da1c1c245019e05941db81410d22092412681e504d600d41bf808900c2030c35187870d1a1c9c1c1843b076e0dfc33083ff0806103c22585ed23011a461bf86090c22163c2fa8bc71d0d0e0e7288e291d4207746034141876e091400580610cbe050405e81a5238e39a474e831b063e08b419082ad05224b7c7424291819e093412481db049e46420a0c2450112002c030865f07060c7c15681411cd23a74116826f018648ac6c64141848a050411d8291236209d472842918282002c32f8383063e0ab418d8321086e0edc122808900c2030c353877b0e1e1b4c14883f321ae397a1f9c08900c2030c353877b0e1e1a943c487190d461e1c39383b70146197c19b816707e60e142b5848d0bba48842f3823d089e14ec916429180c23a4c19b83851d1612548aa8dde8283002c32f838306360c8421b80cf076e0914044806112f6093412481db03ca093c6c6814104de397c710803f046601e434686910f0e1dec38586e902ce0a4433cc56b23b10506122808900c239447498e29066e00fc11480790d1a1e1c3858679070a005c24a848f01ee377c74d81411b6d363606783b70016197c18d832112f60924127843700c2030c353877b0e1e1b4c6c69221229e15ac11681671cbd3636005865f063e0ab40678e511c5208a48e7497b80c2197c7378e4d04de08b406192eb259a1a8a1c1c0cf076e091405180890cc20e0c7348e9d1d9608b44bd8e8516a30b844c94383886e033c1db8245011201845a88383049a07946c68e571d1a38c4137822d007e070a6c6c2450112018432f82871aeb030c767856b0bf217725a8c4370196033c1db82450112018432f929f01861a8c76787870ad61c9c2ee85e7089e112c8a584031cae3b0c7468407080a08b49018d8923de3afa1c1c0cb048a0224030865f1cde39d47268271045a030c97586a30ad61e1c2ee868d0dca))))) (q (q (q (ReplayFast.packedGroup 6 0x18433089f1041a061c01880f3043e15ac0b380b50e2209dc3b58e851bba1aec71249f1811a1b6c93283b700e61a7c20f80cb019e27bc14080610cbe37fc13b8691016a030c2018405080e15ac3518e0b1ae217743c3805901621a34149911321ba08dc03c46db80e61a7c21b841f019e27bc00586610db6397c4168e111de209ec04589f08db701cc34f841f019e002c33086db041a061c018824d151e09dc5f2c27b1c992a3e19b808d076e27bc03080b501861a9c3bd870f25ba0e1236dc0730d3e107c4f78dfd04f615cc05a43eb93de01cc005866107d6381c7628091030e009462a8073248e381c4a7818300c2107c21b84391d863b2c5478ec087d727bc039800b0cc20fac36d8bc79c2a222e0488187004a315236dc9ef07d601cc00586db1116467c707809116a1222e33089ef07d6483c87e86db0cbe17842f2856b111609dc045807300c21a7c73b80c30d461e1c3938bc725de397a5e3c5e713de01cc0c183e9079e112a36dc65f13de0fac2f085e70bca15ac4458277011601cc030866108460edc34f80c30db61a8c35387870ef61c9c38792d70896386c778840301220ff24f7c0730016036c0718d99232638521f5c0730d3e10e421b841f01a6033c44582770116002c030866101861a9c3bd86b907d62f245e38e151df608340c389ef1be12f26039800b00c21984707820d030e37ac01880f3251e04925e3c0730016018433086db1c223bc410681871bda27be0798e2487d7222c045827700e61a7c20f806101861a943c4867d087210dc06783eb168e398c4f78eea87d7022c0398183001601843308e0f1cba3b6c0c381e107d603cc07e8017007a370a5a3c0730d3e10dc20f80cf0016198436d8e111de2397c4f8c20d030e37b407982af2431222e039800b13e2222c9328e7f1bfe317c0488b4716a303c495d4b4780e637fc1068ddd0cc20244005818701fa36d401e818300c210dc21c882d1d0a25ec547c3eb14d70edc24a8077070a282e8c1868c8e3301cc00586611c0e39d40488718911727c4039800b0cbe222c90785e50bc201bc1bf856b25d21a0473f8e4d011a108413d83cf0d3e4bb2445c9f100e6033c21b8439111625ec416869f04f627ba4f8c0db01c64a724f7c08d083e01cc03080c30d4e1dec38786db1c2a3bec2b9820d23a637c24bdc0730016198470787191cf5222e039800b0cc237f438c8e4c905b01cc00586611c2239f438cd1d1030d1b6e039818307d21a4234fc1a7035637d41068e1a8d2302341db80610cbe02d4061856b0d4617743c385e7250d0c8e73e92631c7902d6030808d2382059a039c0b501c2038c74b917b00e50c1e72b8ecd0cc21844304858f1d8215d468140a3828a0b3a039c0a3016a038406d80e300e63a5c7628eff253a1bd477d4285a3161c32039c0b501c6036c07080d90146002c3308e971d8a366494e82e1011e20b406b84391df6264c05a80a30cc619840398bb3151e48b4276854682d3018487a40b582d202d43308285188a3b7a142c169016a0c1a129d159168d091633086da844b3b7c87e8eea82ef107c91e4169848a028c1298177050a45dc0eb8691044a05a403080710cc21844304865f132627cc4f785c9047a16ec2e289ed23e643f42c7429180c208b4148428582ee094c05a82450016197c18f822504da0a1415680891cc60b0491e8df106463bec07c81a124310a16129822504da002c32f8177063e0ab405a808900c208b48a986d70ea61aac06181a51df508960bb8253016a002c32f831f055a0c6c19080611cfe024c8d0915d049a398c12781db045a09bc8c84177816a3b141128177016a091405182e10cbe19845f68be70bea25ec77f4225844a499405a8e7e82ef02d4142808900c2094c122822524ca454406186a50f121b7436192c91d8a02d412280a301121984170882f02f205dc00880f703120904127825504a2372c6cc8e41247a016c06580ac8a6b024c06186a30f0e1b9444789a7055a076c8ac824b049e0a221c1c24b049e480a142c1a31d8908961428253016a028c3308e63044a3b12142c253016a398c73f8ec504f6024c12682490346076c127888a84a702d41228e96816b317c05a423f85c20abc5994225845a2d420a0c661235d02d612280a30cc208942fa80b503ae45dc0a085ed13e205a6116921a828305041228225016a075c8bb8a0b0d2202240308e5102d2030c0d28e9c82d3002c030865f0d4e1dec36981691cde024c126831f1c52076c1568229042105a633090fd1d26028c2dd823113dd02d612282250bea05040518253050a471c1128b7704a609142fa81410146022403080b51d9a395c29a85ed1a0a08b4049856b2406269c1278a6a816b08945bb808900c2030c35187870dca094c12285f50146198432f80b50bda0fcc6868be905f60a3c1168e68816b08fc049822516ee022403080c30d461e1c34680a3028209142fa8253070601bc34f91431cd608b405a807907520f341e18f051dae0ce41cf848d094605a46fb40b58112018406186a50f121c6436180a30072001c001800500760fb40ba888b1b46100c0c4824f016908fe1128b77047e094a34fc253048a08942fa814101462f1c142d265234a14d40d182848a6b19847668ec11cea17b487e8bc8850b022403080c30d4a1e2438c86dd0d861a8c3c3868d24ca) (ReplayFast.packedGroup 6 0x89414380730d3e27bc03080cf0cc2002c05a81870062093410680f301fa2f1c04580c30d4e1dec38786150c120b3c3098439096245d40c183b713e22d1c34883850ad64564129840714ea488411e9193039e48b46cf40b580e61a7c4f78439083e018432f8e011c22385470d8e0f04e2023405a83b7066e030c2b586a30d4e17743c3877b0bce1c9c387844f070a14f424a8e191ba60534702422580e6060c00580610cc20c0c1128e07248e3b340488187129e00cc1fe808b04f216ec76190fd08023b0420f89ef1d8a3b2c1db81a90e610ff638c82258606002c3318661044a222c932843b06b202541fe840123ce4aea445c22500e6002c330888b115e025487e84011c1e00cc0c348af91160c0c5bb8225001610ec45746bb80c237dc7438e6b034e0abc5e486bb0ed61b54118915294d71984048800b030e03cc106807303060184046842d0b7639346ee82af024a1aec3b586a90186036c508d1931af9172e039869f0cc20244005818701e608340308e871e0e2f24045928b0d761dac35485cb018522be03981830016018432f8e0f1c3a37f4708835900de0234216926324e64ba46fd8d710d3e386c0ee822901b619ac4d385c31421222e30483030c220dfc2c78b77044a01cc00580610cc2197c34f888b07ca0254200803306620cec8988e0b1c3a386c8ff83b1086219ac1c388af0e1e1dec35389ef0185222e112800b111610ec53548bf8cc20244005818701e60834039869f1bee4a2473582af242e172e06d85ca91170c0c039869f16ee0894005843b01c60dfc8f480731c3a37f47088575016910ee330888a86b301cc958422580e6060c330843b117e49945ea83591cfe16ec1124bd581a60c0c5358661019e002c0c38031043e1844304837f0b0929ae0398e14917f01cc21d869f019e0c0c005866116ee22fc70a820d030e00c4079824d18ae27bc5ea48bf8c120c0c308837f0b1e10ec039865f0c263bfc70a8e631df615d4106866b1be212c424a8cfc8a631824308837f0b1e3a145478a6a8877107c06980cf060601cc00580610cc2038c298869f17d2499494988bf041a061c01880f301fa087c21d83e521fa1a046f5808b01862a1610e86a7055a2a1221dc56b24ca4a4c039869f01c6107c0c1806108760e4c607808b01861a8c35587870ea61a343b68c450b76091433585e90ba1311607180611ba200f41e78076981f17c432f8e871d0a19ac2f483cf19592fa603985310d3e0c0c5bb80e3083e033c00580610cc222fc1068187006203cc1268bd507ca43f43408e5d1bd6022c15791b897ab107c039818300c22f1c04580c30d4e1dec35c8bc90b76397c1848dec979301846fb83091cd52f1e20f80cf00c220b47268ddd011a0abc06191cb244d22fe071841f019e01cc0c180610cc2383c70e90fd117e38449319273049202346fd8d71049e030c01f840723e2027a4f8c3b701c6107c0678061016a20b46e3808b007a1cc2298c30313e2083405980d30cc2033c00581870062087c10e82ad0ad6093494983b701c6107c03980610d3e2f1c89f808b01861a8c35387870ef61a343878530978f0dfc21d80730d3e033c330800b13e2061c018824d252603cc10680e3083e01845e3808b01861a8c35387870ef61c9c38786b9257e04946fa4bc7819e198400589f1030e00c4126929301c6107c039869f016a083407991451d092d460d38df71bda0fae2dd8ddc86130abc09240b3841a185430482cf06fe18442c780cf0cc2002c0c38031049a4a4c079803322ea06241db80e3083e01cc0c180610c261a7c21d84b107fe100c18480b3227e022c06186a30f0e1a64393844b089214ec916823d01420fac2e185cba326368a1f5c6610cbe341c2938ce4861301cc34f837f0c1218442c7929300c2197c7838e851cd237d4045857503c20abc2e58b8a81674a4c1db80e300e6060c03083eb151e022c06186a30d4e1e1c3bd87270e1e112418485211bee02cc7354a8f9d0e15d472643eb86fe1824308858f2526038c0308a6b01160faa535c65f1d0e39346ee866b055e2e2a4f8c0e3083e032c03980611c3a09fc4f89265237e37fc34f8e1b018619ac354876b0dee0b6c8c249f180e638741bf86610c22182432f858f1bfa15d470d91470db701cc70e8dfd0aea0dfc30486110b1e09fc071841f00c2197c34f843b1c3619ac45783eb81861a8c35387870ef61c9c38792be860701cc005866113de0c0c7038ec50122061c0128c5500e6491c703894f00c2107c21b84391d863b2c760833714d50c0e039800b0cc20c0c5e3830307d601cc4bd89f10db639dc32f83030bc217942b583eb13de01cc00580610c2a1824907806f25d2441c34f8253059e08346fe827b046238b24f8c37f0db6483a4bdc6630cc2024404780951ae210644338e108db7002c5a8430387d627bc039800b0cc2182432f8613019e107c21b84390d3e25ec36d8e151df63bac1068187011a37c425880f3092a33b45ea830313e125ee039869f0872107c06980cf13de002c030866112f6383c0458277041a061c0618deb01e61a9c3bd86b9024a2f241578e5c8db701cc34f8439086e107c06783eb13de002c33086090cbe184c36d882d1c223bc40458277041a061c6f684b101e612546768bd513e30c0490b46db8db64994039869f083e034c06789ef0016)) (q (ReplayFast.packedGroup 6 0x85e07080b300e62fc20a0c0b30282085c112c20d2411085e059800b0cbe0c6c0398dfd04de2e3c70041418282060e10692090165050605a80731c0238446fe8141084238520a0c22d00e6384404680b30016018432f80c324621a9c6ff877b0da6480418f40b5816601cc00586150c12197c18d831f064e490c16540b380e6002c0308661044a02cc7038e8d248e0244106818702da00c401980f3016a3b0c87e840107fe3b0420f843708061c6412691a51d9a3b2c04581a90706030a05ac0730166491c70386610122002c0c380f3004a00c4112816d0306023405a8e5724ca39d41fe85bb1d9a05040ca81a91d95065603082170185050620f8429233e3b0205ac08d00e602cc70386610122002c0c380fd1b7a45d40c4822502da253c746920b0d1e1e2434d8ec523263624203809c8167089403980b5016649941fe81710d3e198487e809507ca01cc00580610c12197c309819522860504707868101c208340c3808b006610041ff841f0806030c76f85f5048a12c435185ed07e619ac3c38cff0e4e148422641958cc243f404a800b00c21824309825f032a45d40c3816d006603cc07e840107fe107c20184b106060c241c180c30116021c508438380c21a8c35387870ef61c9c35c83831be2389477d4383876e17b4225430980c23a1c6e88eff011600f45344303831201cc0c1865f1d3a377c53a8db71cde3a8474b866b1c6a00f404583b7047a497c53680ab1b01065603980610329097e0398061041a065670091bf1c3a038421880c30d461a9c35587870ef61d4c393870f0eda01cc70e84311c02038470a85f51c3624f41f94171886e48f2059c0730d3e08941438661016a43f41f28073016605047078e5d01c2083439840b3844a02d414380d30cc243f404a800b0c2a182432f861302e208340c382cf006610040598df11cc63bfc77d84b1055e19ac24a8b7482e30a1c06983e500e6018470e8e011bfa47fc21880e1045a38b40b892bd0676382c1d892eb0d0a003c109417180e6387421883e523fe37f433090fd0c1218442c7888b1c2a1b6c44440d38cc243f4039800b00c210dc96892bd00660cec8988e0b1c02383c6fe8dff00820ec4070822d00f21a343c386cf0ae6475205ac073030602d40ca926506b208345a880b5032a49941ac86610122002c0c380f3006208940b6820d2526034c03081711bda39f4045825f0186107c8ce8eea84bf01b410bc061150905c605a819524ca0d6433080910016061c07e80f3006208940b6820d00e6060c0b8929300c2023412f82170185097e039818324ca01b403086a70ef61ae412f85bb251e489a12fc6a30f0e1a340308dd1007a08e403a419580e61a7c11280b501a62ddc181816d041a06543488140832b02d45bb822501a60c0c10686150c120b3c1c18195042f10b494c419594e2093c04686610122002c0c380f322ea06240b6820d00c2030c35186a70f0e1dec34c868d0d722f241848217032a026c6bc807504be48da10bc08d00c2030c353877b0da61a8c3c386e50d32093c0398183045a0a2c8a785c322b2269c10b83e9000a0774157809f1bae097c6b6430980c2377c1848e5087071984048800b030e03cc1068a6b0d750c0e0398e1d06b238047088e0f1bfa0234216869f045a038404980730306018406186a30d4e1e1c3bd868d0da60c0c6e982af111e08442e181db07050c0e11680e100e60c0c07d920b1b550c0e037809300e6018495480751bf600e402081e5006e0ce470540d3816a0894039818301a649941ac820d02da2d4494983590cc20244005818701e608341bf91e900e6060c0308303011a030c353877b0d720fac29885bb2512049a298c0611c4a3a121f5c3eb1bed0c0e0308e7d1bda3bc4045849525b105c67498e6f0b763a82069c0730d3e02d45bb8225115e0244106816d0cc2002c0c380f306fe47a403085cb01861a9c3bd86b9060602d41128b77115e08342e586610122002c0c380f30c2a1824167816d06fe47a4069817114e2093c29845cb8c2618241bf84b10c22163c0468ef31bda3bc4903849510f514c6116837f0c1218442c78061117e453c901857517fe0be444741719d2649fc6ef8a75011a485a069c8af041a05b41bf91e900c2034c29885cb1d26022c0f0920702e122be1bf86090c22163c0398e1d1bfa15d40398e01045a197c70d866b1411222e049807300c209340ed869f134d02d611280b524791cc64a08dea8d23397c4a08dec82db002c8c9928c81a70cdc214808d050e1984048800b030e03cc106806101861a8c35286a70f0e1e243bd868d0cfa1ae436980d302da0c0e6ed9213024d05b633080910016061c07e80f3041a01840f08017007a36dc6d3822d055e454a069c6610122002c0c380fd1cde36d49058e4c816b0894039800b00c2198406780d3083e10e44f7869f016a08340c3803101e603f412683fd02da3a4476d8deb1b86023406186a30d4e1e1c3bd868d0d72482c092928f1cb905b611280cf0cc2002c05a8187006209341fe80fd00e61a7c0698303043e15ac0b643fda53e4544737416d93e239fc7758e97011605b2181c0cf0cc2002c11280b5030e00c412680fd01e60834039869f13de107c0308287178e022c06186a30f0e1a341fe83031d26397c9058dc687fb27bc7318dcb24163a5a181c337083e) (q (ReplayFast.packedGroup 6 0x197c1ac8b8d0b92170c5c8425f9cd60abc12f430381de0e4c041425f8cc23bfc93b92b7080e2d820b4c00b02d2355a0b8c0110126093401381410062007c30a860901de052406b82c702760e440414169801635942168d3f00ca05c20a0c0bf0022185430886090b1e0504167825f1cbe37b47799207055e05a212fc66324e6106404992630492093c12680890346097c30486110b1e476c0ed823b06060e0c1f383f382b639521f3c6630832197c1578df11ada37ac2038bc50aea0c0465e4383a4e608ec32f835907ce48e41c18e6286b319841ac8b7887cf197c2ba8edf1b220e0e2038b670b922daa1accb8707d22d92181c0891bee3bfc93b92a51dce03e418143078c1218442c78661060e39ac72e8e6909ee15bc5bc43078c2618242588661060e2de45b8857125123b9a183c4f71e0e15c40b4425fa3d2476c12f4141817e0044049824d02821824308858f0016198432f8d3f1aca354c3d68c071ac502fe0088093049a49cc00586630c2a18243098419060e10e405f8e1b1c1e381c7088d371bfa38546b88141080e0b3c6e984b1055e12545af40bf80220c1c21c866324e61064049824d0476002c33086090c2602fc6a68ec31d8a2f3c7658ec10282101c27b8de509621254658430781260934013865f25d2178205fc089017e00440498249049e0934939926323b60f9c12f8141060e397c6f68edb1dd63654778827b055e03e4184c49501be485a183c6090c2a0b3c8ed808924e6024c12681db0492093c93186110cbe0b7407c830709ee094c149858b0bb90c1e77d8ee51c8e367c181c337008a101c06f809f002e19fc34e42dd8cc61064330865f257237c46b68407178632cc1808b6084bf002c0b88d56828300c401386150c12184c0a482c7028204ea0b8c00b1a7e356c69d8d2b04f6011420380df02db49bc04f4011802202fe8e3869f1c0d00460058011017e05b40b8825f05b735340ad8ea484bf185430482cf0cbe0b8412f8e5f1bda3bcc15792e7167d097e17086150c120b3c330825f05b62f9c1f585bb055e39aa16dc29104bd0a36148828d04a61bd41968ebc852313dc95c82af1cd1097e170866116662cec27b85bb1e0d08fe18384f71d9505c605f816d0c2a182400882cf1cea39346ee8e87055e05c41bf8216844b10541ea8082842f198432f8e85060a060e3358b7c82e318443048e7b0b1e2a3c0b4c2dd167102fe30a860900220b3c0058663017e1ad47038e111a6e37f46ff8dd31c2a01a407782af02e210e406b808f02d225ea0b8cdfd1ba60abc30486131c1e12c470d849505b62cc205fc011017e060c037837f0872185430482cf0cc619840b880ef01ae023c20c82171d86472476288671b11085e33082e1100a20bc41a882b25720fa41578e5e8307185430482cf0cc2184c90784b102e2060c7618e571d823b2c6f2849509ee2dc475289e1041e33942eb90d88307184c30484b105c2060c95c82171cbe3b6c77882af092a2cc20c1c25303aa060a10bc6130c1212c495c84f71cd23b941578b310926057478141838cc22ccc9168e69055e37d20b8c6150c120b3c00586611a7e34cc6a687ad047d02fe30a8609059e002c33186611a8639d473e8e4d1bba01a407782af017e10e406b808f103620440b4c41907d2202205fcddd0cc218243098e7b09623a1424a84f716e1004605f801102da050c0b4416da54e1ad20b4c00b0cc235346ab8d6505c216ec3d68be6802302fc035800b01e2004406b81431a6e002c33087ad0e2a3532008c00b0022034e0a18d368023002c6f380110286358a008c43923b6107c05f80b5237e00443c486a50e1a030c0a184f70872476c20f800b0cc6198432f8d4d1ab6354c170833717da034c5f081470a8d034e29380d28023050c36e86c309ee002c0088d4c8283052c25340d3888a0e12008c2e100223bda05fc00b0286350a05dc5e9171102d605a827704ea395a05acbe51ce902ce757807389ee3ae2008c01103c205e49508e5e801702cc039800b24ca02d412f9193231202ec297924d234502ee03980b304be002c32f831f0582034c6ef81a91d3902d6059816d00e702cc11280bb012a02d406980b7017a02cc039800b0cc2197c6fe8e01017e37fc18d831f049a0c8415680350522100205fc0b500e638046fe822d0cc202ec87e8e0f07ca034c05f80b7017a02cc030814122ee47fc8ea8685076e38520a0c0d3016e02f4059800b0cbe10dc18d831f0bc20c8415685e702d102ee0c180b501a602dc05e80b300e6002c030865f1bfa380411680bb01264574126824f06360c7c0ed919a817708b40398e1101a602dc05e80b30016197c1ac8dff06360c7c19082ad02d202ec2f386d70bc217743a984390ad61c4c70a81671c1d034e059814113de034c12f817103ad034e0c18141016a198487e80b300e6018430886091bfa383c700822d04de034c8bb858f086215d471687d3246105064f780b30282002c32f831b24ca085c8d580b300e637fc1368bf0842f02cc0a0800b0cbe0c6c03680610cc2085c0489175030e03cc0e580d7083e0c0c061808b011a20b2181c0b30016197c18f82ad00c21a9c3bd86b9024a02cc005865f063e0ad4039924484bf45ec0594217816605040b6c00b0cbe0c7c15a80731c09050605986150c12050410b820d02da495453783270595) (ReplayFast.packedGroup 6 0x440c180f100da1854304823b051a0a44185804d0286056c18282c9080608740ed814100e7056c13b81a3002249948df81c723da093c92c86e30ea61b2438f8073258e0cdc1f6430b8cc610640ad80f124ca01b430a8609060609a414e8305003e006c10e821f0592290c183c1af01ad0c163088601060615940c180f100da198c30a86090c26050c04182c902ba053c10e848507b600d41bd430380da1854304913702860b22148c2e1030608ec0058d5305220cdc0c1800b1aa6356c1da806705c209dc0789265237e1804330861105ba0a645ed824f1a7615940ef92590dbe1dec38783870f5a264c2cb8be285bb002c1968d4a8523002c6ad86630cc234ac20c84070f5a2f0a146c011001649946a1815b1ce50a1e0f1820a849304bc0864245826a12b211dc4290cf508961da91de830710e48cf4011802202fe702800b02b634da008c011017d05de005815b1a9905c60348051010505a632f817105f62daa061c2e1047502b60058d431ab60b842dd8a8280230044005825e802302b4008800b018609146b140c38c2a182427b81690146094a056c01100160cbc056815b1aad02b6008832f02ee002c0569215044a092419080650186056c00587ad1ac619ac330865f13e649b491140c3885a092414381a30112056c0058d63244a19ac06186a90ed61bdc18582ad028a060a124c00b02b6351a112c00b22ad05de005822502ee097a112c0110cbe0a420bbc011051a024c124824d03ca09ac0748027050e068c044817701ae10e48ed822505ba056c039816885bb024c12681e50492093c005865f1a7e1eb48de92230a6a19e4901429181aa48ea146c00b015a097e6ab815b1d5d09160ad8eb88483056c19742258016351c1128e9c847f1aa406140bb82920b3a056c011015a0fcc00880bb0159034e21092108177019414381a30176034c17081e1044a3bec21080ed01123a7407280c30d4a1e2436186dd0482093c8f6894d0312373c07b817281a7089474240bb8cc61984133841901760b8411f80d31d2e3bec12a84f7147508fe6cf822589ee056c0b4c6150c120b1c197825281a719842038a391786095427b8e9c8177198430a86090cbe35f47428e7f09ee101c5e18cb30602056c1638b60815b0a1c0d18089001634fc6ad8d431a8e0194072842105c2078406186a50f121b0c36e8241049e09541288d2b1a76023c02b894d01d234bc05680f7031205ca008c00b0c2a182432f8613002202ec7038d371bfa034c70e8e1b0cd606bc0ae82cf1ba6386425582af09222dd2069cdfd04f60194708808d033e0354066865f0bca38542b5842101a6498c939824d1bf635c40ed822b02d1034e7088e150842035432f85e50ad6483c0468dfd001634dc0cf822501be034c6b842259bfe078413d8065001634dc06186a71c0a1dec369814904320abc6e9416981be269a05dc0bb017d034e0dc804d019203440668663044902fe00582da8177004406686150c22182405f80d31cbe3bcc0b482cf1bda0abc12285870ae208fc05d8eea848b3bcc30886090cbe0b8459f8b3b0b92161c59c423b8b762d3a10bc06524f9034e30a860902d20b3c05f80d306fe085c11d92730489060e00586610cbe34fc6998d650f5a358c1578182848b0dfc30886090b0e097a10bc21705c20a3412242179d0e39346ee82af042d09163308b3b166616ec95b40bf8022067c06a80cd0c2a182432f85e50bc215ac05f8e5f00ca09ec0d782cf1bda03e4157823f03c2466410c423f9cfa0c8c124822b05264abc4be40bf8022035432f85e1019a18543048169059e02fc931927304920a4c12984f701aa197c2f2856b0112067c72382dd1b3e0a448a48e691df608ac031827b01be223a112c225015d02fe30a860902d20b3c069837f00220354068800b0cc6184c05f823f04a61eb4182829105c205c420a83d506720574255839e847f035432f85e103760a4c91940bf8cc60b7420c823f05c205c414882af017d08fe3308e7f1c9a35f41828407055e2d820b8c66116762ccc1f48b2e81a7022400880d523b6483c8f480d31d86395c7668ec1246a0cdc2ba81af1bca03e40b885bb1cea2f3c9318e31008a005c33e87890e1a474c941417181aa483c11f40d38c12004406a920f0c22163c06686150cbe05c472f8ef3240e06bc06941718c2a18240b482cf002203549078307052206fc1294169835e00420a0c07304a5034e1678ded055e2ce45c38b8b05c20bec2e28e7d169a28345c440bfa55a094a008c00b0cc6197c008809324e6093400f8027017e05047038e111a6e37f470e8d7101de035c06983031c2a386c20c84070cd615c465e40d38022050405f8e1d1bfa384470392730cc6185430886090b1e383c2ba80d3059e374c157841906b1034e0a0800b01a5050605f801101260934013801f001605046a68ecd01de035c0b4837f0606472476285f10bd21c2a0b4c011047605045e792631c62011472b8065017e434c761808916ee024c12681db1d820cdc0b48de501f2068400b867d0f121a9406180df1d8905a600581431a99050604480bf0022024c1268027003e0924127927324c608ec30a86090cbe068c0a0837f02d203bc0b880d7059e0c0c2f8825f1cbe3bcc77582450bd215c43358d2284bf17c4331841905ba097c1c18291055e1c2c2f48e628707)))) (q (q (ReplayFast.packedGroup 6 0x90e12881df04851dd62a286668ee300cc07f810102ee15de2bb857d0c391dbe28c86230ccd1db61148566868b146c3334343868a0d0c30e476b811609dc8bf4769a2c2084a0c3c2af030e459c10840c3818641fa3b3c33f06e91d8e2ec85048ec303c419582988ebf077495491610421044e17881128ebb01ac0db80d68eab1914281475380760f0c20580770ea3497404e4741864e0c5a39fc1b7064e0adc18b46f984ea0784045806523ca48a437c430780d60c1a39dc27923c91cde17081a302e51cc619983848e5b017c1ba471f8d4e481438f472588160272391c03b00e91c7e08982f101351c66093916704311c5e19c83748e2b00d41bb470f8c3e199a385c26f0ae217ac87b82128e13049c8d386ae8e07125409546ff8d4a4a1a37ec47102291bee19c81768df3084415683168def487c03c46f588720ce41d046f386660e1a373c43901ad090e13686e704851b5e04d86d70d391b8e90f807c8dbf0ce41bc419b8336199a19fc33f067a187236ec1a50d491b6e03a91630ac91b5e90f80748da71a4429f42cda3f21bca162c2c50c1e0b320cac06d03291b3e219916482db021c0b646cd80ca269a365c05d21c51a1603386848d93022c92c46c781c644f2361c42b23a51b06043925e8d7703c4150416f884605ba35cc087128913ae30f84ea80f3018403c407580c201d203dc06100f501de030807680fb018403e4173811205ca108c0650421027e043809e8487022c1214175811205d20bcc08902f10e260338388870f019c1c3409b810e026a1f7c08d07dd0e160338384871b019c1c6438b80ce0e2a10ac06504290866032821884270194109412b80c604aa093c063024d04a60318128824b018c09243ed811a0fb21f8c08d07e10276043809c8143021c05046b588821032123c08b048d083630f820c8d671e0c3ba46ab8f061cea354c78b0e451a9e3bd86b28d4b1e1c8b646a38f0e1da234fc7870e2d1a6e37f86fc8d231d7c3ae46818ebe1cda33fc7710ecd19f63b887248cf71e3c3b146798df61dba33bc6fb0ea919d637d87408ce71bec396465b8df61c2232cc7530ed9195e3a987608cab1d4c36646018ed61d422fec76b0e7d005e3c480168bbb1e2438145cb8f121b2a2c7c7790bf915a63bb85fc802f19f400b456780ca221a2b2c0f900c646520f7c65f03dd14d630f865a87f302541fc40b1811e02c2298c6210ac9142603690ca843b01b410e43fb812a0fea1ffc09507fd08860368220843f01b410f422380da088a125c0930495141e32f86748a0b197c33945038cbe19da242c62309091406330850289b3198428244af8cc2141a245c6610a010e8603783a0827701ac09d40af811e02ba244c6210ad1121e31085668907188c24544458c46121a20ac623090510063118488810701a404143fd8c3e195a1f9c61f0cb10606048818082ff02440bf4185812206121f5c6610a110e8e03783a2874b01bc1d2439f80de0e7a1f3c3e5017d0936049824c8017002c90e43a78c7a44221c1c34121cd0d6602890da864701b4860430b80163592184c00b1ac50c160058d5e8607002c6ad42dd8016355a16dc00b1aa50a460058d46851b002c6a1425f801634fa129c00b1a6509060058d2a8477002c6a6420d89b218fc32a418783460194157925a82ef01bc1d34169a41a1b1a069c7530df1030e82a82af201102fe8bd8010816b1e1c360407385c62412008c0b51d5e004405a8ea48023004410680b5035a185430482c900e6198404881870167009406140738022059430a8609041a02d416484af00e60cbc0d691930cc602cc20c80be818700c410e40b580e60044005815b1aae353404681ad22ea063c0c49193041a002c6a38d33244a34ac697827100c6069c02180b501361a6c3c486a501a6356a05ac00b049e09545388d4280e701cc0368011041a024433086150c1206b40c38031043a0b24196923e815b00cc1bd40738022024433081ad030e00c41268011041a185430482cf001602d416d8661012206b40c380f322ea03c48c98165095e083405681c7016605a403986630832030c73e8ef31bda3bac6ca808b034e049421380df239905a63308091030e03cc0128165095e083433180d70832107c21c869f017e39f46f68eeb1b2a3bc476d808b061102fe05f8252816702cc6f141418016352a056c32d02b6094c00586631a7e355c69982af07d2106405640c384a60fac1f480ad055e39342dd8e6a817f0fa405640b3855e3952056c169168501ce03180651bb5004605f80111d4a05dc008c01100e6056c0a186150c120b24059825280e70044039824080230a3417080730022499400586611a8e02b40a0818313262e741418a3b1a9609940f180c28307002c3d641418022050419740ad8016351c6ab8d650bea02b20a0d2650016351c33080c303c634ec13282510f5a28ea061c00b0306354c03686610c12184c10e82b91a661eb46b184b1228101ce30a860902820a34148814302b60b2475e807301863aba039c1410522056c757801100da0504932828d05221854304825f047609a4026814301e2056c164821d03b6088c041808f038e06fc05792bb0806107c1c98072847703c414e823b05310a4607882dd1c95097e0ad830284770cb4078806d0c2a18240a182c9037e0874111802d14864aea0a0c00b04be) (ReplayFast.packedGroup 6 0xda056c01d01591f5e81f90550b7641723e5c7e31a8e34ec3eb87cb07fa207c40e8829915616743ee481f8fb2229c2d088b88f971f5c3f18d471a761f2c3ec88a70b42168c45c8d5310bd1f2e3eb87cb103b16cc2cc87d48f971f5c69d80cf103a1f743ea863f0c76166c3e285e50fbe1efc2e384eb11061f2a40ecd3b0b6a16744558d5310b91f5e41487e31a8e34ec40680cf019a303c31e8643063e20743eb881f117a0c0445d88b48faf033c2d987b70fbe0c043eb88bb8bc21714843481d805a087406780950126207445d80c3060241c445985e10b76421a607c8290fc6351c6a68829181e16cc17287b0981f34ec1fe8c0f10531f8c6a388371a761ee42da85b3105220e46a9c4f121c134ce27483f28ed31da403c47e39aa634cc3f148838a4e42820f7c64303dd21de43988770a46220a44dc0950122144426c48918c7a0ff2442c89b110a149c448489b8a4214b444d4d63805a08726afc095012218341f54d5385ce354a6adc5151a55355e2c7868108e5350e28e84189a7f136c2554d238a16348a69dcd3b1a8634fc6a9c2e50fc1353617287fe9a97023c0498266882b137c20a4d47811e024c14982669a8734ec3f18d3f811e024c19682669a770b9c6994d37811e024428d811d033934ce17887ee9a5f174432c92489a57025404784189a47025404884d89a1b033404a865f063e0042685c2e505e21f8a684c3e909f133b6267863f2211211e04a80910a1a33b23d0c8470f41341e60788389a0b0b9c3f54d038a9a08f41f485be99db11742574ce7811e024c1344ce58b521f7265ec78904d132ce16b8bfe8f5b10a43d64cb184d2317e00d802d0415315e04a809108c60faa5f6c5ad0b4a1f62406c80d17da0ba4423c2e50f3920fe04a809108c612ba40ac03b00ee497435c480d97da00ac066813b028e051462b880d019a071c18b480d838e317c88a809301220724406907105be409a406c815098620fc17c880c902b211c17c881498bf024c048902b20e60b848414c57805603340a3813b17da071c0a28bff188b0b8c4274c0f85ca20025f6cbed0f42071c603c82505d61fba5ffc63f07e52fc631f84dd07e52fb617987ee97d307ac10f4be7a52a458c09249c980b202c21a7c9d913920d3c4da4be583e207cc30e4be3811609b49244be183c6087a5eac0f1065a0a6253ac3fb23c6143c53a4bcf811a10ac35245378a7a14da5e4c0f1178f06c406b4bc588720e925e1c32b062d1e363c6877c89f7493c27d4b9181d23f2a121c5bb04852e3e27b83ec971b068407c817297134784225409ba4ba026a37ec0490df92e1e288819c96fb03d407c8fb696f3005c3474b7780c64b62362c1a102e61b140934b7180be00da5b5c64b0c392d96218856f070d2d462f6828e836706cc081813a86fb10d41be4a97836a0c5a547c1990ccd240e4818a8f12ee16a458b4a8f8b6616944b74903964e25d42d68b1491f323e417482e512062a3c0ea81c711d52a3e17282e905c617fc30488e116c22ada481c63b0c8223e417182e905ca240c31f863d0bfe18245478ab311c22a242938301238a1e443ca92410e8a1a44333851b0a3a14445588aaf16d62ad2547c2e705ca0ba454781c711a52a3e16b82e905ca071c4778a8f16e20cba547c29311e6167446049039586071c47b48f98c762a5c5b282f3120623e40e3891292072a5c17981c716a2241a47ccb6505e62a5c16b863d151e190431f81c71206149c47c88c50446083c82d4b65952e0b5c31e8a8f0c8218ec0e388df05ea285c5b88b65065d2dc60df831e96cb0a4c553859d12bd2a5e320863f0c7617fc3048b5f16ca0bbc17588df15362a1c17e8b71153e149c8e287910f2a49043a286910cce146c28e851115322a5c5b58a9c96e32d9417582ef0392237a5b2c63b16be2a4c5b88b65173d2dc617988fd0c7e2e6c31e8a8f0c4a17fc304852716ee19b43c8879524821d143488b710ccd2dde2e48ba496e3146c28e851117322e5c5ce8b6b88a612d423990bf080a14fa5b2cb6515252d9e679866c96cb0bcc0e488fc96c3145c3334b5f97560bac5554b5185ae2d1a5a7c2d709d243825a3c4ef21c12d0e2ce896c920324041778b98967f114c25a8474965f114c5974b3b8d221e52597c4b5238a11d43998792951f2a8c17982eb1216071c5d14a858a261052541c64107f929d6231850094e318243334a6f8ac60d2c2394a6d8c2e158a535c2d707e50df61a083a086e70dcc010837c94d30cec1ba4a3ba212182c2984a398a1a11742424a1188a628369208472941704dc4f8c64d096127be32682c893c30d9c22d8444934f0d9c241497b8c2e14c42b1805f067a0dd24a7c64d026e0b224a6c4b922512516326813709a212aa4a0c3670ac524f62aa8036917f1dfc32848af8c42199a0e6c5550aa600da0dec1cd037a035a447c11d0909222e14985f88e9319f43a44889852617d2443c1e504951e063c0865090f7023c9594867803a081a416c059015d0c36170830c905720b40d0882a905b20b47fe81a9205920b60d381a303563ffa415c1a503464052404d2050e191f4e07180db01c23f723d6c337077a1e3e1c38a0b00f11e2e03184950d8643bc09547898c42082a3c3c04107620e1c50580768f070134057477b8366040c0bf477981fa06b40c7817e8eef037c023840b013d)) (q (ReplayFast.packedGroup 6 0x6603780690032202a063c64d059d0066034806f07520344063802900321c2423784c108e213147cc837510da214c28a81d905ae225a436c3a90e1211bc014801900de01a42388f9906ea1474429c06f00d2354443a470980d201bc087886d0e123c446a882db018e006442980af0cce01bc03484131f4a0efc7cc485380d201bc3848f1100d201bc6a882db03351c26034806f00d63cbc07a8ddf1e8a068438488529bbf0344012912e90db12cc037806b147212a443643f380d201bc7d283f307963e9a429c043031604521f9c3f309c60fcc034806f1aa20b6c86683a9005200641ba8de6901f14641b68a6d08010fce034806f1f0601ac79783f31017057c7d343f3892212ec25f83f3112d056603780691016203c6ef88531bca056478e4de580d20ebc6f248539bbe203c037806910a5379e0378069104320847cc83c11f4937960ac8f1a90a7214c7c14de380de01b4324858a90430ed44104ddf87920ef4407880b00de42240ac8fee901f203c40581591bc6377c1de80691e3d378e1da8dde8d0f1a1c2264ddf80de377c7f8806f00d20f3c78e4ddf901e05644054ddd80de01ac30b860b096121660a08666901f202c037806910b211fc4078f1890b30ea46ee8069028221626eec80b00de377c6ee81531fd5377e03481531e3137761d480290032202c23e83750a3a00941db81211fd9376e315865090831a24239480b901605444204dcf80de2112659c0e1045a09bc3528b770d1a000c03a4b678d1a01d259fc3050ccd21d616d8666908301bc42088751fe60f347f8487587760edc7fb484180de01a44208f1c901701bc4058874915b01bc03483bd21f1224e1e483d1215d22060f086cc90f309d48fb475f84521d7a43ac06f00d23e0c7c483b31f0d21be18b8f8e9097212c7d3485b87ce0b7242cc029003222bc1bc4853875e3e02428c2292079212e1d78f9e908b0f3c1e890b489ab18fc26a910890833c841d98f1e90430ebc7ce48178aa214c2409c6170c1612b22c6c27b127516262c6860b0b11203e1de8fea90170f441de908e87630ec48454809879e3e0a403c4130ccd200e313866c8ffb02ac20e478f8a1a199a3adc7b31f0518960378069076a3e0a00ac015000a1e3a1f9c6250eb60fca3e0c63b07f90fce3e083f309e2373a3e0c2d707e618941fe863d0eb61f046ee806d0ae6416a3e1c40306f51f06278885a8f7b010403b83570bba1a3a3d9c3b7078642223d3c80901390b4e32082d307f91d6e0378069076a0f3c7d443f387e61894037806d00d23ec483690b7076e08c4037806907c21ef21f9c06f00da01ac3d3911f19660b5c82d83f32122403c31e84930eb51e9e037806907c218941e58dce8f0f0ccc3c347a385ee0b3a312c7a305ae18943e1806d20da01ac80c87a70f821e8c06882d504621ecc15787f721551f0e31287a70f8601ac037901700da40143e0857304620e9c3e847fb8bba0d523e1c7a305ae01b403787a7092641a431287c10f46034416a87c30f660abc85387f7863a1f3631d91088f8701b4037823120d11f06037806b00d23ec479b84931f511e9e3d182d700d6189403784a910820bac3fb47a38c4a01ac03784a900da427c848900f20b6124c1f9863d0c821d6e43c880f041e1f0a3abc75720d215bc83747578ae615c485c4625901612cc037806d09e213a426e862505ae194c16a87c10eb61d5c3e6858d0f46170444088750c66376a3d1c63900de01b42c685c10f46214417588028f47376c42282eb0ff51d5e037806d1026203c41088170c62163429f85c116ce1d5a3adc56b0eb5189626e84e909e212cc54188910c4a201c40b46259016224454180d109ba13c42598ddd0c4a0c7484287a30f4e18dc1c08dde8f4f219417e883c8f47212c17e88ac8c4b202c26e8ddd09d212cc1fe86250c7a377c3d18381112621bc29f87592482071c59f87a702221ff23d1c4e909e212cc42988590a7e1d6492081c7167e1e8c08887f49bbf220443a88790a7e1d5c679856f0cd9377603790909baf375c3384ddb8cda375e36987949ba71444333482385ca208a42ac22d045240da405c63b07fa137427484f10c7612cc063806f00da01a416b82d50f82202c3ad858d0baa0a847b4823920951d6e42a885b112621bc43c881708a618e429f87590eb649043558473075e126242acdd30b4621526e9c5a310b2214c29f84530eb61aac8908dcf907a0bac3fa480b8f82374c3e6820f100f201c409880f1b9e202a6e9c0c700de01b40348019004e16343e485d504160a84115903904723d623e6c84b05d61ff23e4c06f00da37423e0c06f00da1f243e187bd0f82114c29f87590eb64904355910322420d443e887cd1ba315442c54dcf88a6448429f87390ead372e3498711076e399a342c6850425371e19983ad0709370e22486f78dee1caa6ded0eb074136de21c83a087f30cec1fc4db581ee062c0ba4dab8c8e141a6d3c1ed0439368e27b81789b3f06ac13f92849b33068407c812a9b2b018c0d492489b230d2430e4d8d84ea0862252c107094a04ea6c4c0e7010536061758aa695230bac5484d7d886e0d241fd4d798cfe16f26bac5d51ae3190c2824d6d8c9a18726b2c6412211353632383110a05303e2a8856294d314c42b1805f14d122ee32684a689f3148c27c48838156099a40fc35d06d6) (q (ReplayFast.packedGroup 6 0x33d667a859f0b4226d2528ca511e0933d663885b713b5029e28e80a71c8d3366151862d056131fe63f8c2c908321043284b1f95ae2c7c2d189769923324456b8b0f09822baa648cc911c5a131c5634c91959a13145704c7f898e304a636c5a11e3d1fd667a87f498d731b463f8c6b209531b6636906f192131b66628cd9097e31b2837c4b9098a31e2834c39f0b1133d6175883c9923324425b8cf4a097333425d8c74a073189c3168629171540de27487cc9dff0fa477f49c98a3604740e289c9033928561768a14960b287c1768ab295df2bbc582852115f92bbe293852315dd40b6075829ca05740ac2d885b312c540ae4ba85b715a9409e2d985a11639405e065829ca0130db4802c33b07f53ffe16b90e09ffb146c2598fa69fef146c08e84e709053fce2938c389fe3183423d91089fdf162c2c38fed88720e7a7f5d0e9040d293617882eb14993f7619d83fe899f116c2674a4f85d6293a7d3c11d09051a1e0d586869d0f0bf48e2495183fa07ec4a844cf899e3a1a782cf0515813e960fe81fb12b13e0e296852319e93da62d589a29eb30f2c1e283b921593c860fc89789dd707dc4fa4ceb8c9637aa54bceeb145123562298cea91a7235454b88d291ab0bac17988d491b70bcc46d4a7985e229e278fcabb05da289a78ecedf13953c6e76b866c94a30bac5284f1980be0de2781cf03156d3c1e2e4862f0cd922fe1518773117d29461788a509e0b0bb45164f0385da288a77fcab505da2882529ceff05d60bc45294eff945e0bb45614efb8a2a151a77bc4951f9d256e0fd895a9cf718f473d4ef38a4e19b2476c2f511d924f6244853106de24f2778caad0b6e2582775c2ed15793b6e3268137095536461ca84a691c33b6c56145058c76141246ac2f111a9234e46982ed11c10d1e1a38d909dcf205c2c48dfb22713b9625c84c319dd0d2601a802106913b7e0658ede952f0bbc54b4a4b85e2292a46dc2f111b5293e1788a4e9dbf0a647144a9785ea28621a4c34906762a5a76dc5c915753b5e2e085f092330bac48c45f38b8217ca76ac43d08193b3e1a0843507f53b361ed805307c13b2e30c8562926712e44994ec58b6e167c4fd4e1d9c3a0bcc9384ec385d2238a73ac5a50b562b5248ec91d1ce93b0606a831c9d7f00cc8f14ebd908a388675e8e208f03189c3c04ebd85d60b945ca48658032219241ec01910793ae61728ba69d5f00c41264eab896629aa750c2e315453a7654f82e3156d2ea61728ba897570b945d54e9b85d60b945ce4e97953a0b8c55a4c3385d630ca749c3650ff93a4609b8e069d1b18cc17e866e9d1706e406b48e985d223a2743c63f094d07ce0f981e50a613a1647782ef15753a0e26b84a69cff185c30584a69cfb0d94607491d85e60bac48e4e7591ea0bbc5604e5d9cea3972720c5511c8139ee16b83fc9cef18bc2e3866c9c8318f42c2491b9236390273ac2f305d6247a2e2c5c50b92327a739c4f107b5330e2918527198531ae25e84c718d513e622a84f89cdf119c30e4e6b826212c2734c467027227c2733c4f12211398e2969084929b114c4a64e5f8042082a714c4370be92a6654c82e505d62e6254cca9905c62ac2652c2e315551e363c68650921b24347144c9d993a32924a6c1110c56253272ec8f705de2b0a728c36507bd393635987649c9706b406b4e4786de10723fac0190fe9389647e8e249c8323c41778abc97bb0b945ee4e3d954e0ba44794c7f8982130c25a8c7e9c7306b40ec49079c720bcc17289069c732a7c17488ea921b0bcc48648fd85d60bcc17288fc92370bac179891a9c6b2a8417488ec9c4b389446fc2ef05c6237a718c2d91d6938b626084c315ad38a655282e911e1389647082e91525388655682e31529387647182e91529370e0718dc28ed7068c3b54e1b886e29d26e5c0e31b952d460728b508a6f109429b478b83521e2a186c2770619061e13d81868ee310e43b8470b845e1c2a10ac0f104291c26032870891270ef44494da3834a368a392c0df0e491b1607c86c48ea7037c3a946c984ee1b22361c0670d851b0601d86c0882b144c20a4de5884237923fec51d0ff9386616b8d329c2b06dc96946b981b61ae2708c661030a00cc8b980d523c606d40084d89809a3622707c2d717e1382e2ba86849b5704742004311862236aa703c4db09513816018801d0415085619681d8802b005410a4e018c32162a342c0150d0936360f08d8c922f016c090490192020b8c17489169bff144c2424dfd8c6a18ac3188d249bdb169c6f645c3993a328c2e18ca8993b171c2e28c9c9bf7192c2a885849bef37dc2cc85b3137d37de4e2859d1941211642290f89beb03bc1504927959e31bc0888926908b0ef44224b2f82222cba6f8cded193616cc4de4ded8b6a16c44ff49b386a60d444d946d780761b5a3c1c0e70f0505b606f842702d937ae30e833f1bcf156401b4de5866a10141f646d781b61b5a6efc191015d1a2e0c881808c4b1a2c33640198032057c3124a97840e121a456c2ad152d006645680188c4b01a46ef86251f0d377e1de80189b9f428484b85bb20e921d60d48495024d006600c806f10ea0f3c846489788fa199a43ac15f1b9e0062436ca3906e9214e0d4812490170bb414543f387920f3c856415985de0a2200cc06f00d205647c183f300311c2604581e1002d) (ReplayFast.packedGroup 6 0x41d4607836f040e078c01680270806079c433835f0aa2179c310834919a2198477885c116d618746f586251a2e0b642be84f3035641cc82c908f20f63f9484c808b04ee019421183b501ba1bfa4aac955038e0bb45d2495592aa296c5c94349869238a48f14d6d8cc235b28cdc1c714a535b689f8d6ca33305440ce5167a2ce28d28cbc2eb142d46561728b9aa327031414c51738aa629a275ec4f31d7941be17582e305da285a778c60d20dd33462c49129070514be29790d319a12e967788ba48a5f071c8b98f8321a6208c2978418a30316dc2cf8a08a2e7071c8b88f8322e6004486988aea27b05ec89e4d6d88c635b2834d12920d145ce1a483faa25b313445d50e3838e305a83acc0f20ea205a50ac2eb1429071602981c4a1a7434c2fc4c8f99ea130c2628c8f0b4226ea869c1c70a3a146c86985f1203241d460750d3902e071c2f89019a2e60a627c1c0cb053114be1a491e2851b4574297825505191c960238724842f42ac80c906d205e085c83b41e78c32079c86948678062219a735c05f0ac52fae19d8036976b2fac5da84c517992fae2619180947b0bc451e4b7b97d60c045bd4dcf81ea049a6d5c88b040d208e0e38822994b4af40084bab97560bac6524c5da18636aa59ecb3d1f06373c62e47e58fca0bb441e4ddd858e05341674d278cc22d82687c21f22a9334633088ae998318845ce4ba59746167c5ca4823974a015c6608823040e15542b14cc1a25a2e9265bccb70c16185c7358ddd006d32de6db85f6974b208c2444b9d8cc2374a5ccc46b0a2242e428083fb02f643aa46ad0e311aa334255bc2e5156d2ac655882e517322e545cf8b9d174a391c5cb4b9392aa252a52dc5a114b52d7e3258adfa27e1872061cb931a4e330468783e90185150e18c8cb71c422b7c2a18b5e95bf43142db89868a871e1434882e50a862b7a8b1c2fb165919b631386510efa33cc8b1866c9de30b947784ca3807a01da4e3cca30b42271a8c8d2bd16c145964c389a105f226c27bdd165255625f242acf7b1ea62154819518588ba42e28c0c4c7175d27ce0fa89f2950345cc2fa4955950216dc4aa509da13a426a404c3b51011208e41185f901d60a628bfc64d1cdd25562cf895495032a042d1895894ab295c2618a54a2cf0b9450c513f854e459a53bc06d227d298e52e8a770982298a51ec2e5147945de8608666a2eb00443335173819617928b1c46321713dee8b18f7aa2db19341ba8339189a129a8b3c2a9006d459617e83011311208e411912d84c217e2860d12d0021345e31390c08c4b189c3124cb380ca32ca65bcb81196e030a2a1c43d0a85331642d86669987330c6624d0186ea154c2984cb79a2e32dc1f48d0090470164055882291c3238455e509da13a19ac84051638466089c7af48238c4214c430885531045456631085e5049a035421b803506360044411c34506e91fc63f882eb10452cce326846705521872336c66f166619b2899c51b218600dc08d84849a4b349417182eb12bd34968998960995f2efc1728ad695b3167c4b14a1395b2284c65785a31a492b6663182eb15b216dc4bc5157833a06e48974c17982e0bac6484b339d1a0bec59a8523166545563269124a29f453c5e951538156350a8a8c1370589333e7c486d71fc931fe30d82c6989b282c2794b3185f60bf45984c17982e308461a84c11899305e63f84c50986305a631cc6318b2167c6114cc5998a14b46674f7ba08e21547bd4ba985560cfa560cac105d60b8c5544ac197522b0259ec2fd05f62cf28a7c2e515d92eae5d58ac2904f0bec413514b81fe040430e51498ae61e2a8a3ceb90b6644ca8a2c51b02be12120e2c1c501053a2e0e28e8aa28706c418d5131a262411c1188f7aa283054c0ce50db8c82436a85cc51109152ad61758ff3173d1fc63f682e30fe12ac655b8aad156a2abc5588523217144fe03580d106360b1289ec46b0a0144de17d895e99fb18a467e513385ca2622898c22f04723d7a4abc5ad12ad44a6324858699ff189c3158cfe8fcb00643f2512184b21b5a88fc33907452c9e59385a715ad445e2a685bca22716ac2d685a5138533a622a845319d1440e22a8453187143e627783a6a1ef1e4c74650f589da0f8a873d2050141438e22a845719993c8625e8cc69bcf155c6f34deb8c9237aa3c6c6270f191e068e287810f25297e25e84c314bd18ce15186330d653c0e1ca83da8c73115431c49838b5a260a45fc5930b5a27da31cc62d117d163e31c82a30b1d13ee31884570a5a13ec3384a4d949a3c0a4adc95b05e23c824adc95b145d437631e90db85aa0ff286cc11d09d212127f9c5231fe50d1e21b834723c51b9e03786e6952f2b3c1758c18881b0fa42064a4f949e2a5a525ca4b1561292652482f1155d435e1ac8530a1a7158c865c05f040d432627887cca18343243284f1b8f223c6a232c4650c3942fe358870ca1730d3421e84c10e8f445c0fa47338e8e1ccc0fa4f1b8c62149c78d50ad85ae1f02850c4f11ffd425e2938e76a12301640ce45fb87d213f42fd85bd211317042825087903e158a83ac05f22660dd2838c34d220541be2318feea09717642f84f058c923c1278fc551090d3c161ca858a9c8f11541f484c1069a10f4239840d0cfb19f439a47498e921032063c137018d38b600f803506e92dae310855116d5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19f625a86b50cfa4402557c4b9155d2fae0d6817e838706c48bc417580c2070a08dc175023601da5dac1a90922373a5d2c42f1b8d2e5e21184931b8d2e4e214833707091c0e0d4870296f70ccc1d6847106a92de6070807896a31a4c03b4b3f8e2243b40934b3d82fe140222cc0f508b2126a447c51b111d1e7e17282f30f3d2c7e229849895bf01bc0368acba0a62ade24a905a95632de403c4aafa23a28443bf4a878c96030c30c82ce950b0d9c6074a7797ca0932529c581043d29262118dca944309cc5a8430d83460c32509c51b21b1237e32f88ae91270bac46f48658a2244f2367c27f0d9d216603191b890970f0c02080768dab1b543498075000a084a41fc39509b60f8241ec05d06e9138e2718dfe9047176406b47f58a060c4e18980d68fcb148c88c47c9811e025420d46a99126212a2a1c139095514be09c82ca88cb42dc1de8fb0851b44fc8bf42178c1a183c08641f18aa60d842b141c59a02122208dd18b0d1d030e325858a8033208c00c851b14a6006408d8c0f06c20a3441186210a5e071c14680190236303c1b88817040634dc23283610aa218840e28141018629dc32590c315bd030e0e387f50032146c1468823023a067469b811b102e080c607837106c200dc0bd88270032445408d8c0f0a360a34411811d038a071c1b88817040634dc232819d0366058c2598319049e06242fb913903e2498c10b86a90a86030a354cf7b0d5216dc71046a9967a2dea232c2d9023a192c3f291448237071c3fa828d1046046c2328203003234dc102851b18b914be5b08661231a0ffc008411b8032146c0e388230a5e046c01280d114ee466408e912f08ba451208dc1c7051a006469b88230a360d840f98371218600dc08d819d02064514929821f058914be0e3801905b207140a0851b115d07ce2aa82030a6100a60f9824c80330a344118019102e080c52780190052147414681c71046350c0f8c81706b2188404a885905b2192c3e481b914864b52014c0190aa229a4607828d102e08141ba8339005200bc4bd90ff0406071c41186210d520724126826706b2216454381f118d614ba354c0190aa2303c1468817040a0dd419c8029005e080c0e388230a2e293c1ac86a9227237ec413c5d71d151aa62c586491d7907c616c864b19d60acc2c541938ae626fa00cc019163e0b943544019851a064c00c91530bee38a42f24193851a208c00c81f1032618840e483590a3a13cc6358b3e8cdb0b9456541f18a3a18841358465052a0dbc04187330062199c330814102a2455a0c9c019051a208c0c98203149e006428e8823083a208c0e3828d0032064c310820506be2f841ac851d10b20b648cc8a2103e20244037913e83e3288430d8a868327147414681c710461884134826b08ca2fa414a836f01061ccc0f88a2110b100660e48823051a064c5428019040618842798c6b0cda099c1ac8b3e8cdb498c52740198392208c0e3828d03262a141018205049e062433685630c32182c2a98aaf04ce0d645f08a21224a0c6410b8a13107e2e6401b8865107a00644134a13942629245584a2185b228848cc4aaf8126498c65b466d838e208c1468193150a0814310856114d219b4133835919892a1e16c864d026e057c256466da4c645642fb4193851a093c41181890a2e064c33684f318d63f945428203149e0d647c48ccf0b6e1b02336c193038e145c288828d049e208c0c48a87040a080c5098ab1155e293c1ac8be1156e19b476591548cdb3b5c647866c956f25ec8b683191492085a557c51122e60ffa543c28d10462a163998a5b8aaa14c2524c2eb05c60bf454342179fbe413c7bf82310dad064e0e38a13051a208c10b84650406071c28b8511156229242798c6b149e096c5f0819294a317942f84a4f849a099a524c1c7042e0b64524856286930d246484a498c2e057c76d4a21a4a6031a232c269090e1554126433d8c9a119210bca49038e0b6428b828d1046288401a8021067a1ccc2fc825b17c245b42798c6b0327145c2888189032606e40a282e305d60c6c10b8aef153d288614688231441292e6fe8cfc9493071c28b85111562318a510c375003e0814399c24d04d113e639984f88fcb1f24861434985ca2ed2146c1c714a21f9414684b321a618845108b610692184c5424a21851a071c8378a20942f0b8c50b4a219c42131452549c98b4231ea3f2c1c721a60a343f284b3182e0db47d347e58fca272414684b3023a28e24e4d0e305191f960e3828d0fca3ff460b47e5838e0a3460b89c906e20d8404884b30fca44cc4aac0310cbb06b489743498c2612140e2815102810a361468817181e017c1a48207004e00b452181bc851b18841a481c710460a3432e90e506be3b7c8c8428d8c420d24693895484830a44146824092ab071c78e90d3038e18848bb8a490be91aa66018bbf0b46267a1a4d19b0692071c4aa8c0f06960db4527918514a21aa4176911d0efa33cc8cb82fb05ca448c511852314411aa688e877f0d52459a529c36d083925560e3895514a1293e76f9008949345c48ba46a98d52293c52482f11dfd1aa63548a53156e1aa41728aaf1daa2ab2529cb97173e3b545ca46ff8c9239ba1a4c349038e29422bec09517d50d260e3834914a514be008830522d245021a4c52f038e434c4118955102e41d44438419102e) (ReplayFast.packedGroup 6 0x3c2c7948f371e6209dc21783371e66089603380df04490a1686e8891101a33942b5808f012602441428f151e963de417084650e1a462c5c6818b02a23c8a232c0951f5a0cdc214802f00360e341c3849307520ebc2328fa109d20de2142c63d0ad60254017801b085e12541428601071a0e2c19983a91f360de442384e1099e21da300c091012a3d1c07c871121da21d2142c56b011e0244361870d23160a146808f0d05c203e46d142858d861c4430090ed092a10bc0d3809301223cf407c84f71b320a1418085389a0315ac36191dd085e069c0338085012209dc59f91e501be3d22672c56b012a02447c88f411e563e5459fc1a101f2125459f86c290df006c016820b0126024417d88490fe61eec0fd886e91672004450801b012600b404888390fba082c0fd8f5510df3ce41708f4e8b4f169c0f7886f1dbe1f02437cce51141169e45987c1116a02540498f711f0a169c2dd8f8c8b4f22cc04a8f8501223cfc3e088a10baa22e42d3886310de349c44648b39dbe3402142c09301223cf47948f790d860a146d148378fd222cc11e88369dbf057c3e64d01914234042ea8ce599ca22e2437c095012221bc26c4d01805a46b42c4486f805e006c423850f0fef0dec1ef47af812a02447d18f450fee1ebc4508edf116a340444688470a1e21bc4384ee3819a457a76fc0911e8a025478e486f90d63e647c447af8c7a0ff4047801b012600b443782d304163d5c134808f1e22024c7ba825723261ebc11a8f7c90df15ac69d802d043a3d9400d8edf01263dd4115886f23f621e2437c0931eea07840488f45011e3c4406682570d9221ba3fbceeb1f4e3bfc77185970b2a0334015802d043e1efc7b2820d05aa04ec3db8f2f055e3e3c27890a10fed3b8e00d802d1dc61f3a7d3c8a10b2e1f727ccc02f003621ac1bd83e9108e2232684c02f0036356c1f08d0907bd3e261a98f989e3b1364680888c9dff1f041fe80cf005a19042f282211de33eac2b88f649dd71f5400d802d1dc7087c7b2822b1dbf082c7ab4e4181263dd404a8fa31f5616ec45a8e4111493b6e1be84189dab00d401982aa9bc7146c46f4d9188d2122a68dc26901d602ba5c1c621170533be92e86b8962f0f241e783bd1da22c5c76e4cdf8126023c13387e299b7351c3f14ccd81ea06a40934cc7872212b2646c0e301c23a525eeccdd03f62772539c96d160e07e4511495192a23bac5394b8384c20822570c6210c46334c4eb81fb15c12c5e02f882695f707744ddc26f042525de8c187009273103c1bd47a781be2e4c20387a69153038c425483f8c3e188c63a8ad7022224aa413c6210c461b7a3edc6650a8d129e25986650c3e129c3ed882713d2130c2a389e2904f209c30f8bdd15f5209e25986650c42130c2d6854719dd1f6e30f8623198e3332253c4b319b6209c25384c509861f6c66d86210c3e21844548111120625bc41f859312e122a631088cb0b4a164c467883f119921864b1811111911f6e0e48621137627d443088be894f209c25986210c3e27fc4548959140e16544e28b170fb617fc30284a68fb7187c3ed87dd18aa17e2454c61f0966336c4bb811111a221844e284c1039227e2430c5ff0c0a3642413c4b31272336c2cb85ad0b5e16a441385ff0c3e18145c185f9107e22ac4548b1718aa129e1c884a6907f17c43018de3107e175c0408860970718842ff861f0c0a36444ac4b178bfe181409a84aa90c3180c2ff8605072a12b42c58137026a358a413c61f10c22b5c4318ca11956044449588270be124e62598cdb0c42187c5c184c509822c5c6898111039224e25c1c4b30c4217fc30f8605191a326c253861f0c4212cc2ff8605072a346c2558edb04462e0c10781451ca532362598cdb0986168466f84b30cca188430f8623191a0e542a38c7a991b18843118c8d0392249a66fc6050bfe12cc2534cdb8c4217fc30f86230c0a3b5466f8cdd0b4216dc66d84a699bf17fc30f86230c0a165c2d685af19be364463a4ed58c4217fc30f86230c0a27644ee85ab0b2626d46c889da99b718843118c6f072a336a663c6210c46331c2d689d496f701245bd4ecb892612447714ccf81ca333a75ec64b059d0d1631183448e2b007c38a428d851a00da675d13f19d539be310819a9a130dec26f83769177116c45d478f8c4619843c748038a46200a4a2cca506760042368c45b1289115e22b8d0883ff1b4491485cb0dd207fa714d07d0ae6413a63fc60d18fd2d3662c8ba306022d32705c4311c1537fe06d80789a3f146424144e189c2442268ccd1920ce15bc8354d198ae615c485949599a32347c4ff8a0f0b22281a0fec9ff12ee07f44ac4dfd83ee07e458b4d199a3237f44fe859913f537f62c985a5140934662d085ad0b663462690c0511fd5347e6908d1f0b3a346a690c5970b5234826f5c5af1a3d358e6b180d69b9708e403e4dc7807e01da69bc0f9024d238e93888e297cb2f941254d2789ee3e2a680cfa909ee3e8a0c0c4f5030133f624984c899a300ec03b4a4585ca2912667c273229a28825d4c03500662ea2662c65b0d4124b602885630415248e49689250a46248a65bc1eb043931ee6888cdb0986346a631c435068205da62ec9430bc5174e21985d28d1344043448dda8aaf155c89f9154980710842254781897a1e022abc5570736162a35ac5110e1d)) (q (ReplayFast.packedGroup 6 0xa0e14183871a4618042f184e105e61362270c4e10f39180606680c51a8e178c0ec4387870e178e0478091170d0e1e3d082f3070d133e243892d07c50a0e3fc84cf0ff2071c14145a78f4a0bcc3fc447588a612e423a453986ce3c7a04cc7e9106e026443444e185ea1f8204cc095011e024c04880991fb23f541f4816b106913661788798899f0bcc3d2449786ce29b420a446586ce033c0178c0f02ee0f6a1f9c51906da1f221c6c51309be269a1c3c0850ffe16cc3d8430d861a1f3c2d9889e861b2fb4042cd07010a033c017802b003600b41868dbd041a05da186c0cf005e021414c839f0c7a4432166c27710b10a6631e8e66850b0b8c3f7428385d6210a131c60f0c321612112c3bd07e502161128d0721b6098c04287bb05d61ec2042c2831dbe08e41188023019a033c0628d6304c602540168091050a02141f584d919ae118c28585e505320b34826856f20910b3606280cf14a20a8214cc8b110fa149c44a408584c6008c06680cf018a358c1188285063a02540498091010a406c821904109ee20bc42182f9102102161318023019a033c0628d6304620a144068091063a20ac0308095011e021414c902320423f4c7fd901f08560ef406d849504ee47045c94299901a098c066831d0462008c06780c51ac6025424b90612006417c27b8495077a215c1068872850b033418e809301224114831849720490a0e01180cd019e03146b18263012a00ac04887c111220ff431f8d5f02761794141823120b6400482a901d20a641742b78b3e8507033418e87bb0f6e1f7c3dc87c70f8a0be4731426385a61f2a12bc231047208dc8184225844a436c6834225844a095c06780cd004603146b18dd10b1218f432182830bc1095e3e5822519be098c06782cd053218ec14285e504ae390214cd10902be0ff2131c263019e031400d808305320a8416690c914a10b3640082eb109d0a666a390a1105222e2131c0c5053a336c14c4257819e179401682211de215cc1c64225844a098c12b42b78c1e3802141c83919b63112131c0c50036020c278815b21c1095e45087dd0b5222e445a87dd1142023c049883904ae213c62f82b704c61fac14181f9047a40d215bc0c5011e00b4399829884af20e46a38d04844b133c23282250f5e13847d385730cd20ab4047801b012600b404887c1043e082c7a68f5b1e763c3c0ef8257056e3d8418682cd0d910ade33482b7070e3c9a270c8ab10660b4c27044cf88ca089406684cf115622c441982d30636213417d801b005a087c3ea820b1ec208ac7aa44cf88ca08943d78573099e165c3ee80cd005a0b4c18d821f0fbe1ee44378f60899f033401688a1114620c4169831b10920bec10f8f6088cb08943d7828508ca0e342b988ab0ae60ff469d84ce89c30b8c42644cf909a0b8c419438d805a088406780cd012602447ad8f3b071a178c18f8f6119b6125e1708825100a0bf441d438d805a088404a8f6701260e347b7856f114911962328573113a22ac3e6857309e221742d787d488cb00b41108465101a3c9a232c02d044219a41c3cf6d01223cec0d080951ece0cdc214802f0036125427b85390e9e1d348ee8ec9070a0fb41d483af08060ddc7b14285805a0884066802b050a18ec32288ab027621fc2b98f27092a3db2142c02d0442033418f82851036229445b88350ae60c047b04285901a00b411080cf012617941428387071a15cc40c88b1060220ca1c6cf5b0b763dba1c3cf730b763e5a142c02d044202547c88f311ece34641578818844b03342d38285044a192c18f4225871a0e1c091828505ee169c3d780cd08ca185c258831f044a0b4c18d42258ad6025404780850126024445e888d116a21fc2498497092a3eb478a8f4b1ef210a419b85bb07d206847d9886b0af2356c7b6889904ea08946eb44658b160a142d38ee307fa169c1c688a1117a22343ee85af10c6342444c85231f150e3614282f70b4e02540488847071a0fac44d860d0c2e118c2c58ee307fa22f443f889910e21eac5978800871b0254048850b095e183430b858b1dc634241fe88a10fba16bc4314387850a169c04a809301220e1c79e8f771e523de427b838c870f11942d38285019a0e1c18f8095056e3e121c3c5a7050a0e343d780cd00560e1c1f484cf0276192c15b83fd1169133e300838d819a0c7c04a80910c960adc16080c30c2e0fac1fe888c870f1ebc19b8429050a169c2b580cd0056133c27083ed0e364774914838d070e12341d7813b055a0b046c68f6289c30cdc214856b019a00ac04886010276138436c9275070e0ebc7a184f71f41180619b84290ad60334048848d0d860e32267c7af066e10a414285a70ad6033404884cf0c020ea436183868c0313d414285a70ad61ebc066802f003602441bb86010d871c4c8ad84e1063d180619b84290ad60334015838d091a04ec15b8d5b110a3e2a270c2ad0582363479d84f71ed9133e19b8429019a00bc015801b07da1c6c8ee9229071a0e1c24683a9077204ec1bc82ad0582211c6c68f6b09d22232232c56b0f5e0254047802f003602447928f0b1e6e3cc427b842f034a0cdc23283ed0e361c748ee91a9071a0e1c6da848f07520ebc78b8f351e5a11fc1bc4465812a3cc40478f0b080e3cca142c5a70ad61ebc04a808f010a024c04888b321ba2034672882b050a) (q (ReplayFast.packedGroup 6 0x18847028e2b007e061c012802b25aa107c2f3811702a6076475a84b18a76190c758418781aa08ac07d80fd1c0618847028e2b009600940158031179237842ff860705923a8c10e8e53045207740c3422b8c0e1814389822b028e03cc3108e05009608ac012802b25aa1c6c019801d0bce1d3471f8dad1baa00f425883a90e9e01dc71b868d234e21d472244b1883e18842ff861f0c4618141bc8e330786212c34b86730896113c202853b1c7613cc21a84b08e9b1814025822b004a00ac96a871b083e17fc30f86230bce00fc3a6875f09c217c403b84390d2e12c43398c0b09e51d7e025803f083e01c4019801d0c42188c2f383a90e9e01dc34b86730896100c3fb474d809603cc115802500564b5438d8def0e9a1a348d3874f1dba21d477c474f887217c23a6c04b09c2371a38dc0e302be3ac2115c22b009601c43108e0501e60a4c721803f0e360ab409781631be602f409290ed0d26138411b807a817b0ab405e80b7034e1d7c76382b51cc91c6e30f8e30845717fc30284b3045604c4255422b80960a5414984b30cca093c2a3822a8c87038c1e6844f088f478403b422b8c3e188c63583a90c4238143038605045604340a28e2b036a36e2115ce39031206443608d671ae606d6253812d8c3e188c09681b5096a12f457541b5825a187c38d8ae0825b188430f812d15c212e468981fb13f104b6310861f0c4612d425e8bdc80970a5400e804b01060a4c3108e05004a00ac30185ff0c3e188c2f884470bae035c09686430b1606d41ea83d7072a0b647158ea71d6a394c2af822b13b227fc25c89e48c8717c409685d7006217fc303821d0c861c760ad82c88c8700940158bc8836b17fc30386051d7a0b2c0da85cb82aa0432223c4470062087c1498295009617fc30386430e3a172c09781610595172e1498031043e111c14a804b0c861c742ff860702860b2c0aa874d0ae637647328daf0b96129a3a6cde91dc2370476584a68e3b187c16c8ea90ae6394a321c5f1003a020c0198025005617fc3028642888f0a5400e804b0be2020c0198025005617fc30284470c8710e40bb80d7026a34fa223c04b0c423814223864302c238aa321c6211c0a111c71b804b0bfe187c31186050fb6390c63d8143095a375424984d8888f0a5402586430fb6111a321c01d010618841ec81610296136c7538eb71bc23aa42af849519ed111e018821f0096187c3118143088e3b843218e5a888f111c2ff861f0c46181425684d90b9637646f986438456276c4fb84c3140d172e24a84931e01136667d85ad13cd111e310861f0c4627ec63d822b1cc9012e0258d58815b0bac567404b8c46188402580ad08060074019837909b20a4c14a871d025e34c415680f30bce358421281a9024a1afc339844b088e037c29e8d291aba02ac0a9864280970a4c38e812f1a62018c15686211c0a34e40798031049e353c02585f10abe35840d481250d6e48142e587771a5209746a0808b03be005c1008333045635445298d3c8e3b187c16c8d488e3712e458746438c0e18143218713835e06b4086470da3ae112a321c1d909da1f6a300c6210c460a541b980850c020de401a803306761e248a98121104e199420c825d22a60cc401980350806138431086231b2206143218d2d1aaa34d46b0883f124e13dc2d689b88c87018438680e30c863b646e08e0d1cf238dc046803d01ee077c11b8ab08e1b188c71f8dc9046e1b0e43089b48c87179c071842308961cac8ee921f02de15ac2b9821f1b8e387a300c6230c420dcc00f805f01521cca270c2950752136430084e11da23b741de80851ab1169e310862304d2178c78c44e189c2180426c83a91ab23b4458b85390b4e09a2300c3c909b213846ac45e3806a008465e44e189b20ea414a808300a63b4426c83c51dea058475844d987820ea426c8d8909c214e41e78d4e8a73016441344e1876a0f3c6a844d987521994310862309c20dcc26c841904d20cec29c83788b4f209c29cc01f049913861e783cb1a9e3b4c0b08ea689b31994310862306e6017c20c833b06f1133e0098384861b0c34118822b1ea50c3681982371ebd0a0e17d82fd1669095e186825705060c3412b8f5088cb0bf48b143f396de2f4c17c8c36870f2f7c5ba82f918850c3611a823704563d72141c22f1e99033e17782e311fd02fe2fc809981de02160298082805f0f0485a4023803e00d41bc401b8036301c00d82e305ca1fca00dccdb010a0c343f184d9070e026405f82830036303c2a880cf019a008c06283d307e600bc6b142858bc237ea00dcd3b181e154431080cf08ca006c017c4cf1bf5006e3108551181e34ec23284f5012a00bc015801b01220f541ca846d09c2060c14282bf16d513863258551019e161c267cd4d0bc11196066802b003600b4686821d07e60f541ca813b05090fce067858b0b12190c2f0428582c62a3c0904283810a20743ec85a1114d02660168099070e13642738367050611941f184cf181e055430c8d0f0f9502661428099010a16cc00d802d040e207429c87be81330a141f980bf10be0d9c7fb80990f511366062808f01260a841334387810a0a1442f85b30f7d0a1604285b70b621f62141c4e713c2119205fc283070e06640e380bf1a160a143f940bf812a339c6a58c5f017e22ba1c3c2830056006c09088470b4d) (ReplayFast.packedGroup 6 0x76c0f0824f04963ef237bc001001e1da2376c08d08424baa374c4031d9d1b1603e8f088d4724ec7da45a797d23ef229cc5390b4e1a8c51045a78b4e1a8e11c86059e1217d60ad8fc08b4f14e413985ed01ca202a29cc56f076a09cc2f680e508461ba437286ed23ba1a8c339838b0ba2113c2938fce89c3208c2fa42ed83160b9c1768a928963277c17d898e894f2d3460282f9171511365c28c5305f22ff2204c40916960c045d0440985fa0bec59b43ef969a0bf417d8b38859b128424f861c83bf2d241808b9e836b04d40b141978c9a12aa0c5c2eb05e20b9451a416982d23fd42048fca82d3102c2028fc8825b038c37b874c802f005c090812d02a2057c0a28d2d1aba34c425384911ac104b600b8d490243056c090815d1d6904860a78db9094e050c6f084911d6d046e1998b64811f10e404740bd8c420a1a047ca530b0200d40bb404b82aa0b2a00bc04b0cca057c2a38016804f022c16640178096187c149814502be054416c82ad023609740138295049e005c6e68db31b4a04b40ef808f031206446d485650d8a1af4170915b1b760ad43b68dae811f085471c819f036236a40948dbb0d6e47e436440178096187c149814502be0b64156811b04ba009c01f8061052a093c0da8e811be6022c0ef80f5017a049435b91f9002e023c10a8e390362385c3648ec6811f0cc43108623014a02ac1bd8ed306660cd47708ecf1dd9012e311804b023605cc12e808f004e0a54149824f1ce2077c6dc8121031206440e481b91c0606d407b8eb5028e062c75186c902d21cda0c5c5ff0c0e0c5c18d82cb0ec64aea090c11b011e009c01f82950526179c0908147060e06bc75a841f09620762090c6230096046c0b9825d1ce2023c01382950526179c0904187803e02ba090cdb91bc201c40b181df011601841278eb10e3604840ec8e39033e06c47018eb71d46109413b917d0d910486030853b1d6e10940c3868d0e4e0484201844c830f3adc0d480f50116469c3528dcf10ea09dc13a827915be3aa47518ebb08722f220b9c1970e11048631086231b8e212c1d483731d4d046e013803f052a0a4c270812101c601dc34691a702e6360c0af81511ace366c253812d0392187c16c82ad028a046c6b585651add05ce09080e309c2009c01f80770d1e4814025824f102a1b043bb8403080e061c149829509c2093c360802703160544270824f0d82062409080e3102a101c2018027007e01dc34792050eee012c33286051b7e05cc6e2418b8312062c0af811b1c2e129c3ed812c8237046c71c4187831219943028ea71d5a05ce19d817282431384013804b0c460a4c127818707de0484010805d0b4e036c40a84030cca18140b985388d8726ac2f1c2eb12dd169e3108d8b046e157c4d5852985de232a1f7c1890d82365a0c3cdc909c20a54149824f1b2e1b040c4818b1c2638e4758811b8cca057c2a340a9a31e1a34954402789c20fbc07180a90236096c2f185e70b4e14a40138d8b10961a5c339844b084a3672013c5a70be202a408d862100be082c0f18d7707de1994311825b0bc60dec20c802701c6317c14a8437060e061c5e482311ad6067c2c68d868a53188431184030a52180602f837a8a53100c07180610bce362c202884b1b261a3434b86730c02460c6bd808b1b423b3c21382791b3a363c22786a5066614a41c24601886e0fea2d3c3ef0152046c12d85e300e2012c31182950526093c2d3860108161b040c489171b7e062c7048e3921ea1b0a300c0e31029169e07186210c46017c3ce43ef8152046c12d85e30c42188c12783ef0b4e017c1d4837b0806365c2ecc0db10290fbe27080a91b2e093c06d88150152365c20180a90236096c2f1804b049e0fbc29ccee908123b421f7c6650c0a05cc0c486c082e70fec1ff80d51679046e71f80a91ae600ec27080db052601dc34b8673049e1b040c488150806188431182950bce101c2058e3b1c660cec08d837b1c6e01742118dad089e062c29d8e391bf1046e0548d730076179c30083d31c863914212853d0c8502a613087a5023602a41d483c30a7238ca054c11b0f4a1e84130825d1c46022c14a80a9031206440cb8df91b5a00f407b806f011e01842f8843900ee21ec1838bc91c8a1a340cf8dd51c5e10948d380b50d4a05cc17f81248153046c03787a50f42098412e8e230116018402586230bce1c246d6803d0bb2007c05480591c660fbc21c8a5310f6391470f8077033e109413a91b287df388c7248ecf084e38ec19a83ee8bb30a5405787a50f42098402585e70f521094722411b8f4a1e8413080710096188c14a85e71c6e0edc08d83df0bb21b0c6d6870980aa0482361c6210c4620fc49385ad0d8517661308e370bce0a5402587a10f4a17c408d8e33066601041db842304ba388c0478061031206440cb8df91b5a03dc03b876b0d1e38bc38481b10386387c2ec92ba82370edc211826100b21d3c71d87a9105a06240c881971bf236b472280f7007a13dc0d2811a8f53188c20180ab089604843958dad243e328a3a7c0590c42188c3a743ef880a1d342dd87291d920fba3d2c2611c7d1e8613080e31c7d1e763e188148f3308c403e475f80ba04823a7c33b12711d362028c028e2719ac634422b92e20b944cc41878c420a5496a8db1011e32c2025c22b02a208ac0258293052a)))) (q (q (ReplayFast.packedGroup 6 0xfac7e491b71fa1068e0b78fbb05163abc7de841f00ca040c7db8089001a03cc0d18fd1086e3f3c7e481a5047e46a416f8da28347107c0818fb7001a15d43d08149834a3f3a082c1031f6e03cc0188149058646a4082843708c63f3a082c2c32352052414581031f6e05bc7dd8107020a00ac0188d691ace0c7c2b585771f8e129410c81a3001a03cc01982e10f4205e421484f523c63f22252c07b045e08c47df87c91e110c7e01981490516040c7db8089001a068c0b78fbb00ca0c7c924927b01e600c41268fbd03c21dac17a86c888c73f246d182e1043110b68f183fb0a1e140218fcfcf085e10ac7e38fc91c3601c2161c28b02063edc0d1816f1f760194044800d0f8608fa0a4c149051714ac7e54219849a3ef20a4cfd102de3eec2b881031f6e068c0b78fbb00ca0034018824d1f7a078417082190d923f0412781491e121c6c3d0822910ce3ee210cc089001a03cc37091f9235249a40bc8431085a13d47e390fd1f9105be3d780b281a315ec2c1861c801b05bc018821d02de00347e8827f01a104ae161812a801b05bc0798031043210e421b8fcb1f8e3f3c7e4828b04420ab43ce800d1f6a125438182c3a1de2e4a006c03102de0a2c1108d691ace041c16182c11f8629dc006428b8432176c2b584371f923f3c21c8fc702de03cc018807b049a3ef413b8fc3063e385415682758f163ed210cc16f004a00ac018807b01ae09347de82771f86087c14587ca82df3eec13a8eaf1f7905362b8827d0462084c36c86730cf20532054c64b0436161a016c5590b8200d4018807b1ad2359c0168fb5027612941ce8649072a07b4834402d884e14ac2b580351ad2359c0318129005a3eec0f585831b4e3ef404582790bd2492435286590e4e17342dd8fc9086a43f41fd846308061ea4225402d825214ac0ed802d00f609f40b7808b011a3ef47e481e5086a3ee43e48f09045202a4109416f84fa018c213852b03b601ec8f2922904320abc7e087411f8504a60d48fce801b09dc7de4007834e018c29580070d9a1a3490f9183234e04a4092848d001a004c35e8fd1011e3f1c211816f0f8e15ac2d346cd8a560f3c03b4007834e018c2958001000e000c01f81251f721afc62d8be124ea15ac0b78fc70b023f4435ec42704fe47922b2c22d16f109460458251240501ee7e587c100f503e6339844880f73f2c295807b1f76067c0d781ad036203e47da452b81c6181212dc3ab0e6103e67e18fb716fa09ec157852a81a70384302407b835e17d403d40d18f563f0a03dcfb500f63c22066c3cf01c610940ba407b83623f0c7e781ad1f6e096c066821f043a01ec2b582ad1fa21594219827f0d7a03e4069865901c21b32066c1b11f8606b47db825b01aa034406681eb1f7a0b8474581bf118a0bbc4c4425b8bea3c240cf8d691ace08dc11c8fcf1f723f047df913905720ad415982ad05763ed47e181ad17aa3edc5be825b0aca3ef435b86bd05c2462c0698da302f2367c7e484f5068e3f4203dca531f8e01ec3674389a1de04a203dc21d02663ed477b821d02663ed4156821f0ad6067c09486bf21da49d4349876d1e120ef403d800707111b3e10f8a531f8e0874156856b033e3f341dc81331f6a124c09486bf24ea1cdc1c546cd8d9e3efa2e8c495071514ae0448858832b32dc0458fbc81f303e4044819f0329064e36686a5000a2d9a0a6c27d0462107c21a85d11f9e3f2c7e483cf01c61bb4295844e80e310e40bb402781e23efa00ac2ad00e2019c21180e3004e1a3490f9183231e1f540a68fb5002a3eec15a8be91f861f8c7de4015877a08c42b98014829b01c4013868d23061f541de837f057205347dd83e10462064a013c3b701c6372c03e8dc71f7e08c47dc8fbb03c644e415c80271f691f562118f090ad60edc1c587d51e120edc2b58423071605347e6848f1f9d009e07183b5003601b421182ad056a0aec159821f1f8615ac0d387871f8a009c7dc8dc70d1a460c8d3816f00260492013c1a71ad2359c3df805f040e03cc12d80271f791f8e0d387c68fc303c418347df80da0afc30e833f020e430c23647dd8872177a3edc3a907920e8419c8fc48e33003400787188fb33ed41608fc285170a2c0768f08851716047e380d9007e0ef411b80790d2a03c43758fbf04da094414585ef1f951f5677b8fb48f9f458403c47b7891a12543db41b383523ed40a181b31e110c8e8c187ab0a120c8c7e3856b077a0e2a3e5cfc124c23ee23e4c06901de035a3e3c08b04ee47923e2c1451f811f0e7e587c1884a3f3a3dfc33f16e11eee7e082b91f691da62f7874c83671e740338fbf01ca08cc01f80790d1a460c8c787bb1f7609bc0ee876904223f4415684371f9e3f245e78b93035206942468fb503663eda3ddc79d1f7e0394119803f00f21a54375868d23061eec2b587bf1fa210dc7e78fc9172612542478fb5028e3f323dfcfbf0466039413985ed17d20a2c1288fbc8f77059c7e484370a723f423dcc0ed17223c243ce8233007e1ec23dbc13b1f691ec607180788f3b0edc1d9879d1e111ebe15c8fc08f530ea41da87a88f570ad47e047a987063f1a3d2c3d501091e8604588808f3b3f343b6c1611f811da6072827d045a0edc705473788463f2a38dc4271f951c2e2f58571045e092c045800f1f7a1c2c127915c849709bc03286cd2406) (ReplayFast.packedGroup 6 0x4b47de809300c63f1402083c3020605d2031c12d1f7a024c3e180d11f8e01bc00a802d1f7609bc2fa8f0901a6018403d833900c64794081c08d1f9210d406b4063825a3ef404980d11f8e01bc03d80d700c603447e384351f92023408183a30ad60412081c5f51e12018400a80d3005a3eec13780d11f8e10d47e4822d1f9e2f3c3728fcb08723f442f6828f064201ec24681031f860524334831a8293123400a802d1f7609bc06985f51e1201843e180d11f8e10d47e4808d0d5a19dc1168fcb08723f442f69203049e3f3c0968fbd1ad2359c29b8fcd093e12845f24103802a00b47dd826f01a617d478480610f8603447e384351f92023435686771f9e3f2c21c8fd10cd614dc0818fc0825b3f2c3e180d11f8e00540168fbb04de17d4784822d01a6018403d808b03c21e845f191e50ad649ec32c921f02563f1419c806306fa36dc7e48fd10b7617b466782470b9e0c8417d86f91f85018e2fa8f09002a00b47dd83a900c504ae02083c30f6104163e18015005a3eec13785f51e1208b40698061032503460688fca8207057c7e640d1802a00b47dd826f0bea3c2411680d3076e108c2b98684805b00b47e540b381a23f02016c06d002a0a042fa8f0900f6006c11c83cf01ae04b40818fc70a723f44082843704423f3c7e482ad01661eec24a812b1726000c93a8697005904b62fa8f09079e00542f78239050204b47e38581072617dc4e1412d8ad617d478483cf002a034c29c8fd1086e3f240b392750d2e372a00ac0151f7d03460a281a91f69019665b913904d100b61db87b0804b08a40ee803f0f62080432a8694802b17d478480150ad6019400a801b00f615c42b98fd10dce3f1a00ac5f51e1200b40368fbb04621f440168015004901ae01f87ce802b192c037806d056e01ac1658fc70bea3c2400a8fca804b3f04016802500f60c9c18e8d75054100962fa8f0900da3eec118806b05163f0c13d8024805b006c2fa8f09001a01ec6b48d6702de00b4118823702923eec7dc8fc1257644e40f182bb24c2107c159828b0f7e3f141e480d10f0e3f1a068cfc51f863f4421a83931f9e141c20b81690e2500b60b78fd1003601ec0168fbb029a035a016c17702de3f4400d807b257600b47e382631f9617d478483bd003600346b48d670a56068c7dc913903c6192c3df8fc5020e010493a86970f6100b620f800d086a0e641c98fcb1f9e3f24068803921d6086c01640d1811a17d4784807b1f960f3c2f4852b00c235a46b387b1025a1a5434b921f1f8a195c33985b9089e112c2ae853d08060dcc7e6847b01a2051c7da81a90d7a3f0c19582bd062d05de2fa8f0902ee01960328fba834b07b410f41a38bea3c241de803f083e003403d80790d1a460c7e7838b0ba21eec3db417782de3f442fa8f0900f609f40a68db11f7a0a2c43c918f0d1a068c7e3843102ed068e2fa8f090fb617d4362414d84fa17d4784841f051605dc7e38fcb0bd205340f08fbd24c607747dc4177877a1a120b7c01b0bea3c2403d8fcb01ae14ac1e78439086e3f1c7e4816724ea1a5c0bb81490f5a00fc7dc8be102de3eea0a4c5f51e1208c411b81491f7505de00d8fcb0bea3c2421b8fc908723f1c0b392750d2e3f3c1e7852b02de3eec2bf80770bea3c240068d691ace000c020803f1f8a3ee489c81e30f7e0ab415f827482df17d43cc8f0882932f847dc4127886e1f22083c42307561bca082c2811f9e019c295841f03c607ac7dc8fbd04da06cc2f7825082073efc2f780d3087210d47e88fc9043e078c0f58fb91f7a08d412140b3835206ac3ec406584463f2c003cfc1055a0ae415a8fb5000e3f0a031c22d01a61b8a012cfb5034e1a8a006c0251f8e1cdc7e780651f6a06a40128fc7092a0034079828b16ee00c40458218804b01947da812901663eec0328fb502060abc7e182ad00f63f0401287411f7d00960328fb5004a3c243e180630ad60034079803301a608b408284390daa43b4093848d073e0ea437b92ea820b034c3e1870b1fa102ce08182ad016500ae10e8fba804b04140318025005601ec1c9808101ad04160328033003a020c065839f21e2119c3b684aa80c73f2c7e7852b00ca3ed40d484250c0a00cc03183a1075205dc24680651f6a0034079812716ee43b40008b5080c701947da800d01e6107c21a8fcf1f923f2c0d4808d0a562ddc7e5852b00ca3ed4031841f1f9e06a400684351f920234352868d0066123424883a31f9a0f4c1eb8fc510963c22081c1031f9e01947da841f03523f2c29580f3001a10d47e4808d10b1040e7e58fcf0a5600cc08183a10ad60e7c233848d00ca3ed400680f31ad2359c0d48425242e022438c8fb71f76042406841038752041487686930bea3c240818fbf01a6372a082c0651f6a04a40328fb501e60492081c025005601ec62a406582063edc0a4802b004a01ec0d180d7172201947e887e11f7e17b4213823f01b205bc7dd81031f6e022412580651fa205bc2b88fba80cb08fc015802500f6068c06b80d9020a3f0c0b78fbb00ca040c7db8089020e003401980311f9e06942168fc908562f3c92486e522b609347de87a10ace15ac15685df062e179c1909107051e3efa11fc02b034605bc2528fba834704147e1816f1f76068c1178fbf0e7e3f020d1ceaf1f7a040c7db810703463f1c21a84391f9e)) (q (ReplayFast.packedGroup 6 0x475c04f433d86022e9a146c33d051916ee2dd8495092242922ddd0a7092642aa164cc0105ca2c72034c06903c60b245f045b982321112234c6610c3a11ac234803685930144105855112590a1e873872880d3078c10f806900360a1c1b282c90f060144040913907aa16ec2dc8bc70362071c2ed831a8b7301a400d8287227201441ae913f0b72192c38e45d195f22abc59442c9a2720a1c03481e3003602042dc864b00a20f542dd835d227e081c0ad82c9178e176c0e18a4e8b9f12e426189e28b77078c6fd820a8b73006c0f1805100d20874105812f103d04060808b6b04150a1e0288286853f03c4195829e8b4f245c3af848685ab0b543208d328827104c416458d80ae082a2c1c2e905ca23d22bfc079064e00f4000457b81ca0f043b4408981121b722bbc491034115d6588852d15e1159e29185211901156686290c71d1914e629c88d10b26233229cc5970b5a24fa262c4c50986295a29bcafd09722bb2250c4a103e6207a295c48f09224042284c60f0c32161a283c465178113fe0768170895f12bc56885b712e112ee49485a1119112be2d08ad8894312842b144a5894a16b42db8c18894b3da44d544a1839a0814244449f83e6421a245caab122604445e94463a1fe1d7a22bc0db0e45113673a8b26886330bc2e48c30885b2fdc1718c5084ef09ec13b903e8813102422644299c7a0b94179890e883742ec85e8fe71f62101c2ec412d825a12ba1fbc62d0c4e2dd208fc521087a01ba08cc119023e00da1ccc12f19d50e2e21785d0869f18c4779431780620c5a128c3cf04a10d0e273824a8173180c05c425b8846096a12ec25d20590cbe2c087dc824f025409342ed849e0bb2120d18904810ca606d8cd0864f00ec6ff432389a222ea190c48f17490c4e3278312818b063c062431f8c8a1d8a18bc01d17310c4e3138a4a85bf16ac76242c398ee322c2938c8285770e0c20c42b981d220b213ec0e91bbd098e02d911a8343068469b400d84c20032128c03f046e1ec208dc3af0235091e0d5866b1a5d090e2eb83931dcd08fe3ad908c8173182c30c861101710866228861714dd0656928819504862c8a0cac27d15ee0654592823f1616149c10c8b2104a2098a0cac23f161609f457b824715ba06542908b01057224320cac23f1616086459084410576090c591863b04fa2bdc29f8759248206545358ae709e241c456942bb84862c8c31d8eaa8573197c12186b51645091e1218b230c3e197c12390cf11e109f613e82438432090a153c21f17c2296a14bc2970bf10a3e8828dda8517197c1a2427d9c1e2c8a13ac63d1ba244e440b427187c61bec1f04263a1422b4a128c23f1616110c16b82510f2a425c4488b1a84a308fc58584bb0da5092e08f8369088908664458218848f0ba45524243964216cc4b9423f847e075455e423f8642072448d42198d0628a2100c11108f107fe28783f706be106a084c10917d5011611381dd04b2037402281fe83db192425641eb86ca158a0f0c867122d06ce76a8342834b069416541a38632420a0cac63b1c31064e1728a46808f011c1aa8cc501390616172899c82ef0b944cb4175977a0b9456a416f8c320aa4153908682d30c4c3aa416786ca1222096c48b030904a6094812d139d05361a1839e82932b3c5628353158d04b61a78129069a26f2094c9b3069d041620e850f23c6105a081c3170a05034e17c8301184503462158b8e818b03f40c2405580aa02ba05cc343074502ce5988b4481630acc10d9261128a45fc3df4093872a3742039c2ef00e501ee306861b059101d6149832e80df0fa43a4845680db01b4059402d8c162502015c6a70229009e2d689e2802b0b9c54f400f8c32182c163400d81d6015c05890cf1811001e2078fdc800b078c5f082092196303a001c41721fa143c20e4001800200540788fbf04e23f0c1368fbd04e63f441378fbb01821f147da85f51e12000c7e380050d1a3bdc1914005802a03c47df80031f8e00041388fc304de3eec3dc87ca800700041388fc304da3ef41398fd104de3eec3d5850880031f0c00080051f76000c3d58006800700b40028fbb001a1f147da801501b217d47848061236a000c01f88591f720ab489c400d801a01ec6b48d67011a02247e48fb7225e13fc3334005800200141948fc0800b003c00087c51f6a009c094806f1f7e003c3e28fb5002a036406585f51e12018435291e5236a32cc3469229000a123403e821307520e042b583a51f8d009e3e28fb5002a03642fa8f09011202e47db88ad0fcd003e00a80cb018a1292000c0150002009a003c5f51e1244e411b8fb88003001c2fa8f09000208cc116802b1f72078c7dd4001802a03642fa8f090f8a3ed47e181a7000216347dd4001800e17d47848001007e44e47dc40018f8a3ed47e181a70bea3c24030801501b246d40038fc30f8a3ed40458001001e3ef40498fb903ca00ac03a868d231e034489c8fba81a30abc108402b8bea3c24116802a80eb005406c85f500ea3c22049c0070f8a3ed47e185f51e1208cc0498fbb055e1ed2049c195000f024c7dd80071f9502ce0f187be800f17d40038f0881271f147da8fc3034e005406c85f51b0a3c22037c0f10029018e25e84c31851005600a802d81663f3a00acfcb0f8603447e3806f002a00b47dd826f0bea3c2411680d300f6) (q (ReplayFast.packedGroup 6 0xf7c02f8268893b006c37144998cfe35d438186d9017617c42e0876488b32abc480411b8e3a049422c811b08eb149c48344598a0e241a092c8930e6d046e328877d0e721dfc920890108ea114c88084590932126c09290ef02350ade01380bb94861d22051c67f0e0635d42c48749014619fc38186d905ee009c5d58ed71a2d028e381864b0036028c03f876b01760b1a051c7030c96028c15b8ddd07c1028e3b486610cfe35d438185890e921b6401380a30c36181c28485c10e36444433f8d750e0616243a48ecf21722eac38186d9004e127448340a38c96028c163476b856e0e3c35947698cfe1c0c36c85890e9217c42e08d750ecb2eac01386250bea0b9455a4027804e1d6c2d68f2119a51d6e4ea84bd13ad1d661768678804f3b9425c84c3004d1d2600d81d30382035a38dc71b0e6e345c17d8bd70b5a26423a0cd1717551c76313871c8e4723f4391473f85d625a239bc9a50b5a30f2398c9b10b5a314a391c9610b5a2ae238ec62b0e3733e42d689ea8e33004415a81408e2709942c682668e1726dc25c89b48e07129417182eb0e05100617782eb019e16dc46040ad8b5a16dc056426384c61002381ca950b562a822c4c5d70726162224ed11d0efa1ce467986270f020d3c29382f70b8214242c4837f1d7a048c24e46f9919e0ba44ce467f8cfe193c48185ad0b4a061237bc1d30dd91b661ca8e908cff19fc5fc8b148cff16cc327899705ca240a061c64b0b0e030c336c3930bc1141e29384bd0c490c8e1ca832288bf3144226c2ef126d0d2665782a58692238c17482a50693388422686f70692141c259811d111e117c309876e8a0f141c88e877d19e61be436c83010cfe1f943c7866c8df32cb43c78b55223a1df46798b5310060b9c2e0888914650d2637b8349089a388432e85070db20c0468b85c105ce0b944448a1a8db31b645db46f7839e3882283c14924ad119616185230a5a31e2226c71305ca113456740d388ca2d0423280d31729119628382f908ca2d7211ec4bd04791a962d08c948cbb2a2c1728b2c8293052470e446185ca262a22fc51b14721214241846108be197435241498cbe0d140a446a58d4a0dda366c1030362140a075c26504d203ac1504169863e05a2147c925051e24821c5c6cd071518163668604851b1b3414644698d9a11a22dcc6cd0b71098e366826282331b3408c44a18d9a12821ccc6cd0731127e366849e82df1b340b740b18d9a02c2379c6cd1bcd155e366855682d31b340b446ed8d9a2f1a270c6cd09c11b963668b5e839b1b340e646e38d9a3a2a2bec6cd0af91b763668d6c8d671b3489f46458d9a24f2314c6cd103d16fe3668bc88b7b1b3496a44558d9a21ea0dec6cd0379035e36680d6806f1b3401b43118d9a430a11ec521051d033e067891505e62ab20a4c645047a052428886f882930c4422a81490c5216fc2de41498292191622a831082931b347108629047a05243228c57063e072c3fa4149847a388418881cf18d613cc288837321e63b4c17281488b7b16f4188467f85ca2b32314c629215a12b2314c4ad062208f430f865f05c60ba46e9891486231c2c5db86d9177d08f62b6823d062216fc22a823d06220a942dfc65f219e005c3629187110515b62b685bd85ce0b9450d456d946e0bc454a4311895a187c11e865f219e0c4422ac2e51d850c4632f861f219e0a9647f82f3152908f611e90ad0de61bb411e8a97054a1bdc38e8c1c854b2ecc38e8bba847b1b8c36e87030dca35d411e82a51912164c64342a5847a0a9463a859318e10a9622a8569194e32842a685bd0b8215b4188888916b629741528e4d1a0516f62a683e9222e1d946a68b5b054a18dc35945698b5a164c4df423d990a31bc64b823d192a175438d423d87d2115464d854f0c5216f42e0831116ae0a942b4867f0b7e08f438c45bd87d216f43b28d4d0d660a945ab471b85ce1c664448a588dcb1c0c36e86e51aea0b8c610859318351b9637287038dba2edc5df85931aea2ee236ec6e30e3219b425686dd0e361c7438187188e3b0fa41a987cd096607d439a867f2112445a38dc71905ca065236ec6dd0e332edc5de85a913151c4e5db8bbd0b4a2efa385d0ad1c411c0e1728ac68df3197c38746f38de62eb237bc2e318291bb63768bae8d0b1a145db46f385c63042376c2e318251b961718c188dc72eb41728ac48dc32edc36ec2e5159d1b662d6898a8dab1b3405586c5052a14740ce860522a60fd44aa87328da70ccc1aa46cf844e34f2366c6d30d9a1b3a369c1c70fe11b3e3cf879a8d9b0ba417987ec8d93147c3334573a0ca15cc85445bb8b764052362c0ab04d502de05b80768d1312e434446b58a26151a356c5bb20251a9602e90908d47236c4768a248c1f186430786150c36369c2c5468585ce2962341c55503c614c233cca5f14ca12e45304677880e1ae2335cd710631195e02780828cab254453946058122392a2facaef0aea2bfa2efc5df1fc603947ed45df81ba037c83c44ad895a444c6f88c990b6e27f2256c4ad195637ac50744ad9bda37c42d489c489570bcc46b43af88ce12aa017c3af005d014602881e300d20d641038d89149d0e2e15f813708d21f7a1c4c1a9092a0e241c5428d8c9a12b440986130c360a32164c5a10591176e4e98cbf0b5232e21fbc62b07ed027e21084070892) (ReplayFast.packedGroup 6 0x2bf2129d11d0c4a1dfc5068cc283c3247c1798ac280af094c16d83890611000e0f5860b0c22185c1b281671cfa188402b83e307b6348400182610bee10e42f2405783d6154c0b38e7d0036136c02b81ad02c239440d2c0710be1015e26d81eb0aaa154c73e8365025e052c01b8e5100ae318c20b411f8c9a150a007c5630e5a14c2002c005001e193c166807e81630bcc466400f801e001403f888b016206941a1836f0696078451c811f0ad90786327807f0032001400781a5027a07821b7c1f10036158c30b85550b710d0e445836f226a079c1a1872d0ac50d0e168860b0aaa0d0a1b7c2d10a62296c30c860b06870d0c10a41e185a2222c31081e1035a158c298848b03ce120453880e6835b18640d641e185a2222c0f08489038a118c029816283c3078424541a580fe001444580b10c9e13cc0a381a4823f16dc2cf82bd1406279c4f6811f13a10b864cc82e911990b7600d84890a620dc40e641a585a218840d281e701ce182430588970ac5069631084890a6211ec30886190c160692058c2d103d218640584215843e0b1a0d6c60b01cd043e244835f0c8902c60f38530801f193c03f8019001e0dbc1c5847905a20d7c00d80b1025e0b7401b40b18c9e01fc00c800501620b84007836f071611e4124801b06be1acc6358be1021e183416782f70362345c10a85f2821f0e2c168864f00fe006400280b105c2003c1b7810f00360d7c359849d03e606b401b449d97aa17e223cc38b05a2006c03f800f06be0dbc359864f01620b8400280190a62191430b812f021e06b608681ad1c720854540410f8c9e31ac124911d0efe490488f834b09e6043c0aa884508f226d42d08c708717006c03f800f06be0dbc35980050162447c32782e109e60064280838b0a0604bc01b82030d06127432784f3221644c442289b7136a23244a689628a07006c359850109160b840f081f3043e450c16245018c42006c29886450c2e1844305812f03490e2e1c5849d86b217e21c5c64f00fe0064007836f06be222c05882e109e60784245820710ce0014124911f18d61884182849d0c1a211484f838b08c91276874911108d9122e27f816281cf0a9c165400f800a02c403f85630172154c30586190c22185c32782e118d613cc00c86210036003c0e6812f0916020c07380cb0209122e0d282d10d52033a007c00500fe12243278019040a003c469438b8a1e1dec280400f8912158c1688be1001e0d0e19585f885c3006c0f8836d101e158c2aa811885bb080c46940b1800a01fc32780b1059b006406785b70b3e127446642c185e62b3215ec5b70b3e27da124d181138d02c6058836f06be0b4400d86b303d30a9c8aa40b185a212242b181e90c32343a002c64f00fe0064607881701620014085c05f0aa2192c00d810b03e23fbc359821b024a00dc18881191c220922085c05f0aa2192c310801b1c5a0dd44bd84f318d60ce46e88051060a2dac365838b0566058a002c64f00fe001400c810b03b3032c06a81d8821701fc607881700be0d7c00d864b0aa202c47f7821b006e1acc327836d18d613cc028830516d6042c310914b08d21f7c0b182b500320e7c6fd85c1049a21140f690771ff240bc855862505c2122a0f6c5f505e6248a058c6d1026e193c03f80b1181e205c02f837512f60e6c62681ec8163006c607881700be0d7c35986210aa2192c1a18005228601d2047c663257a0c6c2fc841904c245ba036c5510c96188400d8b33059a01b46e84075826e192c4a780b1059d0016607881700be1544325856b055a006c002850300ea07c47f786b3043601440478125006e3f74521894505ba03cc184839f05820b6c3c5825280eb140c607881700be192c1ba897b09e631ac19c8dd100a20c145b582bd056601d40f34503981e205c02f85510c960d7c7f7821b1b55001640b82d10c96006c607805f0aae222c00243158c8e0c54281454185c60bac55045398a72149c2a0453985c62f62294c50b0ccd13662f885f9002e4062226c4d909321134294439980360e62226c5a1089914264d6850785d625c21ccc5bd0bf101fe1cc807f085b141c36185a10859141e2c985ad0455136632785930b5a14e424ec2ef13591176261845d18f5126e2c985ad117e130c4ed449998a216844d5445d8b4227621b4c36908b90b7e16f89f488eb27942d08cf6873301fc33f888b0731117650085a11a390e6612085ad0b4229e458943698b2616b4504435b8c9e164c26c42df8b42344215bc2df0ad20b7c35289bc83a30adc351407f80fe06fc33f807f1486006c0e880d68687175c1ce85848647006c06b42b78b5a090612082e505e22522120c95f05ce251a0d3c9a105ca25e2047c6230cc2117430e407f80fe06c4047411b90b60902047c67f00fe02066ba831a80ff1c0c03f84e70cfe0c8c00d811b0bae020409981a71d9a0f6c543835b128a086c2bc8124810319fc381807f0646046c2eb84e70c46006c06b808107c20f8c1c7808f034e0da44a28399028a31fa0d3c38f011e3af430d83430d65049631183110dc9046e2f8867e80d301a41ef40a594221e42051c8930e4501fe33f8d750e061b6438e82b7017619443be8739055a01fc4808bab024a046c22984750f1a069c24d407f8146499424c87030c9619fc00d8865093a175c1c985f70b0a3e0c379807f014a))))) (q (q (q (ReplayFast.packedGroup 6 0x345c09c82eb12f216cc59441399886311c11e8c4e823f199c0e3851e821b205c03f410b8aa2121c32580511ba2039e336858680db303c03f40698aa2192c00d83951ba2086c0348e690c5101a60348486801f01fc2a8864b003604cc0f985310ac6003c03681f106da3fbc07380510cc20ffc38c406d8c9e003c2798c6b026601fc2a88531040a158c325862100da0d7c19c810b1ba201441828767023e0664457406d8c9e003c2798c6b00fe154409985630a620814001902b03e6192c310801b1fde00dc1ba86b300a211a41c5830505a21b9486881d9029a21140f682f3051d003e099807f0aa214c410281f30006006c007845b03e200dc09c81970c4215442988205003607c422d86e50dba158c1b683ff002207cc01b81390d66192c23f810d13e206c41ce843b0bc2075c2c3400f826601fc2a88531040a158c0f980030c42006c09b800f09660a341cd839d006e1acc03a806d0201003e09b813300fe154429882050ac607cc32580030c42006c007828d07360e7401b86b300ea0e2c036c2b50bc244a2007c15f026e04cc03f85510a6208142b1864b0006193c00d855700da184c30a86610cc627bc89690fd065e075c130839b0832003a036c07f0aa204cc298801b040a158c0f98621166601b401b861b0672282a092c9a30b66307a08fc2b3057e058a073c55106e2049205dc39f050902a62a8864b0d0602a421c8dd0801f017c3688374800702ec03f8003001e006c12484a1023e0c4c2f8803300e217e415380f3011e222c2e0828102de125c15684ed039204bc1f08a5104c6151c0a7815b0a16039c162821705ee059472e814b8cde1e443cb87450d360c94163814b09f630aa163c4b9220630e461f84fd1849098e27683e1086e056c82c908f201a42548a4909e817702ec001411f89a6119c08f400f800601fc00d800f0a2607c4039824903e60466188811909c5092600185f903aa442a039c01d06e20b740f886210036158c30b86110c16098a007c64f00fe0064001813303e6023c4bd800f049233d4313888b0be20b2c10282cf069643fc37a857d218222bc28582db058e01ca16dc64d1d050b3e099807f00060b2c10285f10b82193c00c808f001e09240f9821f0036158c2f286190c16073421c8e69058e345c09787a28597000c03f81330bf20a543278019011e07cc244882d0e650b1e67a82c70e1612e44e4400f80fe25ec607855108c6003c53485f900fe303c19c8dfb0bae205c3258dd100a2006c2df864b1ba200445b588af05660afc2a28162811f18842f885f9011e0a4c21b8a5085270a4c86090cc811f17e414985f10c42303c40b85d706be43340478ca4858f16dc2cf84bf13cd04ce12085b70ad900160658270800704cc002807f000607861b38ff680070b2c163813303c201fc002800300360b3c2508033062e2eac0bf82fb05ca0b6c4ca85a117dd0b6e17d831305b50bee18986510efa33cc0ca85f50c4a1e3478388e105f62a8a16dc2e50ca21df467982eb24963fcc7838ba2859701fc002801b0c9a04dc26d82cb03c20b1c167c241031631b2165c3af09410b1e0e38133800a01fc09981ad86ce139c1b7413383c20014099817f05b60b1a0bfc17f098612e467885a113c504ce002813303c20b1c16d82cb06960c4c32887850d221df467981f5029606b48a7834f0f0210c429c85a109610b2e09981e100fe001416382cf05b62f8406a801b02de18842b186170c22182c2a9830905961282184cf831a4217dc03883de85b70e4474842cf858e035403f80050266078400d816f091214c452d836b0c16073410f82cb825e0c6c167421589b6331a0fac6510efe490488088fd15660b8c54d40738ca21dfc920884103ea01cc88141e982aa0f8a0d6ccd50b42275a0a5ccc90b422752099c1e1000a01fc168821506ce01fc0f0800505a2222c00d816f03d204cc33c814b02ff1d6c16585a105ca2b920a5c4c305ea0d0a099c07f000a000c0f082d1042a0dac0d68531054e222c433813302fe18840a5860d0c120b1c2f8843707d61b22099c2d1061e04cc16242c783c229420a5c1e1000a01fc168821506d606b429882a71116081c1a5801b02de07a418982970c42039c16382f70eba17e42f8843705b643a442d83e702963bba16dc5f10b82114468b884119c216844ef41ad803606b409781cc842b222c14b801b02de18842b184890c2e18443058555035a348410a875d0be210e41ef41e1800a01fc121801b0dc60782165cbcb097a2f3210cd1951565078603f800506122a1436c81e100c6086416542cd87aa01446e842cb80fe2a14480421989860bbc1a1406380c630ec25c8c2c820304bc32582cb00a2058c0a0810083c301fc0028243181e000c00d816f0c9618842a8836b071207cc23483f9150a1b6424f812f049e0c2416d881706ba0ea41c5847908a20b342e08dfb07aa08642fb81e104c20bac2fa841a843344743bf92410432240223cc6e51c22172c182438b825e0b2c02883052296058a1c4c07f000a0c244694343926624ba184cc0f06d6090c40b801b02de0a5c4458323040e0c3c09986831d790b6e002807f150a1b6440b8c0f06d6090c2a8864b0ad6006c0b783a90c420ab425983d907a637446fd821b0b8218a42348207025e222c02b8b6b08a21b8c166c34b04a607841758aed0d12) (ReplayFast.packedGroup 6 0x144250801d015e000c031806504460354825888b063a107c2f3864f05b2046429d85f1087210dc2768fe52132423c84a9059213e420c04380df080e019c13d86868233018c082c04b11160762028c00300960064031904b00ca222c1b48051096617c421c83e107b6050c1a584a908b20592028c04b0032018c825800300ca0da444590390ca21dfc92081190be217042ac805080cb162410e818700c9018e025806302de04cc0e08019020a012a099c04b00c6222c6ba844c80c7018c52840bb800604d42d08f7a80c71d2403140b1870e12e41f9406380ae012c001888b0176303c1a580b11126018a058c3f703ea240202bc133014501460288057016104ce445804a8177012c00c801b017635d4099816902de10b4082c01b0942237c082803307f604e428f416f803616f4270413587de129a039c1f3043a01ca05dc019026a2942049c1190006024c328877d19e61bbc0b785a10b2602ec4c2416f8232117c2d6850682cf000c08081a2826b0e5419181351c0d05961ad8474827311ac0be83ea820b059c1b281eb0bf230242a981048267006c18f86f70ea9046624c85930b5a26b205dc2fd1d1a17242b88cd90329024e24d864f08ba02ea025c0930482168402540bb917e0b7a049c09300322a1405d40938126072409c80030232175433581ee823304e400c81330232303c40b836b040e1a0c0398758826704e400c80030232205c89c807307ee19443be8cf3031604cc1768bab149a2c147438a18829b06dc2544139812600640e580bb048606ec19140bb848216b405d8aa105ce2892099ca1516560b9c518412f83160bb450b8a188233062c17682410b5a2892086c649072a0912085c433048d04060018409021616b4398810105f2261a085c0031ef616b42044101934216b45fe40b18006230c2d688fa812700640e88a851aea303c40b834b06d6081c0f18073012602c45178a1d155e287a058c4ab05e6237455788d881270bc417a88e711ee2abc47240738c92024a034cecd0c1e3c0c19f837a80af000c02b85ad05e62a3202bc95d130a26041a9820080a3000c4c18b6c803301a402b8069095e0404034864f0032146c0284019821601a4257806900ae0404058864f00e6378c00c410180d2015c08c8069021a04bc257810119e904be034864f0a2e014602882b6820301a4327807300a214440928c8f0b4201a408089c11372153c31c412585ca2ee2085c0690215043608c806902190466034805700d2193c09281190a2e0144039412580d2049467a80690c9e01cc31080190cbe237c86785110b3e16dc15e8a0313a2391c4f6412580d2046625780b180d216dc2cf80b080a3237c00c404b80960142086c4af02170bcc25d4101800625fc2d08b58801f003c51582e7154d033e1128820818720247c383bd211901a6061902b019e01a41728bbc819f16dc2d88184818f2ea41ba40c3818601cc3278d750032031c2db80ce818f10044b082f3118d030e4458132815b0b04492407380e6193c25680c3111602b425240c38c9e000c2d582a481770b941788a3e80e702ec03985ad0d0901ce0398962817716dc2d5895305e225ba056c0ad0bc502a61af85628007000c6a680a90176030c171895f0b662a9a061c9610b662afa05dc2eb228d02a6001807f8036191c18a876301ae03c42fc4075a04e04ba036c8c10b6623ca034c5b308c1014651382e71545012e17882e51481003e1788a448007000c03f800f00d201b402b838d06ce137c20a8489005a186c1f18051027e012a036c07f000601a400786d100d901ce178894a80db144c00d8a8503e201cc05d80a9023101a6001806d00d201d403f855100da16cc00185630696030c2e88ae8818701fc40b806d0b66000c03a8cff001e031c27680c305a2040408582d11865042e00184b905d63102080c01b00fe15442b1881700be0d7432582cd0b66188418286e508a230cc328877f248229ba063c06d00fe15442b1834b0b66000c03a85b718e631f45578cac80eb003c001807f026e135c36c85510c96188400d88170ac6017c06381f3051a0e6c1ce86b3006e01d408082b50bc2161a036c003021a04bc0858003021a071c036411f92ce0b944c7410d823e01fc607810d0c960b3400784ed03820f840e9801b0726035a061c00f09da006c03f8c0f06ba017c35985510006030c0f98101093d030e607805f0aa2030c10340c78aa2158c02f864b003644d40f382070d0602a47f786f7018d047e001902b001e075408f40c38436030a08fc2eb024a16c44d7410b85d6047a007c003001e01a4085412f92e216644ba411f935e16644d6410b8006003c07385990455039e0c2897480db1be42cc82e080d316cc164405780ae193c6fb89c30b42327a02bc5b70b62167c502400f800601fc007805706ce042c27383e280af000c03f800f00d201ec03685510c96015c166853080f7332c2d985cf0eb5015e03f8003001e015c3258dd10aa2039a02bc01b00fe003c036836b06ba1acc73e85510c96188410d846900ae0c141f083930dc61b2202bc07f001e192c2a8862100da0dac00d835d0d66086c2348069006e04bc1a583a90ad60ab41e98dfb00ae1704372845100f60b441298baa80f7192c03f85510c42003c036836b06ba006c01b86e51cfa1acc234812f000601a403d82f7023e)) (q (ReplayFast.packedGroup 6 0x414a049c887207d01ce1e68dc28017184401b8e110cc2015c298856306ca002c60480071b1217e414883030bde060c49a82f31605002e00580992311002e33086110c12197c03983e521fa478c0058303086e0ed42f8858501420c2a039c11b002100de0e380ab0a3a06e405387fd1a8634ac1af810f033a01cc101803701263abc21b88830be21aea039c6d500e5043e3fe835f0a3a34ac08b810e812706dc0ff809280db003c10d806d03ce13fc09c81450bf20cb48704139874e04e408f4145874e442487087cd09aa0514320816f0381079e2a38517044901b62a3851700da079c112c1d51239079e10d8efb0d6a0dcc1d385f9221243843e684d50c820cb40a2815b02de047c0e0c21103820c74069811183ce1ab2036ca3b1df61ad410d85470a16145c40b85c10bf21224298834b01321bd42a48e7f108a235456b8c67125631d46448ca7022201b423b421b838217e411284eb02b62f5410d83e0844b07542a38517043b003c48e421b88720e62045c08b0e75085e2f4844a83fb07f410b8dfd1f4a28b210bc9ff1bfa29f2082c65f1b12020c065913b020908562a8863d22723fba108cac905ca2ec2103c3b7000100de1028203006d080607a88528003000403b414b8be235f421b856302960fe2022c1dd044e0114137821083eb017c02c873283e336dc2f841ef8842101436341eda34e460c24a842f099e21d20f3c52b0b75078606482a083bf3dec8b241d9879e0ed47c741d7a0c608c47ca40758d7601d2087c1f3006e081408741cb8c9a072a0e9c52703a502e605c911f0ac5074e29f8b3b1ced07463fe915306960f9427c41cb855214ba0dec58315520bcc4884193832628b41738aa883270bc40c940a5814a0d3a0ddc4530c6a355a033c0d50bc901960328066836f3afc8974199806a397a00aca3d002900b6016912a821709fc085400d97060032031c0631c6901a603482f3033106b655182e911dd068e0d185a512ad068e4a985b314f5027e06f809e829718840a54015802a288a0ccc2e51189065e67784568317033c1ef8148830f143c879418593ba33742d48ce282ff267c60685a917f505f661a82ef126105ee318862f19ed059e0b3828303bd05be5e285f082d315c42b7905e82cf2fd462782f9170102ce1c380b306022cc45cd402f9eb200bc85883b5215d059668d82648297198429441398dea2112082c6630cc200444a281048267402c84082af20ad047e08f83d1078a0f2c7ce411f823e0f041e48fae816304cc7af40a181620282099d053076e415a08fd0b1079e3e7a08cc05d06f104360809085201e0abc82d4105883a272a080c4650586159c6494001807a00ec00040b18b8602c2054c23f01520ec47c340bb978a1412058c5c5195902a63d983ab1f01028e296867081433274654409382f600da03dc4f320b101d615c826a80e71aec362406d87d235e439a40578aa602a2028d1eb003a38443318661009a013c8ab404584de0112013c061236900665318a55098a131c530400f804e003c03a82e521f616642d9822a801f009c0018019001e024c0398a850036154424f806d039201ec73e8c0f06ba0c5c1a580a100a2015c57482e517a1028600180190126003c039801b0aa2127c03681c91cfa303c1ae831706962a142d9811f01460b944cd8995131a26440508992814725a40ca896d12ca25ac050c3e90cf9003e01382410b66003a02bd12700ad024e013867e811f023c75c8abe811f0b8c6c040878a822e841728ab880db023c013806d05d2021c2d9895e811f0bcc17280870b662312043c027085101a646082e912bd018e17982e51211015e674847280a318ac3168b7280973a141798918804f0064013805703c20144034804a80af009c00c81ad00ad0146025888b004e00645428d750c46000c32782d900a2146c08083191d4a199a028c04b1116009c00c8a850145009e031804b00a20064749806900c60064028804b0ffa3a4c05584030006222c6ba83190202062412785e70752193c16c8ea51d4642047ef8b6101be028435086730896108c83e839507a6009c0b3406380a20624025824f0bce00641d480030c9e006c44582d900c6023c31084a103e600cc110831707fe024c06a841f20960c740088b610bf202c45ed8087210241fc7ef840701be0a1c22540b18006035418e855d091214c430b860b016205fc098821481630d2c00190390ca21dfc92080b1017604d41f985a113e502c61d490832102413c81d83d9004a3dfa049c051009606e41cc408f8096018c034c88b0859018e02580510032006c03182430bf206e42de406380a2012c00c801b0be2175c2fc80170b7a01a425981bd00c6009c309810c80d3012c2f885c11aea222c034408781762eaa034c1010e81019e7508aba80cb0b941758ba280a3012c02880c901960e62031c4b30006009c324839500d10146031804b20960144032808f02090196031804b1116412c03284d9000640e402883690bf2024c2f8843705250196028804b0032222c73e80a280a3000c03180d500960064825888b063a193c00d80650446014425082d900ce12cc04385f90be20a042e08439086e151c1f0850b0286381c08c853701620bac7148c588233000c81c80bb02964214714907d20fe2cfc8034087803205fc1c881311c0d019e00c804b0036) (q (ReplayFast.packedGroup 6 0x27e00d803b089e17a4373905c808341640068fe920b62ed40d7900080330064828853b20ae416c212804100f705747af4041915200c434b90550ce61ba43634031915247840f7401983aa07248289059001a3fa423890e1001e05f2006c13920ae053c7af800d01fa40740189053008241447298e5501f622a4213868d20ba469c3b8848d034100360209051001a416401d801907520f1c08c4019a0b61de480e800d20b2006429d84910aee1afc87686750d261324237811d03cd00c60209051001a416400c853b075a00c4237813d200233f439e81ed20b500c607080311fae027c03d9000813f003482c804120a20eb41bf8493013e08440a783dc813f0034091821a8063415c0069059008241441d680e1003214ec211803101be03ec2248f5f0e5604fc8ee8b97200101561dc90588083415c04f9053001a4164070803b07660104395921f01f2415402a81ff1fad015620780548083027c82980ed0082003482c83b30846006429d814f1ebe038c224840307c220f2020c00d20b20ecc211833b20aa03e439581e7003214ec07180d90082112207cc00d20b20ecc8ee8217172503b62379053029e3d7c00690590766070204fc1e720ae03e47eb809f001a41641e683290d2e19cc06d80190a7603b422440f9801a4164070905701f23d7c07183cd01b21cac90f8dc700fa40cc604913081f3017401d83d5010503660709057007601540069059003214ec07183cd01b1003607080191ca6395400680f90212046c828805d08fe0ce43af86df107a03fc28a82bb1db6154437f411ba0ae055c7af80ed01f503e600c803b01c2015428a80c8801b00640ab8f5f0a76414c08490570162108c07180fb20a211fc07c84030892003439540f981f6414407180e1003214ec01d882d107a3f5c19d832920aa1a5c20380f8821313b400c40fb81c2006429d80311152478436340e18032394c72a8b6081b3100c20780d90891031682b8f5f079a02c42519058815b0ca406d875080f703ec3844041880e3f5a00cd05b20ae10940a990590a7a006409e900100f6079c24883a9008101ee24881a9234e1d2c2bb8533203a13d4062404181c6109429e868d0e4e1cf403e844f0b66132a006cf5f1caa487c00640318076100c20580551fad0036194807d1fae44c4006830c8033054c82c80ad00f6305c018905120b2089c7af83c700320524056807b008231ac1a482ad039604dc8aa9151038e04240b989170386400480e85df10aa1b6a00cd059015a01ec64880ad006201ec113905120b23d7c1e3804105d60bc417980190d823f5c244826124da411c81f80e104da01dc34a86eb22620a2203dd05b17fe01ea08cc6571ebd01ee82c803120a2053c09e8f5f20020f1c2488210806300ec02e803120a604640a9905920b6123c03d411982a6123408d803120a602b482c818f1ebe0eec0c190ed20ae108c08c92750d2e047619481731fad046608d803120a601740568b93070a4154198857d0232155408e8202831f017401d8082823700c482980fb01fa400480e811b091a068487681e70307292482b411b81f64004018905300ba046c82c81571ebe0ef455b8210823700ec249807b84220eec08d403180ba02b47298e550dbe0ce41ba8403031e40740c1875f006203fc07d9001036e154437f914b0c7a31ac03d41b786720df41d183a10dea4154246841f20b6068427b86b71d920fc412687d6831f02b402e86df012203f40e685a7030702b402e833906ea394c72a90ce823b03f40c785a6815b415c0c19059036e089411e811d015908f682b8183045706e482c42278076195a112c03b077e0f348288f5f00ba020a10dc37f095107060e08217891e416a0e0ca490bfa0702101d01d027a068480041ff8652079e0a78f5e838313240dcc53d20b506de0c181b7029e0f820dbc183036e053c1f141b7823a060c82b803b06c620b41ea8fd707523d7c19486930bfa4164237819da0b614f400784cc8307139c0ce840309a2060a0ced05708fe41440ce846f09a2055c7af804111521a3c2ee86d306aa414c19a838320a906761e181571ebd060e23f905120ae11bc0c1905302ae0e0c7af9055078601040a2c8a9080a0cd40a2418388fe414482b846f00760eac199811d02ae01547af8fd7008222a420581458ff61a3a08dc0831ebd033613b80cc822f10dc183410f81be1c3404e40f1828e4002076c42520b5011e205804681d349743bb40d988424152064ce531caa199a049c427042d00ee82b80cb0192416c21280ed08aa03c47af8fd7208e00ec087905701b2046c2f78b88807700ec04990530192032c82b84551fae027e20184071d9e4152049c0c90196415c82d84551fae024c82a81830192032c22a8fd701e2411c08b80c9019611547eb80ed1ebe03c4823810f0d72051434e4093a0ae03c482380c9019611547eb80ed1ebe10940878337080e045c33b869d0d32477434f8b930a420fb201dd05b01d23f5c07680f10076027c82a403b81da3d7c01d80f1208e415c212810f01b206742248dc30e52215490286b9049e0954049419da0ae032c0c1c403081640148284145a43e046a09cc13d2001046e11c8326813f3d7c01d904720ae10940878407013e370c12782550126215208bc24f04b209540499032821f415c1e780ed1ebd029e82b80a1876a) (ReplayFast.packedGroup 6 0x5b47eb404381aa0cac04086ba8033415c0068fe900263d7c01e80090002415421080e3079e01dc10886970ce6006480081af094608ac04f401980263d7c1e7800d1fd200f407180770d1a469c6e781a920b5004e004801902ba416482b800120aa00347f4905100920cd41df840508e20d5438385fd0339002605390570012004c07180428027000482a801320a62e4c93a8697001200347f48ca3008500ae0009055001a3fa401e80e3006201dc82886970ce61124201840705723f5a009c009028e414c10b90588013414c80080090026124c07c401380124004000905520a6004c5c9815d00a9004e0068fe901ea03fc3884009a002414c0009055001a3fa47af803d002602c40048b9280272b2c80040098e2249d48768697016e373a003c40520ad000600090510012025401d9057000e3d7c03080e311521a3405a80130056414c21a8341028e400406b8605033e06c482d901d17ce413c212808905fe05e427a91e28057002407880090026000482880071ebe22a434691a701f9004e0068fe901ea03c2003c15d00110006004800d000e3f5c03d811320a6415c06f815d1ebe02c400081190d19002600680091fae004c02680850056414420783d501c100ae04e8189002600ac80e905b001a3fa407b90590dfa0244357409d80123f5c009804d20b641640068fe9007602bc207905720a20efc29e8471013a13242488122813b00347f4873d0123469c5da8122810b00247eb8013009a416c82c800d1fd200ec829848f010a02bc201840f20ae414412d897716f5021682d905920a600347f4802b203a03dc0048fd70312036400390508027416c1f2801320ad011e45490568087050c7af402ba0b600247eb8191005600247eb83e520ae004c82c853d001a3fa43c1840f0822414468f84710a8e24ba015d05700123f5c0c483e500261e0c20880c880273d7c0718012803300ec3d24009801a3fa40c680088027415482c90570a7a3d7c1e68425001a3fa401e80770d2e19cc22486930bfa190c2f3801301da414c007848f0995004e7af905920ae0f340068fe9007a01dc34691a7176a40040d786970ce614f4212809f07c10026009808500be02747af8009208e44c436b824f020d002604e800d1fd2006407a9001002600ac023824f00120ea405880c50672405c1cf4009813a011c1278f5f0026021402f800d1fd2006407b901d012203d4800800901e600ac82b80df008600ec0568329080e487c82a857d03ca416c81f8425022e0a7c82e904f0356022a04ec00d013a3fa2042c00d1fd2021404ec01901ea048a042c02b0142011e7af800d1fd2006407a900120ae1b041e6814720b10066009802b20ae00347f4804300324164023833b010a02747af80ad06521b04201868f0d62045423781090142017c1f08374821300347f4804320ae004c00c9059008e021404e8f5f0dd202b2083c25524d640fa050c24f00760a7405040ed82ea0e0c220848d001e132a04ec01300761e9404e40e1867621b486a409da0ae00ac00c8047045602742f485ef20ba411c09381bf1be9027682b90530846004c00c9059008e021406f800d1fd2010c227872b0e3e1ca204bc1b9089102161d980ed20a5011e00c90590026415c06f800d1fd2010c01d9055080e027434e86a7022a011c7af80970752021204bc013001a3fa4021905720b2415420380471ebe037c04e86a10ce6108401d8449096a1e9c3d29052808f0f340564019a0ae00347f4804302ba3d7c00c9055080e0f3c056401982ba3d7c009905701be00347f48043012e01ec08990530162081c07086c08027415c82883c120ae414439286990d3e1d4c7af840b001a3fa4021809702124164009846f008e414c1eb811d00320e0c1089055082e3794632852120b5011e392869d0e0a4774205811b0666041c2c8835680271c9434e86a701be010c023801302290426392869d0d4e037c23886fd0026011a015d05701be00347f48043021241640879051077e11c439280470d3a004c015410f821241642f39057001a3fa4021813720aa101c21083cb021d04de09b8339021241642f39057001a3fa402180ed20b614f4212810f0c86100c7af90d500a60f5443641378212415c06f800d1fd2010c82b9053084641641d985e720b614f4321844f1ebe1c9c0f681238286400208dc4230235047606f800d1fd2010c1eb84a320b6400407d80f50d6e48143588725013a0454828840308de014c38b410982ba042208dc40b0756043a084d057001a3fa40218f5f0ea641440848329015a1a34203905500f6044c8298119a0b607b4078411387a60e0a084d057079e3d7a07dc00d1fd212342518ccd200102867af9033208e215489040078076103c41680c90a22001a03dc48d001a3fa405080ed0946416c80081a91b9e43b4349832900f5028682b80a101f63d7a050c48d20a6028406f800d1fd2010c03b84230d1a460c1c2801301e2292407fd0ed01fb21d482d40fb82ba050c25440f982ba4162076c0ed086a00ec30240ed87520cec21a8a750705038634786b10225036619090bf0df9010686b85f8803300ec00c87a500320ce429d9057001a3fa47af803d01c601041cf80d5083e0f3c223809e8083415c7af80e3001a3fa401e853b00760ea41e980770d1a1a5c00d91a70ce6010404f841f01ad)))) (q (q (ReplayFast.packedGroup 6 0x18840138e950056078c020808104123a3c20e8d7f00061c4a015c02b001e009c6a28e27046e039a015c00f004e351474a83cf001a17a474f858107c2057c0078e89004f15ac013802b0bd617bc77e85811dba0ef400683df006e010602f80bc806f08e40078c8d0c42187c71f803f0f5a3ba43a78d9704d609640d181fc8057009c11c80e6804f35642f7800f0cca188407382351a72078c05e80810412017c20e8d290e26353c001ccb70816000c0154017801e08c41178d44801f003c30f8027002e064a013c61f0c42009c481402b8c42187c2ed402785ca05fa00cc6210c06187c78284ac802b003c0fe40118c42187c4ac400d8056003473d8e20801b00340928ad0801b00440068174802300ac00a80090b2e1b82006c59d002900260138fff028e009c5a7801921420b5c1fe809f012a0b4c8878009044617e404c8fff00221d840064029822201b40b48572801b0034086865c801300241d34027825e00662fc82950032184401480270912010401b8269082622ba01bc48903e600dc1a281f50389010601384890052011c1b581650032009c30881f31cde1cca013c0190aa2154c2b08027041a069473940278032009c2fc85610be21544445804100ce0c6c86d80a080830064305888b21b61b32013c0190ac2184431086190c16009c2f883470bf2098420b88af22120044274851e804f33040534019814e00dc01385630c42436c05680190cbe18ec86480c68033158c86d910f00820e9c870801906ba17c4038815b07c100661d380188083436c88784f100120066020888b063217e40528135003102b67f88a12814f222c712406d80da2bd2052c0990032077c04c80190b46034a050c0990032028406780d28033028405280190029029605082230022443c052851103ae006408040a5847622ba050c16f03e20e5c528409f825e0276825829719b606fc06b409b801e064a04cc35901321222044c089025d025e19e8c60812b224430f83fd11162e74306860b0a62158c013913510ce0dd4287812d07ea2942048c31f0cbe1d54048814c81273a6c74b409183660e82046cd15041e2dfa045c00f0379022601b8e24810b003c560408183c61632036c2e517b1001e036800715e501b60fd806c80f7211488f811e80a3097c028810480ef0e8c01a822080df0bcc172890a80db07dc533406185ca0bac5cd405790a23e1a02ac20f16c501363e980e501ba3c4a024c4b50149003631e86530172030a004cc0f0012003200ac46112c5003602a8c0f00920d84006400b9d3a002c586888b0029010e23e8372801706540058e9d05a6000c587400b92da002c2d98b0e80170134583800b008625b402b863d181e0034004910880870134583896d0086303c02bc59d1611010e0268b0712da0d942da8acc801700540268b070086002c56d4043809a2c1c0168acd087e015c1a58ced0085015e0268b07181e2d0c58440438f1e2bfc578840d00de1c842ba87430cf60a2c2fd88eb02d6010a02ac81700ae0852026c5a912d9010e0078bf3007a010a024c215102d011e0f5860b1ccd002e28c800a80872a7c1758b9e807b0b5c47c83fc8077036c04d857e8057003c65740279cd614c2008c62100621514013802b0cce43cc8a180108057009c01885f90a8a188419586670023052c0084027806217c42fc8545004e1884005910b039e199c604802b0839002e00588ae806301b42f8402ba2f6004421b8944804f009c51d86210a6218443ba402783aa072410e401b92b6280453f81f7163100660ec90a3077a3e4a009c05f06ee1394300400d981e205c13a805f0e2d00261e98274800f25a40fc8a1e80030064201801b20a200240039057000241542038fd70572395419c805900263d7c1d4800d1fd200f407180770d1e1ac40c4827d203a03dc08a846f1cde0dea00cc0131ebe001c1d4800d1fd200f482b80e300ee1a5c339800120aa108400c809720b1006e00c9059000e0ea40068fe900263d7c01e800120aa11c40a290568033001c1d4800d1fd2004c7af803d0012000482a808d00760f4c82b905101c622a4018840500360cd43de868d0d2e157c34f8673206637943a6857b012616a4823905d24c610e4376905b209e1494066400780263d7c00c90510792416c013801920a2004c7af8009000e03ec8768693008d001e00c9051000241540038027001a00647f4905120b211c40098163026206d4000905520b610ac19a8f5f007a0d54380865b0d3e1a5c1f680d1065213d480e868b1fad009e82b800120aa0064828833500263d7c07183c3115200c420287bd0d1a157434f81491bca159c82d4019801a3fa40098f5f007a002419c8019091a0e7c7f69057083e417482d802720b20f3429e802b0c86179c2f681c70d76411a013c00906720064246839f1fda447c0a3905b00263d7c82b80e320ba107c2b5800d1fd200f40009055011a40040d480490086411c1399131004d01260d480131ebe038c82e806100024154046800d1fd240fc3eb808b04f2487c6ca92691946196476485d30b9a14b421f83f08087416c80081a900263d7c071905d01aa01840009055011a00347f480430d1a487c8d386bd0402413c1568bc28087416c80081a900263d7c071856b001a3fa401e8061000241540468ca30086413c13f810b0bce10fc80b825d049e) (ReplayFast.packedGroup 6 0x11e87c80468013002402340978072025a032c03900c902a65a380468027004c02340a79506011a043c039010d023e01c808e814b00e409740a184ea011a04fc0390811027626a80468137399c02340999fe2011a04ac7cd008d024e47c804681230e9c023408b89de011a042d109008d020e31f8046810318f4023407f89ca011a03ec03912f901de01c821880eb00e461340718072231a033c0391891018601c8aba80bb00e44b0405980722ae202bc0391585013e01c8c4a808b00e4544404380722d2a01ac039135100ce01c8c52805b00e4595402b80722e9a013c0391745009614c8046804713c402340218072349200fc03900c1007627480468037443c023400d841a011a003c0471aa6011c86d80470072006c0008007003a032c0b88f87001a423421c85051d82427411881a6803b011c01084dd001e0e94846800d8046003200dc0072272005e86d8046800f011c0038009002e006c83c804500ae00040238039000e2244004801b20f20a6c5f480ea8037005c11a903c802f011c01c802109ba007c023800700122244073802109de006c00b89f68037011c01c800901ce1424023802109ba12cc038802b211a02ec0d34007803a09040238039207a00740118f87004213bc32a84dd000e08cc83c829b0006013c00d402382ba008200ec0470042137475980231fc6362401680570002009c4488025043e010c01a801c805b011c6c4802109d200b4012c0470156008426e8eb311221c3c02c8025082200641d283a3010a035401981808047011c127802111220574023802109ba13a47c3805d00ae000410f80350046007202ec047004213a40168403032d011601c8df48043011c29a8047213201740108f8700fe422c5f8911e8043011c01c805d21be01140008067207a00841568075074a0e8c06a8ec1006604ec099407597e2011a033c04700ba2fc41d280cb02e101160238bf11aca01da010cd891fc60084077804520f10086023805d010600845f883a280bb423403e9098809f149c84d404b89ba011a01eca99007300f4023402d86e604a4845402b80e6074a014c073002a273200ec3a30031003e4488046800b011c870815b001e0074002400f808e4424002863d011605bc0078066803b011c884863d011617c41f0843904e1003e05f802e800b011c884860d0a3600ac023804f003a003c289851901163ffc16a802d00ea011c3318fff1c0a082c01c871503c6079431d863d000a099c0f0894318ba04ec37d8028800b104c3c18004805b011c1d3802d008e3ffc0254053a1c2011a00ec047088a022c87091090c7a07a40aa801c809f092c0298445009e0172029c0530116019e02391090c7a007202ec05d00cd0036040800d1f0d022e88a8ced01150216849909b09ee40a2025c04b002e01ec073400d876a0032040c3bd001901fe1e3800c80fb0ee4006407b8b46003203cc5af001901ce221800c80e30e04006405b89820032007c50d001d011e04581c70109000e03f8002805f0f6c017800c803b01ec006400380e218ec1fe91090cbe35d4004800300f2016c00e90c900e6197c023405b80e2083431d8d7509ba016c04e810280f301c431d80792211011e0238378800701c431d8e67000501e62748070800701c481b80710c760ff4884800900060dcc6ba910f00e702ec0b0818a80e30214445809a80df10f4006406d8b2a0032035c06f0359019e08f800c809b0134007405f869a003201bc4b7001900ae7ff88d2803f1cfc10c401d803e0074010802b055611b401b40038006061a02dc003012101660018806809b000c5ce404780062ea2020c003219d00fe001819a8077000c5b04039800643a201bc0030c3900a618c80290166059c09a85210ead00ae00f80210ab5009e0018666804b143c007c00f01250066054800c801f071c00740178b36003200ac43f001900461a8800c801f003c17288e8801f24141798a9c80070484001800f0bf1000e001800f0c42187c008856b002a005c07380191a8a39b47278c8d004e21e200cc61f002e039c00a80110ad6000c00786210056082438981db003232340128e611376009e8c7868d1bda01f2012c5ef01cd006600b803701cd005e00180170472009200bc00f0006005c7274015801e188400a820903ca49b4127878900be006474a8d451afe00e47474019803200540f2878900be1884104824f24da000c013822d1cc235dc72c803988160f0c2ec40278032000c012c0171a79006600a926d03ca1e2402f805b00721884104824f0006003c0738019009a00dc332841d0c42188c2f78e611b2e3b441378129075201e401d86950dd6056200cc00f1d2a35146bf8e8f01d204aa00ac0110ad6000c00786210c0617fc30f8623004e039c0158e951a8a389c727803f03ba162c00a824f04d612b400c8ded04a200941c7868d0b4a157c8c7818513d23a3c109805907a603041bd8e99080612d4039402b8006009c073802b006f17bc6ac402b8006009c073802b0bde3982015c0110c3e000c01380e7005600fc2b5862115f6463c3468ded0ac900ae2f78e3e804f009c0158d39045a387a015c2330d9d009e0078d451c4e08a47274015802215ac001800f0c42187c12b80e71bda00542f78d591cc238fc646806b15f5005630f8621001e005471340038c42187c4ac800f0cca)) (q (ReplayFast.packedGroup 5 0x840098023000601340e480330446019c291906c8027001401e802100060134019822300a200ec020806700ea017c02d806f0055004601f800700c50036175800a8013001c0058021001205da003c005007a002c00380170039001e00385970021001e2cb80130a96002c006800708a6007a003c00d000e18dc15182f30ee60054038879100ee07241a780348027002c009801b003d004e00582a300250056003863321ed004604480208017008400a800b013a25a40348005002a259c012800912de004401b91010e5e33cc00181a70c62013401680a2801700541208015004201a4002801512ce0094005805b0006069c004896f002201340e885230e8e01bc4b24025802a00a40108003034e00944b88007005e0bbc0e488c0805f001400a80210006069c00689690c62259c00584b5005d00560108031002a0024589800f801e0242018c0450016022c01c80450016005401f80311629011603d80050ad6011400a803f15c60084001800d16322bcc0bd8007005f149c1a780490f260d2c3558023163e0dfc0174045800a12cc00a8021010a0024041860915c62bcc25a800b0076018a00ac01500f100ae2918746805300ac01f8059009e018400b8057008a008400280810122011c04d84b3009600a2027c0590b2e017201fc009004100e62f38021814a023c010859d00ca00fc0298039009d014e010808f0b52021a027c005040a005c60780a1067200941ba403f811e00842d48021010e205c2ce8064805b069c89b805c8057003c04a402980ee00f4008845322021a04920802900f20172014c58f0a9a3c6c027401d85d600b2003ced7000d001600e8004800f005c00385c71522001c014801700f900a603d80158126026a003c0070b920652003c007041e0082003c2eb000d004e008854b006e06ea003c00700da001c2a582a30c5e004c15886f10ee6005401e84530033003403b401580fe0012009c5c70cd217042f88096800f171c175808700120b940154005800a001c04c4001a2d60002007c15f0001001e0a88001814e003c0298023005201ac05480550002001c12080090282093c1a2837302523e040a081890dae00fc7f04007815200a402a8001001200540cc80530012004c02980070031005601482230619001e02583a28003001c00a822300010156035802902820102014c15d00a5005600a808d005201cc02a8cb4811b039c65d820f16d100560378015011a039a035c06b001210a40548007015601cc483406b801e01a4035859700c502ae0118052805300a40034099890a026424140898006069a02fc03d0022017c03a402d85ca00b201cc0390111) (q (ReplayFast.packedGroup 1 0xc32f8001013e088c72b4003801a000c01f8007002200ec004800500ce15ac021820f002600f425a801880070044004800d000e00fc021820f0ad6) (ReplayFast.packedGroup 0 0x2c175800f0002002c17280268003005c01f800d0012001c2b58043041e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35449 : (runProg 6 (evenMask 217) (s35449,get4 s35449 0) p35449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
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
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h80 h84 h87 h90 h93 h104 h111 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s35449 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4308 u90 90),(R Z7217 u28 28),(R u1 Z4 1)⟩,⟨Z887,(R Z5182 u84 84),Z887,Z887⟩,⟨(R Z1923 u117 117),(R Z5578 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2950 121),Z6252,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 Z185 76),Z4618,(R (R Z7736 u28 28) u104 104),(R u76 Z185 76)⟩,⟨Z1182,Z5305,Z1182,Z1182⟩,⟨Z2180,Z5679,Z2180,Z2180⟩,⟨Z3322,Z6478,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z422 65),(R Z4969 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1566,(R (R Z5393 u90 90) u117 117),Z1566,Z1566⟩,⟨(R Z2342 u111 111),Z5822,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3632,(R Z6690 u111 111),Z3632,Z3632⟩⟩,⟨⟨Z647,(R Z5091 u84 84),Z647,Z647⟩,⟨Z1773,Z5493,Z1773,Z1773⟩,⟨Z2658,Z6060,Z2658,Z2658⟩,⟨Z3860,(R Z6840 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4366,Z7325,(R u65 Z23 65)⟩,⟨(R Z967 u84 84),(R Z5200 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1981 7),Z5596,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6352,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z271,Z4688,(R (R Z7767 u28 28) u111 111),Z271⟩,⟨(R (R Z1233 u84 84) u87 87),(R (R Z5334 u90 90) u93 93),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2223,Z5700,Z2223,Z2223⟩,⟨Z3380,Z6532,Z3380,Z3380⟩⟩,⟨⟨(R Z491 u90 90),Z4993,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1606,(R (R Z5412 u90 90) u117 117),Z1606,Z1606⟩,⟨Z2402,Z5866,Z2402,Z2402⟩,⟨Z3671,Z6744,Z3671,Z3671⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5114 u84 84) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1814,(R Z5515 u93 93),Z1814,Z1814⟩,⟨(R u52 Z2675 52),Z6098,(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨(R Z4068 u93 93),(R Z6860 u111 111),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4434,Z7569,(R u1 Z39 1)⟩,⟨Z1044,(R Z5230 u93 93),Z1044,Z1044⟩,⟨Z2044,Z5622,Z2044,Z2044⟩,⟨(R u121 Z3048 121),(R Z6384 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4905 u84 84) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1384,(R Z5350 u90 90),Z1384,Z1384⟩,⟨Z2253,Z5752,Z2253,Z2253⟩,⟨Z3441,Z6576,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z576 76),Z5050,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u65 Z1698 65),Z5431,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z5982,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3732,Z6770,Z3732,Z3732⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R Z5134 u84 84) u117 117),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u52 Z1830 52),(R Z5531 u93 93),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2825,Z6142,Z2825,Z2825⟩,⟨(R Z4150 u84 84),(R Z6891 u28 28),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4506,Z7599,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,Z5270,Z1114,Z1114⟩,⟨(R u121 Z2119 121),Z5651,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6430 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4939 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1461,(R Z5375 u90 90),Z1461,Z1461⟩,⟨Z2280,Z5782,Z2280,Z2280⟩,⟨Z3522,Z6638,Z3522,Z3522⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5075 u84 84) u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1746,Z5456,Z1746,Z1746⟩,⟨Z2596,(R Z6018 u111 111),Z2596,Z2596⟩,⟨Z3799,Z6809,Z3799,Z3799⟩⟩,⟨⟨(R u1 Z823 1),(R Z5157 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5559 u93 93),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R Z2875 u87 87) u117 117),(R Z6194 u28 28),(R (R Z2875 u87 87) u117 117),(R (R Z2875 u87 87) u117 117)⟩,⟨(R Z4192 u90 90),(R Z6993 u28 28),(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4328,(R Z7251 u28 28),(R u1 Z9 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5186 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1931,(R (R Z5582 u93 93) u117 117),Z1931,Z1931⟩,⟨(R u121 Z2954 121),Z6262,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4631,(R Z7741 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1203,(R Z5314 u90 90),Z1203,Z1203⟩,⟨Z2187,Z5685,Z2187,Z2187⟩,⟨Z3337,(R Z6494 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z430 65),(R Z4973 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1577,(R Z5398 u90 90),Z1577,Z1577⟩,⟨(R Z2347 u111 111),(R Z5832 u117 117),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3641,Z6713,Z3641,Z3641⟩⟩,⟨⟨Z652,(R (R Z5102 u84 84) u93 93),Z652,Z652⟩,⟨Z1789,Z5500,Z1789,Z1789⟩,⟨(R Z2662 u116 116),Z6068,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3868,(R Z6844 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4376 u93 93),(R (R Z7357 u28 28) u104 104),(R u65 Z27 65)⟩,⟨Z973,(R (R Z5204 u90 90) u117 117),Z973,Z973⟩,⟨(R u7 Z1990 7),Z5608,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),Z6360,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z292,Z4702,Z7781,Z292⟩,⟨(R u121 Z1277 121),(R (R Z5338 u90 90) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2237 u111 111),(R Z5704 u117 117),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3386,(R Z6542 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z518 u12 12),Z4997,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u80 Z1638 80),(R Z5416 u90 90),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2408,Z5954,Z2408,Z2408⟩,⟨Z3690,Z6752,Z3690,Z3690⟩⟩,⟨⟨(R u7 Z723 7),(R Z5120 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1818,(R Z5519 u93 93),Z1818,Z1818⟩,⟨(R u52 Z2679 52),Z6106,(R u52 Z2679 52),(R u52 Z2679 52)⟩,⟨Z4112,(R Z6866 u111 111),Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4448,Z7581,(R u1 Z44 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z5236,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2052,Z5632,Z2052,Z2052⟩,⟨(R u121 Z3058 121),Z6398,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4909 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1390,(R Z5354 u90 90),Z1390,Z1390⟩,⟨(R Z2264 u12 12),Z5756,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3447,Z6588,Z3447,Z3447⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5059 u84 84) u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u65 Z1704 65),Z5436,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,(R Z5990 u28 28),Z2507,Z2507⟩,⟨Z3738,(R Z6774 u104 104),Z3738,Z3738⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z5138 u84 84),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u52 Z1834 52),(R Z5541 u93 93),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2836,(R Z6150 u104 104),Z2836,Z2836⟩,⟨(R Z4162 u84 84),Z6895,(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4544,(R Z7615 u111 111),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5282,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2126 121),Z5662,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3211,(R Z6440 u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4944 u90 90),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5379 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u76 Z2284 76),Z5793,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3547,(R Z6654 u104 104),Z3547,Z3547⟩⟩,⟨⟨Z606,(R (R Z5079 u84 84) u90 90),Z606,Z606⟩,⟨Z1753,Z5461,Z1753,Z1753⟩,⟨(R (R Z2612 u116 116) u118 118),Z6032,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3818,(R Z6813 u104 104),Z3818,Z3818⟩⟩,⟨⟨(R u65 Z847 65),(R Z5163 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,(R Z5563 u93 93),Z1879,Z1879⟩,⟨(R u52 Z2884 52),Z6206,(R u52 Z2884 52),(R u52 Z2884 52)⟩,⟨Z4244,(R Z7097 u28 28),Z4244,Z4244⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4340,Z7258,(R u1 Z15 1)⟩,⟨Z938,(R Z5191 u84 84),Z938,Z938⟩,⟨Z1959,Z5587,Z1959,Z1959⟩,⟨(R u121 Z2958 121),Z6272,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4648,(R (R Z7751 u28 28) u111 111),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1208,(R Z5324 u90 90),Z1208,Z1208⟩,⟨Z2196,Z5691,Z2196,Z2196⟩,⟨Z3353,Z6508,Z3353,Z3353⟩⟩,⟨⟨Z459,(R Z4977 u93 93),Z459,Z459⟩,⟨Z1586,(R Z5402 u90 90),Z1586,Z1586⟩,⟨(R u126 Z2384 126),Z5838,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3647,Z6724,Z3647,Z3647⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z5106 u84 84) u93 93),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1796,Z5507,Z1796,Z1796⟩,⟨(R u52 Z2667 52),Z6076,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3882,Z6850,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4400 u93 93),Z7490,(R u65 Z31 65)⟩,⟨(R u52 Z980 52),Z5209,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u7 Z1996 7),(R Z5613 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3030 57),Z6368,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z296,Z4708,(R Z7808 u104 104),Z296⟩,⟨(R Z1363 u28 28),(R Z5342 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2241 u111 111),Z5717,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3413,(R (R Z6550 u28 28) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z523 76),Z5019,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1659,(R Z5422 u93 93),Z1659,Z1659⟩,⟨Z2417,Z5962,Z2417,Z2417⟩,⟨Z3708,Z6758,Z3708,Z3708⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5126 u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1822,(R Z5523 u93 93),Z1822,Z1822⟩,⟨(R u52 Z2683 52),Z6120,(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨(R (R Z4128 u84 84) u90 90),(R Z6878 u111 111),(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4466,(R Z7589 u28 28),(R u65 Z64 65)⟩,⟨Z1077,Z5245,Z1077,Z1077⟩,⟨Z2083,Z5638,Z2083,Z2083⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6408,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4919 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u76 Z1426 76),(R Z5358 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2272 76),Z5766,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3500,(R Z6610 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z5066 u84 84),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1726,Z5442,Z1726,Z1726⟩,⟨(R u121 Z2535 121),Z6002,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3754,Z6795,Z3754,Z3754⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z5143 u84 84),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u52 Z1838 52),(R Z5548 u93 93),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2850,Z6168,Z2850,Z2850⟩,⟨(R Z4170 u84 84),Z6900,(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨Z141,Z4584,(R Z7643 u28 28),Z141⟩,⟨(R u7 Z1137 7),Z5290,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2151,Z5667,Z2151,Z2151⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6454 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4948 u90 90) u117 117),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5383 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u76 Z2288 76),Z5797,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3574,(R Z6664 u111 111),Z3574,Z3574⟩⟩,⟨⟨Z618,(R (R Z5083 u84 84) u90 90),Z618,Z618⟩,⟨Z1758,Z5473,Z1758,Z1758⟩,⟨(R u52 Z2620 52),Z6040,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3830,(R Z6819 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R u65 Z854 65),(R Z5169 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1895,(R (R Z5568 u93 93) u117 117),Z1895,Z1895⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R Z6216 u104 104),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩,⟨(R Z4262 u90 90),(R Z7153 u104 104),(R Z4262 u90 90),(R Z4262 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4352,(R Z7287 u111 111),(R u65 Z19 65)⟩,⟨Z943,(R Z5195 u90 90),Z943,Z943⟩,⟨(R (R Z1974 u104 104) u118 118),Z5592,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z2962 121),Z6280,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z267,Z4668,(R (R Z7759 u28 28) u104 104),Z267⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5330 u90 90) u93 93),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2210,Z5695,Z2210,Z2210⟩,⟨Z3372,Z6518,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z470 76),Z4986,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1601 u87 87) u93 93),(R Z5407 u90 90),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨(R u126 Z2391 126),Z5854,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3663,(R Z6738 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z5110 u84 84) u93 93),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1803,(R Z5511 u93 93),Z1803,Z1803⟩,⟨(R u52 Z2671 52),(R Z6084 u104 104),(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z4056,Z6856,Z4056,Z4056⟩⟩⟩,⟨⟨⟨Z35,(R Z4416 u93 93),(R Z7517 u104 104),Z35⟩,⟨(R u52 Z989 52),(R Z5224 u93 93),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u71 Z2022 71),Z5617,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3034 57),Z6376,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4724,(R Z7831 u111 111),(R u7 Z308 7)⟩,⟨Z1375,(R Z5346 u90 90),Z1375,Z1375⟩,⟨Z2245,Z5741,Z2245,Z2245⟩,⟨Z3425,(R (R Z6560 u28 28) u111 111),Z3425,Z3425⟩⟩,⟨⟨Z535,Z5045,Z535,Z535⟩,⟨(R u65 Z1689 65),(R Z5426 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2427,Z5974,Z2427,Z2427⟩,⟨Z3716,Z6765,Z3716,Z3716⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5130 u84 84),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u52 Z1826 52),(R Z5527 u93 93),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2689 52),(R Z6130 u28 28),(R u52 Z2689 52),(R u52 Z2689 52)⟩,⟨(R (R Z4136 u84 84) u93 93),Z6887,(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4486,(R Z7593 u28 28),(R u65 Z68 65)⟩,⟨Z1088,Z5252,Z1088,Z1088⟩,⟨(R u57 Z2099 57),Z5646,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3120 u128 128),Z6418,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z334,Z4928,Z334,Z334⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5362 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2276,Z5772,Z2276,Z2276⟩,⟨Z3506,Z6630,Z3506,Z3506⟩⟩,⟨⟨(R u76 Z588 76),(R Z5071 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1739,Z5449,Z1739,Z1739⟩,⟨(R u121 Z2548 121),(R Z6010 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3759,(R Z6801 u104 104),Z3759,Z3759⟩⟩,⟨⟨(R u80 Z808 80),(R Z5151 u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1859,(R Z5554 u93 93),Z1859,Z1859⟩,⟨Z2859,Z6182,Z2859,Z2859⟩,⟨(R Z4180 u84 84),Z6976,(R Z4180 u84 84),(R Z4180 u84 84)⟩⟩⟩,⟨⟨⟨Z164,Z4602,(R (R Z7692 u28 28) u104 104),Z164⟩,⟨(R u7 Z1145 7),Z5298,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5673,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3317,Z6466,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z398 1),(R Z4952 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1554,(R Z5387 u90 90),Z1554,Z1554⟩,⟨(R (R Z2316 u46 46) u61 61),Z5806,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3611,(R (R Z6678 u104 104) u111 111),Z3611,Z3611⟩⟩,⟨⟨Z625,(R (R Z5087 u84 84) u90 90),Z625,Z625⟩,⟨Z1762,Z5483,Z1762,Z1762⟩,⟨Z2652,Z6052,Z2652,Z2652⟩,⟨Z3840,(R Z6826 u111 111),Z3840,Z3840⟩⟩,⟨⟨Z877,(R Z5176 u84 84),Z877,Z877⟩,⟨Z1919,(R Z5574 u93 93),Z1919,Z1919⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),Z6238,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩,⟨(R Z4284 u90 90),(R Z7167 u111 111),(R Z4284 u90 90),(R Z4284 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4310 u90 90),Z7218,(R u1 Z5 1)⟩,⟨Z897,(R (R Z5183 u84 84) u117 117),Z897,Z897⟩,⟨Z1924,(R Z5579 u93 93),Z1924,Z1924⟩,⟨(R u121 Z2951 121),(R Z6254 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z190 u84 84),Z4620,(R Z7737 u28 28),(R Z190 u84 84)⟩,⟨Z1193,(R Z5309 u117 117),Z1193,Z1193⟩,⟨Z2183,Z5680,Z2183,Z2183⟩,⟨Z3324,Z6480,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z424 65),(R Z4970 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1568,(R Z5394 u90 90),Z1568,Z1568⟩,⟨(R Z2344 u111 111),(R Z5828 u117 117),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3633,(R Z6692 u111 111),Z3633,Z3633⟩⟩,⟨⟨(R Z649 u93 93),(R Z5092 u84 84),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1779,Z5497,Z1779,Z1779⟩,⟨Z2659,(R Z6062 u28 28),Z2659,Z2659⟩,⟨Z3861,(R Z6841 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4370 u93 93),Z7326,(R u65 Z24 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5201 u90 90),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u7 Z1984 7),Z5597,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6354,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z287,Z4692,(R Z7777 u104 104),Z287⟩,⟨(R u57 Z1239 57),(R (R Z5335 u90 90) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2224,Z5701,Z2224,Z2224⟩,⟨Z3382,(R Z6534 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z493,Z4994,Z493,Z493⟩,⟨(R u30 Z1608 30),(R (R Z5413 u90 90) u117 117),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2404,Z5867,Z2404,Z2404⟩,⟨Z3672,(R Z6745 u111 111),Z3672,Z3672⟩⟩,⟨⟨(R u7 Z719 7),(R Z5115 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1815,(R Z5516 u93 93),Z1815,Z1815⟩,⟨(R u52 Z2676 52),Z6100,(R u52 Z2676 52),(R u52 Z2676 52)⟩,⟨Z4074,Z6863,Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4440,Z7572,(R u1 Z40 1)⟩,⟨Z1046,(R (R Z5231 u93 93) u117 117),Z1046,Z1046⟩,⟨Z2047,Z5624,Z2047,Z2047⟩,⟨(R u121 Z3055 121),Z6386,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4906 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1387,(R Z5351 u90 90),Z1387,Z1387⟩,⟨Z2254,Z5753,Z2254,Z2254⟩,⟨Z3443,Z6580,Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z5053 u117 117),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u65 Z1700 65),Z5432,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z5984,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3733,Z6771,Z3733,Z3733⟩⟩,⟨⟨(R u80 Z794 80),(R Z5135 u84 84),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1831,(R Z5534 u93 93),Z1831,Z1831⟩,⟨Z2826,Z6144,Z2826,Z2826⟩,⟨(R Z4154 u84 84),Z6892,(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4508,(R Z7602 u111 111),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1123 u94 94),Z5275,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2121 121),Z5652,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3198 126),(R Z6432 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4940 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5376 u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u76 Z2281 76),Z5786,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3524,(R Z6642 u111 111),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5076 u84 84) u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1749,Z5457,Z1749,Z1749⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6020 u111 111),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3801,Z6810,Z3801,Z3801⟩⟩,⟨⟨(R u65 Z840 65),(R Z5158 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5560 u93 93),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z2876 u87 87),(R Z6196 u28 28),(R Z2876 u87 87),(R Z2876 u87 87)⟩,⟨(R Z4200 u93 93),(R (R Z6996 u28 28) u104 104),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4330,(R (R Z7252 u28 28) u104 104),(R u1 Z10 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5187 u84 84) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1937,(R (R Z5583 u93 93) u117 117),Z1937,Z1937⟩,⟨(R u121 Z2955 121),Z6264,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4640,(R (R Z7743 u28 28) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1205,(R Z5315 u90 90),Z1205,Z1205⟩,⟨Z2188,Z5686,Z2188,Z2188⟩,⟨Z3341,(R Z6496 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z431 65),(R Z4974 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1578,(R (R Z5399 u90 90) u117 117),Z1578,Z1578⟩,⟨(R u126 Z2377 126),(R Z5834 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3642,Z6714,Z3642,Z3642⟩⟩,⟨⟨Z657,(R (R Z5103 u84 84) u93 93),Z657,Z657⟩,⟨Z1790,Z5502,Z1790,Z1790⟩,⟨(R Z2663 u116 116),Z6070,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3875,(R (R Z6845 u28 28) u111 111),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4380 u93 93),(R Z7358 u28 28),(R u65 Z28 65)⟩,⟨(R u52 Z974 52),(R Z5205 u90 90),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u7 Z1992 7),Z5609,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),(R Z6362 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z293,Z4704,(R Z7791 u111 111),Z293⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5339 u90 90) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2238 u111 111),Z5705,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3388,(R Z6544 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z519,Z5000,Z519,Z519⟩,⟨(R u80 Z1640 80),(R Z5418 u93 93),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2411,Z5956,Z2411,Z2411⟩,⟨Z3691,Z6755,Z3691,Z3691⟩⟩,⟨⟨(R u7 Z725 7),(R Z5121 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1819,(R Z5520 u93 93),Z1819,Z1819⟩,⟨(R u52 Z2680 52),Z6108,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z4116,Z6868,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4450,(R Z7583 u104 104),(R u1 Z45 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5237,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2053,(R Z5634 u117 117),Z2053,Z2053⟩,⟨(R u121 Z3059 121),Z6400,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4915 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1391,(R Z5355 u90 90),Z1391,Z1391⟩,⟨(R Z2267 u12 12),Z5758,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3489,(R Z6592 u111 111),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z581 76),(R Z5061 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1712,Z5437,Z1712,Z1712⟩,⟨(R u57 Z2509 57),(R Z5992 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3750,(R Z6776 u111 111),Z3750,Z3750⟩⟩,⟨⟨(R u80 Z798 80),(R Z5140 u84 84),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u52 Z1835 52),(R Z5542 u93 93),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2842,(R Z6152 u104 104),Z2842,Z2842⟩,⟨(R Z4164 u84 84),(R Z6896 u104 104),(R Z4164 u84 84),(R Z4164 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4548,Z7622,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5283,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2128 121),Z5663,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3231,Z6448,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z363 71),(R Z4945 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5380 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2285,Z5794,Z2285,Z2285⟩,⟨Z3550,(R Z6656 u104 104),Z3550,Z3550⟩⟩,⟨⟨Z609,(R (R Z5080 u84 84) u90 90),Z609,Z609⟩,⟨Z1754,Z5463,Z1754,Z1754⟩,⟨Z2613,Z6034,Z2613,Z2613⟩,⟨Z3823,Z6814,Z3823,Z3823⟩⟩,⟨⟨(R u65 Z849 65),(R Z5164 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,(R Z5564 u93 93),Z1888,Z1888⟩,⟨(R u52 Z2885 52),Z6208,(R u52 Z2885 52),(R u52 Z2885 52)⟩,⟨Z4248,(R Z7130 u28 28),Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4342,Z7261,(R u1 Z16 1)⟩,⟨Z940,(R Z5192 u84 84),Z940,Z940⟩,⟨Z1968,Z5588,Z1968,Z1968⟩,⟨(R u121 Z2959 121),(R Z6274 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4654,(R (R Z7754 u28 28) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1223,(R (R Z5327 u90 90) u93 93),Z1223,Z1223⟩,⟨Z2198,Z5692,Z2198,Z2198⟩,⟨Z3355,Z6512,Z3355,Z3355⟩⟩,⟨⟨(R Z461 u12 12),(R Z4978 u93 93),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1589,(R Z5403 u90 90),Z1589,Z1589⟩,⟨(R u126 Z2386 126),Z5841,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3649,(R Z6726 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z5107 u84 84) u93 93),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1797,Z5508,Z1797,Z1797⟩,⟨(R u52 Z2668 52),Z6078,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3883,(R Z6851 u104 104),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4404 u93 93),(R Z7491 u28 28),(R u65 Z32 65)⟩,⟨Z982,Z5210,Z982,Z982⟩,⟨(R u7 Z1997 7),Z5614,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3031 57),Z6370,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z297,(R Z4712 u117 117),Z7822,Z297⟩,⟨Z1369,(R Z5343 u90 90),Z1369,Z1369⟩,⟨Z2242,Z5731,Z2242,Z2242⟩,⟨Z3415,(R (R Z6552 u28 28) u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z525 76),Z5022,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u1 Z1663 1),(R Z5423 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2423,Z5964,Z2423,Z2423⟩,⟨Z3710,(R Z6759 u104 104),Z3710,Z3710⟩⟩,⟨⟨(R u71 Z742 71),(R Z5127 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1823,(R Z5524 u93 93),Z1823,Z1823⟩,⟨(R u52 Z2684 52),Z6122,(R u52 Z2684 52),(R u52 Z2684 52)⟩,⟨(R Z4130 u84 84),(R Z6882 u111 111),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4474,(R Z7590 u28 28),(R u65 Z65 65)⟩,⟨(R u30 Z1078 30),Z5246,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u57 Z2086 57),Z5642,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3107,(R Z6410 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z329 71),(R Z4921 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1427,(R (R Z5359 u90 90) u117 117),Z1427,Z1427⟩,⟨Z2273,Z5768,Z2273,Z2273⟩,⟨Z3501,Z6614,Z3501,Z3501⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z5067 u84 84),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1729,Z5446,Z1729,Z1729⟩,⟨(R u121 Z2541 121),Z6004,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3756,(R Z6796 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5146 u84 84),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1846,(R Z5550 u93 93),Z1846,Z1846⟩,⟨Z2851,Z6172,Z2851,Z2851⟩,⟨(R Z4171 u84 84),Z6919,(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨Z160,Z4592,(R Z7648 u28 28),Z160⟩,⟨(R u7 Z1139 7),Z5292,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5669,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3258 u111 111) u128 128),(R Z6456 u28 28),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z387,(R Z4949 u90 90),Z387,Z387⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5384 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2289,Z5799,Z2289,Z2289⟩,⟨Z3608,Z6672,Z3608,Z3608⟩⟩,⟨⟨Z620,(R (R (R Z5084 u84 84) u90 90) u117 117),Z620,Z620⟩,⟨Z1759,Z5478,Z1759,Z1759⟩,⟨(R u52 Z2623 52),Z6046,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3835,Z6820,Z3835,Z3835⟩⟩,⟨⟨(R u65 Z856 65),(R Z5171 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,(R Z5570 u93 93),Z1897,Z1897⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6218,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨(R Z4264 u90 90),Z7154,(R Z4264 u90 90),(R Z4264 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4356 u117 117),Z7320,(R u65 Z20 65)⟩,⟨Z958,(R Z5196 u90 90),Z958,Z958⟩,⟨(R Z1975 u118 118),Z5593,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2963 121),(R Z6284 u111 111),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z268,Z4672,(R (R (R Z7760 u28 28) u104 104) u111 111),Z268⟩,⟨(R (R Z1230 u84 84) u87 87),(R (R Z5331 u90 90) u93 93),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2212,Z5696,Z2212,Z2212⟩,⟨Z3373,Z6520,Z3373,Z3373⟩⟩,⟨⟨Z473,(R Z4987 u117 117),Z473,Z473⟩,⟨(R (R Z1603 u87 87) u93 93),(R (R Z5408 u90 90) u117 117),(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨(R u126 Z2393 126),Z5855,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3665,Z6740,Z3665,Z3665⟩⟩,⟨⟨(R u80 Z693 80),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1805,(R Z5512 u93 93),Z1805,Z1805⟩,⟨(R u52 Z2672 52),Z6086,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨(R Z4058 u90 90),Z6857,(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4420 u93 93),(R Z7522 u28 28),(R u1 Z36 1)⟩,⟨Z1023,(R Z5227 u93 93),Z1023,Z1023⟩,⟨(R (R Z2024 u104 104) u111 111),Z5618,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u121 Z3045 121),Z6378,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z311 7),Z4728,(R Z7837 u111 111),(R u7 Z311 7)⟩,⟨Z1376,(R Z5347 u90 90),Z1376,Z1376⟩,⟨Z2247,Z5744,Z2247,Z2247⟩,⟨Z3427,(R Z6566 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z545,(R Z5047 u117 117),Z545,Z545⟩,⟨(R u65 Z1692 65),(R (R Z5427 u93 93) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z5976,Z2454,Z2454⟩,⟨Z3719,Z6766,Z3719,Z3719⟩⟩,⟨⟨(R u80 Z787 80),(R Z5131 u84 84),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1827,(R (R Z5528 u93 93) u117 117),Z1827,Z1827⟩,⟨Z2735,Z6134,Z2735,Z2735⟩,⟨(R Z4140 u84 84),Z6888,(R Z4140 u84 84),(R Z4140 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4494,(R (R Z7594 u28 28) u111 111),(R u65 Z69 65)⟩,⟨Z1103,Z5253,Z1103,Z1103⟩,⟨(R u121 Z2112 121),(R Z5647 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3121 u116 116),Z6422,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4931,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u30 Z1449 30),(R Z5366 u90 90),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u76 Z2277 76),Z5774,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3517,Z6632,Z3517,Z3517⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z5072 u84 84),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1740,Z5452,Z1740,Z1740⟩,⟨(R Z2556 u117 117),(R Z6012 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3760,Z6806,Z3760,Z3760⟩⟩,⟨⟨Z811,(R Z5152 u84 84),Z811,Z811⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5555 u93 93) u117 117),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2868,Z6184,Z2868,Z2868⟩,⟨(R Z4182 u84 84),(R Z6982 u28 28),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4603,(R Z7693 u28 28),(R Z165 u12 12)⟩,⟨(R u7 Z1146 7),Z5300,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2164,Z5675,Z2164,Z2164⟩,⟨Z3318,Z6468,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z415 65),Z4960,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1557,(R Z5388 u90 90),Z1557,Z1557⟩,⟨(R (R Z2318 u46 46) u61 61),Z5809,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3613,(R (R Z6680 u104 104) u111 111),Z3613,Z3613⟩⟩,⟨⟨Z632,(R (R Z5088 u84 84) u93 93),Z632,Z632⟩,⟨Z1763,Z5486,Z1763,Z1763⟩,⟨Z2655,Z6054,Z2655,Z2655⟩,⟨Z3854,(R Z6829 u28 28),Z3854,Z3854⟩⟩,⟨⟨Z879,(R Z5178 u84 84),Z879,Z879⟩,⟨(R Z1920 u117 117),(R Z5575 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2945 57),Z6240,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4286 u90 90),Z7175,(R Z4286 u90 90),(R Z4286 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4316 u93 93),(R Z7224 u111 111),(R u1 Z6 1)⟩,⟨Z909,(R Z5184 u84 84),Z909,Z909⟩,⟨Z1925,(R Z5580 u93 93),Z1925,Z1925⟩,⟨(R u121 Z2952 121),(R Z6256 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z194,Z4624,(R (R Z7738 u28 28) u111 111),Z194⟩,⟨Z1195,Z5311,Z1195,Z1195⟩,⟨Z2185,Z5681,Z2185,Z2185⟩,⟨Z3326,(R Z6484 u111 111),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z427 65),(R Z4971 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1571,(R Z5396 u90 90),Z1571,Z1571⟩,⟨(R Z2345 u111 111),Z5829,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3635,Z6700,Z3635,Z3635⟩⟩,⟨⟨(R Z650 u93 93),(R Z5096 u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1787,Z5498,Z1787,Z1787⟩,⟨(R Z2660 u116 116),(R Z6064 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3863,(R Z6842 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4372 u93 93),(R Z7329 u111 111),(R u65 Z25 65)⟩,⟨(R Z969 u87 87),(R Z5202 u90 90),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u7 Z1986 7),Z5599,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,Z6356,Z3018,Z3018⟩⟩,⟨⟨Z290,(R Z4696 u117 117),Z7778,Z290⟩,⟨(R u57 Z1248 57),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2230,(R Z5702 u117 117),Z2230,Z2230⟩,⟨Z3384,(R Z6536 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z514 u12 12),Z4995,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5414 u90 90) u117 117),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2405,Z5868,Z2405,Z2405⟩,⟨Z3675,Z6748,Z3675,Z3675⟩⟩,⟨⟨(R u7 Z720 7),(R Z5118 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1816,(R (R Z5517 u93 93) u117 117),Z1816,Z1816⟩,⟨(R u52 Z2677 52),Z6102,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z4092,(R Z6864 u104 104),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4442,(R Z7575 u111 111),(R u1 Z41 1)⟩,⟨Z1047,(R Z5232 u93 93),Z1047,Z1047⟩,⟨Z2048,(R Z5628 u117 117),Z2048,Z2048⟩,⟨(R u121 Z3056 121),(R Z6390 u111 111),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4907 u84 84) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1388,(R Z5352 u90 90),Z1388,Z1388⟩,⟨Z2256,Z5754,Z2256,Z2256⟩,⟨Z3445,(R Z6584 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z5055,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u65 Z1701 65),Z5434,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u80 Z2493 80),Z5986,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3735,Z6772,Z3735,Z3735⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5136 u84 84),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u52 Z1832 52),(R Z5537 u93 93),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2827,Z6146,Z2827,Z2827⟩,⟨(R Z4156 u84 84),Z6893,(R Z4156 u84 84),(R Z4156 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4510,Z7604,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5278,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2123 121),Z5656,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3205 126),Z6434,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4942 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5377 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2282,Z5791,Z2282,Z2282⟩,⟨Z3545,(R Z6644 u111 111),Z3545,Z3545⟩⟩,⟨⟨Z599,(R (R Z5077 u84 84) u90 90),Z599,Z599⟩,⟨Z1750,Z5459,Z1750,Z1750⟩,⟨(R (R Z2608 u116 116) u118 118),Z6028,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3805,Z6811,Z3805,Z3805⟩⟩,⟨⟨(R u65 Z843 65),(R Z5159 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R Z5561 u93 93),Z1871,Z1871⟩,⟨(R (R Z2877 u87 87) u117 117),Z6200,(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,⟨Z4206,(R Z6997 u28 28),Z4206,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4332,(R Z7253 u28 28),(R u1 Z12 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5189 u84 84) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5584 u93 93),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),Z6266,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4644,(R (R Z7749 u28 28) u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1206,(R Z5321 u90 90),Z1206,Z1206⟩,⟨Z2189,Z5687,Z2189,Z2189⟩,⟨Z3351,Z6500,Z3351,Z3351⟩⟩,⟨⟨Z436,(R (R Z4975 u93 93) u117 117),Z436,Z436⟩,⟨Z1579,(R Z5400 u90 90),Z1579,Z1579⟩,⟨(R u126 Z2380 126),Z5836,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3644,Z6715,Z3644,Z3644⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z5104 u84 84) u93 93),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1791,(R Z5503 u117 117),Z1791,Z1791⟩,⟨(R Z2664 u116 116),Z6072,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3880,(R Z6847 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4390 u93 93),(R Z7367 u111 111),(R u65 Z29 65)⟩,⟨Z976,(R Z5206 u90 90),Z976,Z976⟩,⟨(R u7 Z1993 7),Z5610,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),(R Z6364 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z294,Z4706,(R Z7798 u104 104),Z294⟩,⟨Z1341,(R Z5340 u90 90),Z1341,Z1341⟩,⟨Z2239,Z5706,Z2239,Z2239⟩,⟨Z3390,(R Z6546 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z520 76),Z5001,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u80 Z1649 80),(R Z5419 u93 93),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2413,Z5958,Z2413,Z2413⟩,⟨Z3696,Z6756,Z3696,Z3696⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5122 u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1820,(R Z5521 u93 93),Z1820,Z1820⟩,⟨(R u52 Z2681 52),Z6114,(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨(R Z4121 u84 84),(R Z6871 u111 111),(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4452,Z7587,(R u65 Z62 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z5240,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2054,Z5636,Z2054,Z2054⟩,⟨(R u121 Z3060 121),Z6404,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4916 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1392,(R Z5356 u90 90),Z1392,Z1392⟩,⟨(R Z2268 u12 12),Z5759,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3495,Z6600,Z3495,Z3495⟩⟩,⟨⟨(R u76 Z582 76),(R Z5064 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1723,Z5438,Z1723,Z1723⟩,⟨(R u57 Z2512 57),Z5996,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3752,Z6793,Z3752,Z3752⟩⟩,⟨⟨(R u80 Z799 80),(R Z5141 u84 84),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1836,(R Z5544 u93 93),Z1836,Z1836⟩,⟨Z2848,Z6154,Z2848,Z2848⟩,⟨(R Z4166 u84 84),Z6897,(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4554,(R Z7627 u111 111),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1132 7),Z5284,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2131,Z5665,Z2131,Z2131⟩,⟨(R (R Z3232 u61 61) u64 64),Z6450,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4946 u90 90),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5381 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u76 Z2286 76),Z5795,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3551,Z6658,Z3551,Z3551⟩⟩,⟨⟨Z612,(R (R Z5081 u84 84) u90 90),Z612,Z612⟩,⟨Z1755,Z5467,Z1755,Z1755⟩,⟨(R u52 Z2618 52),Z6036,(R u52 Z2618 52),(R u52 Z2618 52)⟩,⟨Z3824,(R Z6815 u111 111),Z3824,Z3824⟩⟩,⟨⟨(R u65 Z851 65),(R Z5167 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,(R Z5565 u93 93),Z1893,Z1893⟩,⟨Z2888,Z6212,Z2888,Z2888⟩,⟨(R (R Z4258 u90 90) u93 93),(R (R Z7132 u28 28) u104 104),(R (R Z4258 u90 90) u93 93),(R (R Z4258 u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4344,(R Z7262 u111 111),(R u1 Z17 1)⟩,⟨Z941,(R Z5193 u90 90),Z941,Z941⟩,⟨(R (R Z1971 u104 104) u118 118),Z5590,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z2960 121),(R Z6276 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4656,(R Z7755 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1224,(R (R Z5328 u90 90) u93 93),Z1224,Z1224⟩,⟨Z2207,Z5693,Z2207,Z2207⟩,⟨Z3357,(R Z6514 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R Z462 u12 12),Z4979,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1598,(R Z5405 u90 90),Z1598,Z1598⟩,⟨(R u126 Z2388 126),Z5844,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3651,(R Z6728 u111 111),Z3651,Z3651⟩⟩,⟨⟨Z683,(R (R Z5108 u84 84) u93 93),Z683,Z683⟩,⟨Z1799,(R Z5509 u93 93),Z1799,Z1799⟩,⟨(R u52 Z2669 52),Z6080,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3885,(R Z6853 u111 111),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4408 u93 93) u117 117),Z7501,(R u65 Z33 65)⟩,⟨(R u52 Z983 52),(R Z5222 u93 93),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u71 Z2016 71),Z5615,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3032 57),Z6372,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z298,(R Z4716 u117 117),(R Z7823 u104 104),Z298⟩,⟨Z1372,(R Z5344 u90 90),Z1372,Z1372⟩,⟨Z2243,Z5733,Z2243,Z2243⟩,⟨Z3422,(R Z6554 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z526 76),Z5033,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u1 Z1666 1),(R Z5424 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2425,Z5966,Z2425,Z2425⟩,⟨Z3712,Z6760,Z3712,Z3712⟩⟩,⟨⟨(R u71 Z745 71),(R Z5128 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u52 Z1824 52),(R Z5525 u93 93),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2685 52),Z6124,(R u52 Z2685 52),(R u52 Z2685 52)⟩,⟨(R Z4131 u84 84),Z6884,(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4478,(R Z7591 u28 28),(R u65 Z66 65)⟩,⟨Z1079,Z5248,Z1079,Z1079⟩,⟨(R u57 Z2089 57),(R Z5643 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6412 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4924,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u76 Z1430 76),(R Z5360 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2274,Z5769,Z2274,Z2274⟩,⟨Z3503,(R Z6620 u111 111),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z586 76),(R Z5068 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1734,Z5447,Z1734,Z1734⟩,⟨(R u121 Z2542 121),Z6006,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3757,Z6797,Z3757,Z3757⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5148 u84 84),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1848,(R Z5551 u93 93),Z1848,Z1848⟩,⟨Z2856,Z6178,Z2856,Z2856⟩,⟨(R Z4172 u84 84),Z6920,(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4594,(R (R Z7649 u28 28) u111 111),(R Z162 u12 12)⟩,⟨(R u7 Z1141 7),Z5295,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5670,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z3259 u128 128),Z6460,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4950 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5385 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2295,Z5800,Z2295,Z2295⟩,⟨Z3609,(R Z6674 u104 104),Z3609,Z3609⟩⟩,⟨⟨Z621,(R (R Z5085 u84 84) u90 90),Z621,Z621⟩,⟨Z1760,Z5480,Z1760,Z1760⟩,⟨Z2632,Z6048,Z2632,Z2632⟩,⟨Z3837,Z6822,Z3837,Z3837⟩⟩,⟨⟨Z864,(R Z5172 u84 84),Z864,Z864⟩,⟨Z1899,(R Z5571 u93 93),Z1899,Z1899⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z6224 u111 111),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,⟨(R Z4266 u90 90),(R Z7158 u104 104),(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4360,(R Z7322 u28 28),(R u65 Z21 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5198 u90 90),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5594 u117 117),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z2964 121),Z6292,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z269,Z4676,(R (R Z7762 u28 28) u104 104),Z269⟩,⟨(R (R Z1231 u84 84) u87 87),(R (R Z5332 u90 90) u93 93),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2214,(R Z5698 u117 117),Z2214,Z2214⟩,⟨Z3375,(R Z6524 u111 111),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z479 76),Z4989,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1604 u87 87),(R Z5409 u90 90),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R u126 Z2394 126),Z5856,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3666,Z6741,Z3666,Z3666⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5112 u84 84) u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1808,(R Z5513 u93 93),Z1808,Z1808⟩,⟨(R u52 Z2673 52),(R Z6090 u111 111),(R u52 Z2673 52),(R u52 Z2673 52)⟩,⟨(R Z4060 u90 90),(R Z6858 u104 104),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4422,(R (R Z7526 u28 28) u104 104),(R u1 Z37 1)⟩,⟨Z1032,(R Z5228 u93 93),Z1032,Z1032⟩,⟨Z2041,Z5619,Z2041,Z2041⟩,⟨(R u121 Z3046 121),Z6380,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4732,(R (R Z7843 u104 104) u111 111),(R u7 Z314 7)⟩,⟨Z1378,(R (R Z5348 u90 90) u117 117),Z1378,Z1378⟩,⟨Z2248,Z5746,Z2248,Z2248⟩,⟨Z3428,(R Z6568 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z5048,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u65 Z1694 65),(R Z5429 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2459,Z5978,Z2459,Z2459⟩,⟨Z3725,Z6767,Z3725,Z3725⟩⟩,⟨⟨(R u80 Z788 80),(R Z5132 u84 84),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u52 Z1828 52),(R Z5529 u93 93),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6136,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4142 u84 84),Z6889,(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4496,(R Z7596 u28 28),(R u65 Z70 65)⟩,⟨Z1105,Z5256,Z1105,Z1105⟩,⟨(R u121 Z2115 121),(R Z5648 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6424,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4936,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u30 Z1450 30),(R (R Z5369 u90 90) u117 117),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u76 Z2278 76),Z5777,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3519,(R Z6634 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R Z5073 u84 84) u90 90),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1741,Z5453,Z1741,Z1741⟩,⟨Z2560,Z6014,Z2560,Z2560⟩,⟨Z3762,Z6807,Z3762,Z3762⟩⟩,⟨⟨(R u1 Z814 1),(R Z5155 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1866 u104 104),(R Z5557 u93 93),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2873 u87 87) u117 117),Z6188,(R (R Z2873 u87 87) u117 117),(R (R Z2873 u87 87) u117 117)⟩,⟨(R Z4184 u84 84),(R Z6987 u104 104),(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4604,(R Z7734 u28 28),(R Z166 u12 12)⟩,⟨(R u7 Z1148 7),Z5301,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2173,Z5677,Z2173,Z2173⟩,⟨Z3319,Z6472,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z418 65),(R Z4966 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1560,(R Z5389 u90 90),Z1560,Z1560⟩,⟨(R (R Z2320 u46 46) u61 61),Z5810,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3619,(R Z6686 u104 104),Z3619,Z3619⟩⟩,⟨⟨Z638,(R Z5089 u84 84),Z638,Z638⟩,⟨Z1764,Z5487,Z1764,Z1764⟩,⟨Z2656,Z6056,Z2656,Z2656⟩,⟨Z3858,Z6832,Z3858,Z3858⟩⟩,⟨⟨Z882,(R Z5180 u84 84),Z882,Z882⟩,⟨(R Z1921 u117 117),(R Z5576 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6244,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4294 u90 90),Z7179,(R Z4294 u90 90),(R Z4294 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4322,(R Z7248 u28 28),(R u1 Z7 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5185 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1928,(R (R Z5581 u93 93) u117 117),Z1928,Z1928⟩,⟨(R u121 Z2953 121),Z6260,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4630,(R Z7740 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1200,(R (R Z5313 u90 90) u93 93),Z1200,Z1200⟩,⟨Z2186,Z5682,Z2186,Z2186⟩,⟨Z3328,Z6492,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z428 65),(R Z4972 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1574,(R Z5397 u90 90),Z1574,Z1574⟩,⟨Z2346,Z5831,Z2346,Z2346⟩,⟨Z3637,(R Z6708 u111 111),Z3637,Z3637⟩⟩,⟨⟨(R Z651 u93 93),(R Z5101 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1788,(R Z5499 u117 117),Z1788,Z1788⟩,⟨(R Z2661 u116 116),Z6066,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3866,(R (R Z6843 u28 28) u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4374 u93 93),(R Z7353 u28 28),(R u65 Z26 65)⟩,⟨Z971,(R Z5203 u90 90),Z971,Z971⟩,⟨(R u7 Z1987 7),Z5602,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3019 57),Z6358,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z291,Z4700,(R Z7779 u111 111),Z291⟩,⟨(R u121 Z1276 121),(R (R Z5337 u90 90) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2236 u111 111),(R Z5703 u117 117),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3385,(R Z6538 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z515 u12 12),Z4996,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1637,(R Z5415 u90 90),Z1637,Z1637⟩,⟨Z2407,(R Z5871 u117 117),Z2407,Z2407⟩,⟨Z3689,Z6751,Z3689,Z3689⟩⟩,⟨⟨(R u7 Z722 7),(R Z5119 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1817,(R Z5518 u93 93),Z1817,Z1817⟩,⟨(R u52 Z2678 52),Z6104,(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z4102,Z6865,Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4444,(R Z7578 u28 28),(R u1 Z42 1)⟩,⟨Z1049,(R Z5233 u93 93),Z1049,Z1049⟩,⟨Z2051,Z5631,Z2051,Z2051⟩,⟨(R u121 Z3057 121),(R Z6392 u111 111),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4908 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1389,(R Z5353 u90 90),Z1389,Z1389⟩,⟨Z2259,Z5755,Z2259,Z2259⟩,⟨Z3446,Z6586,Z3446,Z3446⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R Z5057 u84 84) u90 90),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u65 Z1703 65),Z5435,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z5988,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3737,Z6773,Z3737,Z3737⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z5137 u84 84),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1833,(R (R Z5538 u93 93) u117 117),Z1833,Z1833⟩,⟨Z2830,Z6148,Z2830,Z2830⟩,⟨(R Z4160 u84 84),Z6894,(R Z4160 u84 84),(R Z4160 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4524,Z7612,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5279,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2125 121),Z5661,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),Z6436,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4943 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5378 u90 90) u117 117),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u76 Z2283 76),(R Z5792 u117 117),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3546,Z6652,Z3546,Z3546⟩⟩,⟨⟨Z603,(R (R Z5078 u84 84) u90 90),Z603,Z603⟩,⟨Z1752,(R Z5460 u117 117),Z1752,Z1752⟩,⟨(R Z2611 u118 118),Z6030,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3806,Z6812,Z3806,Z3806⟩⟩,⟨⟨(R u65 Z845 65),(R Z5160 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1876,(R (R Z5562 u93 93) u117 117),Z1876,Z1876⟩,⟨Z2878,Z6204,Z2878,Z2878⟩,⟨(R Z4240 u117 117),(R Z7031 u111 111),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4334,(R (R Z7254 u28 28) u111 111),(R u1 Z13 1)⟩,⟨Z926,(R Z5190 u84 84),Z926,Z926⟩,⟨Z1957,(R Z5585 u93 93),Z1957,Z1957⟩,⟨(R u121 Z2957 121),Z6268,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4646,(R Z7750 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1207,(R (R Z5323 u90 90) u117 117),Z1207,Z1207⟩,⟨Z2194,Z5688,Z2194,Z2194⟩,⟨Z3352,Z6502,Z3352,Z3352⟩⟩,⟨⟨Z440,(R Z4976 u93 93),Z440,Z440⟩,⟨Z1585,(R Z5401 u90 90),Z1585,Z1585⟩,⟨(R u126 Z2382 126),Z5837,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3645,Z6718,Z3645,Z3645⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z5105 u84 84) u93 93),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1794,(R Z5505 u117 117),Z1794,Z1794⟩,⟨Z2665,Z6074,Z2665,Z2665⟩,⟨Z3881,Z6849,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4392 u93 93),(R Z7392 u111 111),(R u65 Z30 65)⟩,⟨(R u52 Z977 52),(R Z5207 u90 90),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u7 Z1995 7),Z5612,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3029 57),Z6366,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z295,Z4707,Z7799,Z295⟩,⟨Z1358,(R Z5341 u90 90),Z1358,Z1358⟩,⟨(R Z2240 u111 111),Z5707,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3412,(R Z6548 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z522 76),Z5014,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5420 u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2415,Z5960,Z2415,Z2415⟩,⟨Z3707,Z6757,Z3707,Z3707⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5124 u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u52 Z1821 52),(R Z5522 u93 93),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2682 52),Z6118,(R u52 Z2682 52),(R u52 Z2682 52)⟩,⟨(R Z4124 u84 84),(R Z6874 u104 104),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4464,(R Z7588 u28 28),(R u65 Z63 65)⟩,⟨Z1076,(R Z5243 u117 117),Z1076,Z1076⟩,⟨Z2055,Z5637,Z2055,Z2055⟩,⟨Z3071,Z6406,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z326 71),(R Z4918 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1393,(R Z5357 u90 90),Z1393,Z1393⟩,⟨Z2271,Z5761,Z2271,Z2271⟩,⟨Z3498,Z6604,Z3498,Z3498⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z5065 u84 84),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1724,(R Z5439 u117 117),Z1724,Z1724⟩,⟨(R u57 Z2518 57),Z5998,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3753,Z6794,Z3753,Z3753⟩⟩,⟨⟨(R u80 Z800 80),(R Z5142 u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u52 Z1837 52),(R (R Z5547 u93 93) u117 117),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2849,(R Z6160 u111 111),Z2849,Z2849⟩,⟨(R Z4168 u84 84),(R Z6898 u111 111),(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4570,(R Z7631 u111 111),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1135 7),Z5289,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,Z5666,Z2136,Z2136⟩,⟨(R (R Z3233 u61 61) u64 64),Z6452,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4947 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5382 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u76 Z2287 76),Z5796,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3572,Z6660,Z3572,Z3572⟩⟩,⟨⟨Z615,(R (R Z5082 u84 84) u90 90),Z615,Z615⟩,⟨Z1757,Z5472,Z1757,Z1757⟩,⟨(R u52 Z2619 52),Z6038,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3825,Z6817,Z3825,Z3825⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5168 u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,(R Z5567 u93 93),Z1894,Z1894⟩,⟨(R u52 Z2897 52),(R Z6214 u104 104),(R u52 Z2897 52),(R u52 Z2897 52)⟩,⟨(R (R Z4260 u90 90) u93 93),Z7145,(R (R Z4260 u90 90) u93 93),(R (R Z4260 u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4350,(R Z7275 u111 111),(R u1 Z18 1)⟩,⟨Z942,(R (R Z5194 u90 90) u93 93),Z942,Z942⟩,⟨(R (R Z1973 u104 104) u118 118),Z5591,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z2961 121),Z6278,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z247,Z4666,(R (R Z7756 u28 28) u111 111),Z247⟩,⟨Z1228,(R (R Z5329 u90 90) u93 93),Z1228,Z1228⟩,⟨Z2209,(R Z5694 u117 117),Z2209,Z2209⟩,⟨Z3359,(R Z6516 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z467 76),Z4981,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5406 u90 90),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u126 Z2390 126),(R Z5849 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3661,Z6731,Z3661,Z3661⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z5109 u84 84) u93 93),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1802,(R Z5510 u93 93),Z1802,Z1802⟩,⟨(R u52 Z2670 52),(R Z6082 u104 104),(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3886,Z6855,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4412 u93 93),(R Z7512 u28 28),(R u65 Z34 65)⟩,⟨(R u52 Z986 52),(R Z5223 u93 93),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u71 Z2019 71),Z5616,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),Z6374,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4720 u117 117),(R Z7827 u111 111),(R u7 Z304 7)⟩,⟨Z1373,(R Z5345 u90 90),Z1373,Z1373⟩,⟨Z2244,Z5737,Z2244,Z2244⟩,⟨Z3424,(R (R Z6558 u28 28) u111 111),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z529 76),Z5042,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u1 Z1672 1),(R Z5425 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2426,Z5968,Z2426,Z2426⟩,⟨Z3713,(R Z6761 u111 111),Z3713,Z3713⟩⟩,⟨⟨(R u71 Z748 71),(R Z5129 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1825,(R Z5526 u93 93),Z1825,Z1825⟩,⟨(R u52 Z2686 52),Z6128,(R u52 Z2686 52),(R u52 Z2686 52)⟩,⟨(R Z4132 u84 84),Z6885,(R Z4132 u84 84),(R Z4132 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4484,(R (R Z7592 u28 28) u104 104),(R u65 Z67 65)⟩,⟨Z1082,Z5251,Z1082,Z1082⟩,⟨(R u57 Z2095 57),Z5644,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6416,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4927,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u76 Z1439 76),(R Z5361 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2275 76),Z5771,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3505,Z6628,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z587 76),(R Z5070 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1735,Z5448,Z1735,Z1735⟩,⟨(R u121 Z2547 121),Z6008,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3758,Z6799,Z3758,Z3758⟩⟩,⟨⟨(R u80 Z804 80),(R Z5150 u84 84),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1853,(R Z5553 u93 93),Z1853,Z1853⟩,⟨Z2857,Z6180,Z2857,Z2857⟩,⟨(R (R Z4176 u84 84) u117 117),(R Z6961 u28 28),(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4596,(R Z7682 u111 111),(R Z163 u12 12)⟩,⟨(R u7 Z1143 7),Z5296,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5672,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3260 u111 111) u128 128),Z6464,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4951 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1553,(R (R Z5386 u90 90) u117 117),Z1553,Z1553⟩,⟨Z2310,Z5802,Z2310,Z2310⟩,⟨Z3610,(R Z6676 u104 104),Z3610,Z3610⟩⟩,⟨⟨Z623,(R (R Z5086 u84 84) u90 90),Z623,Z623⟩,⟨Z1761,Z5481,Z1761,Z1761⟩,⟨Z2651,Z6050,Z2651,Z2651⟩,⟨Z3839,Z6823,Z3839,Z3839⟩⟩,⟨⟨Z875,(R Z5173 u84 84),Z875,Z875⟩,⟨Z1902,(R Z5572 u93 93),Z1902,Z1902⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6232,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨(R Z4278 u90 90),(R Z7163 u104 104),(R Z4278 u90 90),(R Z4278 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4364,Z7323,(R u65 Z22 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5199 u90 90),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1977,Z5595,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6350,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z270,Z4684,(R (R Z7763 u28 28) u111 111),Z270⟩,⟨(R Z1232 u87 87),(R (R Z5333 u90 90) u93 93),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2217,Z5699,Z2217,Z2217⟩,⟨Z3378,Z6530,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z481 76),Z4990,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1605 u87 87) u93 93),(R Z5410 u90 90),(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨Z2396,Z5860,Z2396,Z2396⟩,⟨Z3668,(R Z6743 u104 104),Z3668,Z3668⟩⟩,⟨⟨Z705,(R (R Z5113 u84 84) u93 93),Z705,Z705⟩,⟨Z1813,(R Z5514 u93 93),Z1813,Z1813⟩,⟨(R u52 Z2674 52),(R Z6092 u111 111),(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨(R Z4066 u93 93),Z6859,(R Z4066 u93 93),(R Z4066 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4432,(R Z7568 u28 28),(R u1 Z38 1)⟩,⟨Z1038,(R Z5229 u93 93),Z1038,Z1038⟩,⟨Z2042,(R Z5621 u117 117),Z2042,Z2042⟩,⟨(R u121 Z3047 121),(R Z6382 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4904 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1381,(R Z5349 u90 90),Z1381,Z1381⟩,⟨Z2250,Z5750,Z2250,Z2250⟩,⟨Z3430,Z6572,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z574 76),Z5049,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1695 65),(R Z5430 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5980,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3729,(R Z6769 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z5133 u84 84),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1829,(R Z5530 u93 93),Z1829,Z1829⟩,⟨(R (R Z2744 u54 54) u61 61),Z6138,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4144 u84 84),Z6890,(R Z4144 u84 84),(R Z4144 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4504,Z7598,(R u65 Z71 65)⟩,⟨Z1108,Z5268,Z1108,Z1108⟩,⟨(R u121 Z2117 121),(R Z5649 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6428,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4938 u90 90) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u30 Z1455 30),(R Z5372 u90 90),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2279,Z5781,Z2279,Z2279⟩,⟨Z3521,(R Z6636 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1744,Z5455,Z1744,Z1744⟩,⟨(R u52 Z2576 52),Z6016,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3763,(R Z6808 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u1 Z817 1),(R Z5156 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5558 u93 93),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R Z2874 u87 87) u117 117),Z6192,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨(R Z4188 u84 84),(R Z6992 u28 28),(R Z4188 u84 84),(R Z4188 u84 84)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4616,(R Z7735 u28 28),(R u76 Z182 76)⟩,⟨(R u7 Z1149 7),Z5302,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2177,Z5678,Z2177,Z2177⟩,⟨Z3321,(R Z6476 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z421 65),(R Z4967 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1564,(R Z5390 u90 90),Z1564,Z1564⟩,⟨Z2330,Z5815,Z2330,Z2330⟩,⟨Z3620,(R Z6688 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R Z646 u93 93),(R Z5090 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1765,Z5491,Z1765,Z1765⟩,⟨Z2657,Z6058,Z2657,Z2657⟩,⟨Z3859,(R Z6839 u28 28),Z3859,Z3859⟩⟩,⟨⟨Z885,(R Z5181 u84 84),Z885,Z885⟩,⟨(R Z1922 u117 117),(R (R Z5577 u93 93) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2949 121),Z6248,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4304 u90 90),(R Z7185 u111 111),(R Z4304 u90 90),(R Z4304 u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35449 ok35449)
