import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s25863 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7084324429206577840156) (lf 155653) (lf 155653)) (node (lf 12416491657) (lf 8412724209487914467392) (lf 12416491657) (lf 12416491657)) (node (lf 5302214727) (lf 1103489671851704356) (lf 5302214727) (lf 5302214727)) (node (lf 3522845) (lf 7969885246033140170794) (lf 3522845) (lf 3522845))) (node (node (lf 112161730035853) (lf 125354795368476) (lf 112161730035853) (lf 112161730035853)) (node (lf 12550840499) (lf 8855473099850629562452) (lf 12550840499) (lf 12550840499)) (node (lf 122060489244826) (lf 1103500669115629636) (lf 122060489244826) (lf 122060489244826)) (lf 3408225)) (node (node (lf 13745439023113) (lf 981890283963154484) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107357) (lf 1144040764490956900) (lf 12685107357) (lf 12685107357)) (node (lf 1108016365720617126) (lf 828744804740546580) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 17047175179)) (node (node (lf 35736342700049) (lf 125356540198966) (lf 35736342700049) (lf 35736342700049)) (node (lf 125908377182403) (lf 90169885884436) (lf 125908377182403) (lf 125908377182403)) (node (lf 206716307046488) (lf 891813891624452122) (lf 206716307046488) (lf 206716307046488)) (lf 954863182198259736))) (node (node (node (lf 1089541) (lf 1144013271868014620) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 9150666030031676768320) (lf 1417261) (lf 1417261)) (node (lf 131956429430988) (lf 1103490771497566246) (lf 131956429430988) (lf 131956429430988)) (node (lf 3178801) (lf 8781623053369664536624) (lf 3178801) (lf 3178801))) (node (node (lf 5436088337) (lf 9150395803058917769260) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447573) (lf 1080987063388209238) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287299617) (lf 1103503968992739416) (lf 53332287299617) (lf 53332287299617)) (lf 3441009)) (node (node (lf 155032951603210) (lf 1008905279020646452) (lf 155032951603210) (lf 155032951603210)) (node (lf 140200686117047) (lf 16442785800) (lf 140200686117047) (lf 140200686117047)) (node (lf 1080994217999302828) (lf 8781541973183208931348) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1117015860944044043)) (node (node (lf 11476967587) (lf 1080976073238118476) (lf 11476967587) (lf 11476967587)) (node (lf 15503777987) (lf 87970996813846) (lf 15503777987) (lf 15503777987)) (node (lf 140203773386943) (lf 7969876233336327274528) (lf 140203773386943) (lf 140203773386943)) (lf 139650862153752))) (node (node (node (lf 11074183301) (lf 7822338307344378200092) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577741) (lf 8855464088253328293964) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307415701) (lf 134701583761450) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211583) (lf 7674728344649111994430) (lf 3211583) (lf 3211583))) (node (node (lf 46730922074131) (lf 1144026467081486380) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015777091735) (lf 1026943874973335648) (lf 105015777091735) (lf 105015777091735)) (node (lf 15369789603) (lf 7674521149379438624776) (lf 15369789603) (lf 15369789603)) (lf 5771558923)) (node (node (lf 10477894764999764770828) (lf 9150611980239078457396) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115557171377) (lf 1103478674856214536) (lf 106115557171377) (lf 106115557171377)) (node (lf 1657386792259289136) (lf 7305676347593705472022) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 1008892084880637976)) (node (node (lf 99517413499043) (lf 1786042) (lf 99517413499043) (lf 99517413499043)) (node (lf 118761216049288) (lf 134700241584150) (lf 118761216049288) (lf 118761216049288)) (node (lf 3178761) (lf 7674728330355460833316) (lf 3178761) (lf 3178761)) (lf 123151745466392))) (node (node (node (lf 221195) (lf 1035913683047989276) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 139652204511316) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348761) (lf 134703463465030) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162443) (lf 8781587036667273412678) (lf 3162443) (lf 3162443))) (node (node (lf 117110136348821) (lf 8486529189186280128556) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622837) (lf 139654621511800) (lf 16711622837) (lf 16711622837)) (node (lf 1099008066820014244) (lf 828750301761896460) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 98961818288139)) (node (node (lf 846764701413179532) (lf 139650460467254) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 14161600707) (lf 1103473177566429196) (lf 14161600707) (lf 14161600707)) (node (lf 1859795) (lf 8781541974282720559126) (lf 1859795) (lf 1859795)) (lf 11543085080)) (node (node (lf 10847144907794593103878) (lf 2080954) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130306155323595) (lf 1103486373048336416) (lf 130306155323595) (lf 130306155323595)) (node (lf 3227925) (lf 7674737338654227218470) (lf 3227925) (lf 3227925)) (lf 139653009899544)))) (node (node (node (node (lf 548875) (lf 8264916049926136627228) (lf 548875) (lf 548875)) (node (lf 101166211170440) (lf 1144037463540105280) (lf 101166211170440) (lf 101166211170440)) (node (lf 7449731143) (lf 114360215797796) (lf 7449731143) (lf 7449731143)) (node (lf 3195173) (lf 972870984980430890) (lf 3195173) (lf 3195173))) (node (node (lf 647185) (lf 126454307012636) (lf 647185) (lf 647185)) (node (lf 12282388643) (lf 136353669906516) (lf 12282388643) (lf 12282388643)) (node (lf 1826911) (lf 1103492972668338246) (lf 1826911) (lf 1826911)) (lf 3514795)) (node (node (lf 48929945346057) (lf 112162266251316) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685058221) (lf 9150666049822886068324) (lf 12685058221) (lf 12685058221)) (node (lf 66528037642343) (lf 828750302298767380) (lf 66528037642343) (lf 66528037642343)) (lf 14227767307)) (node (node (lf 10625756967207516209168) (lf 126456051843126) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15369674949) (lf 1103486372243030036) (lf 15369674949) (lf 15369674949)) (node (lf 136905775325369) (lf 8781541976481743814682) (lf 136905775325369) (lf 136905775325369)) (lf 112162668904472))) (node (node (node (lf 4630585349) (lf 954865386053599260) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 8265096220299510841420) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 1103503965637296166) (lf 14698569923) (lf 14698569923)) (node (lf 3309873) (lf 936857586492899398) (lf 3309873) (lf 3309873))) (node (node (lf 1812111379) (lf 954865387127341100) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 15301640278) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12986944728738332016672) (lf 134705073422430) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3375481)) (node (node (lf 102814874558611) (lf 1026940573888315444) (lf 102814874558611) (lf 102814874558611)) (node (lf 17114325179) (lf 2007224) (lf 17114325179) (lf 17114325179)) (node (lf 140203907735783) (lf 936830093333495828) (lf 140203907735783) (lf 140203907735783)) (lf 139653278367755)) (node (node (lf 12013887651) (lf 1008922877246570580) (lf 12013887651) (lf 12013887651)) (node (lf 13356277897) (lf 91269531746326) (lf 13356277897) (lf 13356277897)) (node (lf 140203706269886) (lf 7674737335355692335136) (lf 140203706269886) (lf 140203706269886)) (lf 1117004865827602456))) (node (node (node (lf 73735) (lf 1144026466007744540) (lf 73735) (lf 73735)) (node (lf 8707709976289488486540) (lf 9150621000632472748108) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1098997070629994644) (lf 1103489672657010736) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3350935) (lf 7969903271426765963326) (lf 3350935) (lf 3350935))) (node (node (lf 29138736029701) (lf 116559775957036) (lf 29138736029701) (lf 29138736029701)) (node (lf 9076653869361651925158) (lf 15302606948) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876069) (lf 828750301493461000) (lf 1876069) (lf 1876069)) (lf 954848888546885643)) (node (node (lf 1279039888305586188) (lf 9150620987438333214772) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 869299194305118368) (lf 1103490769484300296) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 132507057660081) (lf 7674638250666331865110) (lf 132507057660081) (lf 132507057660081)) (lf 1116978477548142616)) (node (node (lf 11611185285) (lf 15033909344) (lf 11611185285) (lf 11611185285)) (node (lf 119860459299010) (lf 96767358402586) (lf 119860459299010) (lf 119860459299010)) (node (lf 3293449) (lf 7969903257133114802212) (lf 3293449) (lf 3293449)) (lf 131948912230424))) (node (node (node (lf 42334217805837) (lf 1008926173768187932) (lf 42334217805837) (lf 42334217805837)) (node (lf 62126769446957) (lf 1080983771564343380) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426865689) (lf 1507432) (lf 66526426865689) (lf 66526426865689)) (node (lf 3490125) (lf 8191291228506517274698) (lf 3490125) (lf 3490125))) (node (node (lf 954862087519248530) (lf 9150620983040286703660) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 103916399648939) (lf 9150612004428334268512) (lf 103916399648939) (lf 103916399648939)) (node (lf 57731273252903) (lf 7453250294686092181516) (lf 57731273252903) (lf 57731273252903)) (lf 1080962874132037643)) (node (node (lf 1826977) (lf 1144026467752575030) (lf 1826977) (lf 1826977)) (node (lf 8338874188302428700867) (lf 1103490769752735756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2040053) (lf 7969930271034297679894) (lf 2040053) (lf 2040053)) (lf 819754091852234776)) (node (node (lf 12282290339) (lf 112163071557696) (lf 12282290339) (lf 12282290339)) (node (lf 130306155323589) (lf 1103496268653133856) (lf 130306155323589) (lf 130306155323589)) (node (lf 3293463) (lf 936839988938145830) (lf 3293463) (lf 3293463)) (lf 1117018059967332376)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6715425576528734748700) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994466657705893576714) (lf 9150611986836148224064) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 62128917192781) (lf 134701181108260) (lf 62128917192781) (lf 62128917192781)) (node (lf 3260711) (lf 7674701315354766327856) (lf 3260711) (lf 3260711))) (node (node (lf 1140957193) (lf 131951865233436) (lf 1140957193) (lf 1140957193)) (node (lf 6863008549520194945170) (lf 1144050659022012500) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15101321435) (lf 134703462809670) (lf 15101321435) (lf 15101321435)) (lf 3539301)) (node (node (lf 48930482233353) (lf 981901279079596084) (lf 48930482233353) (lf 48930482233353)) (node (lf 1564735) (lf 136354877866086) (lf 1564735) (lf 1564735)) (node (lf 1621361844068098150) (lf 720657311219318804) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 123151745466379)) (node (node (lf 15101075617) (lf 17047142454) (lf 15101075617) (lf 15101075617)) (node (lf 117111747289221) (lf 1103496267847827476) (lf 117111747289221) (lf 117111747289221)) (node (lf 136905573990584) (lf 7674584212968361459744) (lf 136905573990584) (lf 136905573990584)) (lf 1523736))) (node (node (node (lf 4630683653) (lf 12483526684) (lf 4630683653) (lf 4630683653)) (node (lf 1351106279510409228) (lf 13690912844) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 48933972254741) (lf 1103478677137915946) (lf 48933972254741) (lf 48933972254741)) (node (lf 3473717) (lf 936859785516154954) (lf 3473717) (lf 3473717))) (node (node (lf 12013707411) (lf 8265006130714777223212) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 15435874390) (lf 1499191) (lf 1499191)) (node (lf 123709622460577) (lf 828743704423596040) (lf 123709622460577) (lf 123709622460577)) (lf 3473785)) (node (node (lf 14698111123) (lf 8412724202890844700724) (lf 14698111123) (lf 14698111123)) (node (lf 35738356162593) (lf 2007144) (lf 35738356162593) (lf 35738356162593)) (node (lf 139654084813030) (lf 6493974572352735019030) (lf 139654084813030) (lf 139654084813030)) (lf 2080779)) (node (node (lf 55528357404707) (lf 1117009268303659092) (lf 55528357404707) (lf 55528357404707)) (node (lf 14564335813) (lf 12349259798) (lf 14564335813) (lf 14564335813)) (node (lf 3195139) (lf 7969930276531855818784) (lf 3195139) (lf 3195139)) (lf 1008922871206674456))) (node (node (node (lf 1122313) (lf 8412670146501176623132) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 1144050658485141580) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 1103496269726875696) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522881) (lf 8191291225207982391364) (lf 3522881) (lf 3522881))) (node (node (lf 83417800140907063963435012) (lf 1008900880974135340) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653868811560468630) (lf 15436824678) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 195719848296484) (lf 8781397851398063046664) (lf 195719848296484) (lf 195719848296484)) (lf 1116978477548142603)) (node (node (lf 103914386186389) (lf 17047126068) (lf 103914386186389) (lf 103914386186389)) (node (lf 4765294659) (lf 1103503963624030216) (lf 4765294659) (lf 4765294659)) (node (lf 132506990543024) (lf 936849887629803542) (lf 132506990543024) (lf 132506990543024)) (lf 864785690750451736)) (node (node (lf 15369281669) (lf 1080989267377651812) (lf 15369281669) (lf 15369281669)) (node (lf 1679437) (lf 1103500666297057306) (lf 1679437) (lf 1679437)) (node (lf 3244301) (lf 8781623046772594769956) (lf 3244301) (lf 3244301)) (lf 1785880))) (node (node (node (lf 81000834017453136196747268) (lf 139652607737884) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11216124835161333678096) (lf 8855446078252865290324) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16711885013) (lf 1103496270666399806) (lf 16711885013) (lf 16711885013)) (node (lf 3375445) (lf 8781623067663315697738) (lf 3375445) (lf 3375445))) (node (node (lf 1237015) (lf 7822239241346715402292) (lf 1237015) (lf 1237015)) (node (lf 855787295844221098) (lf 1144040764222521440) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 131407143526567) (lf 7969876222341210996748) (lf 131407143526567) (lf 131407143526567)) (lf 12214255623)) (node (node (lf 1564823) (lf 116560447045686) (lf 1564823) (lf 1564823)) (node (lf 55531042086981) (lf 118756651761676) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114800375) (lf 8781623039076013375510) (lf 17114800375) (lf 17114800375)) (lf 98961818288152)) (node (node (lf 11879637157) (lf 1144030866470240320) (lf 11879637157) (lf 11879637157)) (node (lf 936861435992506508) (lf 134700912672800) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3490073) (lf 936849888971980842) (lf 3490073) (lf 3490073)) (lf 139653412601880)))) (node (node (node (node (lf 1335443) (lf 8412526031313100505116) (lf 1335443) (lf 1335443)) (node (lf 11544125602) (lf 1144040762075037760) (lf 11544125602) (lf 11544125602)) (node (lf 15101206733) (lf 12349390886) (lf 15101206733) (lf 15101206733)) (node (lf 3391789) (lf 7969885249331675054128) (lf 3391789) (lf 3391789))) (node (node (lf 2214731785) (lf 1144046257217339420) (lf 2214731785) (lf 2214731785)) (node (lf 169328347742228) (lf 131956025983062) (lf 169328347742228) (lf 169328347742228)) (node (lf 1843297) (lf 134703731245130) (lf 1843297) (lf 1843297)) (lf 3228009)) (node (node (lf 10330573015638421438472) (lf 116560312827956) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 106115691405495) (lf 136355548954736) (lf 106115691405495) (lf 106115691405495)) (node (lf 16175177901) (lf 891813891221798932) (lf 16175177901) (lf 16175177901)) (lf 123159932829707)) (node (node (lf 2617548835) (lf 1080969476168351808) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 1103503964429336596) (lf 1630279) (lf 1630279)) (node (lf 16376496316) (lf 891813892027105312) (lf 16376496316) (lf 16376496316)) (lf 1026926274868150296))) (node (node (node (lf 11074084997) (lf 8412580074508629049372) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 14631403596) (lf 95119232770189) (lf 95119232770189)) (node (lf 186922681532436) (lf 1103490771766001706) (lf 186922681532436) (lf 186922681532436)) (node (lf 3408183) (lf 118759604682840) (lf 3408183) (lf 3408183))) (node (node (lf 14161207443) (lf 918828887755554860) (lf 14161207443) (lf 14161207443)) (node (lf 170428463505430) (lf 16643981398) (lf 170428463505430) (lf 170428463505430)) (node (lf 1013431976446263456) (lf 6272568599774962565128) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3219847)) (node (node (lf 18143888236565) (lf 1144037462734798900) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691421873) (lf 1103469878763061256) (lf 106115691421873) (lf 106115691421873)) (node (lf 62129856716849) (lf 7674584207470803320854) (lf 62129856716849) (lf 62129856716849)) (lf 819740897712504856)) (node (node (lf 10773348927598900822020) (lf 131953878499414) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 118761216065732) (lf 1103496267982045206) (lf 118761216065732) (lf 118761216065732)) (node (lf 3449251) (lf 7674593222366639472676) (lf 3449251) (lf 3449251)) (lf 1080980466318344216))) (node (node (node (lf 1188963496369373188) (lf 9150539909450900865052) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 4228243499) (lf 1035944469373567060) (lf 4228243499) (lf 4228243499)) (node (lf 53332287348821) (lf 134701986414640) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162439) (lf 7969903275824812474438) (lf 3162439) (lf 3162439))) (node (node (lf 117108525670547) (lf 14631141420) (lf 117108525670547) (lf 117108525670547)) (node (lf 136902151184567) (lf 16644784248) (lf 136902151184567) (lf 136902151184567)) (node (lf 1099008066820260036) (lf 972852293282758664) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 11543085063)) (node (node (lf 720662262378037388) (lf 954865387798429750) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624713411) (lf 1103464381473275916) (lf 13624713411) (lf 13624713411)) (node (lf 2007219) (lf 7453376400973216923670) (lf 2007219) (lf 2007219)) (lf 119858310512664)) (node (node (lf 125906229436549) (lf 1080990366889279590) (lf 125906229436549) (lf 125906229436549)) (node (lf 1495239061920104460) (lf 1103473178908606496) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3244303) (lf 101166210678822) (lf 3244303) (lf 3244303)) (lf 1035951066443415576))) (node (node (node (lf 112711552966797) (lf 8855446047466539712540) (lf 112711552966797) (lf 112711552966797)) (node (lf 132504104607917) (lf 8855464092651374805076) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610245066907) (lf 134702925938750) (lf 122610245066907) (lf 122610245066907)) (lf 3539285)) (node (node (lf 10256777044238889312262) (lf 1026922981702271028) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 855786745484361882) (lf 9150666047623862812768) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1108016365720846534) (lf 7969903243938975268876) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 116560715481099)) (node (node (lf 1318945) (lf 1026940574022533174) (lf 1318945) (lf 1318945)) (node (lf 14295802051) (lf 1103464382010146836) (lf 14295802051) (lf 14295802051)) (node (lf 17114783927) (lf 828755800259641370) (lf 17114783927) (lf 17114783927)) (lf 12080021528)) (node (node (lf 11879637129) (lf 1008926176184107072) (lf 11879637129) (lf 11879637129)) (node (lf 5436465227) (lf 1103478676735262756) (lf 5436465227) (lf 5436465227)) (node (lf 3391773) (lf 7674728333653995716650) (lf 3391773) (lf 3391773)) (lf 1117024657037197336))))) (node (node (node (node (node (lf 286725) (lf 7527046286976412385308) (lf 286725) (lf 286725)) (node (lf 12416589961) (lf 123158187999296) (lf 12416589961) (lf 12416589961)) (node (lf 6375989323) (lf 1103490771363348516) (lf 6375989323) (lf 6375989323)) (node (lf 3244321) (lf 8781541985277836836906) (lf 3244321) (lf 3244321))) (node (node (lf 918828892453707908) (lf 8855464061865049227292) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12148170915) (lf 9150621005030519259220) (lf 12148170915) (lf 12148170915)) (node (lf 122060489179290) (lf 1103503967650562116) (lf 122060489179290) (lf 122060489179290)) (lf 3440993)) (node (node (lf 48929945346069) (lf 8412580087702768582708) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953559221) (lf 131956697071716) (lf 12953559221) (lf 12953559221)) (node (lf 9076870067985174806694) (lf 7969669061156398088212) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 12885426187)) (node (node (lf 53330676293657) (lf 8855464076158700388406) (lf 53330676293657) (lf 53330676293657)) (node (lf 14295867589) (lf 1103473178103300116) (lf 14295867589) (lf 14295867589)) (node (lf 25233924200) (lf 972878684917268506) (lf 25233924200) (lf 25233924200)) (lf 1008906378532012056))) (node (node (node (lf 872488965) (lf 7822239228152575868956) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 1144046259633258560) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698586323) (lf 1103496269055787046) (lf 14698586323) (lf 14698586323)) (node (lf 3211569) (lf 972881985465417790) (lf 3211569) (lf 3211569))) (node (node (lf 5436219409) (lf 100067101294636) (lf 5436219409) (lf 5436219409)) (node (lf 101716973625493) (lf 1117015860944044118) (lf 101716973625493) (lf 101716973625493)) (node (lf 1585320401457315920) (lf 134704670769240) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457393)) (node (node (lf 10537361555) (lf 12080300084) (lf 10537361555) (lf 10537361555)) (node (lf 17114341567) (lf 16442884116) (lf 17114341567) (lf 17114341567)) (node (lf 1957999) (lf 7969903248337021779988) (lf 1957999) (lf 1957999)) (lf 15301640199)) (node (node (lf 12013838499) (lf 1117004870257147980) (lf 12013838499) (lf 12013838499)) (node (lf 15436669122) (lf 1103472078725873686) (lf 15436669122) (lf 15436669122)) (node (lf 140204243271902) (lf 8191237162221244547104) (lf 140204243271902) (lf 140204243271902)) (lf 112155958018072))) (node (node (node (lf 13221666949) (lf 8265060165114212745244) (lf 13221666949) (lf 13221666949)) (node (lf 6936768500368374268044) (lf 9150611993433217990732) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1098997070630109380) (lf 1103512761998884906) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3244351) (lf 7453376422963449479230) (lf 3244351) (lf 3244351))) (node (node (lf 46732801122323) (lf 954857684774584364) (lf 46732801122323) (lf 46732801122323)) (node (lf 101717107859607) (lf 15034171488) (lf 101717107859607) (lf 101717107859607)) (node (lf 15504007363) (lf 7969669054559328321544) (lf 15504007363) (lf 15504007363)) (lf 14629928971)) (node (node (lf 1279039888305635348) (lf 1144039661758087220) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115557105825) (lf 134702523547656) (lf 106115557105825) (lf 106115557105825)) (node (lf 132507192107217) (lf 7674611229068567592982) (lf 132507192107217) (lf 132507192107217)) (lf 1026906483658555416)) (node (node (lf 125905692565667) (lf 131956026589296) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 130851950936086) (lf 1663051) (lf 1663051)) (node (lf 3211529) (lf 7674737337554715590692) (lf 3211529) (lf 3211529)) (lf 125351037157400))) (node (node (node (lf 352267) (lf 10469687324) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 1008926177526284372) (lf 1450033) (lf 1450033)) (node (lf 66526426882073) (lf 134704134553680) (lf 66526426882073) (lf 66526426882073)) (node (lf 3391821) (lf 8781623065464292442182) (lf 3391821) (lf 3391821))) (node (node (lf 117110136283269) (lf 125355869110316) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711688377) (lf 8486529217773582450784) (lf 16711688377) (lf 16711688377)) (node (lf 1892455) (lf 7674566187574735667212) (lf 1892455) (lf 1892455)) (lf 119858847449099)) (node (node (lf 1319067) (lf 981890284097372214) (lf 1319067) (lf 1319067)) (node (lf 15235342531) (lf 1103475376589717516) (lf 15235342531) (lf 15235342531)) (node (lf 1859763) (lf 7674755344256643710998) (lf 1859763) (lf 1859763)) (lf 1080958476085461016)) (node (node (lf 10847144912192639614982) (lf 1117024661466447984) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912724082829) (lf 1103489671583268896) (lf 114912724082829) (lf 114912724082829)) (node (lf 3162391) (lf 8781541983078813581350) (lf 3162391) (lf 3162391)) (lf 1035953265466703896)))) (node (node (node (node (lf 286739) (lf 8486276978811053899804) (lf 286739) (lf 286739)) (node (lf 101166882275464) (lf 8486529200181396406336) (lf 101166882275464) (lf 101166882275464)) (node (lf 7449862223) (lf 1103500666968145956) (lf 7449862223) (lf 7449862223)) (node (lf 3227941) (lf 8781623050071129653290) (lf 3227941) (lf 3227941))) (node (node (lf 647179) (lf 8855473069064303984668) (lf 647179) (lf 647179)) (node (lf 12282388627) (lf 17047388244) (lf 12282388627) (lf 12282388627)) (node (lf 53332690001999) (lf 1103496271203270726) (lf 53332690001999) (lf 53332690001999)) (lf 3539297)) (node (node (lf 18143619751945) (lf 8855355988668131672116) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685058205) (lf 1144046262049177700) (lf 12685058205) (lf 12685058205)) (node (lf 66528037642341) (lf 7674566191972782178324) (lf 66528037642341) (lf 66528037642341)) (lf 1117009263874179083)) (node (node (lf 10625756967207516176400) (lf 8855473083357955145782) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 14295801989) (lf 1103489670777962516) (lf 14295801989) (lf 14295801989)) (node (lf 136905708437720) (lf 7969903251635556663322) (lf 136905708437720) (lf 136905708437720)) (lf 116560715481112))) (node (node (node (lf 1409392645) (lf 119859250954268) (lf 1409392645) (lf 1409392645)) (node (lf 1351106279510458404) (lf 116561923440716) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698569875) (lf 134701315325990) (lf 14698569875) (lf 14698569875)) (node (lf 3375413) (lf 972886383511928902) (lf 3375413) (lf 3375413))) (node (node (lf 1812127763) (lf 119859251085356) (lf 1812127763) (lf 1812127763)) (node (lf 9002839869819446395028) (lf 1080989262411497558) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1585320401054597152) (lf 134706147213416) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3408249)) (node (node (lf 120407060603027) (lf 14631206964) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325175) (lf 16443228222) (lf 17114325175) (lf 17114325175)) (node (lf 139654084813030) (lf 8191327227616722354196) (lf 139654084813030) (lf 139654084813030)) (lf 15435874315)) (node (node (lf 15235113123) (lf 1026937275756085332) (lf 15235113123) (lf 15235113123)) (node (lf 14564335815) (lf 93468555034646) (lf 14564335815) (lf 14564335815)) (node (lf 1148553160883421374) (lf 891800694129475616) (lf 1148553160883421374) (lf 1148553160883421374)) (lf 139651667558424))) (node (node (node (lf 188423) (lf 954848888681562140) (lf 188423) (lf 188423)) (node (lf 8707709974640019669132) (lf 136353133035596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232775721031) (lf 1103490772168654896) (lf 52232775721031) (lf 52232775721031)) (node (lf 3408193) (lf 7969930293024530235454) (lf 3408193) (lf 3408193))) (node (node (lf 46730922074117) (lf 8855392013067104190508) (lf 46730922074117) (lf 46730922074117)) (node (lf 9076653869361651925142) (lf 1080989269525135460) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 57731139018789) (lf 720650714149552136) (lf 57731139018789) (lf 57731139018789)) (lf 119857236639755)) (node (node (lf 88521223397525) (lf 1144040761269731380) (lf 88521223397525) (lf 88521223397525)) (node (lf 869299194305052832) (lf 1103492968507588616) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 132507124990160) (lf 7969786155846221561878) (lf 132507124990160) (lf 132507124990160)) (lf 139648445939736)) (node (node (lf 15369347237) (lf 1080987068354396256) (lf 15369347237) (lf 15369347237)) (node (lf 13691871426) (lf 12349292570) (lf 13691871426) (lf 13691871426)) (node (lf 3326217) (lf 7969930278730879074340) (lf 3326217) (lf 3326217)) (lf 136347495612440))) (node (node (node (lf 80999653353768227677749252) (lf 1026940572277702684) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62126769446929) (lf 8412724220483030745172) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526963769369) (lf 134706147819630) (lf 66526963769369) (lf 66526963769369)) (node (lf 3539277) (lf 936859780147445834) (lf 3539277) (lf 3539277))) (node (node (lf 954862087049461892) (lf 136350985551916) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103916399583387) (lf 1144039664710877280) (lf 103916399583387) (lf 103916399583387)) (node (lf 61029808136231) (lf 891813890684928012) (lf 61029808136231) (lf 61029808136231)) (lf 1116991671687872523)) (node (node (lf 1269911) (lf 954863182332723254) (lf 1269911) (lf 1269911)) (node (lf 1613893) (lf 1103492968776024076) (lf 1613893) (lf 1613893)) (node (lf 2007269) (lf 936831192845123606) (lf 2007269) (lf 2007269)) (lf 102266661404696)) (node (node (lf 15503515811) (lf 981901279884902464) (lf 15503515811) (lf 15503515811)) (node (lf 114912724033677) (lf 1103500666699710496) (lf 114912724033677) (lf 114912724033677)) (node (lf 3326231) (lf 8781623047872106397734) (lf 3326231) (lf 3326231)) (lf 139653278367768)))) (node (node (node (node (lf 1204357) (lf 837768497206820892) (lf 1204357) (lf 1204357)) (node (lf 1342097980609806346) (lf 1144039662563393600) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 12396644407632502292496) (lf 1103512761596231716) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3309863) (lf 7674728336952530599984) (lf 3309863) (lf 3309863))) (node (node (lf 2214731789) (lf 136349911810076) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 123159932829782) (lf 1482805) (lf 1482805)) (node (lf 17114603743) (lf 1103512763877933126) (lf 17114603743) (lf 17114603743)) (lf 3457383)) (node (node (lf 10330573015638421454868) (lf 8265096207105371308084) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1432179870104207406) (lf 17047535718) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 1621361844068098148) (lf 8781370836397368541204) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 704519)) (node (node (lf 123708011454621) (lf 9150666024534118629430) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840311429) (lf 114359142055956) (lf 125907840311429) (lf 125907840311429)) (node (lf 2007277) (lf 7674593220167616217120) (lf 2007277) (lf 2007277)) (lf 131953878499352))) (node (node (node (lf 4630814725) (lf 1080966175620202524) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292645) (lf 1117004865827684428) (lf 97318390292645) (lf 97318390292645)) (node (lf 186922882998340) (lf 96768432144426) (lf 186922882998340) (lf 186922882998340)) (node (lf 3506485) (lf 972888582535184458) (lf 3506485) (lf 3506485))) (node (node (lf 14161191059) (lf 105564659515436) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 1080990361923141718) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709958062288) (lf 666607518621007880) (lf 123709958062288) (lf 123709958062288)) (lf 3506553)) (node (node (lf 14698373275) (lf 8486511179185817124916) (lf 14698373275) (lf 14698373275)) (node (lf 175926223028272) (lf 1103458883646619656) (lf 175926223028272) (lf 175926223028272)) (node (lf 17047609574) (lf 828750302432985110) (lf 17047609574) (lf 17047609574)) (lf 1117024657037197319)) (node (node (lf 55528894341157) (lf 139652205330516) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027366537) (lf 1103489670912180246) (lf 14027366537) (lf 14027366537)) (node (lf 3227907) (lf 936836690403262496) (lf 3227907) (lf 3227907)) (lf 1026937269984591896))) (node (node (node (lf 9739988966106397196292) (lf 8486457122796149047324) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228259887) (lf 119860995211348) (lf 4228259887) (lf 4228259887)) (node (lf 1540282755513507862) (lf 1103500667773452336) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3547567) (lf 8191327254005001420868) (lf 3547567) (lf 3547567))) (node (node (lf 83418980732527781374738436) (lf 11543429164) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115288719541) (lf 1080990369036763238) (lf 106115288719541) (lf 106115288719541)) (node (lf 1603338648727093284) (lf 972878683709308936) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 139648445939723)) (node (node (lf 103914386186381) (lf 9150666023434607001652) (lf 103914386186381) (lf 103914386186381)) (node (lf 5033730115) (lf 134699302060040) (lf 5033730115) (lf 5033730115)) (node (lf 2023669) (lf 972878684648833046) (lf 2023669) (lf 2023669)) (lf 918828887084204056)) (node (node (lf 99517413499013) (lf 1117018064396681316) (lf 99517413499013) (lf 99517413499013)) (node (lf 42336231399437) (lf 134700510019610) (lf 42336231399437) (lf 42336231399437)) (node (lf 3326221) (lf 7674638259462424887334) (lf 3326221) (lf 3326221)) (lf 131956025983000))) (node (node (node (lf 95118293049477) (lf 8412724189696705167388) (lf 95118293049477) (lf 95118293049477)) (node (lf 11216124835161333661712) (lf 9150593983432754987092) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16711950553) (lf 114361960628286) (lf 16711950553) (lf 16711950553)) (node (lf 3391829) (lf 8781623070961850581072) (lf 3391829) (lf 3391829))) (node (node (lf 47832447000599) (lf 100067638165556) (lf 47832447000599) (lf 47832447000599)) (node (lf 855787295844221082) (lf 131956428636256) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 135805726941383) (lf 7674737324360576057356) (lf 135805726941383) (lf 135805726941383)) (lf 12214255627)) (node (node (lf 1826967) (lf 1144030865799151670) (lf 1826967) (lf 1826967)) (node (lf 55531042021381) (lf 1103503963892465676) (lf 55531042021381) (lf 55531042021381)) (node (lf 16712130791) (lf 6272613645666841002010) (lf 16712130791) (lf 16712130791)) (lf 119858847449112)) (node (node (lf 12416508069) (lf 119859653034048) (lf 12416508069) (lf 12416508069)) (node (lf 1062963875027697804) (lf 10738270240) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3522841) (lf 972878685991010346) (lf 3522841) (lf 3522841)) (lf 16107044888)))) (node (node (node (node (lf 1597587) (lf 98966515908636) (lf 1597587) (lf 1597587)) (node (lf 12483657899) (lf 131954281152576) (lf 12483657899) (lf 12483657899)) (node (lf 16174948557) (lf 1103486373450989606) (lf 16174948557) (lf 16174948557)) (node (lf 3440941) (lf 8781541988576371720240) (lf 3440941) (lf 3440941))) (node (node (lf 3288473609) (lf 7527082324569524437036) (lf 3288473609) (lf 3288473609)) (node (lf 169328347742228) (lf 1026943867054456918) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332690018385) (lf 1103500669920936016) (lf 53332690018385) (lf 53332690018385)) (lf 3309929)) (node (node (lf 1269787) (lf 8855392017465150701620) (lf 1269787) (lf 1269787)) (node (lf 12953575611) (lf 17047617648) (lf 12953575611) (lf 12953575611)) (node (lf 15906676941) (lf 972878684514615316) (lf 15906676941) (lf 15906676941)) (lf 1785867)) (node (node (lf 2885984291) (lf 954875283671515212) (lf 2885984291) (lf 2885984291)) (node (lf 56630687948871) (lf 134700107366420) (lf 56630687948871) (lf 56630687948871)) (node (lf 140204310388959) (lf 972878685319921696) (lf 140204310388959) (lf 140204310388959)) (lf 12885426200))) (node (node (node (lf 10000375941) (lf 105563585773596) (lf 10000375941) (lf 10000375941)) (node (lf 103915460059277) (lf 9150593979034708475980) (lf 103915460059277) (lf 103915460059277)) (node (lf 1531272257522401300) (lf 1103496269324222506) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3424567) (lf 1071975470918910040) (lf 3424567) (lf 3424567))) (node (node (lf 7748434236364146507923) (lf 981896880496148524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 170427993604118) (lf 2080854) (lf 170427993604118) (lf 170427993604118)) (node (lf 123709555343520) (lf 6493929528659879837704) (lf 123709555343520) (lf 123709555343520)) (lf 3416479)) (node (node (lf 18143888236557) (lf 8486529193584326639668) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389105) (lf 1103472077786349576) (lf 106115691389105) (lf 106115691389105)) (node (lf 62129454063665) (lf 7969732112650693017622) (lf 62129454063665) (lf 62129454063665)) (lf 954848888546885656)) (node (node (lf 11611185315) (lf 136351925076054) (lf 11611185315) (lf 11611185315)) (node (lf 114362498449544) (lf 114359276273686) (lf 114362498449544) (lf 114362498449544)) (node (lf 3482023) (lf 891813892295540772) (lf 3482023) (lf 3482023)) (lf 1117009263874179096))) (node (node (node (lf 1188963496839159814) (lf 1144030864054321180) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 7449468971) (lf 14227783764) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882133) (lf 1103512762401538096) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227975) (lf 8191264204709729747014) (lf 3227975) (lf 3227975))) (node (node (lf 117110136283283) (lf 123156845821996) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711622839) (lf 2080986) (lf 16711622839) (lf 16711622839)) (node (lf 1099008066820260004) (lf 7305586270103599759372) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 11543085067)) (node (node (lf 846764701413228692) (lf 1008908583326974006) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 14161584323) (lf 84671790792716) (lf 14161584323) (lf 14161584323)) (node (lf 2023651) (lf 7674737329858134196246) (lf 2023651) (lf 2023651)) (lf 1008900880973791256)) (node (node (lf 8412526040113556504708) (lf 139653413290086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1495237412451287052) (lf 91270202834976) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3260687) (lf 1071957877524906022) (lf 3260687) (lf 3260687)) (lf 15033171992))) (node (node (node (lf 94568470126724) (lf 9150593952646429409308) (lf 94568470126724) (lf 94568470126724)) (node (lf 16174817457) (lf 9150611997831264501844) (lf 16174817457) (lf 16174817457)) (node (lf 122610245001371) (lf 130854635290686) (lf 122610245001371) (lf 122610245001371)) (lf 3359063)) (node (node (lf 12282159251) (lf 12483723316) (lf 12282159251) (lf 12282159251)) (node (lf 12953559227) (lf 1144046261780742240) (lf 12953559227) (lf 12953559227)) (node (lf 1108016365720846502) (lf 972854492306014220) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 14631256075)) (node (node (lf 35736342732825) (lf 14631223350) (lf 35736342732825) (lf 35736342732825)) (node (lf 15369543875) (lf 1103469879568367636) (lf 15369543875) (lf 15369543875)) (node (lf 16577781943) (lf 7453250302382673575962) (lf 16577781943) (lf 16577781943)) (lf 1080962874132037656)) (node (node (lf 12416508041) (lf 1026940574693621824) (lf 12416508041) (lf 12416508041)) (node (lf 5436465223) (lf 12349374500) (lf 5436465223) (lf 5436465223)) (node (lf 3440925) (lf 7969876238833885413418) (lf 3440925) (lf 3440925)) (lf 139654083772440))))) (node (node (node (node (node (lf 548869) (lf 7822194192156302082076) (lf 548869) (lf 548869)) (node (lf 101166882275492) (lf 8855446067257749012544) (lf 101166882275492) (lf 101166882275492)) (node (lf 7449731147) (lf 1103492970386636836) (lf 7449731147) (lf 7449731147)) (node (lf 3277089) (lf 7969903260431649685546) (lf 3277089) (lf 3277089))) (node (node (lf 139275) (lf 9150611967044938924060) (lf 139275) (lf 139275)) (node (lf 12148170899) (lf 1144040763417215060) (lf 12148170899) (lf 12148170899)) (node (lf 120410617757850) (lf 134703328591940) (lf 120410617757850) (lf 120410617757850)) (lf 3473761)) (node (node (lf 18143619768329) (lf 105565196386356) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953559213) (lf 136354743648356) (lf 12953559213) (lf 12953559213)) (node (lf 62129454243941) (lf 675621314945531924) (lf 62129454243941) (lf 62129454243941)) (lf 13690830859)) (node (node (lf 10625612834976674545680) (lf 9150611981338590085174) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 15369609413) (lf 1103478675661520916) (lf 15369609413) (lf 15369609413)) (node (lf 25233924184) (lf 7453376403172240179226) (lf 25233924184) (lf 25233924184)) (lf 12214255640))) (node (node (node (lf 1409359877) (lf 100066027552796) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 954875276960628812) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 114360350015526) (lf 14295916739) (lf 14295916739)) (node (lf 3244337) (lf 936856486981271620) (lf 3244337) (lf 3244337))) (node (node (lf 1204243) (lf 9150404810258172526636) (lf 1204243) (lf 1204243)) (node (lf 103915996881045) (lf 139653009899606) (lf 103915996881045) (lf 103915996881045)) (node (lf 1585320401457315872) (lf 14496366680) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3482023)) (node (node (lf 12550643867) (lf 1080962874132316212) (lf 12550643867) (lf 12550643867)) (node (lf 12819325111) (lf 16443015204) (lf 12819325111) (lf 12819325111)) (node (lf 62129856897103) (lf 7969930269934786052116) (lf 62129856897103) (lf 62129856897103)) (lf 15301640203)) (node (node (lf 15235063971) (lf 116560715497556) (lf 15235063971) (lf 15235063971)) (node (lf 14027382981) (lf 90170020102166) (lf 14027382981) (lf 14027382981)) (node (lf 140204243271870) (lf 882793494874718240) (lf 140204243271870) (lf 140204243271870)) (lf 1026932871938015256))) (node (node (node (lf 13221798021) (lf 8412634117704157593628) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486564) (lf 126457528238156) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1098997070630109332) (lf 12349472816) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3277119) (lf 7674737351848366751806) (lf 3277119) (lf 3277119))) (node (node (lf 29139004497941) (lf 981901278542725164) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669463) (lf 139653010899040) (lf 135802102669463) (lf 135802102669463)) (node (lf 15504007331) (lf 675614717875765256) (lf 15504007331) (lf 15504007331)) (lf 123151744958475)) (node (node (lf 1279039888305635340) (lf 126455917625396) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115288670369) (lf 1103486371437723656) (lf 106115288670369) (lf 106115288670369)) (node (lf 132507192107185) (lf 7969759134248457289750) (lf 132507192107185) (lf 132507192107185)) (lf 10469212184)) (node (node (lf 125906229436579) (lf 136354073100408) (lf 125906229436579) (lf 125906229436579)) (node (lf 12175202411205714526218) (lf 1103469879971020826) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 3227913) (lf 7969885242734605287460) (lf 3227913) (lf 3227913)) (lf 126450683002904))) (node (node (node (lf 614411) (lf 1080949679992782876) (lf 614411) (lf 614411)) (node (lf 35737416622125) (lf 1026940576035799124) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526963769429) (lf 13960151120) (lf 66526963769429) (lf 66526963769429)) (node (lf 3440973) (lf 8781650087062056714310) (lf 3440973) (lf 3440973))) (node (node (lf 810733704834072708) (lf 9150611975841031946284) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1116998273120780468) (lf 125359358771296) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 61029942616135) (lf 720652913172807692) (lf 61029942616135) (lf 61029942616135)) (lf 12080021515)) (node (node (lf 1319063) (lf 105565330604086) (lf 1319063) (lf 1319063)) (node (lf 14161633475) (lf 1103478675124649996) (lf 14161633475) (lf 14161633475)) (node (lf 1728691) (lf 7969903249436533407766) (lf 1728691) (lf 1728691)) (lf 1116987273641295896)) (node (node (lf 10847144912193109417990) (lf 139654084378736) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 112713566560397) (lf 1103490771094913056) (lf 112713566560397) (lf 112713566560397)) (node (lf 3227927) (lf 7674755353052736733222) (lf 3227927) (lf 3227927)) (lf 15301640216)))) (node (node (node (node (lf 548883) (lf 94568469331996) (lf 548883) (lf 548883)) (node (lf 101166882259080) (lf 125357211287616) (lf 101166882259080) (lf 101166882259080)) (node (lf 1712209) (lf 118758262374436) (lf 1712209) (lf 1712209)) (node (lf 3162407) (lf 891813893100847152) (lf 3162407) (lf 3162407))) (node (node (lf 647215) (lf 9150620974244193681436) (lf 647215) (lf 647215)) (node (lf 12550824099) (lf 9150666041026793046100) (lf 12550824099) (lf 12550824099)) (node (lf 192420978090062) (lf 1103500669249847366) (lf 192420978090062) (lf 192420978090062)) (lf 3391845)) (node (node (lf 48930482233365) (lf 1144026467618357300) (lf 48930482233365) (lf 48930482233365)) (node (lf 12684992669) (lf 1144050660095754340) (lf 12684992669) (lf 12684992669)) (node (lf 1621357445551800420) (lf 7969714097152671875092) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 139652204494859)) (node (node (lf 12953329821) (lf 131953610063926) (lf 12953329821) (lf 12953329821)) (node (lf 15369543813) (lf 1103490770289606676) (lf 15369543813) (lf 15369543813)) (node (lf 136905708437688) (lf 936833391868379162) (lf 136905708437688) (lf 136905708437688)) (lf 14631256088))) (node (node (node (lf 2483134469) (lf 1008908581582143516) (lf 2483134469) (lf 2483134469)) (node (lf 1351106279510458380) (lf 9150539935839179931724) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 981901281160872082) (lf 1103512761730449446) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3391797) (lf 108864000032838) (lf 3391797) (lf 3391797))) (node (node (lf 10134659219) (lf 12483657772) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 1117018059967332438) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123710025179345) (lf 5903624711100845686792) (lf 123710025179345) (lf 123710025179345)) (lf 3424633)) (node (node (lf 120409073885339) (lf 1080983769416859700) (lf 120409073885339) (lf 120409073885339)) (node (lf 1144019871287689398) (lf 16443375696) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 16108085478) (lf 972858890352525332) (lf 16108085478) (lf 16108085478)) (lf 16107044875)) (node (node (lf 8338730055520019054755) (lf 14228602964) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027382921) (lf 1103478675795738646) (lf 14027382921) (lf 14027382921)) (node (lf 3162371) (lf 8781541979780278698016) (lf 3162371) (lf 3162371)) (lf 116554004594712))) (node (node (node (lf 319495) (lf 981901277468983324) (lf 319495) (lf 319495)) (node (lf 8707709976289488437388) (lf 17047322700) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232775720983) (lf 108863462883376) (lf 52232775720983) (lf 52232775720983)) (node (lf 3440961) (lf 8781541999571487998020) (lf 3440961) (lf 3440961))) (node (node (lf 46732801155093) (lf 9150539918246993887276) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076626847213796245654) (lf 1117018066544164964) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 195720049893444) (lf 7305658325498614562824) (lf 195720049893444) (lf 195720049893444)) (lf 1008892084880637963)) (node (node (lf 88521223397517) (lf 131953475846196) (lf 88521223397517) (lf 88521223397517)) (node (lf 869299194036617376) (lf 1103496267042521096) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 132507124990128) (lf 882806692101259286) (lf 132507124990128) (lf 132507124990128)) (lf 810742494416699416)) (node (node (lf 12148056197) (lf 1035953271103864932) (lf 12148056197) (lf 12148056197)) (node (lf 14631403723) (lf 1103489671180615706) (lf 14631403723) (lf 14631403723)) (node (lf 3178765) (lf 936838889426518052) (lf 3178765) (lf 3178765)) (lf 17046355992))) (node (node (node (lf 81000833945388945089052676) (lf 14631010332) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11215908654132681342992) (lf 8486511196778003169364) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101272277) (lf 15973417070) (lf 15101272277) (lf 15101272277)) (node (lf 3178833) (lf 8781587038866296668234) (lf 3178833) (lf 3178833))) (node (node (lf 7822230220957683957892) (lf 17047060524) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015911276699) (lf 126458870415456) (lf 105015911276699) (lf 105015911276699)) (node (lf 1612349146718330950) (lf 972878683977744396) (lf 1612349146718330950) (lf 1612349146718330950)) (lf 139650056749067)) (node (node (lf 1564827) (lf 981901279213813814) (lf 1564827) (lf 1564827)) (node (lf 46734412128323) (lf 1103496267310956556) (lf 46734412128323) (lf 46734412128323)) (node (lf 2007253) (lf 8781587010278994346006) (lf 2007253) (lf 2007253)) (lf 918833285130780696)) (node (node (lf 15503646887) (lf 116561118134336) (lf 15503646887) (lf 15503646887)) (node (lf 130306155323533) (lf 118757993938976) (lf 130306155323533) (lf 130306155323533)) (node (lf 3408153) (lf 7674638261661448142890) (lf 3408153) (lf 3408153)) (lf 15435874328)))) (node (node (node (node (lf 1335429) (lf 7527082315773431414812) (lf 1335429) (lf 1335429)) (node (lf 102815948431523) (lf 126456722931776) (lf 102815948431523) (lf 102815948431523)) (node (lf 12396716465226540220432) (lf 1103478676869480486) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3326247) (lf 7453376415266868084784) (lf 3326247) (lf 3326247))) (node (node (lf 3288473613) (lf 17046929436) (lf 3288473613) (lf 3288473613)) (node (lf 20669964324) (lf 125358956118102) (lf 20669964324) (lf 20669964324)) (node (lf 17114587355) (lf 1103496271471706186) (lf 17114587355) (lf 17114587355)) (lf 3178857)) (node (node (lf 10330573011789929414664) (lf 8412670159695316156468) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 174826644299822) (lf 1144046262183395430) (lf 174826644299822) (lf 174826644299822)) (node (lf 16175177957) (lf 738671709728833556) (lf 16175177957) (lf 16175177957)) (lf 704523)) (node (node (lf 123158188531868) (lf 1026926280639807552) (lf 123158188531868) (lf 123158188531868)) (node (lf 125908377182341) (lf 1103500665894404116) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007229) (lf 8781415878990712094752) (lf 2007229) (lf 2007229)) (lf 17047175192))) (node (node (node (lf 9463472261) (lf 1116994972639232028) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511147) (lf 139651667640396) (lf 103915728511147) (lf 103915728511147)) (node (lf 186922882998292) (lf 12349423658) (lf 186922882998292) (lf 186922882998292)) (node (lf 3522869) (lf 972891881070067792) (lf 3522869) (lf 3522869))) (node (node (lf 10403111059) (lf 1144019870011621420) (lf 10403111059) (lf 10403111059)) (node (lf 1396149973036613654) (lf 139653412601942) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 123709958062240) (lf 6051207670890045292552) (lf 123709958062240) (lf 123709958062240)) (lf 3539321)) (node (node (lf 120409073868947) (lf 123157382692916) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926223028256) (lf 1103463281693196296) (lf 175926223028256) (lf 175926223028256)) (node (lf 1974385) (lf 720658410730946582) (lf 1974385) (lf 1974385)) (lf 139654620708875)) (node (node (lf 55528894275589) (lf 125356808634454) (lf 55528894275589) (lf 55528894275589)) (node (lf 14564237449) (lf 1103490770423824406) (lf 14564237449) (lf 14564237449)) (node (lf 3318163) (lf 972865487422292000) (lf 3318163) (lf 3318163)) (lf 1035944469373550616))) (node (node (node (lf 9739988966106397196292) (lf 116558702215196) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449485359) (lf 1008922871206690900) (lf 7449485359) (lf 7449485359)) (node (lf 1540279456911376406) (lf 118759067680816) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3195205) (lf 8781623064364780814404) (lf 3195205) (lf 3195205))) (node (node (lf 83418980840616371454885892) (lf 1116987273641639980) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416639157) (lf 139653413552230) (lf 12416639157) (lf 12416639157)) (node (lf 125909316706469) (lf 7969885227341442498568) (lf 125909316706469) (lf 125909316706469)) (lf 954857684640038919)) (node (node (lf 88521223348365) (lf 1144046258827952180) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 1103512759717183496) (lf 5033746499) (lf 5033746499)) (node (lf 2007267) (lf 101165136936982) (lf 2007267) (lf 2007267)) (lf 954857684640038936)) (node (node (lf 125906229502117) (lf 139653279072356) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388872717) (lf 130852219371546) (lf 44535388872717) (lf 44535388872717)) (node (lf 3162383) (lf 891813892429758502) (lf 3162383) (lf 3162383)) (lf 17047437336))) (node (node (node (lf 112710479093893) (lf 8486511165991677591580) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953460909) (lf 8486529211176512684116) (lf 12953460909) (lf 12953460909)) (node (lf 136354476007636) (lf 1103500668712976446) (lf 136354476007636) (lf 136354476007636)) (node (lf 3424597) (lf 1071975465952804952) (lf 3424597) (lf 3424597))) (node (node (lf 10256632912558071889926) (lf 9150404814656219037748) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 855787295844155546) (lf 136354475212896) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 135805726941351) (lf 7969885229540465754124) (lf 135805726941351) (lf 135805726941351)) (lf 1116992771199516683)) (node (node (lf 1827007) (lf 12214517814) (lf 1827007) (lf 1827007)) (node (lf 11953868503918561476612) (lf 134699570495500) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16712130743) (lf 8781370839695903424538) (lf 16712130743) (lf 16712130743)) (lf 1008905279020367896)) (node (node (lf 11208532105) (lf 12885606464) (lf 11208532105) (lf 11208532105)) (node (lf 1062962225558880396) (lf 1103473179177041956) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3162395) (lf 7305766430581369323562) (lf 3162395) (lf 3162395)) (lf 16643981336)))) (node (node (node (node (lf 1597603) (lf 8855247889082935050268) (lf 1597603) (lf 1597603)) (node (lf 102266125508770) (lf 136352327729216) (lf 102266125508770) (lf 102266125508770)) (node (lf 132506252353741) (lf 104464745218086) (lf 132506252353741) (lf 132506252353741)) (node (lf 3457325) (lf 7969903263730184568880) (lf 3457325) (lf 3457325))) (node (node (lf 5435957257) (lf 7822230229749414133804) (lf 5435957257) (lf 5435957257)) (node (lf 101716973740181) (lf 1035951066443415638) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332690018337) (lf 134704133898320) (lf 53332690018337) (lf 53332690018337)) (lf 3342697)) (node (node (lf 1270030489893355530) (lf 9150539922645040398388) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 140200686117051) (lf 17047683192) (lf 140200686117051) (lf 140200686117051)) (node (lf 15906676909) (lf 7453376399873705295892) (lf 15906676909) (lf 15906676909)) (lf 136354072559627)) (node (node (lf 2886000675) (lf 119860459159628) (lf 2886000675) (lf 2886000675)) (node (lf 12027664488512300269574) (lf 1103466581167652886) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 140204310388927) (lf 101165808025632) (lf 140204310388927) (lf 140204310388927)) (lf 1080969471201902616))) (node (node (node (lf 11074117765) (lf 9150449837458353291292) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125901) (lf 8486529206778466173004) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307530389) (lf 114360618450986) (lf 119311307530389) (lf 119311307530389)) (node (lf 3522871) (lf 122058139566174) (lf 3522871) (lf 3522871))) (node (node (lf 1220629) (lf 112161729380396) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 1117024657037197398) (lf 101717107957911) (lf 101717107957911)) (node (lf 15504023779) (lf 828744803935240200) (lf 15504023779) (lf 15504023779)) (lf 3383707)) (node (node (lf 18143888187405) (lf 125356405981236) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389089) (lf 1103473177297993736) (lf 106115691389089) (lf 106115691389089)) (node (lf 1657386792662138960) (lf 7674593214670058078230) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 85767678558232)) (node (node (lf 12148056227) (lf 17047175254) (lf 12148056227) (lf 12148056227)) (node (lf 118760544960648) (lf 1103500666028621846) (lf 118760544960648) (lf 118760544960648)) (node (lf 3514795) (lf 972878685588357156) (lf 3514795) (lf 3514795)) (lf 139652204494872))) (node (node (node (lf 1122437) (lf 119857237114908) (lf 1122437) (lf 1122437)) (node (lf 4228243495) (lf 1080980466318360660) (lf 4228243495) (lf 4228243495)) (node (lf 48934106603545) (lf 130853695766576) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293511) (lf 8781560015069509140550) (lf 3293511) (lf 3293511))) (node (node (lf 99516339626117) (lf 9150593961442522431532) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526453) (lf 1117024663613931632) (lf 12953526453) (lf 12953526453)) (node (lf 1099004218327990436) (lf 7969669056758351577100) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 864790088797028363)) (node (node (lf 846764701413228684) (lf 1026922981836488758) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15235326147) (lf 1103469879031496716) (lf 15235326147) (lf 15235326147)) (node (lf 2023635) (lf 7969885235038023893014) (lf 2023635) (lf 2023635)) (lf 1026915279751708696)) (node (node (lf 1368103) (lf 16107651184) (lf 1368103) (lf 1368103)) (node (lf 1495239061920055308) (lf 1103478676466827296) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3293455) (lf 7674728331454972461094) (lf 3293455) (lf 3293455)) (lf 1080987063388209176))) (node (node (node (lf 112160656171140) (lf 1144037461124186140) (lf 112160656171140) (lf 112160656171140)) (node (lf 131954281685164) (lf 1144039663905570900) (lf 131954281685164) (lf 131954281685164)) (node (lf 120410684874907) (lf 1103490773510832196) (lf 120410684874907) (lf 120410684874907)) (lf 3318163)) (node (node (lf 12215050386) (lf 1080966177230815284) (lf 12215050386) (lf 12215050386)) (node (lf 12685107381) (lf 1144050659827318880) (lf 12685107381) (lf 12685107381)) (node (lf 1071983720075411622) (lf 8781623033578455236620) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1523723)) (node (node (lf 53328528777241) (lf 123157516910646) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747289283) (lf 87970862596116) (lf 117111747289283) (lf 117111747289283)) (node (lf 1144050661371723958) (lf 7674611231267590848538) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 1116991671687872536)) (node (node (lf 12416589989) (lf 14631305280) (lf 12416589989) (lf 12416589989)) (node (lf 6376005711) (lf 1103486373316771876) (lf 6376005711) (lf 6376005711)) (node (lf 3473693) (lf 7453376411968333201450) (lf 3473693) (lf 3473693)) (lf 139654620708888))))) (node (node (node (node (node (lf 286731) (lf 981879287236100124) (lf 286731) (lf 286731)) (node (lf 96768164659336) (lf 9150593972437638709312) (lf 96768164659336) (lf 96768164659336)) (node (lf 6375989319) (lf 1103496268921569316) (lf 6375989319) (lf 6375989319)) (node (lf 3326241) (lf 7969930282029413957674) (lf 3326241) (lf 3326241))) (node (node (lf 385041) (lf 1144039660147474460) (lf 385041) (lf 385041)) (node (lf 12550856883) (lf 131955623329876) (lf 12550856883) (lf 12550856883)) (node (lf 999919527894007962) (lf 1103512763743715396) (lf 999919527894007962) (lf 999919527894007962)) (lf 3490145)) (node (node (lf 48930482233367) (lf 8855301945472603127860) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953559197) (lf 17047519332) (lf 12953559197) (lf 12953559197)) (node (lf 66527500755045) (lf 6493974571253223391252) (lf 66527500755045) (lf 66527500755045)) (lf 119860995194891)) (node (node (lf 10625756950164750401552) (lf 1144039661892304950) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13758931077) (lf 12349243412) (lf 13758931077) (lf 13758931077)) (node (lf 206716307046488) (lf 7674737332057157451802) (lf 206716307046488) (lf 206716307046488)) (lf 1116992771199516696))) (node (node (node (lf 2483101701) (lf 864793393506025500) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 981901280690208844) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916691) (lf 1103500667102363686) (lf 14295916691) (lf 14295916691)) (node (lf 3260721) (lf 909835988728627270) (lf 3260721) (lf 3260721))) (node (node (lf 1543675923) (lf 918836590108311596) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 1035953265466703958) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1585320401457250336) (lf 1103512765085892696) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3252619)) (node (node (lf 14698127515) (lf 1116991671688151092) (lf 14698127515) (lf 14698127515)) (node (lf 140200551866551) (lf 16443113520) (lf 140200551866551) (lf 140200551866551)) (node (lf 62129856897071) (lf 8191291198819703324692) (lf 62129856897071) (lf 62129856897071)) (lf 139653278367751)) (node (node (lf 11476983971) (lf 119860996030548) (lf 11476983971) (lf 11476983971)) (node (lf 14564253893) (lf 1103473178237517846) (lf 14564253893) (lf 14564253893)) (node (lf 140204243140798) (lf 7453376406470775062560) (lf 140204243140798) (lf 140204243140798)) (lf 13690830872))) (node (node (node (lf 7231862348606289805445) (lf 112160655638556) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707655931444491223180) (lf 8855473095452583051340) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1098995421161226388) (lf 104465416306736) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3309887) (lf 8781541996272953114686) (lf 3309887) (lf 3309887))) (node (node (lf 46731190542357) (lf 8265096202707324796972) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 1035953273251348580) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1035953273856082082) (lf 6493974564656153624584) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 196619)) (node (node (lf 1279038238836817932) (lf 8855473082258443518004) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 869299194305118384) (lf 1103489669972656136) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 132507191877809) (lf 7305703369191469744150) (lf 132507191877809) (lf 132507191877809)) (lf 1080949679992307736)) (node (node (lf 12148121765) (lf 17047437498) (lf 12148121765) (lf 12148121765)) (node (lf 120410282221763) (lf 93468823470106) (lf 120410282221763) (lf 120410282221763)) (node (lf 3260681) (lf 8781541981979301953572) (lf 3260681) (lf 3260681)) (lf 704536))) (node (node (node (lf 1155085) (lf 139648446414876) (lf 1155085) (lf 1155085)) (node (lf 62126769446959) (lf 14631469140) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287332377) (lf 14497022040) (lf 53332287332377) (lf 53332287332377)) (node (lf 3457357) (lf 7969930299621600002122) (lf 3457357) (lf 3457357))) (node (node (lf 954848892909928580) (lf 8855473077860397006892) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105016045559979) (lf 8855464099248444571744) (lf 105016045559979) (lf 105016045559979)) (node (lf 61029942616103) (lf 738667311682322444) (lf 61029942616103) (lf 61029942616103)) (lf 1080962874132037639)) (node (node (lf 1564833) (lf 112162400469046) (lf 1564833) (lf 1564833)) (node (lf 15235375299) (lf 1103486371706159116) (lf 15235375299) (lf 15235375299)) (node (lf 1108019663920054450) (lf 8191264178321450680342) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 139649519812632)) (node (node (lf 88859811120685952352403462) (lf 139654621249656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886871693) (lf 1103492970118201376) (lf 130305886871693) (lf 130305886871693)) (node (lf 3277079) (lf 7969930279830390702118) (lf 3277079) (lf 3277079)) (lf 1080989262411497496)))) (node (node (node (node (lf 548899) (lf 9150359765465805717532) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 8855464081656258527296) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 1103503965503078436) (lf 62128917192783) (lf 62128917192783)) (node (lf 3227943) (lf 972878686393663536) (lf 3227943) (lf 3227943))) (node (node (lf 9961593105863934033926) (lf 1144040759659118620) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 12550824083) (lf 1144046260975435860) (lf 12550824083) (lf 12550824083)) (node (lf 140202833862875) (lf 1103503967784779846) (lf 140202833862875) (lf 140202833862875)) (lf 3424613)) (node (node (lf 48929945329673) (lf 954862082821095476) (lf 48929945329673) (lf 48929945329673)) (node (lf 7084401006900703232156) (lf 131956831289446) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1621361843598311524) (lf 8191075026037589147668) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 14630436875)) (node (node (lf 15100813469) (lf 136351656640566) (lf 15100813469) (lf 15100813469)) (node (lf 125908377247941) (lf 1103492969312894996) (lf 125908377247941) (lf 125908377247941)) (node (lf 1121531563521802424) (lf 972862188887408666) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 125356808634392))) (node (node (node (lf 4630618117) (lf 1026922980091658268) (lf 4630618117) (lf 4630618117)) (node (lf 1351104630041640972) (lf 1008918473160179788) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1744981) (lf 130853024677926) (lf 1744981) (lf 1744981)) (node (lf 3424565) (lf 1071965575314260038) (lf 3424565) (lf 3424565))) (node (node (lf 10403094675) (lf 1116994973712973868) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424645268) (lf 139653278367830) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123710025179297) (lf 6493920521460625080328) (lf 123710025179297) (lf 123710025179297)) (lf 3449251)) (node (node (lf 12550627475) (lf 139652607934516) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 16443441240) (lf 1581121) (lf 1581121)) (node (lf 17047617775) (lf 8781623037976501747732) (lf 17047617775) (lf 17047617775)) (lf 16643981323)) (node (node (lf 1351717) (lf 1080980471284629588) (lf 1351717) (lf 1351717)) (node (lf 14564253833) (lf 96767089967126) (lf 14564253833) (lf 14564253833)) (node (lf 3187075) (lf 7969903254934091546656) (lf 3187075) (lf 3187075)) (lf 119860995194904))) (node (node (node (lf 581639) (lf 8265096193911231774748) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 9150666036628746534988) (lf 3288719403) (lf 3288719403)) (node (lf 48934106488855) (lf 1103492971191943216) (lf 48934106488855) (lf 48934106488855)) (node (lf 3506497) (lf 7674755369545411149892) (lf 3506497) (lf 3506497))) (node (node (lf 46732801187861) (lf 1144030865128063020) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 139653279334500) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 195720049893412) (lf 7969741112153366380552) (lf 195720049893412) (lf 195720049893412)) (lf 10469212171)) (node (node (lf 86322065875085) (lf 136351522422836) (lf 86322065875085) (lf 86322065875085)) (node (lf 869298094524989600) (lf 1103500665089097736) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 132507124760752) (lf 891813891356016662) (lf 132507124760752) (lf 132507124760752)) (lf 102266124468248)) (node (node (lf 15369412773) (lf 15302344804) (lf 15369412773) (lf 15369412773)) (node (lf 14631395522) (lf 114359544709146) (lf 14631395522) (lf 14631395522)) (node (lf 3195149) (lf 972867686445547556) (lf 3195149) (lf 3195149)) (lf 125358956118040))) (node (node (node (lf 81000834017446539126980612) (lf 1080983767806246940) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124826914795126800) (lf 123159530176596) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 136904298930389) (lf 1103489673596534846) (lf 136904298930389) (lf 136904298930389)) (node (lf 3342673) (lf 8191327257303536304202) (lf 3342673) (lf 3342673))) (node (node (lf 954862087519248516) (lf 9150666019036560490540) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015911211163) (lf 8855473106447699329120) (lf 105015911211163) (lf 105015911211163)) (node (lf 131407143526599) (lf 7305766414088694906892) (lf 131407143526599) (lf 131407143526599)) (lf 119858981683211)) (node (node (lf 1826971) (lf 8265096208204882935862) (lf 1826971) (lf 1826971)) (node (lf 55531042021443) (lf 1103500665357533196) (lf 55531042021443) (lf 55531042021443)) (node (lf 2007221) (lf 972859989864153110) (lf 2007221) (lf 2007221)) (lf 954862082686615576)) (node (node (lf 126456052375714) (lf 8855392024062220468288) (lf 126456052375714) (lf 126456052375714)) (node (lf 1062963875027697860) (lf 1103503965234642976) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3424537) (lf 891813892698193962) (lf 3424537) (lf 3424537)) (lf 1080990361923141656)))) (node (node (node (node (lf 1597573) (lf 981883685282676764) (lf 1597573) (lf 1597573)) (node (lf 102266125508770) (lf 8855473088855513284672) (lf 102266125508770) (lf 102266125508770)) (node (lf 12396716473473078771728) (lf 96768163708966) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3162411) (lf 7674737344151785357360) (lf 3162411) (lf 3162411))) (node (node (lf 5435957261) (lf 9150666010240467468316) (lf 5435957261) (lf 5435957261)) (node (lf 20669964308) (lf 1785942) (lf 20669964308) (lf 20669964308)) (node (lf 139653010940122) (lf 1103500669518282826) (lf 139653010940122) (lf 139653010940122)) (lf 3211625)) (node (node (lf 10330573015638421454856) (lf 8486457135990288580660) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 174826577117230) (lf 1144050660229972070) (lf 174826577117230) (lf 174826577117230)) (node (lf 16175177933) (lf 7674593213570546450452) (lf 16175177933) (lf 16175177933)) (lf 136347495612427)) (node (node (lf 1335331) (lf 12886425664) (lf 1335331) (lf 1335331)) (node (lf 8412670172895966150788) (lf 118757188632596) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1941693) (lf 882806692772347936) (lf 1941693) (lf 1941693)) (lf 119859652853784))) (node (node (node (lf 10000343173) (lf 139650460254236) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292621) (lf 1026940575498928204) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522401300) (lf 104465013653546) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3359031) (lf 1071971072872398928) (lf 3359031) (lf 3359031))) (node (node (lf 12013723795) (lf 7822338316140471222316) (lf 12013723795) (lf 12013723795)) (node (lf 170428463505446) (lf 16107044950) (lf 170428463505446) (lf 170428463505446)) (node (lf 123709957996704) (lf 6124994647185017716744) (lf 123709957996704) (lf 123709957996704)) (lf 3187075)) (node (node (lf 1286173) (lf 8855446060660679245876) (lf 1286173) (lf 1286173)) (node (lf 175926222913568) (lf 1103464381204840456) (lf 175926222913568) (lf 175926222913568)) (node (lf 62129856913457) (lf 7305649325995941199894) (lf 62129856913457) (lf 62129856913457)) (lf 774704900767711256)) (node (node (lf 10773348923200854310916) (lf 1523798) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14564335753) (lf 1103492969447112726) (lf 14564335753) (lf 14564335753)) (node (lf 3326211) (lf 8781623044573571514400) (lf 3326211) (lf 3326211)) (lf 14227767320))) (node (node (node (lf 1188959098322862084) (lf 8855392004271011168284) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3154468903) (lf 1026937269984608340) (lf 3154468903) (lf 3154468903)) (node (lf 1777753) (lf 1103503966308384816) (lf 1777753) (lf 1777753)) (node (lf 3342661) (lf 7674755370644922777670) (lf 3342661) (lf 3342661))) (node (node (lf 99516339626131) (lf 1008926174841929772) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526455) (lf 16107913328) (lf 12953526455) (lf 12953526455)) (node (lf 130307497435301) (lf 8781541966586139164680) (lf 130307497435301) (lf 130307497435301)) (lf 954857684640038923)) (node (node (lf 103914386137229) (lf 918836590779400246) (lf 103914386137229) (lf 103914386137229)) (node (lf 13356277955) (lf 81373255860236) (lf 13356277955) (lf 13356277955)) (node (lf 2007251) (lf 7674728322658879438870) (lf 2007251) (lf 2007251)) (lf 94563771711512)) (node (node (lf 125905692565637) (lf 15436562534) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495239061920104516) (lf 1103472079396962336) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3211535) (lf 972878685722574886) (lf 3211535) (lf 3211535)) (lf 1026943867054456856))) (node (node (node (lf 112711552835717) (lf 123155772080156) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686381) (lf 125358553464916) (lf 16174686381) (lf 16174686381)) (node (lf 122610245066955) (lf 1103503967247908926) (lf 122610245066955) (lf 122610245066955)) (lf 3490133)) (node (node (lf 10256777027746147745798) (lf 918836590645182516) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 846779546229620890) (lf 17047486560) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 131407143297191) (lf 8781541968785162420236) (lf 131407143297191) (lf 131407143297191)) (lf 139650190983175)) (node (node (lf 999903581619568790) (lf 139650191245366) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 11953940561512599404548) (lf 9396092940) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 17114783975) (lf 7674593216869081333786) (lf 17114783975) (lf 17114783975)) (lf 1026919677798285336)) (node (node (lf 12416589991) (lf 139650862334016) (lf 12416589991) (lf 12416589991)) (node (lf 1062963875027648652) (lf 1103475378200330276) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3195163) (lf 7674701312056231444522) (lf 3195163) (lf 3195163)) (lf 2080792)))) (node (node (node (node (lf 106663500726404) (lf 9150395794262824747036) (lf 106663500726404) (lf 106663500726404)) (node (lf 12483649698) (lf 17047224384) (lf 12483649698) (lf 12483649698)) (node (lf 16175079633) (lf 1103489671985922086) (lf 16175079633) (lf 16175079633)) (node (lf 3506477) (lf 7969930285327948841008) (lf 3506477) (lf 3506477))) (node (node (lf 3288604689) (lf 98967589650476) (lf 3288604689) (lf 3288604689)) (node (lf 99517816152213) (lf 15033172054) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332689952801) (lf 1103512764549021776) (lf 53332689952801) (lf 53332689952801)) (lf 3285391)) (node (node (lf 155033018785802) (lf 1144030865664933940) (lf 155033018785802) (lf 155033018785802)) (node (lf 12953575607) (lf 1144050660901060720) (lf 12953575607) (lf 12953575607)) (node (lf 15906480301) (lf 7674737328758622568468) (lf 15906480301) (lf 15906480301)) (lf 15033171979)) (node (node (lf 11208532131) (lf 13691732044) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106338197510) (lf 1103469879702585366) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140204310257855) (lf 7674728328156437577760) (lf 140204310257855) (lf 140204310257855)) (lf 1116998268757737496))) (node (node (node (lf 13221601413) (lf 1144019868937879580) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 125358016593996) (lf 97318390243469) (lf 97318390243469)) (node (lf 117112149942421) (lf 1103500667370799146) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162431) (lf 130854232637544) (lf 3162431) (lf 3162431))) (node (node (lf 29138736029715) (lf 9150503889449974857772) (lf 29138736029715) (lf 29138736029715)) (node (lf 105015777091751) (lf 139654083772502) (lf 105015777091751) (lf 105015777091751)) (node (lf 15369789635) (lf 7305586267904576503816) (lf 15369789635) (lf 15369789635)) (lf 105557411430411)) (node (node (lf 10477894764999764770828) (lf 8855464075059188760628) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115691323553) (lf 1103475376321282056) (lf 106115691323553) (lf 106115691323553)) (node (lf 1657386792662138928) (lf 7969741119849947774998) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 119857236639768)) (node (node (lf 15369281699) (lf 125358956822628) (lf 15369281699) (lf 15369281699)) (node (lf 118761216065672) (lf 118757322850326) (lf 118761216065672) (lf 118761216065672)) (node (lf 3547567) (lf 7305766427282834440228) (lf 3547567) (lf 3547567)) (lf 14630436888))) (node (node (node (lf 106507) (lf 1008892084881113116) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 1117009263874195540) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769431) (lf 12752191550) (lf 66526963769431) (lf 66526963769431)) (node (lf 3342663) (lf 7969930297422576746566) (lf 3342663) (lf 3342663))) (node (node (lf 117108525670533) (lf 1144037462197927980) (lf 117108525670533) (lf 117108525670533)) (node (lf 136902151184565) (lf 139654084640880) (lf 136902151184565) (lf 136902151184565)) (node (lf 9003074083391570215076) (lf 6272586616372495335436) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 954862082686615563)) (node (node (lf 846763051944411276) (lf 12483739702) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13624729795) (lf 1103472078054785036) (lf 13624729795) (lf 13624729795)) (node (lf 2023603) (lf 8191246163922941165590) (lf 2023603) (lf 2023603)) (lf 1035922479140667416)) (node (node (lf 10846928735012479320070) (lf 16644522104) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724082885) (lf 12349341728) (lf 114912724082885) (lf 114912724082885)) (node (lf 3195157) (lf 7453376409769309945894) (lf 3195157) (lf 3195157)) (lf 1117015860944044056))) (node (node (node (lf 112161729912964) (lf 8486529180390187106332) (lf 112161729912964) (lf 112161729912964)) (node (lf 12282405043) (lf 126458065109076) (lf 12282405043) (lf 12282405043)) (node (lf 122060489244874) (lf 1103496271069052996) (lf 122060489244874) (lf 122060489244874)) (lf 3342687)) (node (node (lf 18143619768341) (lf 1116994974249844788) (lf 18143619768341) (lf 18143619768341)) (node (lf 12685107373) (lf 126459138850916) (lf 12685107373) (lf 12685107373)) (node (lf 1108012517094375590) (lf 6493929535256949604372) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 136351925075979)) (node (node (lf 53330676293661) (lf 8486529194683838267446) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311491) (lf 1103472078591655956) (lf 125907840311491) (lf 125907840311491)) (node (lf 2039929) (lf 8191120065332397817882) (lf 2039929) (lf 2039929)) (lf 139650056749080)) (node (node (lf 11879620745) (lf 139652608032832) (lf 11879620745) (lf 11879620745)) (node (lf 7449747535) (lf 104464611000356) (lf 7449747535) (lf 7449747535)) (node (lf 3490077) (lf 7674737340853250474026) (lf 3490077) (lf 3490077)) (lf 6641602571436743295004))))))
set_option maxRecDepth 524288 in
private def p25863 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe8a0d1c1a303b51ae62e280568d6f15bc2b482e48d5f197c1cf4247883e1542121c2470b2e090a353c41b0aa11a9600c80b70552076a34fc139004a014a30bc3eb00fd0d7603182230336185a1adc35d06b6159a34ec1051e650b3e2e085f502390b1e163855f059d185e12786168c47017c311460d80be183234dc04d1dcd023e026808e8b5f013c2d7400b87fa002a20bc253082d177e05485de8d33017c78b46938ad23a82336c3fb0cd916462b4859080af012402b40598092016202ac04900a9077e02681de80df017c037407180be01c208ec061023904860308120873f013c1cf406b80be01aa1cec04f0739047e030811e83c701340f141e7809a079a0f2c04d03c903de02580f681f3012c07c43c580ca0f12036c05f00d9084e03182128c771abc31d45ef8d5e17ba347c6af0d1d198e35d86628c331aec30c45f98d7617e22d9c6a70b651a2635386988c171a9c30545e18d4e1782330c6b71e3d16b635b85ac8ca71adc33046518ca6194231ac6530c69180632986008be7194c2f946878d121a1a33bc6890ced19a634486688bff1a242ff467f8d4a1a4a333c6a50ccd1926324869c8cfb192433f466f8c9219ba32bc6490cad195633e869a8c0b1a7c30245b18d7216c2304c6b90ca916de35c8608802316dc00845b38b6600422d8c5b1002116b62d6801080a702640248052862709641894f358092026c08580250272014a799c0ab01eb012c07a4a4f8082293a26dc56b09b50aae2b782aa855b15bc15644458ada111226cc56b09b113862b584e089bb15ac26e44df8ad6137a224c56d0891110e2b68442888f15b422342a98ade0aa2157c56f055d0a9e2b782a68b1f15a42c741a58ade0692798c3ed0b313cbe28d8598830b04440c34053830a014a796c0ad01f91876352861c9e570c141224ee584a6027c198826c8c2f185c10946478a3e0fba321c643062d176e2ed83168c8719f4323460f84ba01341898ee50c1e1a9c3214f298aba169a793c41b07dd17d635b85f49e4b017c04a8229005a01aa791c0a701fe03d277ec01b072d196e00e839683c301340f0460d8c1a01ba2ecc6590b81023e77e808e8bab023c2ea85d90d6e1a9c2e0865b073a001402b400185660002336c049073d105633684149e43023c2ea86b70b82015a78fc5d5011d3b9e77381e08bb7176c0474ef380923bca78ec5c50c493c6e082809900b7012402d4ef3804e014a309c1050132094400045e980923b7a20bc33104e1002e24f841680030124000867d0c26077c00580031de5000602485c90bd2000277ecefd03c9176e2ed86458d3e191277ac011011e3bd42d8465f8c92197a306c60d011d175e2eb808e9d33023c2098e990ba9177e0128049013204e402a85df01a13c6678a8336830b180c0c24f178092024403580551dff17142e8421180c608422e9c66f0c92174a11fc23f1dfd3c56356864c9e273c443bc8919018e206a788cf11018a033442a4f118f6e033c3a245bd8b7a19da753ceb109491ab635786ac8bbb177404746738d7619ca30bc6171d4e09b2787c507139d3c362838e868bbf177c35c85c29e171adc30b4f098d4e183a301c6030b8b1a9c2e24f0789d611445584f05852a3b5676a85828b9f1ae42e74ee19dc209ba77fc03d00f53bf677e860e9df7013477f460d8baa1adc2e645b5806a01ea2d7c60d0c2616bc2da85c10cba3bea781c5d9011d3bee77d80569e031a9c32d4eff833a0782000c053000203d2311c06b04da173c35c86228bcf179c04745e58d4e179277ec6a70bb1179e2ed85e701e918a62da86289df700141cf4ef982aa1a8a2f1c6b70bc53b7e029808f1dbe1702777ceef0c193bde35b860c8bef1ae42fb46598d6e196277ac6b90bad3bce07a80531de3178c777c6b70b813bb635c85de9dd7027c7714ee98b6a184a773c613011e16d42ee4ee5833a077a771c26d1dc3023c3108edf8d6e1752351c03b00f516ee2dd86a29dbb073c5214edb8a52169231ec56d0706110a2dfc5bf0c793b662b8858d8ad20b8c2c6458b8ad211c42c545bd8b7a1aca76bc17d09493b56355862d8d7618b2769c56f04fe0aa2768c5690b193b3e0d1801e9d9b1a1c2de864f06691af60c183348c6f1af431b462f82fe0cd22dcc62f066a16e43264ecb81e60ae2764c5fb0ceb1abc33a45f18b7a17c2763c5690b153b160c984ba9d8719c433dc6bd0cf53b0617982f51d7f0a3410c4ebd8bf63aee357862e9d73006400d84c69d6f06ac10c4eb588c203cc229426b84d6060419b4eb389463ac635686af0d053abe2b584429d5b0bdc755c1a104313aa618e82f2949f0a7c05880e494930d7c1e44a4786be0f3a521c56f05ba0c0c1534a41815a039251eca3d148214142858a489483293c2838a46947b290c520850914793a9e35b86209d4b0bfc17b463f8d6e18fa751c3050b31179e34f85e6834b0bf414082a68347068c0d285669d43162c2b983a29d3f02cc2164e9d815a039a2c8c4730b213a6e2b485909d331adc3364e978ade073c2704e9586b20f7c1e44e9383b2071400f4e9188d61612747c51f0aae3a3618685989d170c1c2cc4e89834e085a743c5831d0b133c355868d8d761a32741c5571d03147c2cc4e7f88c6161273ece7d14e2116c5504e7d88be119452e4e7b884a109c00f4e7984d2150273bc1a703dd) (q (ReplayFast.packedGroup 6 0x2d6e09686fc8e5f018402f80630e361bf40968bc7047a2d6a38fcf590bfb1c7c2478730828b1b9485c8145217a1bf20a2c7050d9e1c0c0a2871f1eb217f47a941458e0a0184032805f0e5e12cc25a840d02f20f642fe8144a17b1c141e8871b025a120485dc48308520f2a85cc5350dfa1cc485bc31d216b16a42d385770a5942ce2af82f08e5f11b438484730e5e1b1c38a90b1a14242be2de8e7ea15b111c05e829aa15711b425950a98d5a160a853c193096d429609690908e0b429428d8704a14b1c9485286db0a3e1c12852c06300be06cc117861b1d760a52851c287059142860668fdaa13f0dac1dd509d8ae6163281dc3212075426e17e82f0a1330bcc17c82ff1d6d425e2b184fe9e8f0a0417e82f28b5f3d1c2d741e7833a079a4e6c50b0a12273284ac50b0a122bfa849c45b08a91a660118698a123108c240435b8ace0d6c847c4c5003d42362328e84a117069c10c5089833e07ba77ac03f00f5035603080ab1de900c601880d494e71174230846314e5421e2839085a052160a81ec4eb2079420e24083ce8b9b19cc34084aa878b173432983c48c9f0cdc25586870c9d41662009058a103114407b507f84d20cda83ec1fd09b541ee09e907a8b63018c0ce85b0a0f7024c03650798ac2111a83bc38f1f4e111a83acfc70a7941ce159861280df08a403750718a2a403a837c19903bd41b62de84329df705fc255425784ae3bea835c30504993b5676a8296a0d304b414382f2a0cb41942c35067a09e1aaa832c6ab0ce610ea280c4bd09b5000612e800089fb14042ad84fca0c7008c76f50619bde0894706505fa052161a82ec51f00f20fda82dcea70b0d41661aa83c4a0af1aac316829481df0b6c0774f47801e000c7a346098a2a13621bbc3770c12170a2bac51d1d450b662ba82d91da141567cf84ce9e3b3c741374cbd99a6041c65e505381fe32f2680d053020a042c68050539a1204046994fb5861a3ed2828c301025a056a827c62d052d41361318206a0970bf42cc5049897a13fa761c5711da13ad68238ec31d69411e0668fb28b5f16bc0f050458ac215940d65043843e0864820c287207f0bfc179503d84be078281dc5790b4940e603d90378602166281ac3670acd40ce23d8a4883cf095c0f350319e2a161a817c6750c9940b61b383caa057063c25b4fb785f63eda3bbc77710a340ac3a180cd10a140ae06280cf0f651dde3bb8819018e2452814cf9b0d55409e2b88ec6a04b0bec2cc50238a5240862bb85a2a03f0e8c1de458f8aea0b6c2c7501d886e406e33c90198c6a0a6280bc5790642169a80ac597202705740ad9011807601fa807c4bd09b1403614280db0559402e186851f00f20922804c37b071a007a77ec0131df93e7e7cf8690a00f18b414c5005838e090a801c67b08a540060638fda9db715dc76d4fff86060a9a7fec0bd08693fee2b98ed09ff306cc14c4ff78912148c2d44ff586e213327f9c67708653fc61b884329fdf11a47f6c0cd1fd13fae0678fe9852e3f9e31a8fe58d6a16127f1c46d08853f862858e869fbf031414b4fdd83663a1a7edc45d08693f6621a8fd7852e18d433c4fd5884612127a4c4011e913f4e15c85850b7e1ad27c5c56f1f153f462de84349f9f0c147d74e859d0a16027e6c03f00fd394e0d481ab0acd368e03f830d00f916b602681990b5936866d0849b0942368a6d0ce53093e368274ac4811d293f2e73b82069f9314fc7e3c5bb0d613f1602080ea9f8713dc0f74fc19dfe01aa108c4c30af6159a0cdc24f0336088c1084fbf881213941cf4fbd84fe0c2c1544fbb85de085a7dccebb0c993ede18c828705e13ed603c81609e030c447804fb388b210d27d8c68d099d3ebe13a834e9f5b0b8c74d4fab838e0a9a077c5751da103a6077801301d13ea62fc86809f4f158426c4fa5884618f27d1c42308853e8628a85509f3f18d414a4f9d884611127cdc68d09993e6621184469f2f01e47cac12d02bd3e4e1c484489f230c0c0e782ae9f1f05a42594f8d883e12ea7c5c3030b313e2618182a89f0f0e3c26f4f8588b63e0e7be84349f03064c1a44f7f825a1202757c3891d5d3df633b86b30b093dee13d834e9ef3060c2554f7781be111a7bac4c1097e007a7b9c45f0b093dc62328435086602f41b5816107ee05e420684aa9edf108c23f4f6d8aba11fa7b5c2ff0b313da62c28f159e2a0cd27b3c4570b093d9607082ac9ec7033c0a34f61839e0a9a7afc31106693d66032805f1eb13d7613a83469eb73ba42fd4f5988220f627abc26302f20d2a7aac59f05e53d4e030805f1ea305fc0a24f0182f20d22774c6ad0b0917f633385fc800f013432e8f011dd23c0c00381e09e9f165c1f74f4d807e01f27a5c3cd079e0d641fb4f4986aa3d1e1cf8f458bb2015a7a1c0291e83026c02b4f3f806a01f2305c5470a59178628f83f48b670cc402941b9856603d206ac5e10c1616cc0dc80d49cd3009c02b4e579cd20ff42038e569cd339a41fd8e5a9e7b0af4162836186c60d842b34f3b86160a9a1a1c3430b313ce613f82a69e6f0ac407e425b84b63c0a2a4c5490b313cce28b859886df0d441ce41b986de06e2737ce71081639ba2d0c5a10a613cc61ea806c9e3f0a54316864b06653c5e134894c882b198420a4ee78032076a750c0d7037a007a35dc07b00fe055c798435786ae) (ReplayFast.packedGroup 6 0x13841b381d7003d44360d78294a2170834884cf3f0499441e72883caa20b11940bf8f18a1fb10ac09a8480a0db41b42c250f78abe3aa287ac40d0aa1368603884a705fe43dc7589023220a43d46d08a8914fe141c788c5830d5618b478882969b4343f41b88da11126033c87dc297200f401c3194da1a1f6368287eca4b21f643f287ad023220a43d453b51059232253c49e8909128a440e1b89086a2030c9c87fc5790b4d43f66d08a4aa1ef2a2c17f8eb112a201c425390f7163a43ee22b90cf21f3107c25950f7963a36862c28da10d5542f685e8ae8a1eb2c145548d0b110143ce1af83ca9b4319cc21a8433019e22041b88846894f04b46d0407185fe01c430f84a6a167072c1224bb9a166169a253c07105fe129c20e90f3096d129e2538bb8a1e7058c0b382f4a1e3116c42f44a780e20bfc09984a69d93033c0a38ec91f6543be1ef8443084a108c1e750ed82fe05ec3eb4f85860a3e12875cac308be2a5a874cfe915b1439e06c801ea1cb3ee42c04fe79fce0a62372c01f01ca1b9223ec47d1071438e0bf874487230e447bb50e185ae0b1a86fc0af01c943760b184b49a4f0e0c69350db888e02f411b4d2781ca111a038c0711a4e270286cc0bd052d3dc67b885829e333c642c250d7883a12ca85ec4591559349e0388d27061a01e485e8adaa1ab09dc12650d381d6057a85ed0bd05de0f3c0af90b58036005c07545ab864e16aa7b8c6ab0d6619cc3438f708b5715e42d54d2780e2349c4e04e5186ce42d20d5c1ab1ca1434610f801d079d433e23290cd88b62a7a865c5090b0143261c2900ea18f05ac16545b98b720a5a85ac35909b1349e693807115b60ca485a50c5823608da861c3850f59401e33b84388c0309d430045cd943e225454585cd15753ee680386aa9a4f09dc6934f4b852e3ee419b4d2780e2349c11c8f4b17730bfc7588bb89d1f0ca485e4d2780e2349c17f8eb1049a0f8c7478bb9a1860ca45dc8950a1870bfc85e8bb912553a3e17f84b70b32059c74750c18bfa052285fc0a30829349e038892b05fe0bbc85e8eb11a4e299a7a5c41d1e9542f62d390b98aa61662747c559207d01c67478070a05f119421d4e8f80f23a3c093830d02be1204215821f002a03aa758c5690b313a3e0968e8f0901344e758858680e301c46d08d1313593ea60d084de9a2701c42408da11a253e1613a824c9a27344c4f045cd88b2033c0bf85cd1f65344e47d855d0aae344c4db8831019e3e144ef841908e612ca689cea30b4e0c444db89971062344c4e44e518342136a6d0c4810aae3daa693cd271a57033c44a4d2795763e1458e4d1382fe033c19a902f1f652ee65dc8a8a9a17116c7f54bb9963a2bdc44a89bb88ca3faa038c9bb00e12e6622b8432937704cc0b689e1216a1074250c163096d01c603884a08f5b072c270460d8d561602300c1cb049911f60be8798846f05fc0a14071826626b4099860d00e208dc206816d08fa046c20d87ad02c626ec47d8831019e265c300817f09563ea40a14b73834e087a4ddc16d0ad217442cc852f046a17444dd88fb16e6265c41880cf02fe341c68985371a212dce4cc89b908b22dcc2c48831019e05fc6844b7391322d46067817f1a1926ee2b48e53043d1eb613a83051a1d183600a821e8ba315c42d34237815e03b2038c23707ee04cc1e88071060a08d42e889ac8bcb117c3d645d182da058c47d85d10bca20c2300c46508b226ea2f2c0cf06d6046c300860d015e1792306c11b06d6033c30080ed0bc9180622b843b0cf218040a1817d02fe1e822f2c0cf1a1611644db45d18b52169c2bb86a70a5901c62cc860d00e226b2061c2770aa101c60b6816b0442087c00c81a701da058c5b98b990056033406780c30d3201c42e885e517722d4424d4d258342087a5a8c3a7076a2d245a89081166d2ee66118c7103722ee2306c16d0b32154c2d3822102da05ac10f8019034e03b40b18b9916e600ac306813d104118365f48bef17c22e7c5ec809707fa012c12e860c97332e645c8849f16f52dce5b68b73093e2d7211bc3c707ca0f8c03b8237094304cc4e44237846e34944d6449b9a4e126c2508bee9a4b04d410a801e9a173434692849f1a5508de11d823700ce04c4076816d023616642b485530b4e368409981631a16287c4ef8f5b1ea222526d0c16d1a1f058c1a54d0b88ae342c24d84a11b4210c46874d0b9a16394424e8d9e9a4f2fac24f8ca09a1710c4693849d1a1542b628290549d43073475046a5815a1a92311c0950c45061604c8184a133096418b406f8ac64262016c02d00dd16c602685b09e63025c7984f9786023e5a353c5170d4d1a7e085869e801702840054417813e105a2efc10b0bbd41ee015907aa13714142674f9185ba3e42791c04b1e453aa617d8ea89d7b0a0484d4b5b87ce08f4397c66b00fd1c7e01e81da8e0b0f341e584230dcb0d642234685879a0f2c00e83651efe0872335c015043116be27585ae8cd3165c30fc12d094f12042b282f6828b0514372870500ca017c031872d094e145439281b3045e186c30f8ebb0cd20f6c38d836b06e21c2421190ac8bfb3af414b44a78e5a146436d41458dca051438f86670cd6180438d90b90d9e17f434284890e0a0f4420884a702f21cbc5ad9014a173018402f8147018a1b1a5e3c41109451c7e38d871f0e09))) (q (q (ReplayFast.packedGroup 6 0x57a8c0c1d109c145c626084bf22e145f618082f3051a45c28bcc0eb22ed453e00c842d229d45868b182f0a0e7354c6eb8cd31c1e366c8398e229d8305ac760492187122482874d12303560bda490c30112420a0407081cf055924868bc916121d224aa3bad17d0eea118c4905179a2f243a40708950a2ff0d240fe834aa2fb11ac22f8770a2f70c04891815f002a01fa8bcc447084e10942b090e909ba3a4c4a8517786020bcc0b3815aa2eb158426084bf088e036406f801ea2e7458c17950e9871243a28b8c30122c6007c8b7c1292245458e146828f003d454e1988daea1d3454c8749161892a4292874d0e922b70c048b1510d82ea456a874d15322c2443422380bd21d215c42e89157062227f414b862d0c960cd48b6c1830fa143a688690e8a1ef43dc8ab50e9888e02f4221845721d145ae18e8348a21b454c8b0855d0ac2455c794831113fa1f440c183350c9618b4886516988be11ac3e35167963209a44755165879e0fd28b0c30122a62b0c211812d088e02f48ae914522aa0a5c315862d0c6e192c4be8ec10622458446d8a0304d20cca8b1c16f229545865508ecb0fb9457e0e884dca2bb0c74760515b8aca05bc17951599d6e159a8abc31d0b4d45562b585150b31454e1808adb214a04b48a5515186b20f2a8a7c56b051a13042b3514d88e23eb2886d10d09b9452e0ba8ec0a193146c8645149817a3fa28a3c3010c370494179422d8602186c3268333066e0c440bc82f102c2083c033822ca28b0a1c19382f2a2870a1c19382f0a2832c1c1b88a4ca27f158427d513d819e0a5a89dc56b0a3640da89cc2691e95137e25e84dc83af187c0eb851b09bd0d6e2bb835aa26b108c89a513788be2aea89ac447088602f422b8fe8a25b0e3c372c51b09b101c689683cd00e244b437251258b0a1aac316912511b144ce0bf84a4a2633f7c3b0512f9fbe1f92896c071084604cc240512b8a323daa372c56d0a2e40dc1e7801d0036005c1b286e4a25301a42fe44c58af613142b35127a1160bc2891c21905ed44762b685172049446e18882f4a22f0fdc2da83ba9d4f3a9c2c2511386d6111a2fec0c50bfa051a7a8c0691ea1441e26081bf09b5441626081c309b5440e1b580bd088d434e211804520fb01042234fa988be296a728c5151ca13d7e28a854a9d1f3d7c10c43db850e0be2038c07107b641f47d4841b0a2e0f3c1ac8e8f002e01ec1fb507d80e20f3280cc50715a13fe628b8eb09d1f145c1808e8e9f53145c17f8e8e9f37033421a4f5f89823ea25ccc3711f35224e0f6911687b701c456d42ed818e1dfa038c0710b26146428a851707b6224c81182ed1192246453b8a7f0b9a2a22449c3db151519a620f854e87b701c428b85150a32164c1e18f5f20460bb433483db173222044238893220622225cccb9914962c1486988ea87b70f6c40d46698d0a19a2176c5710ba20f2c816836509020bb42b34f5f80e2145c28c8f5f112a145c28a85191ff1197632a865c9ebf075c334407180e224ce09983291e52120233cc1791ebd17360d98f0c89431194499407180e22a2a14dc27b068d08c622f890e80e301c4118829b09be128444a44df860204b424085610aca3ab417984df07ca059c0ae44a18462173420e84b30536128422b8951019e3e0c58e44a189421544240855d0ac241f476845cd853615ac8128a1f12a20a6c2b5902515ee05fc0678137157617347d9840d203219e214dc29b0bfe225286bc27b0d4d42860d9901da0ae161280cc651066e098c2a845ff860204b488e429b846201c44a885ff05362c742b49025143d0a6e58388ed0366406420e84b3096e115c0bc829aa033033c57b86a702fe098c7a545ff819e26ec7c1845708b6435c54f429b819e0a6c80e863306d617fc1fb806702913e7e7eb90a09703107425b48bd82f20cda333c56505f1199622d892089a310742a5423180e222f488384d1046221521ecc5710b4508c6038910709a20f0c33288c9145629dc0d98069052a18c430e8667046243d41ec4665a20e2464268c071117a19945c08847101a22041b881b31f3e13425c0c81b117b1a1430f4665a03201c433280cf220a446c8828137117a06cc1e5801d0036005c0ed80ed1701441609b88e3147e01a41e5801b002e020c0768b569733033c5cc50d386e201a48694b99a20a444a347c4731d8d199681183c307b7242444f893d128a0dc403483db0cca1a3c33a84cd0a0e253c5cc9026a0332a2c80c861f22462252892c1b30529187e180861ea247441c0388ff8a2430d9481a511f88b6234a869c0cf07b6199433a84388e5f107c2a541d783ae19ac3978301025a434a88ec4810aae166287ac26321e93fe64a880cf160e29341b890071ff223b288dc37121f5446617d828706320bca88bc57b2145445605e8f82a03301c41e58bb9803a08620ebc019043101c617f8eb105fe075c5dc807115151a4680c869080e30bfc0eb807117730ca45dc5113a19e3e0a253c4651f0501c62538071112a444c4a880cf220a2c72889caf5126a033c8668f82a20b3e0c22b90f880e30bfc03884a703ae441413c910ea22309dc859510583ae129c17f8b1d112a287c232910512a1443e12282498492072403e5105a20a098c88781af048936861b384c683af01c46d082150796006c0eb510f819e3f9a0ebd00909b2) (ReplayFast.packedGroup 6 0x1aac3568ffd0459472604c8056a38f0dac84351c5a38a05725fdd125060204b48e385850d5619cc5fd51c78d0a2a2a8dcc193060246de0968ee8a24b44948db91b8a38b16641f6c3ed096d46ce180812d236612128dcc565163a01d48da8ad8a36f01d42af868ea36b123c7bf516f91de06cc4a95125a24a45bc8da8b1ca2f70c04096917aa36b46e41808eb12337466c179516fa24a45bc58e4ffd8ce63ff22ffc51700ea12442ff42df85be0d228d7c5730d1d46ae19282f2a32746fc56d516f86023ac456d916f00ea0c0409691b5031e3ba230dc3010652186a8b3c473204d44963428a9b0d0a2b648928ec6a24f063c25d512588e601d288ac31d05ba0d22847c179096d2a6e2b88ad88d0b01d4247893283af118c54d40758d0a075c03a909d159101d60eb868500ea2c1a45ec45f11792fee7568ffd055922f623587c28d0b22f4147828d0aca449c3428457088a44542214685917a449c8b38685224a1594180812d090a452484746858d0a2c748b3868515b21a1447581b3224e22f41438281051a15940eb8301025a12148ae908f01be0b940ed8bfaa2cf22f41408951117a0a042b291ab1255449e03a8adb0cd622f288ac0df06f2007a875c3111fa5423e223815f07ca1c1245ec8bd21d6427456144c38986423a793c51707063c9a875c8bd00ea2bda874c12d05e542b623187e0a11b0df4223500385ae0a6a544d1251255292e80186a8917b2a2445e908d213a23648758a4a917b22f4342909d15b1428e1938579214542762119192a11b2a24180906d81c20ab48b781cd037a3f447f9ce7b06f2111a7e8c1bd039a007a7c1c57b03da130c1d084fe9e2f3c5c4764a8980ea2b6c45e8075151611945444f17a1422542544c301025a0bcc45e8167222a056a45ec0750d0a2c72335c565232518c618d8f468ba7145c1fb407580ea075c572807503ae0c042e9915d025a2b222e9c07503ae238c54481d700ea29dc23285d3141a2b24180812d127a22f41348b030c6219aa2e9c1d7159211947be8281060204b475685d315512c168458206951301d434281d71609174e15680bd1f65104e2e984129497428449549e982ea408a490cad70b0a3f5c3558a390ce63fc230ec0bd094f3f442c3422b829e0fc2107c0a30a720954770407580ea0c04092915c80eb01d4537820f0456236c54f81b308b64072115c4a700ea24d2107c68515e901d6490861d094e083c2328075224a129c30e8921041e24ac03ac465060204b44f4866b1f063f9411580bd0ca215940ad815f090a05e403a83c7236e0cd24f4c301025a119444f89230b0a3f9435586510ce63ecc21980bd06e2056c48481790c623c5c19b420f8d0a2b64490861d094e1a14180812d129e23ac55c820f036611643188295149618cc1b88ff2841f23ac8b381b31e3e083c14a492193fa18744908465094e2a2431889e906e241b2544c905116606cc50d850b211924863428a1c8c3b129c342861d151118c67eb85590455187648c861d1f52407230ec1b3119108ae09691ae841f0c4431882f50c3a083c11544a79242129c5614ff981e635ba7ebc517206d129e7eb8921024a1a141409177017a129c56c4fd79242299a75fc5210b311a167eb81d715ca3f5c89386851d7e2b0c2b481d7204a43a42904ebf8d0a3f5c893893511b60c047fc8af3036642b484e8aec8d0b3f5c5618ebf0d09446e1888eca9d7f3f5c5018af71fae236c1808ff915e609a40969127126a06cc8d78ebf22363c7a893cfd723522bda851c287224e428a8b7c301003245ba8e1c471204d47060668296a1d30c0409691930aca448c2118ff921d146fe180812d237b0c6c17951bb836642b28dcc12d15b53b9e0208ee6a2db11647f84fd7a2da3f5c56d4685a326159409683010d0946de188917ca2f30f1c8b1516da2da464c2119178a36b04b41808f472296059c24191b387ce05728d8c62d0bd945b61408301025a45b28d7c30106520bca8d6d121079d3f560968fd49faf46a47eb902708e246b45334fd7a35210bc8d68fd7125546b68bc91ab892a3dfa8d4c2e11d8546560ff83baa3070d841d1516d9d5a0b840d250e9802a00648c14ee982b6057401d80ea83af43a40eb8ee8a1d343a47748301050204b4342c2f722961a12490c12d06523d1a0ebc301025a24840eb4f6188223de2774d13b060245548ca892b15860a0476e8f6112422b5c5338465147227f42088ee90d0645b27b0c28106023d8456c51a7817203f27b0c2e11ec145c60e784dca1d30c04140851b21d204a48d2917109b2136c1bf8e92a34b03740ec82aca32b0a4c8ca517ba24645ec00a801901d5460e0759182a32b24848ca919322f304b41809178a32b46544908fd794ce2a5c3e880cd1fae411a8d1c03f02bd45b68b684aa83af452c0eb51a18caa143a8cfc1f309fd467684582bf05e1466e0b39014a33309a429f5197871a13728cac92114de2a7c3ed8f9f819a3e7a8bcc5650856448c00a9178a3270c04096914b1efd453e00e914e8d0b1a14241519186d6419245ec5851fd21ad405e8651117a056a335c12d06023fa47f280bd0ca2460c0ad8179066a0c4433582f483af04b40eb8482a31f148c2d1518d8912169a8c5c5150a0128be22d8a2ea31314542704a2588be28928c3c183066d461624491569d673acc2c2518380fe)) (q (ReplayFast.packedGroup 6 0x48ce17e82aca46303847de522f8ac240b424250f5a1ea12aa915d22b0eb611943aa522d919a23742338764a45711ac23488c6851b230c14652299cf6110a910c3032441489e13d918b0a661532912c3b3040d43c6878884ea44713dc1de4ed385a63b4a910c2d31e71487e1828279069547ae1f18420a1a314648124e6d88060ff42058e6c9e4301247904235a3d6434411a8557090108d62a2821b046a16628f5cf4700e104e601280a90272026408e91eb00a9487620083550739486e24e818499ff042c0828cfea4330e0c7e652179bae0acc71152158622169c2448452a31b0c448c6521389121292908c6ab1e3218b413192110529403e1c4851d201d3d562af855d025a3dfc1808f54a42306bc103520f825a483618082f2a25744ac03a46af88d647ea008c6af0021482e1c486089997040407f8ccaa40b02740508116a403146413c854ca3ff01f412651d98a2a0e248074601860a18028ebc0ff23ad395e2448e568d0b0c0c34251a5861646927c3c51d0f59025628d8f86805b025401651058a3a44128b3c2fd23b1179e02585e687b30f649025075839614021ecc41f131a41d41ec9167131e14248ff8988a0eb26344ba840d0f0a148c8b3898f08c647fc4c4850920ea432a8ffc57723fd3f1e29e8fc723e947fe24985a70652257a8fec46d096947d6231858087b347d42b883d9095a3b1a8fad1f523fe168a8fad1ff0aa62634206898f12ea1e1423185810d6216ec2a0826323ea16a4188920b23fa48044b251fd869e165c8fe52018aee26242a9855d0f0a09a445192011ed205ec74688249f570c247d5520b8b5215dc4c485530aba2634206898f12ea1e1423185810d6216ec2a0832312ca0b9413488a3061248042cc52098c1616a24f4c9e91db542a626c910720111a8685486a0a40f0c242cc5205a3ea47fc25b51f5a3ea47fc901c1670b4d47d62b8898f240625c48fa85850d5619cc0c78825086a031c3c2520388da480c4c690f982d243e2901c571131e06444b285771312154c2ae81790a12160c35a865120fe228c9008f6b12bd480628e851f1302259c90090869e2b3c542c1520186d60dc47f18970a3ff123c4bd51fda04a257a8fdc0c51fd147e624784b6a2d70bec8b551f78a66152a8fac97108b625d28afc28b051212f47c1900922be46ca8f9c2cb03e60b420fac1f505990e4e28a8393230147c628a856b1d150e0625f838109b132ee08580ff197547be28a91ed872a46028f5c5f70b8547a62428adaa3cf13d42b351e5860e064c0b051e38af613fa8f0c1ef05ca08228e6d163239946ae1ca91aaa39b473400f51df82c205740578fc4a3bb010c075505382ce0562680c01f025245ca658cd011992414c6584e0f870210942234df38a2a136a676cdf31c1e089467651db82ea0bca798c02f1e61476614082a8a3af029c07b51d584f2093272bc4031cad474e16681710591048e091815b02ca02ea8e8c3c707dd3b06215812b1d81473e0938480a39b03648bbc12922ed472e2bd91b30acd471601280549b7b383c6de82231be546fe26d8563097e130415680d7003d46e61418285003d46ae1858381235546ce14491b28c2f00fc30b51b38516007a8d5c0e1233740341568283003d06ae0d5821ea32739ec00f80d9088945f62b282c8a2f315f42b3515b82e60b1a8a5c1270909447e05880b30acd427614582c88f7f447c22d84690f7d41b6836909ca24f0a1c180812d2355449623187b8a23f1ebc2318a52a22b2a343fc845d1579230e88f88c308c61d5284eca5b08c61eda836c45b08d21f1a7f0c1b31fc13f5e140861a9e2f0f842cc45439f4a150a5fdc22d08ae01d420c906d00e90a3646688d508ba1d92116c075045a0a3423680750326456c25a4a898aca0e440968bfa928f25943cd80f313e92486283850b128d150e1c184190c7a112421285428a930b9471c4543897605541e783f0851b08b484e828d12422a22146c921045a3c5c2a185650abe0a34143844501be3b1c0ed82e51b7a23ac0d9894e8a87150c116856d0a923f5c839cadb0602108c0969123003a3b022a4c5430a922c72836d15b0965152611683011d6214842b681250a913c5e2a1822d00ea11bc58e4ec1879612125fdc56522f212122a4c0750602452c0c791c48a872484116856d00ea0c042cc8f17222a0ca42a485650abe0a3422285a50432150c83682f48a9301d42b683010b320ca481382f305e22fec760908b224a1574222844302960b9425d8549076641ca892c0750b4a150c89351159e2e01d4116856d0602166429083290c361594222844307220df41f4917d20db052c25d4f1780ea11b41164921845a0c04140906c8cd70e0c224422d845a19ac78b8075237e0a3c8dc466b845a19ac03a819306021a12335c075045a064c89283010cd624848c985650ab2166429091b315112486892866b045a0c048ae812d151119ae1168281237e19ac56d468585ba3dea335c07503260c0488a422da24a08b4140866b151117fe0798d52845b1a1411689210bfe2b6a490c3010ade16647eb892115b517fe2ff917a92430c04096919a8d0b08b4892868512422a225fdc327228d248634285350ade24843428a66845b2fec1168f17951244925fdc22d224a1a1478b422da24a2fec1164ffd9fa20a9a116ca6713fa2b5c46c82690b0a) (ReplayFast.packedGroup 6 0x4e298fc56305160a248048608898f29542638eb9002a039216fc30305bd498e1c29262a63b05a41a4531b802a0064073531981ba035c261531785463f1298ac5770b4d0d7604f833106b9180e90d860325b948760ae803b02b53d167a2921c9dbf01241288edea62700ec03e5311850a03f28d8c0c5022646c414b530f8e9606546cd530d8922473a985cf7509b94c26208853ca5f7037497d50d58a32072486a518181ba48ca854d0a9220e3dd48049180a60f146413c8550a56f4adc76e530589ba13842b185970559465e25e9196a60705ec8185301861a056a97fc587022617c43594f3989b6165c79c52fd8612071c92f52fb83a648ca946c1af1d0929ce845928294ab006c00b80e49223244406380cd1039244642b80c51235205e40b884d018a244240bc0c7019a205a46ec8ef11ba104445f47cb94e61f2c234846b14a91f663ec928c9547165c1a347cb94e61f2c55150cd88320fda3e5ca7308ce297a3d8c2fb069117962f287df0f7611643e545e58bca43343d845e588ca179297cc55d0aca0b2a7c0c3071f0134ce4a28509129932f665e8d32a40f15bc90352f5850e4bd27b2c30b1ec94bd618092f49fe3116c7f852f7888a0ec422352f5a3b63dfa979c57715ed4bc60e980e305594bbe28f80749e07027c78152ed860e0d2a829c16d20a54bae2a3827c9f9b0f8c03f801707953b4e1818ed287cb0f947e65233850248ca779c5c10c7e0c52778c0f51de23bca974c02700ae1704785819aa5b7147c75141e383c6009c7774f0384aa3c0a07bd2db01ed4b9e7a0800303bd4b9615981dea5c7138c00451e7843e40fc10c44f189e2479a970d03f21160be296fc3ff04c23c0a96ec09902220152119c6151dee197c2e0839f000a01620d0c1a10466086296dcef100b54b661fe8f20a17f13dc1d145398a7242fa777ceef00ad4b5e1298660a5ab018c12c8f02a5a73bbc0f252d1813a015a32ec65d073d4b3e27481e08cbb19742865299a4b63bbc7a141899dca0cc40c4528589ee4a141d1801d03de0cac299522d80ba0f02535c46908d629aa3c0c51904ee1e02915d089041934ce6cd8cc9021234ca410c2ff10412276915922c8fff0bb43de474d8e9a227440280cd0ffd227606280c711391d363aa8737019e1d32942c4f7074600740f785330af2169c0b7849507b6270207cc10501f1179e05385e69d4b32ac64884eb185530b60228396807f00fc2b5856d185903b602180ec985b0d6494c465b8ad615b400a865a98432ed46468b8d250a1f021cec39d09ce13a4649439d985a1394610400d801a0e72410cea502da0bc2176cd2b05da2082966cf8b060e03a27a5c0c51e954b2e0f6820aa59301a45ab52c7882212aa962c45b08694b0e0638434a58311b47c64fa787123e9c7f14f9388da3e4a300c51d0c014afe2368444a57b09dc2a652bb8c92172a95cc06907b9335e2748cd6a56f158c26e5061a0c233aa95ac1fb09fd4ace1da84e0a12f157c84b4f5d860a3d72958c1ed09fe158c16452af85f60bd2061c597018508fe1c283f709c208fc3535079803a006c1484095871e41e404a52ad890a05bc23f52ab85fe4aac10a9160a557007c09a9172a50f0df41e385e0838713040e180948f030c240e382448ed315a42b6856f12a64a1c54647398ed21e040678738a553164c2a852a78a0e1fba952c9211276142449f52a3813a026c62841e38332078a950c0a304d94a7e2348770a53b09dc353529b832612d282ac1b320a9316e12f825118b51f063e08b308bb3176402c529987ca0e5a94bc3bd077e3d361f58f4ca52b0e9464252938ad615a42b68a82a5231f8c947c5090fcd4a36536846b0f691f6623284690fb1207e42c80cd103d2a0e53d8a8d0a0a2a0a945c56b0ada4a2c284850b14e94a2e2b5856d112f29e42838a80911b223428288968f8315a42b6856f0f82249c52f80cd0f951f0694684690ad61f043e1850b0f911f06946846908ca115c94587c0a51b15ac2b68a570a16141c52e8a5913d22982945c41f1f1e3e32944c4690f854a1e06687f8a50b113c2268c8ea50715ec168528185ba0a6a93fc16902c643da93dc327050e49ea93ec32724f74514746c16b05a111de2b68e8c86cb0d9423b83cea4f30c141908f5ca4ef06bc74341d58a3a07542805275839649ce28e84daa4e30e3c221526f85ca08128edc16f23b549b6024804b009e32fa43fc50b10fd49ae2b68598a4d300d403f52678086110a83ac51d20e949960208a4f01ca04d417952638a361382808c3e32021498605780b30901497e16a8f38a4bb16540ad525b84ba07928bec55d22f949660cb821886ef10242d7435380520d4c1e9837724af024402b525585ae07b410246278646169a0c4c1890c0a189a65eccbd022204146a9525387be4542928c01901c9493e88f80e49a0b0c1c0ae4cff820a341208fc5f7023d32ee1aa8401073d32be67f8cbb195d4936314841699bf018c0308cdea497018c12782231dc549261d983b509751a6e01b80ea80130d7c1d14007800e0e7c004800f0d351d2e3a58a090f4205f441f474b8e9621f40bd87e08e97060c0bf874aa48f48bc242915109b94916025804d05753cae28c8f2aa487165c2a85241891e120291fc0cd209d48f616b91d2a47705c4166523981363c7402b523788ae407291ac04503b5)))) (q (q (ReplayFast.packedGroup 6 0x48ae11c926e81ef042407b522780ae3aa40128b56a24b116c8924f1d83324b3a58bc09b1e3a3d0a586c31d05f60bc257ec0711edd14e64888747019e1dea1ffc3ff0a7123be58b8b1f0a0a2c32474ca9108ce2bf2472c8e911de1414472521382d2169a02ac0250132042c02a51d5863a4bb2169d01706420b4c98e441d883a3bd27dec2d51f7946fe2b28425084e3f447b24ef587e63bd41f7516d9ede457e1e58a550e0945762bc848f0b4d3e8621380e4894b18b4252481784ee0c342cb81cb102d15062088540923b169c343848922651296340864b03061af48c684a4903f072c13b8817a31244147d08f4d265d1ffe17687ff10b6031448f47bb8376072400f4773902e1ebc06787728efb1df440f80c7018a24723bec7bb0e92033c3be4d119a22332c69a5111912a2bdc4dd8a8a905b060c0bd882ca20712cc41880cf135943d60fd82d094071de4501887702f61f6a871d02d08fd43860e792b68c0700a430150db84ba4b92861c09b00b5429628a922697f713245fd422d899208b22a1c46d0a85417e28f90c29f8f147c9034f6d86124bc2795c2d724f13c5694592929d9f09e47954ea98046495a4a2c519128934ce0aa931299bf017c66f4d01861646fa4a7c3011a01083e1ff820e81ab012c06a494d81363d22352c0130d49251618291d4927b0bec8ae4933892a24ca49ac51d2221131614484c492470bec8b94919a456082a484c0411d9d241607280e900863e8a19cc3390b3123ce23d83ce913f037c06c84c290370e141f747798ef205f40c1883a8ef3438c3cd464f8b0e1aac3468fe92206133229fc37108ca417a293c46b1a263b5a259c779016225344a8853f0a4e23cc4a784b3126a4d1c482846b124639fc35986870c9e408c4a28507127a145487a8f188c9f12cc49a88f3129e11ac49185271cfe1acc34392128a7f254447d84b3126a4d1c48288f3129e149c491845f20b61224058894d125601c478a83111eda169a293d347120a12cc86d893484cf099c293853e816323cc4a7864f096624d4058891908ca129c47d85810d661a1c49580bd113e4b1c48486ab0ce610cc1b584ab081a4d149a5881a913f4d1c48284b3126a05e40bf90511035193e479894f096624d4058891908ca14d49a3890521c23f1c44f890904d2104447d80751036128e0bf864e816325442b6853511e6253c25984a31a6643842858577127a12f41c484df037e074473d8567088e02c48af80e500ea0a42251c92311e6253c259893508be160435586b30bf21a1c754881b214a242425188faa14b23cc4a784b3126a117c2c086ab0bf21acc3438ea9103623cc4a785810d661a1c2598935268e241485284ab21b7060c3bc50a5896610341c1934c9d5312cc49a88f3129e117c9a3890502fe44cc2558489082224ac84889090846046c1c190da894723cc4a784b3126a117c2c086b30d0e1044251892b09124292479c569096624d447989091d5210444a69335258644ac47d4ea99d522464259893511e6242499d9347120a1de4491818309561a04339916d086610d449e836b018e206c47d93379f0e01d2873c51908ed3aa6238933491e723cc259856911f6182675480748723146c1c783810c12158426084470722439a961c4b3268e06543bc8905126a206c0bf8471123203a40638b7c91e7206c3bc892312a24b0c244934711e62412961d337096624d499d9347120a44cc34086730b164b0c48c4ea98a3e40da23cc5650aba455c23c8ea8a69f1224759534da68a23ea9a4c2d726494bfe07992fe9f8f3f1c699533ba676248a9a3c951268e4d24495534b818e1de29a4c8fb21ef04cc87b5347892a24aa479c5d1062212cc49a8183066a23ec32691010c763b2c4795345a0ba01d29a1c3c106ae0efa9a0c42325e94cfe2388fa49f8f3f1c4a6533b896624d42308778a673060c23384a4a66f15c44a8533382ea3e02525ca4b0b0147d628f847689674ccc2594fc99f92160a870c94d1a66142c99d50cb83da438284fc0c7094d3f1e28590c9127914f628f8f6a89672544259853d08e6253a29ec9230a7a103425b87791f8e05e4259845726722534699853b262a0c8c99b4fc7896611b448c8179081a115c8fa86ab0d521acc339867b0be23f1c48290cb11e603cc84981170732014484f8432a19715e42d3831120613f1e0bc9017032623cc40d80f3018e044a29ec53d11e615e4350c32b0b4d14f649184b308ae1de42c286a90cf603cc22a84b31f8e148c3bc80f32672253422b85850d5218dc35885bb07321a8429e83110b3a142c69982b5127a07748244fc7a672253425984570b5240844a290cb0d5218dc3bc911b12451a864a685d10b524c544a785231a663f1a259c4b3081a4ce4350933d82ce12d22ffc4630bfd1a864a685d10b524c544a785231a661a8299dd07512794ce6999933b12461de423689192672253c20f902b103642be06390af25894cee20f933309654ce62399334a66f3c644825335a04e2542999c951091e24aa859c51d060a09d485942a5854a03a2831c05f00920244831533193e2033c41f532f849a090c17f821ea65b107c23a532b860a3dee14d81671ef54ca653084690f994c9e16a80e8a36303cc8d846918d22426a992d31d0b4d4c8e18e931d22ad1a86350853c9f6306cc7d853218096012408b41398216) (q (ReplayFast.packedGroup 6 0x1e727b9c2870632431c88c4afb8866132c80e4a238aca46cc1c58f769333132c21b46ad83ae1ab428588908d5b075c28586ad271a224c4f246ada4fa075c28581ed0af6288c7b48999132a075c2858adf0d5a23ea56fcadf1542118c3ee4adf88d6117c3e446ad83ae142c57981d70a161fcc55b85850d6a194435e83111ee606bc7f380bd0d5a270a511c56d1f0615ec57d8abf0ff6288c22f85850d6a194435e8adf0622108c3568f7301b2242293ec57f03ae142c92b899503da15ec93e8a8f268b3da44d7527d83da15ec93e8f6911f63fb43f9527d92aa240e7f787fa83af075c48193af16153f6e06d801e9207142448181d7276e2c02481c90303ae2b242bd927c8f630c643d849039206224c4ea4a4188c6116c3d94903955e3f6c4ca8a411072240c9b0879894833f6c4ca934514fa290423187ea9483075c2368f8303da15ec2c286a90d6a19ec32893bb06224ef42228fe3071646cc52082d0a77b15ec2b0856523c60b441cc80f108a94eee19a888702f61faa9dcc27f05aa474a482c56d08da3e947ce8905015e48bc88f5345885e116c3bb9344a70b07b42bd827f05aa0b340b88ae29fb7075c9c28fdb275f4ebc5654fdb9fb614240eb9385276f2b1c9d7c57924f94e167ed93af16154276236909d06f23e8a7edc57b03ae3f6c93e8ac8a5fb124c25a527d891e1a828c9c30703260b5c18f8348a13b11b42624fdb9f06075c7ed8a7d08da2b3c262c56d08461ab426280df23253f6e3f589951fb5415e1438e8d24193f6e7f789429ed30a1c180927c83af075c5724a0b864e41a24cac57b04fe0b540f691d28d5b15b421184c5088e0e2c1c183791d82007a0ebc6ad03ae27441808995228a2c2a4cac12d15951ab60eb86ad061614247de925f017a3a840708f8314ea2a9c28487e3270a3f6a356c9950d5a075c183937f13a927362b690d30345265635689cd0d5a282c4ca832b117a1ab447d8f69136a1e3c7b9cf730d6617c47c181ed03063c64131820700a2017408b91b301e24a0a7b4c1af136a415c7b94ae383da15ec164909d1f0646cc02e92cb04121eec13e4a0b93aa1ab60eb86ad063214244498a0a8d5b075c2848ae303ae0a1c30d81d725fa07b40eb82870fd63da40c183350c9a1ab47b98aaea5fb0a1c30d8a129ed30c44906816b25052b8e50583271601282e8348ac691c322f43f581831ed1075e4e788e115ce142457192fd03ad224e18c82d71125075e49887d703ae21cc8fd87d691c3238450582d5276e0b4c58553b79106283c0bf93b5832a2f7a505c8e1127e282c44153b388be2aaa97ec2d506c1282e35787e691c322044e7850927660b5497e836111c20b4c58048e191c2282c134827d18894ece25992218d5e1f921b0c1a5039a4bf417e856f050e15ec0f682cd0d4a3ff4261836123c53b4e13f8ed3244202b416653b18642405c865c173219548867e89220a75f14245804a4385020bec52182dd039a4eb67569167015e039a9d5c17d258d458618d9160a7530a0416e8faaa74f11a484f53a5852e12ca874c30121d205d497d528186064a029d0c0e127414e8e186807902b94e868df8444a5db064c976539f819e3b52999d33325354e7618e915702d205bc90f893c843b394c10e539b850e05cc0b792e1a5c20b429ccc16f202d4e5e2b68e8aa1cf439c03a51b182fa11848d852af8a5a169286ec4232482123c86e42419f3a123c9308904847b05ec83f41d38aee130c2b341c18612111c9a98427084a074c0e0801e829b0c74120823d23aa0534957433f867e484a9cac16d0b4d4e4e2499362a723124c2d3538fa6d2057a9c6c30726fd1c163828fd4a36b108c8da538b83d641129c4d31b05594e1e0c692eca08f411c9c2c5bd1ee54e0e24790f6a2d70c747a382dd02c645aa811c49320454c760d784ce97f715bc98e453d8a7a2fea9c0c48f217649029bfc57926914086291848920414df62bb8626a11f1034847500b88d24de2692d02f1a4a402a9a4c32126914af628c92bc85a70c0c169537b82ea168a9bccb990c19193e283864ea6ef033c2535375817a48ca9b9c0cf200d3e561808f94a6e3123c93c536f891e168a97dd2fb0c3d4b362cb92cc974303cc5d0536d891e12d29b5c0cd08ce129625282969d9b3b34255461f8c3e3dfc10a9292a6d3058c0b0536786fa110a9b2cd3302aa039407480b30c793bc604d8ef0a6c714b42d4536188c647ea1bac35106e94bfe23192fea6bf145c935518f978e4c24244918ea6a74d4c1564f6581c24d4c7b25359a6b20ab29aec10501fe2cd29adc45d08654d662b28444a6af03842235069860241a29aacef70b823d022f9c5f31fc94d4e2b28446a6a3071c7b2534d830612a29a5c4e9196d4d1e231817b25fd40be18680790a3e09327bec4651efa40ba90bd2171aa543a614090e8a68b16142de92c4a67b038418584470aca0aa299dc0bd25894cd628c9206a64b11b46b753238a0a133298ec2fd1e65468e02191a2a5e30bec99152e586464c9283bc51b20ed4b3e1c286e4a587031c962509980363ef4750925e9acf2dcc1224d5f8a32091a6acc46d08911f2e73d84468bcb1f2c2f246418c8235642018d5e8c83101c2008d66823f426408f8640a56f159c949c42b0852007a945d125156d3e3e7c784baa4f34cf42d352579cfa2be455e84591519) (ReplayFast.packedGroup 6 0x526899918d0c5d048645a8aeb116a20fc047853514261ca439387eb0152221c3738311159e41a44ea40a988d6161435a86510d661a1c35585f903063b5c2558f19066a0ff405182531dc210542eb80691ea217dc0a480a9024123863eb84650f6522d641f80390a0e1fc45788a190306238445a894b05aa48c49da48b58072141c45a88e115e21fc423591fb111e4d0456a48e195e21fc4235857f150a3fb44a582d508ea319a45ac5070072276a44fd313049920fe047883f05f60c64801489387460eea437c5471a1d20fe41f88658642278241fc83f011e00e416b827b069a05a480b8532907f40ec4f044c7898e493a419c18d060e049c90e807f1a0906d60da80e48fbb108c95647d3850e0c6488c8fb702d629ca3e6c56d0846159a3e4c561113e4bda3d0d11f05591dbe2cb854c8e8f01dc8b244f1a55213c2268c4290796058c24144c581c63f6a164c16f0909075e28b84d0836b499c22240dd81ba1dbc231890e81bb116c94f40398072023c0eb899512a100e60da808f03ae00e406e8793059216e44f887a113ee284c45a883f266206cc80d92c2859306d404781d7007203740c792c113e21e844fb84c5142506d604781d7007203743a3808f03ae00e406e82c9036a107c0ba902a8f2709dc6af42c9811e075c01c80dd05921d1e2dc86ada652116c23187bc86c3063c7c642c9811e075c01c80dd059206d629a85b9036a0d822dcc41f215605a496041b58b0a1acc2f886ad0e8e1ef442d817b018a3c642dc8119036a3f9a3a3cd2b1fd11ab63f58a7d215e221a1b0c7cd1fde2982164c08f03ae0b2201cc2d704f64cac92a92cb00720b5c0f6857b06c1037635686bd0afe15ec0f6895104fe0b5491d80dc8dd3247c23a82d5261d1ab650f86ad0d7b1af4552846b0f991af622f90ac8d5b1ab41888af70b0a1ad432886bd0fed1b9e4708aea8d5b3e0c0f686ad00a201748d9928301e20b243a585850d6617c408b87f68d5b0b243a581ed24221612164c57b03da415c4f040dd9f0607b42bd92b122fa0b2406e83a708ea0ebc2238a23149e082221bc42313990d861b0899503b50d86144831f0591075e1958eda81bb07b46eb8f830af6138c1588e2305920b1c92d91b31dee008402e81650b82334c8e48d9a811f075c2858507011e0d8455980dd086e1b9c49044378a0e142c3f78463086e222c06282d71fce27640d983191eba239a21bc46305ae142c283933308da1ba454040dd83ae141c28583611566023c3f784630d5a248416a80dd111642bc540822b88da319a06ec57f06c2075c356892105aa09fc285850715661fbc73f86ab0ce6118c047830b1f7a48c479d90991ffa02f406e8a81037a3fc45698437147a4a4c1e3836b083208ac24246ad83ae142c1b08507142e2acc3f78e7f0d6a194435985f108c61d1c356888a8e8f075c28583610a0e023c55987ef08c61ba454089d915a646d458a44c588c61ba21b0c1d70a161d1c262892505aa0d844dc44c58f261d1c262813703da15ec0eb850b011e1f249dc890512591f263a384c503ae142c7bb82d506c242bc4d747938e8e075c285877b05aa0d843c9474783ae142c3a38893137213149b087471126075c28587928e8f131414981370af6023c0eb850b0e8e1f243e9846914ba241454c47d38a1647ec3e4474783ae142c04784c5052604dc2bd8747224a118c48287d28e8f075c285808f098a0a4c09b857b0e8e24145a884c503ae142c2c286b30d6a17c432887d30d5b03140bd86ac8e8f142c3ee8d0b0b0a1ee435986b5018a05ec2f886510d5b3f9c78c8335023206d60da81b304a648e2262c4c51126075c285808f232620ca262c1d70a161314432850b03da15ec4dc8f69157d131604781d70a161314356938510391ab6285874708c615ec14986e910ae241443744c583da075c2858995098a23f42bd8f6912a9131604781d70a163e0c3568457224a118c26287d28d5b07b4356909d0af6142c4e1832520ad1f763ce89ef0dd303342c286ab0ce61ba2356c50b0d5a2a3c2bd93448dd326647f346ad8b0a1aac3398afa811f075c2858507011e2bbc559845f0fde1ab409b817d23f6248416a93b50dcf0b4c58a46ad83ae141c285808f0fde2bbc559888b0d5a285c9c68b148d5b075c283850b1cfe2b4c35a86510d7a0c4483489d8811f075c2858adf0d5a023c55086e71126272a373c50b0fba281473f817b0d661ad478c85f10ca20cd4188825315c60b5449b80c51fce04640da81b32471023e0eb850b0d5a023c769850b0f9205f456f8137032a47ec49282d517bd023e0eb850b011e224c9d889e4811f1ab453881ed03ae142c56f81370562065404789951f061b9c374877b120e05f473f8ea71e321acc35a8489091624b434386511ede12ac19a83cb0146094c1e88414811f142c283808f16a347ec3ce408f82fe161478c8ea70d561acc35a848b0bf21a1c3288f53095618bc0518253011e2f6a538c6ad03ae142c5a88aa114e242bc3ee4b5183ae142c356813716a229743e4817d018e3434769c893137134362bf847515be065468693271b352d467c181ed03ae142c2bd8b5105ae224c9d88ed312aa142c4d7850b208e1e4a5a8c57f08ea075c2858adf0d5a04dc0ca8b51132a3dde48d90af0ef52d4609b829301d22d443dc817d122234325a8d04716a2))) (q (q (ReplayFast.packedGroup 6 0x1aac3398a4515623fc453f441d8a2e10745fd849300e12bee3f885070f6920fe0a18d0d02862bec2bf8475032a2fb43bc883e9c47050c6afcf0f13ad343e259901d1a1e34ae53b8ae513762202687c50709962a0257dc1430d0a09ec550832315f60bec680d27f06952bee6868a1895ab161435586730866299a550caa115aa2bea1cac51524160e248f68561072a3dd24b7c1cf1a011e0e3c1846912dd2bc616e8af09a1b1f6428388e097bf43cc92983bc9543050c550841f15f614548fb4b1394fa11a43f54aa180722c4c57d851507122a8474b81950e9615fc1728bde95432a8457d4bdb88d61faa57dc14315f52a865898515070247bc9058eb7154118be28b841b070618bc7934b1396262d46545846515ed245e14789169627050c2c286ab0ce62bec28a8a8b086610d444a836b019e3a5c4a84afb9626141c583491785fa073c89180af24651286250891691c329ac470491984f624621b0c46d06c12bc6070830b267a0aa4571c38b06f246e2374c1272176473a0a1c9e902861ba456ac56b0a2a40dc4f046e982861ba456a845706c12b560a189e115a708b45834ab58afe1792374c9e9054a050a21cc1910dd1050e4f48895028616e45458abb215e1fda0a1cab50872278456986bd05fa0a047ad8fe50e96194419a831105e20bcc08d8143017a3aac9194ad3956a287a55fc28105fa069455f816d1d592afe14082fd034a3aac1784ab588721a16342816725012a96141938890cf0c6c75e4439896610e48c581af13d24764552901d1516116c4334aa58872462c0d7907106d627a48ec829526e62a2a550c9e105f6458221cc4b313d210e245ec8bd15c9175e22f88d2887310e458385b911da2bdc89b90a0887327a454584b313d222544f4913d019e10e48a09006887310e420d851707063c9c1fb85b50776175c523443993d22a2c4f48895096644f406786330c6a19dc35a8aa106d610e2550c41b153216d47b383c09533106c2e9490f88360e0c7938fa5121d2a062c286ab0ce610cc53f481f8a32207a0e2c1c51cf506d654081b51f392a1628f926a87df123c9ca437d86fa0fbc8e8849700e12a0609a842322be1212539c3231db529c644091fb0fc9297657292211101296601c8980930f00e44f48986949f15ac7974a4195ae27740968281224528be0d7836b09bd249625982ab9fd2033c448427fa52604c424241bf831a487a05dc19300e900e601c80bb04fe06fc0e88e7b1d5e115c01c80bb04fe0e244e68a2e84ff00e405d81f58712273426e885b0ac2115c5278446817702ec16a8039039e24942cb827f05563cec74b804301ce02bc0d28f390ac2498c52040bb83ea023c05d4a578ac2123c87140bb817606bc2bf85e514090d360b4834c817702ec19581f4943327dc47d4391a212081a05dc0bb143227640fa40bb83ea0cac0fa80390a2a37cc2b1856121520e4407d8515215215e42d3816f01750e4601c85152152498c0fa8df30af212fc2b180e907223b044e04817902e24d2527c0bd1fd212ca520d24713811b967f488fa86ff0dfc3724a19807212f450c82d5039e3ce250cc1f5011e15fc50c85e5145f06bc5024a1983ea00e42bc81ed209241d44f4850109be165c1d49349142709f41034a05a03a12ca4fbc29313e33c4c7f449ef8fb2142473e49e5841a0afc10349d98af24aba4ccc389133127360e782cc9243216c49084429373146c93190771f4e06bc05e8adf1fcd26662368fe310b6248621284271241265606c90a8929706944f049078a122c4a0fac94b0a122c4c0fa803903da241a4a5c1f5163524960e7925e924307440df801e921f291c1dc4907897a15ec29784fa920b02cc8ee485b89ba158422142cd89ba4c1425f84c1098907d601c851503ea091c20f931f059a47da3ded19523110b3628a90a90af6462c0f681fd05991ba624884b6872302b405792e0859b03ec16641f58072145488390a9002607d41c48e7b07220e5606c8446872307d401c85152152004c8838e7b07120e4474b8395088d0e460fa8039263e0e24905855b231247cc19289e083eb00e428a90a90036004c88381f507221eb413b88170396091437483b30aa11ba6103820d057e253c5b9439183ea0a9603a89e083eb15fc2f2857f120a00e428a90a907220a9400d931f03ea05ac05c83cb23d107d62bf84750b0a1aac339801b03ea0dac21986e90f7a47ec42d41f5a312407c100851509b2462480f855b03e90c7e2328a2e854b1454854931f05ae09ec852831f05360d3418382a502ca058c97c80ba920b00e428a90a90026441c98f856b0af612f495b8ada91cf407448f43918a2a0e14864841b07de0e4400483b887230e1428a841b07261eb4473807b072211d2473c51507ed0e5605680e50082138426d83951ee9048665e87d4807304840478038916b3ae488f408f8af20cac9c84039807204842dc808e807300e458347f194824a2452b475d8e861e94034875c8073023c09087930072141c3f887b5111f08b44f047b5916a296423187b48fe3141c01c8a850a0e223c55a90af0fe122d6234845b0f89075e29981d6907f2b942838aec8243048441f8729139d20fe09080390a0e275c394c579064e1c9e9cd91008dcf12544e0462f8012445a2fbc5790b0a1acc35a86870ca205222ebc6a31f31105622f846514b1) (ReplayFast.packedGroup 6 0x4c40df84f19f0e3d3430041bf837e15b409892db06f912869a7916c872b142c17641bf80ee01f40df850b0a1204c4206812105da24c449d85771d6612248ab88f885db21447f442499d6615dc8c241bf80ee01f41764131826206fc12483850a3a3e9a1c2c4a1072a0e12250c46d082b15dc2499278872b1064247916c8493092482f81bf04920e54285841508ae3e94564441589660e0c7f480bd1f322b221c8d1491f3109260df8249082907060e08507072110561ca850b117a142c2c286b315ca28344408a3f0d0e05fc963439580ee103456f832c87234ecc573432d80ee16143598a1b15e622443438efa837f04c403b80390afe0cb483a8f8724ea072c7a6855b037e182c9bd92ae86fb01dc210432d865a42541b4432d8aee0cb41b4850b1d4e115c9b88ac886d30bb403b928a86c329e422d8aaa865b01dc03e82ef85da142c69580b085db01dc13bc925150d09261c48f86848711b480f84251fc50706559845f15dd04c609880390afe048488281cb1f0e0ecc8f041bf848639dc93741bb842a4e2a098d075024301dc58d850b160d01f673e850b11c101de098812100fa0c2403b812f81c207041c58379038e466a03bc13100fa0c2403b812100724d7c1c840c38712462203ec1310a3209dc2a8813100ee048428c841b00fa4e5c18282770a320d8412483950646105203ec1310242146423b841b02621e4c13b8077024215b428c80390afe207c03e80c3039206ec73d812f25ee3ae405680af032a447c2be859b0b3a05da061c8e724de39dc12181ef002a368a03ed2bd026101de09081310a3227a401c827700fa106c487838321ae030c22b905d037e071c9a980bd00ee1ef402885850d6617c441b8795022a04640bd894680ef048403e890f070604c40df81c70836030c9a9843d017a40343c0851907ee01dc13b854f20ba27a422b90d70f260a0410a84f1003e081c2c291d100a21acc2f8874b02321f520dfc07d083604c413b81211e4e14641c183f700ee00e44f4890f08ae030c86b87930afe06fc43781af037625dc3e541bf80e20df48b191da80fb04c413b807d037d04be0728ff3003d01f609881210a3201f499a812f272e0c1413b851904920e5410f412f82621e4c2bf807d081a09dc090856d0a3200e4097830d0c5e1f2443781bb1cf64bdc06c87bb05220e841bc922906d2115c1e686e9256e122475992f2825f00e403e813113d20cb43c981210afe04bc0e481bb1cf64bdc0ca80e514aa3cb405783cb02ee1f7424b412f84ee146493781eb265e3cfc172820c80fb04c4090856d21a204c417f82770242146409781c705023db4126935100f904be09887930242439c09081310a3209dc17f839505da443c097817505de4244188879313d21af43c985850d6a19443a5833513fd04be0e48e7b05fe04bc3dd84c307420de41b483cd24ca3e62176c2770a3200e42bf82e522150486098929d02624cd409882ed061a00e42bf812104ee146483a81cb0f5a24d44738e77244a4c1a090c13104ee04840dfc5190aa1048609882ed024248042508533064606fa250c13113d20484176818d243e0c6e18d89e0824304846af813102420bb44b4857f00721464186827711ce18bc30f8175094125a609083848943049418680390afe04bc17a84a11f8a057a473d26f1cee0912090c13113d204843c98b5082430484410c9e913c1048609889e905da18bc473817102ea059c30f807112d206bc09088210472414c4bbc0bd1fce12ca090c5650ac6458c1d08369212e0ecc1d881f3024125a64738311026209dc2bf803924de07744f485850d561aa43398637056e261c4b989771fe225a2473c2ed024a04c43c9920d0ab244aa317c30d00e64352250ce772455105690f927f043d0bb601c8131103e0bb44f4929d07221e4c31788e10a0e128420a8a9d21e2342c536439184ee146418483910f01227e79f82068c5f04c440f82ed13d21e4c68742ed826218bc94e82ec90df359c93743919cee071c1c842ed82621e4c2bf85e513c204c413b851905fe0bb414081c7113e0ab2176c1310f2606542bf82770a3200e417280e9221606bc473874b05da342241fc13310364434241481b8266121214ac29509651ef66b382068c5f09dc28c830524024c1c86b8249072a087c18d886f207e15642cc4395802a06ec8ff4249860a14641248ece825f0bfc00d8013025e45ca1b0c5332401050e32a850c8263050c098862f072a0d8441f462f82622a840a1862f103614541c0838921520f2c747842b0f7925be20f84932155206e0a18aa11abe24cc1c247bd883a2702243c31d1a01107624a8f6e870b406456441319542107428a83852152107c88382190856006c249902b047e0f2c0984385883a145426481430a6a00e42bf8a19090e42a48838013003607bc4b783850796179423a83a305ca375c7198e2b06aa13a4200865c870b145420d83850d4e206c00487bc890f2a8420e8515047e42a400d83cb220e0864215813182622702215c28f065204bc17c4131885612540988486943310748f8841d0a2a15ac812841d0afe179450c85151f1508fe28a841b047d10760a1841d1542357c57d893315912bee28387b5045920fe03a8d5e883b050c57d8aa1107e388c20e8e971d4f161435586730fca29dc44092c315513a5e0a185070b0a)) (q (ReplayFast.packedGroup 6 0x1d44d689c9039e0a0c8b882ad06d602f47be42ab855612f42b5857f039e0a0c8b884350a020dac23a81950b2e2b545f68aa50e9615dc95b42778196142406d827700fa275c1c28ad084ef01dc065850901b6073c141860124c63b744f785850d662bb43f68a45142a1a1c7b040db81b609dc4cc83910f7e0b3435643918966266480e8585035e1aac26f867306d610cc56a8a8b059b43242bb848f0b4e05b49c042779332036c06585090966119453f40db81b6032c28481cf05060b3418591a5055a035c985836b072209dc55d8a8b0d5a1fdc2c285bd26b50e463f68a7f08d22a0213bd30b06f615ac13b835b0c5e10b2166c0db0506073c93180cb0a120b3483a83950a02165c1568aa501ce02bc48b89c12526491a166c7ed14fe22248578ab081b70e247c98fe3059a036c2128e92870b01d4096927520be48ba098cb0b0a0e2c52065c399070a032c03b8adf02620e0c56b8391096504c603b838515be0e64065813109663fa405e8ad70e0a27721ccc131019601dc070830b237e111c1c58379233606f40e38a4083b33fa480e80bd035e111c2b084dc838b03847b2844703b207121c2c0770072263403b87f30072032c236861f00ee15fc098837d070a0b942ff8ab6870b01dc065846d02624a6c2498b1a86fb11b49d040cb80ee2a1c03b80cb0b361fca065c03900ee1fcc4c6807708760df42bf84751cfa182c03b85850d561cb406584e30d661a1c354867b0ce60e1455b85850d5219ec355867301e6424c219839906d6132c1de8c0d0402319a1c2caab141e2b9c079909308664ce41a8848b0cb9032e2c286b50ca21acc34385f10d5619cc1c287810dd23ecc0c1933901e6032c78c83350956045c129920525b1182e03b837d0afe11d473e82dd18cd0df61be80770fe6182c2cd462f891e40aa305c077026210ec9458ad716362774581848f25f608b22cdcfef096510ee03b843b0b362a1a21dc131050646940e7830b055a035c985836b017a01dc94585850d5619cc21d8a868507158c1418285201245c22cdc4b300ee3fbc3f9413180ee04c404181cf0c024a2c2cd4601871227322cdc59b010510d67c88edd21c24c6c14290088263180403b8039131a01dc21a860b007211b4098862f0dd2187c0798463177d1e065078507142d04c603b84350262182a30fc0fd1e5a109c222460b8c3e01dc56f860b15e6161435985f10d5617e403b817d2642286c39dcf5301511ba65558507156519962368fa31f4a1f741bc83ca8c5f4a9c3f3461f80ee2c6c041807722d62772305c0770fe510d603b928b00ee2a1c03b84348c0301dc448459b80ee166c5434435912201dc2c286ab0ce610d406387f28b371614355867313ba4dd421a42ab83b2465a041c08309650906155850910fd020e2cd8241010601f44cc90948b370904285808300fa11b44cc84f1960e0cb4564424180fa01dc041846d1636090456b413188da04c21b4c215035906ee0dd8e7a8107020c1b4850914fe1424232cfef0fd90df603b8a8682632c6c1968ad6810727c404181310e76118c425413188b611a439e408381d227c422b837d20ea43241ca808300fa04c423280cf08d22d5c89e900717260f543d3446595160cb4533439583a2465a1bec369072a0da428587f0865b15dc9b8407d896601f41be850908ca0cb41c4913515a11196196807d071212f426e81af246e2482196c32d06fa142c45e432d865a0df203ec07d0965052618e931480fb0df4284807d14fe22244dd8aec80fb01f455a84bd0ad640747f485851fca06bc88886ab0d66194426f9197220615dc339868706d60dec8b1843315aa159c537885508f205244f642ed8f061194300407d86fa142c03b807d05d9128679f8fca86fb0df4259438595ce141c577437d80ee2b7c7f2863505df22447ef87f28383115c4904131838204c44cc859b070a04c2155c88b0a0e220a0e0c4b305de04c41be84570382142484a83891f462b420e0c37d08ae04c403b82ab00ee0df417781c086fb0bbc098837d0a1242541c4839115a1105605e8f9886fb0bbc098807706fa26e403b8131081a2b5c2508af286fb01dc587850716050bbe259807706fa432409882ef08ae3e9420a850b1591105622b8fa515ad0bbe1be90c905de0cb62858a7085df01dc2cd8577081a0cb4313849515ad0aae1c48fa315ad09de26f83b1082904c62598131083213c4155860b04ee142443a846510a50aae27882ef0556142444442ab80ee0aac42b44f182621064278860b04ee14243ec460b883201dc864807c89e304c420c82ef04ee142427842ef8262106486482ee826312cc1b4850913ee182c098885308b62182098c59b026227dc30584570aee4dc4436460b93ee0da428487b513ee115c2cd81310aee4dc45338d0b152d13c67f58a7e846308c427889128463119411841318966182c0988fa914dd180622f896a8263182c1b481310102180442a8509203a06bc53f8a2b1192137c03483b116e1182e86783691fd6180428485850d5619cc444901d145e10ca300c39506d1167601c89830a0e262a13bc0771cfa09da2cdc1210b3601dc86489071635166e03b81210b362b6c1c484231fc610822cdc951112a2a2c6858aba89e3119433241bfa4120d2a098c1bf09e204c20dfc1bf02620c14090832304ea153e0c8834a837f) (ReplayFast.packedGroup 6 0x160435a86510d56048437986f10f0a25d40e288252606020c0bd833704a617e4293873b091609ac2ed41c581c62604232898904560714259422ba38e090a0e2c97b0846193c4c0412f88323f8c7a78365215504864b280e380ee15fc0718121038a0b9463441218456038c09780750242090c2598501139d090e8df9356825f038c2bf82cd061a04ba115c0e300ee15fc236837d0a91038e03b80e308ca0aac0c0c38908da090c42d82011c71038e07180770b021ad4328818106b6220450687e511c61c94391817b045641fc0548ae486b7038c0c0843500ee0d6c3cd8947210e0dac1dc8a0325fe02f47cc89fc877311b430f8bbe86b7038c0c083b9096610d403b85810d6a194435585f90d1a0d6c50183350622075423e80bd0d1a01dc84384cf06d606bc7cc92331381075603b931d03a90d6e0718181086a11b41159087047b0dac11bcfa30fa108ae236861f00ee3fe20c0c0770b021ad432888630f8e1c4c38a89f5047a14d40548abb12de2a7a08ac0f325fe04540c08f2081c7038c03b857f05ca08ac0ca8a031b39038e03b8309038e403407e80e3128e08dc0ca8a031a6908de0e38309201a03f403b932481c711940e382370c160c2421a80770b021ad432886ab0bf2038c50181d506b602f419a831108f90d6e91982ad15c60d6a23ec07725fe1e443ed90c51e8d075603b87450c0220c2071c1c706121194236935901c6421c1b58fe30aca3eac31781d4846f01dc2c086ab0bf2218c3e389f526060c444db8f471d7a0a04919811b1cee08547b680bd098a08dc23e83791fc62a7a21ac07708ca1604355868d0c5a10d2317c1c70c5d11f623e8e7a8c5f3f8c1218e7b03f611f610a9044886b01dc4448a1515fe2ac43f689d71fbe05ec25992ff08fa02f40de81cd22ce39ec21a41c5839e0712091c0fd016e048a041c08312f908f646987c7047a2ada23ec07715621fb450a817b0c02275a216c42d21da11f4500460b80ee22043f28a0d155205ec4e78601a6ea4bfa2ffc3252735166e2b0859a838b46ac0e243ef8abe0fba21fc43f120912fe00d8ec086ff12fc1bf45df884a42322eac04f0ba916fe04d8ede87ff09541ff45bd84a24b9a2dcc09f25ad062604f81888b370d9c841437784be0dda280c0771fba13c611688ac885b20e43a1818310e50ee603b85870d5618b421683b888cb01f421dc57f059b0b94166442d9fba44bc44043b9a2622032142d0670b01038679680fd050a3e2206dc07714de25c43db818325fd032e03b884726f2215203ec0db00fa3f5c06580db00fa43a456d407d81960c2403e80db05020ee41ec407d8196071c06d923327520c2403b80e100fa0aaa125c21f049506ee1e587dc81b7032c7e382cd01b627840dd8077084e0cb44e040db8196071c184843b055a06ec2bf847513c2119417685770ade035c98c80db0ace13fc1d0842c88cb032c0e3830908760ab45b981f7200a4c4c0dd857f08ea278406d89c0887706ec4f0857f08ea15dc4e083ef8aca0fbc920404380860e5a14ec18f02b506ee4f082cd0196071c0dd8309201a15dc1ad829d01c6130c3e689c086b73e644e041bb81960c240e3838b06f240342b78ae3233610fc1ad40cb8376073c065843b246602f425e917106d60e2403b8a8b0d5a419221dc9e1019715dc0dd81cf0a02146c25e91710ade0e541c4837b01960a049198567223e039c21680db00e9032e0dd8577097a45c41bd8395039e14042cb856f05061e8406541bb83761a140dd843b09e211945fd902300ee2a2c58386ad26f22932278c1bb0b7210ea269c051209910ee03b843b08cb20840dd443b80ea0aaa21ac1af0546444c26943999b1e34b46da85df19b10da622b84bb0bc906ee1cc8369037610d48368ad2886b27841ccc3691fae15dc1b4830b037615bc03b84270b32148420c83991381109e2bf85e5078311d4652436983760da41e083d995161fdc44a90af15750f0614082fd07730ca48ed93148733123c90191f8870b4ad41dd436983760bb603b8831135a4e9c3c841bb837603848df837d088a111c03a845702430dac09041bb83760b74166c07718d109de16e83030aca109c2128ffc837715bc0dd82fd059a09dc75f42cd80ee0aae0ca8a0317e506ee0dd846d03a909de236841907063e941dc83c1148e16d41f840cb803e3f4406541d987160de42628e7b257d07564f090dd138107064568b77106201a44cf41bb80ee06545f98997105a1e42090c0770b0e1aac34684cd139d032e0f5821b035901f60e39233050211b47b6900d0376110c2618379098a07ac1b44077807201dc03e808387b2264203ec07d007201dc04182ed0f0a25c47f684b280fb00e403b80cb0a12262401c807701060bb403e81d503820aaa041c07d00ee032c28480390242020c4c4900f038301d44af41218c0201f603b80cb0a16296203bc0cb0a1601f484a81c115ca273c090850900ee1f942358e9115523f9435480f30ca216fc33d845308aa0ae415d84890916097485b800704d628320e0c1210aee2b24278848f08ae2aa42d387e501e643aa06dc127270101f603e83890c0212cc0e081d880fb09dc06d82cd00fa12cc1c2907500ea0e464db845f13910e1625e901d0b0a06bc35584df24e619cc1b58075086626b2166c277097a036c2bf81d5059a179415542cd8616))))) (q (q (q (ReplayFast.packedGroup 6 0x6f426283791f463a6c0188ae082ef0a0414f8176859b09dc0e38abf019611c40ec42a78fbe05fc3cf4277854e09dc57181a51f46271a141c50b15bd09de23880cb034a07620ffc0311639076601889e682ef3e744e341318d4a03f2065c0cb05a60b740658177060615dc1f7813112320c8c296834902d216a20bbc0cb05ba0c0c972413183fe0c8c1a340e786c604c2065c2dd02ee0f640e3830305ba032c2b782cd06060b741ec80e703fe0c22073c3d9019606f40ec81c714860f6406581bd03b20c0c16e829f0506039c0c88cbd0fed039e1ec81cd019606f40ec80e705be05d413b42df860645fc2578277a4c2271a0ecc1d904ee3f8a166cf8103263a2c0b6817502ba0fb480a40cb85ba032c0bbd16713c1032e4f080cb06320fbc0e381bd02ed032e18182dd1ef6032c16e8303061109fe0b4909082ef086475e40e191d21ff2065c3ef038e05dc03a83ef02ee3a840ff81c705ba038413f818d197a1f542148127019620ca13fc17715e20b7423a8ed10aba271c0c691cf02ea0b7a0bbc3ef06163f44057863102ee0c2c16e827f1ff60e8a13fc3ef06163f4416e81c70606073c35281bd039a0b340f881ff08ea179471c89c724c201dc0b48175197a485c3c3417787de0c2c7e880af05ba071c18181cf0d4a06f40e682cd03fe15bc1a783bd077e0e5c1ef83e904fe0ce41a1849702ed0d3e1f78303069e05a40ba917e869f0c0c1f781bd05ba073418582cd038e290c16e83ef060606f40e6830b059a11d47fd8fd1038e073c35281f10a620d3c0f8837d13b50d8e284850b16010c2e1f781ff053e07342b7801b01ce09dc1bc830b1f5a0d8c1de430b87de06841f781cd0036039c23882770ade0a7c1b1886706150d8e1d0836322f10c2e00d80e703e20c2c2be90350fba271a1f7c2dd1ffe0c0c2af92e507b30b744a543b98f1605f4414439b9a22042c67f4399999633120dfc323037d0b1e0b582c6869f0d3c6ec42cda3720b320fcc1f9212d0df61be84e709d238ba1becdd509ca376a1adc35b199a13946684373863227821adc4e719ad0d3e7168d551c7e3c1c71e430b8a5e13f20c5c09903150c261a78167068d0b3626282a8855b05c40b985a685070a9c15480411d39070e04a838f0a36383c8b2803d0f96070c03d426b864e4572097c383025d084610884c32395090e1c18f98847b0604814423792b2256c4ae853f12ad08ae40680cf119107567ee88ac838b02f40c041b1944a28a20c0c36b1f3104561f7856681c70e3c7cc403180ee038c2c186ab0d1a00c422b906d022a1f941c48236824310647c74115847a1332071c03108c6036e4db8abb12662a5a06bc74108be1cf2065c3c7090903060be88b0815312fc8db40839fde1e4203ec53912221ee2018c0a9087600c44b8878512ea42bc412807d039e01dc06b895e80fb10ec0188975015225c43c290af104a39fc355807713022e644b3807d045a257a03ec30b00ee01e428f8f71010500c603e80a914b600c403b843b0b021aac339822b084e10cc54b8115157501f621d807700fa16043558673006202a435885bb0182032c06d80e3039e08ac14181c50866109c1ec87d1022b0dac52b917081c701dc2c086ab0ce64b0c0e780e3024220c2071c0770b021aa433d80f32126114c2448637039e1ac42dd80e301ae27744569199057613ac4eb40d7a466460405e80d723224c2a06dc1cf0f364b0c41d830b05060602065c1cf00ee1edc4f688c9135a48cc05e80db25fe05e40bd885501ae46047ba8df3150e39e4545840d23f2299a060c43b00621474903403180ee10ec2c086ab0d1a02a412182ad006201dc5548e85035e26dc30e9232806310ec12180a900ee1604355868d055a19cc01887e51d0a1e440d78120806302a421d807d00ee1604355868d0d52090c15682cd0d6a194433d86b10b7619cc14992c301e6424c229804f080e032c018888111121b3c40681d511222e64135877904ce3a6473c403180ee1604354867b01e6114c24486b50ca21ac42dd8031139e2c0c471807520fe423c73c403180ee1604354867b01e6424c2298407009e1aac33992c30d6a194435985f10d6216ec34684f1045a275c4ee86fd099a3c3413382691cf2466413583730362045419992df018200c2065c07708761604354867b01521aac3468243055a03cc22984890ce64b0c071888110622fec06542cd80ee160435586730f3627d450692c3107608b44cb42ad80ee29dc3db89ed14b6133c0d789ad045a48cc42a80bd268d090e054843b00fa01dc2c082430d560c242b782ad059a2aa45cc8e8114610b36054843b00fa071c03b858104860ab435583090ade3a043398077258a02f491989cf1732267a156c0770b021acc2f886b10b7619fc355868d038e29dc38487b714b629fc4d69233017a036c3c98a8704ce4c8c84d8033022a0e6c29284ec84871aa433d86ab0ce627b44a3879b13ea4b0c41d8453132e122497d89fc8457073c93141c58616060699d82ac82434cec91940e381e6048407193111add038e2bf80f301c60a4c18581211ade05ac7968165055a08041cc41218afe11d4996902a81c738e46aa8475265a05cc0b284b68153038c23280770b021ad43288121071206047c386f30de21e144b2897d1146060c83f897b131a02a47cc8515132a2092090c0e300ee) (q (ReplayFast.packedGroup 6 0xc6e3f388831fbe24fa145c1cf0516032c2c0831b205202c41b58ed5082a119a18dc5810d5618b418d84b308ce4e0c4ee431b8636109e26780b086371fec4aa8fdf11310a2e065808305161ddc7f484a712290a2e0e780cb0b0e1aac316828b13ee02c2145c07d052e246c9bc890a81bb230c3f88fdd01b906ae04180cb0d5a1604355862d0356109c14541cf80ee1e4c13d841f2486153c0e7845702ce3e320e7c4af04f60c6c294841f2486153c06581cf08da4b0419e8e38839f020c07481cf0ffe0aac68a81b3084e247a18dc27b0636107c92183230a9d14963b887570f8617343e2428b8ffe0a5c48f40fb851603ea28ec42526cd068e06581a289fb4e6488c44f180764d9226fc41f096d134609b8772897f026c97444bd9d9e39dc13d889f12890c6e299831b097906ae0d58a7c897b2b6c13d876f0696058c0b484d1090106d621181b4895f09ec334443f905e26ac4da845b26ed0e6657b853f15150b368b482cc86e73f7446f88c10a7e233a155c7671182402c46741cf94fa1fac4438b130b021aac33992c3155d06ae44393771285049683c91208107020c7c3837303560e3409282ab0af2020c1bd91b3220a073a1b9c1ab01060c3428e81250556451409490a88107020c1c481ab22ea13720e7c9c10ad612fc1fb4083839e06ac065807511f6020c4d641cf839e0aaa163c56b0a2a40dc4e042ab85560b1c4f04319850e3a3417942ab93c20aac09281ab050e41ca176c2c304190aae4f081ab024a032c15582c78a3a15ac7b542ab850e45ec56d41cf811e04920d5c1ab00ee0aac092808f058e115c0e783891f462b6a163c1cf0712032c2598fe9017a0a6e7cc8ada839f032c2bf81cf08ea17940748f13172d073e8368077024a023c44a8a8b213e1fda0d5c12501960b1c0d584bd09be465c939837b097a0c1c2b591cb087e073a0d5c2c7024a0a6c28e8f87216644140d584e70a490a6e0928319024a0b5c163830705362764163812505ae3e0415242c7824a0c641768389024a01dc16b8f8701020b1c0e042ed85da0dcc55a42ed824a0e6425e92730fa60bb21ccc125019601dc257903b0a5a09ec1cc44af824a032c03b82d7073209d427e439985ae163c1068aa30a923cfc835437386e6115c1cc906d06e511f613d83ee86e711f41b98275024a023c2784319863221921b9c575024a0dcc1909017095e0d2c17d82ec86e704941b98575024a163e16b820d15464aca2bac28100ee032c092854985ae0814040908b01d238246e78cfb1a5a089c3a6453989423e62292d105043d13c609284f109fb0b1c4f041ab863206aa163c28705f60c647db908b058d13c616b812489cf0e341bd894e824b049401882818ad615d2092c4e7024a0a0403a89c0824b15ac27e812508ae0a0401884f10a03124c94d41258ad6049427ec51d1d4600c2092c50100ee0a042c084fd0d5618b486c8031024a2702280c0cb09fa24aa092c193060e04940ad44fd89e20a0401880770b021aac06584fd017a18b49d244fd94ae064c8fc91e50c2e1372278c4e715b513b606584b289cf0a04419803089cb3b5405e8f9d11ad128652a81ba850300c4140851d1f0a42cc83a82750941133e44a91fb0fed0a0614080cb00ee131678884b28503030c140845707310a061408b1b08fa0a0452680cb00ee161c44a86ab15b6198c316895111da2bdc14b8411017a060495c4465891242da140c4650502108c923816d02de4c52140c465084600c4140924688cb21b406584650965130e25988471fbe1e9a23ec38908da216a233c86d08cb3fa422cc0c50fa1114e438892f158a1abc3ea443b8ea6031444d4435845233aa213c5810d5619cc9bc8849146a40043d540fb8af203ea1fbcf75256d06b62b381ad1cf50fbe28a824681f70cac07d82d087db05bc85b43e9a6123fdc5e343d9939626844e8853f135d070e420884f178e408498440d781ae11ac0e142e185c228ea1dfd0bd14f50ee64cd89af13520ee4963439b8f1a267441593ab1385070e231885e81c7038c0e142fd8bae1d6c23188d0850305bc14042e188b228ca16ec32327250b3654f84630fb50a061919362837b10641e441a588e2163a098d293078e452a090c46d0241032e0658281059a06940de8fab05fa0b72065c2cd05c204c407780ca87330e2442d42e1a352032a16ac45d14f5032e06589de859b0e6416680cb05c2277a166c2d512660b321ccc0cb05c22b621beca7b08ce2ba21b1c38b1f310d3e24a91ce868f32bc6838cc7020234c219cc6a322c90b1e16382f2838f060c19c40cb838e00e40658c688687260c284897e8197032c16a8030867305ec404430b84061542157c2af0616060c43d430b8f3e0abc41e43098a2e106c181c38307ed0b7610c82dc85e3060c76642df870e48b216ec2f102da0bda169d28b22290b3609880cb05c207fa153c2a70e910a7e1cd8399196507e61d781f884ef006c841413182620bf44f041cf80fe4e3a098c0cb026216440ff4131826227841408fab00e9073644b8a8c82ef07bc1044131826216440bb41c7819600c20bbc0cb03fd039e07388ee826305dc14f81c7039a04c414093ac82631e5414f81c70196073c0988276855f05f40bd8a06855314143fc429f81960abc0d28f2d0f2a09de0ca874b137a2e844b04177819609dc16681770552) (ReplayFast.packedGroup 6 0x6062bf889d1fba08c20a6c0ad1dd1013602681150926064c18390a701534df40df404d822a012c02680790a3e064c04fc30723be3e12026c04b022a013422b84191d89013644781148097012c026811508ae1404166404d8096045404f8275009a02a49cb899f23aa05340bc89670f4e28c497f8a39017a3e52054c115009612cc02680a9063a071451c40a993363fbc3c4404d813e09d4259804b0302161c35986870d5218dc35885bb0d5604545cc804d01524e5c0da831d23aa05340bc81c1039e0fa43ed8a9f25fe02f47ca8ac2839f24cc56b41c1931a0fa44be41b58b0e1aac35885bb0d5218dc5cc804d1f621acc3438663065e257c92289dd13922f1c2a09309258e3d640e740a98302012c2c386ab0d6216ec35486370966027c5cc804d0d661a1c08a80a9063a071453483e914c502a62c386ab0d6216ec3548637173201347d886b30d0e0cbc0549245036a26a437c822a836b13241ec40a9899208da026c275022a064c97691d5062201344ac878b1d96269204fc5870d5612cc7d88115013e02a47d88075114d02a605488b7038222ea054c8b921621d4a04fc1810992012c2598115013e14849cb409f8b0e1aac5cc8fb10d661a1c35885bb065e232c36a86d7013e08ac463409f97323ec44549383118901360c9846d25f9012e05486bd149a060405485870d661a1c35486370d6216ec3558663036a08841978b1b15ee2f1c96385411eb24c242058255013e09b477186210096013437b863f062a0ad2115cbc7258e150498481cf8816114a0e2c307241e07142b281691efd0716096920d051e3ba2054c115032606d413a92ed015205d48fe40a9822a064c18381c501522b6a0e2c1b5022a09d497683110d5a1604354863712c21e5476589bc836b06042648521022a4e5c0da41c188464c320dac1b5039d06060e08115064606020e1c5810d5612cc7d888ac838304540e081c321ce27820e1c1c1022a064c96041c183820e6452641c18382146413c82468383070408a827b03264bb40ba84de83830dcc213418184f64e1a08ac03100ee032c08a414988320e0c855846d1fc6356425d83651df20fc208ac149098a15b496d8114829305242598fdd1daa02f4842818111b106ae7ee88ec829313242598fdd01ba08ac142411580ee035e93b806880fb0c4487f40698196035c041806914ba12ca034c08301ae01a401c814903563b5406287eb0f9e15e401c80d7010609ac03e81148357250c494826b11f10526443886b04d620ba08ac43f11f1035e06580d700d200e4842836b09663b5405e8f9908b221b206bc4b300d200e4788407d8ada108c52b811480d300c4041806900fa06ac06b81c1019622f42538fe50c6a0c6c0e1858502921acc2448687178e28fa0e0cedb063a273a06bc08300fa06ac03488bd0196070425380d7254a09048fd929081af070c18e82fb0b0a1ac42dd8fe50c6a0c6c23281c501ae11a20e2c84523f61e920e1c8f90f1e47ec41741c1819609ec03b8581139e1aac17d831d0c5a0d2c25984af02f2416c76a84890eee2bf456440d79eae1502034c1ab00d2035c13a824881af01f41c881c080d301f40d581c1038a29cc14181c100fa070c040823d08d6117c17e80d700d21e8a0e2c07d035607040e28275072209261828486838b01dc0e08083038a11ac22f80cb0a4907160e281c100fa08f622b857f1fba139444e41c5838201f40e1c0cb0ee9070603b80cb0382161c355862d0985070627681ab038208f44f481c304ea18342bb862d0b02071435886b30b761a1c8c789dc847b032c2c386ab0c5a130c0e1853f0356070411e84ed04ea032c03e868d0c5a13342c0836b0d661a1c0e283b90a720e6a0e2c305063a0d2c177817908d1070e03e828b0386210c8fd87da838706ac12489e9051601f43ed85870d562e642c386b30d0e1ac42dd91fb20523fa443c81c3038a21a2145c249035601f44f48528849301f41248fe90fb6031443b423d835608f40e04249838201f406584cf035608f679584bc838301dc0d580cb09da153c2a481c1047a3a140d9880308763b5211ec53f1d0a06cc11e91fb0ec61044124874e847b3a140d988051daa161414580bd0479070676d831d010207022a7c4ed0a9215d42a78e851fde06cc3a945758a7e153e74281b30a9e47ec3aa875f1daa421c05e836b1f321d622a7c80510163b5484380bd06d63e64403454989da01f474281b3101247ec3ad45298196133e058893688cb160435886b30b761a1c267876d102a23dc2328ed6899f133c294877b0ed64c245e3831d1fed14a676b817d09124b1c85b88fc899f20744098465178d0d0e01c8342895f1f5c7ef8872835701f404181ab15d6221c5ed80830196250c8fd87ea894f1f5c43991fb126106ae03e86bd0355114e12a8eea835701dc03e84670356032c2c38fe9205202f41b58f9908a511a668992c688cf032c4a844279272247c29f890c835701dc0d54415807231a2155cfdd115501f603b807c8517201c8fd8758839f1dfc48f900b121906d67ee82aa80d306cc0348ce680fb032c03e81b50cca02c42c186ab0c5a1f447ef886c836b01f40658f11016101f614584570196073c03e8ad7036a277203ec1cf0516032c03e8ed5123611a43bd428b8196073c041828b0b021aac316831b0162109c4e7938308cd))) (q (q (ReplayFast.packedGroup 6 0xf2a147c24b142109ee2388ad881870a3c452407d80fa11c43fa407d857a1fcc03b807d018606bc9058457019612cc87280bd082501f613d824b08ae11b417282e704f60bdc3cc85870d661a1c3a1842d226640c4244807d0fd509ee01882e905ce115c2c086ab0c5a09ec06181af01960a5213dc78f223a09ec03442e988da0ba217bd0e70f1d0b9e1738f2705ee032c0e4879100e20f3a17bc2e708360e0c22b85870d5611b482e807509da3ec43a742e788ae11b417382e9a1ce1e42173d28d00d10b9623687da857b11b415e87da85bf032c50242bd89da115c15e8fe9017a1e9c12187d0857b01dc2c086b30d0e1ac42dd9309178e148c24487f7057a0cbc01885ab0f210af63598687178e122429a879b216e1e4213dc1af0196098e78284b2849306bc1b941f1884612047cc90d321bd07662398fac83af092c02641d183a2100c2058e5c83a3396c2028e6483530af407e406f835201bc26f41a98a2a441c39783ef08fa1e4c10c84930a66462c83891af072a07c40fe837b02de05d412482fd03b1068e06582e4810f36b41988e4680df063c87c851509621544043915503a2068440b827b01960c3c0b1816700de0bf41bd84d8810f107c7af8167231614cc28a84db0ab6484a03dc16902c6420a038c4590a2e01ec038812d060216642ac8eac80e301c4043836500f6116428b82e9047e076c4798eab03ae098c0d1803d008a2a6209ac32507b5021e22c808680e3116428b82e900e2021e20d808680f7116403d856b1be60e4c2b1855b098208641fb8135035243f2043c5171de901ee043807b02660b7c0ba848285bf04cc333881a851f0a3c4c2408780f6145c17483c700e211ec1318087002a05d417e426380e2157c0d4c17505f1021e28b807b05d201c423d81d7204a40dc1e38459035205a40ba85ff05fa1a9c1c385170922106c2a5802102e6138c2e985b50d463e6416f83bb250a0824018853508ea0c8414f85110c92172c5018f13010e32b20ebc5950ab20bda0d4cda10a2e0ba40388365206e40942b38287092a47dc0ff8ec708ae10340eb85170a66153413181a9112a128c50f41a98966282443e831b0fc101ee28b807b05ce06a2174c56f20950b9e175847b0b3215bc03841a98a2e01ec173849508b201ec28b83c705ce0d9410c81a9002a422c20d91f702ea476c0b989230b2a4a0c72980310ae62c72173c48100e2155c825407b8a2e01ec20d83f280f7116428b8465206e166417582e705d201ec00a91e688cb155c40d445988b20bfc28b859905fe15648ed445988b20bfc41f4459819601c2091cf2d234e048a229d12d071e45d2220c0c7018a23c221fc55d261910ee28d856b1d16449c018442782fe40c42c38311123a1aca20ac03b015e053c07244138ac2135422344099fde29f20edc01d002e076a0e0d2a503810fc60b58173234e12021f4c4170b721882164c2c9092d0dbe2f5865f06dd0f6601492dc879302b401b83c887ab0fc432385b485530aa494787e88553141c15440b381d2039405984428773195c1dc43c9819603aa1dcc5cb1d510e7e1ea84131e610e6e303818687332e6c2cc439180723f721b9c0771e090d8e062817d21810d363bb80dd0ef90cfe1fe84031cd50c863fb85710642169c24a87d086430ca43c8429188f60f2213ac44123b907060e089408467005492841b7868e32d41118cb8810f07dc9688d9303fa36440cc8057010e36cc06581b703c2185432485110a1a077e2bf8039009a0b920dbd2d11b66138c0ef8077036d077e0289342836f07dc9688d9303fa36440cc8057010e36cc7548ce317d2032c1d38d9f0996144c34b86950b6e3bdc0db81df04420ac413a83a700a209f417285450b12224c8c1801d0036005c81c8290801f10242758233207a003c00185d9073d096e031825a863f3f0c00e90be8097264c025898283ab0754450431d814e3bc218dc17b1e950c5619385a481eb029c07a430b8ffe2e1a070cb5101c10bf68b182f885c30b8451642ef934620d4457912911fd0b56128906e82c305840ae80af0d350ad61db830a854b06bc01c8e86851f06cc06588f4851701dc2c1400d8bc619642288407001a4202144c16702d21742142d26301050a0e04a808284f30b54556426b9cf61f2c1da84448497092c1909017219640ec135827584f614b2135c2d706420d3480b424b84d60b5c125426b85b20b5c20a89e6849744640b187b08387486422340198aba070a009c0190026076a124c17522b5091e3b287a901d21df404092c90e9108f6190901704f60d3211bc1db246a41f2118c57b23a508ae17f914483ab2334067880e839f1d2c25541c994aa177a06fc0df06c5070e2b291d28383254c2828948837f29441b88a9083630c7c0d840738082076a023c073039201741c580df008d06d614481e923a5063631e8fa10cd5060603c830d1f6a06340ae40dd809a00c204fceff1d510136065804b80ee0454026804b23ea0454026856d009614f40da404d822a012c04f804d25b6156430d83070a3e42e4692833f060e147c03c8fb51a0a02bc0e0404d822a0c1c06e8599009a06042bf84751945037608a804b009a132497780dd0385063605791dc813f04540c68115009606fc03c851f013d071685a91dd22c907068ef80eb002a092a0dfc04d054a04520dac1d50965) (ReplayFast.packedGroup 6 0xc42bc872680c30c9c37e405f80ca0a2c3818065018e013402f82810e49017e032804d0d5618b430c805f00c61c9436d80cb09660a5c11780bd035e020c03080950e110186030871b0bf2019402f84b30dfa3d8c21d86ce818f092c3814065827e031c35f80cb0dba0194092813f018e1afc06586dd00be01940628061028d04fe36384ed00ca018402f817b018a04fc092c5fb1d763f7a032c6cf00ca1c7403286ff00ca049437a8a0b0e69049603286ff00ca1c7406380650562018409681a3179501960a0806481170334537406580ca15a40658145206d01960328700810b0f8c03f406582fa15a409b80850116018403180cb0ae201940a981930ba2086c66f8d7f065604940b38d7321063f341e78d7d0846127c2468a6f09661c4433e8f9f0735064e0a9806502fa15c42b4806100c6086c0c980cb092a46b483c83ce83270b6c6bc415382de05b42e8406582fa0184032806302a6086c6bd415382fa06a4065856902a6064a0d4c06500be018c10d8ce882bb09fc0ae417d861a15a40e185988283032c0be83010df6020438040c7818e07640a0417d828a3ac20a0c735018e020438e40c7818e050438e80cb0e1e1b8c3618f9f0e0e0b6437791b10d9605149cb41418e32031e0d481b7018e1b140638701019615a40a081c31d161b4a0a0c2fb028a49ac376870d00c2017c0678f630bf619d47d986c0818f032c2b481cd028a3a2c12086d300c2017c0be80c7028217ec33a8fb306c61b82120c06100be12cc2fe86cc839b1c0406582fb039a090453741cd8e02032c17d8569039a09060a2926a839b017c36f814506c63a2c36441c3819605120dbc735035306a476c86ff01960bec23c8717036e0d3c36841b78dd6018402f814524d63b2438541a99db21c820c9c1450b31056601c90848257032c259812b07220132095c03100723f74276411b834606546ce8117022a10b208bc2af054d03fe8d380b70acd03268d882bc817f1ce42208823019a2042047cc2d203d013e545808114cd007e027801e80cf0bfc8a2816f2201013e16680810fee118c55d401f952e118c3e84007817a0c1406581c1018a01dc18d8007003e2b7482889e2803f2c442828acd20a2274a003c0bd060a032c0e080cd0236031403b831b1622001c28280bf162214145668f990352274a003c305017a032c0e080c5019a03240038077003e0c6c55e80f31326039c56e8a0b13c5007e08d831b009e0ac40b2808f00ce007c56e81a913c5023e58882b102360c142828aad01fe2ba40478461162214141b58383147a4b1c20886810cc60f5c4e983c31faa2b3207fc16500cf064c0d18bb0809f046c027898500ce2ba405fd2bf08462b32033c067011f3e645664067955a0c142308b0906d60e0c51e92c708221a04341868b0cc617bc32883dd022e0a3c033907f048d013e58885051631007e7cc8adc8023007c28580110b39007e00f834301e62a9a00fc5070a120d0c008c0f30dd1001e18280cb0382033408d80c9017e031405e8179021a03fc085801f048200e40ac80071aa63e74047812a800f05e401c815901960c140038f990022141c2848aca80233e6401c8159060a1cac0958cb11a9a01741d783b704d6353c6a88197009e0d441fd80108257032c0ef8ac6800f05e41d383b1076a32fc6608cb107f602840ef83430b0a1aa47e98637057613a412e8006803f05e4588831b003e023c095815982d6469c0ac9301038504ae0bc8b11060a09ec2118f9925ee0e9c1da8cc124da32fc65880a107f613a40d18cb7065e07dc73b9089068e32e49258cb4811f111422491a70255007e5888179011e0c140e6801f089204ae6618d5303f60c5200fc323162206dc980804704f63e6409583a706f2007c65f81e9269506de588832119620e9c1d8837907060e2c65f8cc109d2237465b81e903e607dc8e68217036d07360bc81cd02d60564980921906410c8e1da83219f3209ea0e6c1790cd607340b58159260249a218dc88d110907365888cd30586333c22284e9084a0e8c66a408fa57e35641c5846d1cf6073401c81e916220c540b9808f09720d5c29883b306b50c566618d3f075213a46ae41cd88da187c9248cc28237046c0e68a8301ba142453a430585521fbc3f181c78a162c42060c0c10e6e1d440bf875a8183071c060880085fb46842e442f788163c0a177c0390b05038e03881c901c60e3c19c40b3816611220d4cfd522a23e5c03a40b7816e06a2174c579062904c600e813085cf29ac1be42d5804e4d5416a4283835e02f414142e58396417c04142dd8152470215ecf9f14dd02a631986771f35020604080a9011e00c2054c93313be02a4239832c81530af405491f9083e14b215ec48f26de16a42ae816d2481025e04b839e832300e40e0811b03222c42123c0911f82489a0c8c0cd0551046e01c8a828153123c0b181671e524902040c191091e020419185a88103123c16e937d05ca0204037852c810319940548323091e405c313855d248205ac08d937d0ba2032c15e91f926da4e0c04082ef048d0b962478b810a5902061a5804d259a0b9420c808085cb032c22b932d0eee10641db8b570eba20bc14f91fb25490b768fc848f0a8e4df416e42bd891e0c8c21f85a6852b01dc58840a9891e0a541828163015210e214ac305091e490424184291d06)) (q (ReplayFast.packedGroup 6 0x21464a8e4f1bca03fc01482b125a6015a042c3fd080605ec1d084f709e6138c05b816b02e20e9c044808d0912291c841909107e202e40b28087010a36cc06893171a5204e46c640858562138c0f286151dee19242e0813d01a63aac04240879bd237746c98d77007204e468b93171b72132c17e80d2810b0ac491e827d010a37b46fb92991bf102160f386111dee19142e083131c223d0c720402b8806101c1fe840b09120212000c403080e0ff42058489005600046b680859c6e39b4730817b06be05ac841855d0ac2469c16184fa800300ac04284070816021c7318e3b080639c4044808d04420e9472a802900ae170477b8001015a404467e81a71ba208a471081f71bd63cdc83741a785463f147d18a468003021c20584031ce2088469781a7007a33f400081651b6d069e20580870112101c73183a51caa00a402b85c90caa39d40288dd10996069c7108269044614342898e0b09c600e47e541a78816374404484071cc60e9472a802900ae170477b84031ce238ec04681f71bd6066497181e0810f101c2058089011a0884244816507560ec47178dad03a2393401480570b823bdc0b880871c36069c69080011f9a33da0d3c1f71bc63cb4158906f032707f46e340858056102c6b884070816014e1d58d60805701442018407044212240158053010a064c6a58d65034e3514112822319ba00f469d419383260eac6a34193832606a61d58640832708841d5815382a635047558fcd1a6e08a466d4153844208941118cdb007a34da042c05300560144201840702a602140c983ab1c1906761d58e26832705940b883ab03263662042c2211c66069c6768dbd007b00f4042415380a600ac201819d02a638740b8816522a639220a9c15318a90006085800082a7101c20181a1044209a40d48fcd24a633ec678807702a506a61108051080e100c0d081a7044a382492980771bf6054e7a185c90caa054a0d3ceab160906861108e591c32068467a8229044a37147558e00834308847e6419d80a600ac2018407091205940ce83ab02d605c42cd8e151c860cc46d3419d865e06741d581a10586478a0c9c3310326390a0cec32f02e206740d0c1a10b12068a0cec489032f43fc2994193866208840c98fcd19dd064e1108229044a36fc7558df480a700ac201840707fa02340c9819700a600240bd8e30832f022404681971c3e05c4725833102ca36c20cbc19700a7385c0b88e450662014a0cbc4e3065e014427b84f309de0e9c0cb802900ae17042e48ef70caa06740d0820a833b0ac40ce81e504d2374a0d0c6b701fd067615881e51bd200e428841979c2605c472081650662367a0c9c2211a9235a46b18d5b0012138c27b8d3d01263bdc2e08f43030f0e9c6ab409383c2095c0cc8d431d5634e2015c32f0806101c1fe8089011a0884975802b0126358c6ad835f074e42fc0048d571a7a138c01480570b823bdc0f082570332350c0d08d38812708849758403080e0ff4044808d012638a4718835f00120e9c85f84e31c4a3064014817d80ae170477b81e104ae065c10c8df081270884975840307fa02240fb81fd01260e9c13e80d102f6034c95d813c82f700241d18c9500363cf407e413d8a6a03d627180770a21034e02b8e6900523702068c16b07fa0224244833f193a37a46e680090b36138c27980ff0562078a049c22125d6101c1fe84891cae08849758dc300a209f40b8816b046a37fc1138cf307ca0eea029c1651b5100ae110832f25d60ff471a81f71bce0224046802b056207f46e580271dde41ba015c3fd04424bac2038e5f0806399c71a835f0d26068a000c17b027a024c02a85c70c0a061c24f85c10c7e3c2c0158053065e171434c8221009204e406885b301ea064c0ce80d317920004845817c800300040b58bae81a74bac5e781f701a630920cec093027a1a6402a802b00a60cbc2e38605030e127c0bd813901a216cc07a822118ca4bac622419384420674975819318c90676619825925aa0c5c10984070562065c0ce8c4d1f8605f20c9c22125d630f411381fd181103d61108c6d18ba2f540fb8c2f01a700040b581a681a3017c09e80550b8e181404981870b82178c34c82210056014c0688229044a09942f4848b23ae034c7558c3702e22eaa069cbff02e22e92068c17b027a024c02a85c70c0a061c24f86990056014c197822101a2319462292eb18d9034609e809300aa171c30281870d3200ac02983330c9a18ec3258673027205ec24f85c30b9e41ec90d8eed0b82178c197822101ea064c06881a918e64bac63d40d180be04f401580a701a6034478f843306da16b20d4c22102e2069e5e192eb1775064e623816d179103d611082b701ea05f40fb8baf02e2311a0becc17184a4bac617417b80be04f404980550b82178c34c802b00a6171411080490816096c17b906304be0984199864d0c7604e415b80f502f605f460e8171175105f60be819303ee30ca0c9c1a71f7607dc5e4417d83ee311a0bdcc1918be30d45e581a71f75054e00484e30a21051e18292571a1a0b9c2828b10828b1df401c834c82833f3c0b38f5c827f407447c412594de289c2088a68818f02042f2409585f6448a032d0e50965018e54280e900f2477a030c38f0a361384229837f03e20ce202fc73100ca017c197803100c21bf4032805f065e) (ReplayFast.packedGroup 6 0x17c10740b580be1982046c05f0bb9022602f8ee08107045c036c0c1025610b202ad0550965011e56d804700aa2b642b8858d0ae2162c34780cb09662b0c4fe8a6726d61f4202ac06d00aa020c163806d00aa020c11f801f00d206bc16f408381060134564408385ae08f2036c05513860bec036804d1596293c04181af01960dcc496406d89fa270a02ac9c10e5200c2023c06d00aa0b9456d806d00aa2b2427689c101ba142c044808d1daa421405e836b008e007c2858a3926f2299a023c2ff2286085402387ca811b142c06b408985fe450c10a82870196147c30d8ed5210a0dac05e8f130f96177c3a3405580aa2b6a043c27b070614748b2406d95b601b402ac05515b101b656d806d138213b446c8fe1010e148c04489fb04d200c401c8fc881130a140188579050e0c9c8f98eab02d60be2043c2e9006101b656d84ed00aa01b456c8249050901b656d806d159a021c04482d71ee626fa044c077010e1f3c4bc8adb0b061aa431b867b152a118c07992151d95021e56d855d0af215dc56385091daa160c05e86ab010e4afc3e7923f14c9021e4bc8a951582117c3e7923f23f603cc532886b088e4bdc1838123070635ac2088a3680db01b40268ad880db0b5c2bc92f1138a142c1554055a38615c4065858d01de409c347845700aa24044f989eb12c61e5c4fc8f9b1d6a19c424486372236174202ac7d10ae21a3c276805514de3e7c54940558ae21a3c02a84ed01de0ab42b4853526d629944b68a53134e01b4079853d084204945dd4055819612cc2b8868f204e115c065805513921e449b589a680ab1a3c077914f00aa02f4043933706f60e34804916322ed021e268806d10ba3e7c39f405580aa01b416e87d080db1ebc4b6884d0192294a02ac53522764cdc1b584e721f60c4453787af024a0bc2029c0dd159d01061808eb0807b00e406e402b8056089c1148c3080572fdc1128bf880374c5c2b689088003100c203822109120004015805300da00f400d8041033a088406592eb075605940b58d991b021a7c68c90111a0a29540749091079d010606592eb00a238ac719835f02ca05ac6cd8d830d3e42fc68d8209015a40440208d0501c9006e2a3822125d60d141a0833b03fa0b5c171816b003601542ac8c9718160bcc25a821b23d630fc1138b6e80ab4bac2a382d705c6006c1a2808902d636bc6c5869f1e5a348a00dc16b068a151c1d580870aba03f4796801b011a369c0688d84807b00f402a40938b2a0d2c35b408d9d2a120422381bd08e900f62038489080602341d5803d01261574162816b04ee03f2049c4070912100c04683ab044200f40498fcd016a02dc0b582c30b3603fa05bc489080e100c04683ab007a08840498fcd016a02dc27f80ff0582065a05bc4070912100c046816b0b3502d65b48c39044a312a049c3ab1d6e086c10c908b003a0f3c1e58071012614b201ec2211c1a00f47558fcd086a36ea049c0b909fd00f670682211bde4184111803d1b7502360ce83ab011a02d40568d851a3a059434f8da6811b0eac70a8c89044205c4721808d012605ac05b816501fa36146d382b105860b146ef8f350c1e34746fe8eb70ace120c74f40d39dd203a2068c69f1a39024e1d5822102e2390c644816b016e059407e8d851b4e0ac416182c51bbe3cd43078d1d1bfa10f48ac408d82e20eac644801d002e023473d80b701fa08440cb408d8756088400b801d02e2390c0b5816501fa36146d382b10586377c79a860f1a3a37f40758f47042d015620180931c3a03440b88d231c9201540b28dae80ab0234779805481a308840688cf9192e00ec35d40d1844208a41128dc91d563812049c40708060684244800921e6106c0b893150a5d02261a283411e2e12d4210406d8816101c01580530912100c06882211f9a01b404483ab1c1633f411382251ba238840fe8e3a811300ac029806d044212242058407080603447e68e2f19ee380c11282270326386a036c4890816101c20180d1012608840048bb90816101c7e68cf70046022402b85c30b9e0f2c1e8806d02ca36b409d816b1b11034673783ab03a1024e11080b90126329c1d58c92817315740b58bb92105024e110908b227e088484580b90126087205cc35f06ce140a049c3cb21060f84175859880a700ac203840b0126014c6b840938056100c0498d65091206a2049c02b080e08840498d5d176a353c05c8d4725d6151c1a081fd1e2e40b41d8859909ba148205cc22102a5024e004802b01120234110848909c613dc0498025017234fc02b85c11dee095c0f092591a8902e61d5802a812713cc11083ab1a06404466e80931a9608941148d451d5634ea049c22125d6151c043c6270a5d021698b82a31dcd00ae0008403080e0ff42058089011a08840158d691ac635b46ad8009010a00a40c3408589c613dc69e8eef012500ae110802b080e0ff472f84031cce0d7c2058e731c6a02240048171217e138c27984ef1c96379c64d80ff0562183c0f18e071d56372a015c221080e0ff4244802b010a38a472b80b902e2065c0b580871b0d02e6645816b0b3602e46f082c309ea03fa05cc1dd02d6361c8f180879e5a059468f869f1b510216015840307fa022404683a7010a38c4712835f001200a485f84e302fa3062042c3a708060ff4044808d02f6138c27984ef09ee)))) (q (q (q (ReplayFast.packedGroup 6 0x48a0a6cb8d09d22e0a099c56f0ad615a40e080071fcd048e19780110ab216542b48b11237a040c62584e91829040e2b5856901363d0c2e4862904e614144e9410181e2034e01c85550aa615642b481f309fe0b44588839d065614c2035c0a5001e2ca4008856b0ad215b42b783ab169e314c640809b00523d0c2e185c90b9e18a40698b9503e64c5c04280e9184e02b4110813704a22ef4136806b065e2dbc0d184f10562184c5f540d3805215ac2b4856d0ade001c0a284e301a62ef408087f500ce05fa069c01118a616540f98123184e0ac406940a5801e2ca408580a5168e04cc59a8103021a2cdc0b28b38826700445a0856b0aa615642b4856d0ade07cc98b808501d22cf40568221026e094459b810716720554599802f0c46059c19782d10345029608580110ad615b4084813303e64c5c04280ad04422eb45d38251014904ce0858111021e04245bc816516f5042e2b585690ada15bc3fa80a783be1fc2052c0a50c4a17148618f4302122eca052c09b0aa615642b4826d065e068c01c82d10fea04240888167173d003e59481af0b2a15a42b685930ade003c1d58b53194602941cc9317015a2f040848132814b003c1d58ca316a6043c94a8431035e15ac2b4856d0f663a1c3fa400f965216542c98b53190a32440148351014a0e640078bc103e6004462c809b192215542a984ff18560ddc65585690ada14c40b2806717e2042c3fa40a58022316404d856b0ada15bc0f9808501d230ac98b8221026e3d0405285c30b62173c620806b04722dd2007cc91027e003c0f98c2a801f04040088c59013647142e0800d1952178c053800f037232ac2d08c78827f15542a9919e8267098c3fa411d8ad615b41ac83df072d034e12892d31e81027601480271801025e47083be802315ac2b4856d0ade05f459481f703fa080c0c980d3002203a40a28b7f17062dec59a802701320414088805702662e542e0817108ea3bdc5c4825d1e3a05cc5c683ab096d00460be8b290406064c06981f70ad215b42c9856f026e027459c811d02d62cdc083935d169e02bc0a7847504ea2ccc866849900222d1c1dd8b4d096e025c81983f916950476594820303ee027459e817d167207f459d819301a615ac2aa85530ab215a42b6856f0aae497485a813f166e041c5a78475002212dc08e84ff074e05d45a382d1168a132c98682b312f104762b585690ade0e8c5a484e916222ac401c81df01e625fa008cb3d0ad615542a985690756107c0088b48813b04dc0be8b290406064c06981fd03ee15ac2aa85530ad215b408e8bd717b2053409f8b9f02122fac23a8197178a067404e8be90756107c5f2801189fe13a40088b10833b02ac1678e68832f15a42b68475027e2e7c2b790b5004e066409b8593015e053c13a8b5d219a2f8c754809109960d4c2e085c317ce3bdc2e7829121b601ac25b8be10442107c19d827c829b16545bd815b020205ac5cf411d82fa2ca40c98595020a042c08e815b02d62de208ec17d1652064c08881050132080c06981fd0ad215b42c9856f216a04fc5de8ba308ea39a42e085f5023a02bc0a7827516b243345d984cb06a60f2c5db411d826e16542b6856f1dd22e74052811c827f16542b6856f02d60532069c5950ada164c2b78bf116a604fc0858bc1073205ac0694193966215b42b487f500ce15bc2b5817f83be1faa069c0ad01a505f659481f70ad20d140d185530ab205940b382d080a715ac2b4805315c104fe082820316a504ce2b585690ada15bc5e0814516f102c600f822c80df3c141418ed480cf032c03b80b10326019c037812b02a60bbc355862d019605f4436880d026608aa058c06710aa01940bd89ed14de01dc09f801f084d01be033817b019601bc69584b280df054c17786b50ca2019c0bd806500de02c453789ed150e21540bf907f05ca2322058c06500de019c0cb88910196019c0cb80b11fde1d120cbc0770196064e9cf84b281fb03f4259417d91f6440c14b406780ce054a0bbc1a302ed019e0be806706561b9c87f417d82f601d40be8187915a04ac4e7417d82f601d40be80391e0a06bc142417d819623ea0bdc081008d04fe2bc8153027e020454d413f8af204fc0a9c065006104fe09f85710af2263a09fc57115ea15c42768a9b02a604fc0bd88591eaa26c20bdd1b10fe9054e2b8813f09da3e7c3fa413f8ae22ae2047c1db011d04ee0d882e0824b11fc02340e3957a23548dd8aac80e71c7c0398b5680cb011c06380cb0276038c05e8065010215fc125804d069a090c03481af0249038e09d80e30912031c03280810196092c02688bd0b0a1aac359862d0d0e27243c882971dae206209dc0c7060e4dfc0268065139d049645e813e81c7405c032804d139e031e24a90f680cb01dc032857f018e02041e0406583ea108c06580651f3a3e8c93884d7272e1282032c06507123e62032c077017a115c0d780cb00c9023605183fd011901be1728031003e01bc092851501c60e041e5841d24163adc90591ef138210ac7ba40e382761454065935f08a6038c187413b871214549cb813b08464ab4728823f037504ee28a8e8f13822c342af939c827325440d58b06824b00e42bf83c081ff467418c40fd80723c1202fc05f07d1035e02f85e681a3017c2df40c980be1752060c05f07fd02e602f8f20816f) (ReplayFast.packedGroup 6 0x2794161805900ee00fc0c88305049a022429d807314422dfc5fe8331264e05545eb4089802215b45c28bad264e05540828bdc80e7009c29d923904a62caa02cc0110092316405b852d1955010e00880050b2a164c0358245007e31646208017097e304201fc56b0ad201dc472402d80d600441064017802e07cc5a14017800a2d4c03b85690ad600445a0800f169a14ec58487330ade070405185950b262cec069916f03660934122803f1cee2d2c4f283f9168a094c04440059662004459384e3001e005c00285370a76327c27b800f19160eec00892a3008a009c7348f490b8632542e7803f16da00b41e89150800b005c271800f0086095402c81f3013a004495184e30d2a192432c85cb00ae39a40028045182619b427b8c0280b3010c12a84e3002e003c63180f518d61a5432484f70cb2172c63092d1000a19b2021c4e3002e003c0f581ed0ade12cc00892a30ad6010c0228059041a03d434486490c4a172c13792d11d520884012807280b30044951856900b20276288850d012315bc0ef40598d121894138832f0345011660381f318c5010e0138f41247217240d98142802f07b40078b4d0a76138c2b5856d002e010c0338b0b009a1adc5a14043969e003c5a6853b002215ac2ca85690b2615bc2888b090d2a19645a181f31676034c8b783a7049a2d2401f8cbb1695005e2b4856d05a5003e008856b0ad215b40078b31015a010c00b8b41169e034c103804524462d5429b83611611011600780111662010c00b8b4101a615ac2b48077161214dc2968b54802f02b45988043077a003c02280110122314c5fc8c49099601642e48655041a081c04e801117f2132c2b585950ad215b42c980090746025c627801708320d4c5b2809f048a01fa04ec56b0ada138c0524091801e00441038091001e010c022809b1662015c2e48655015a15ac2b6809d09c6488c07a85371826321c26580a58fe2143a04ec00f00860114598856b0ad215bc0e08077013a14dc12a8b09247206cc592409d8ad202442b682d31662003c2b480a5013a2c92052c505038d027e78a85690ad639dc01c810b08ba2ab204ecb31001e00442b4856b041a024402180450136015c2e08f0b0ab216540cd809d1cee00e415f82c313a6042c17981090222058c5cf409d8a5a310a048c0ad165d010e056804324a6325c0568043169e0044629800f1816009c7a085c10cb20e946468b3106aa25347df84e30a5a329a021c3a50022039c021809f0cb6024404e809917ba05a40528c5681231654007809116620e940569297026e15ac2b6809f1dfa010c073809b01da009c7a081010b8e1814081810f191e308490d816517c9043e0b7829d0841040e2b6856f23b903b604d83a50ada15bc6018101004a47745bf4091813e196c02180e7001e2cc41d28091013a03b46018b5f00460402076c0910b2600442ca824d0ad615b477e85690ade009c7a085c30b9e04045b482291e4a04dc076806903aa2e32080c56b0ad225347a284e31e2a1174154409d801e02740088c4b17f2009c7a28f49089e138c5d682ed03dd027e02180e7001e2cc41d280110ad615a42b683d108320fac048809f18962fe40138f4924ae141404b409f8122027c6018b5f0802008c05c894d1e8a095412984e30896304c5fe85a1181d027e0138f410b82170c32985cf005a41645b4404381ce003c008804307a20f7c1f58c05189e027c5b5404381ce003c1d280ad0022010c94b803f026e301462780271e82171c30284210932063c0c28be6808715ac2b68efd01ce003c2b7804301da01a492985930022165412685690ada15bc6028c4f16d62e3c11481d4808702440088137008630146278b6b1cd23bfc79240438ad616542b68359023a010c08140e7801e15ac2ca856d01ce2d2c1ac803f07be0474021810102074da48d140e781ce00445a080ad074a040c94b8617084204dc1108499031e2ce425a818902ea2d12081c00f167600445a085950ad215b42c9824d166608a41464101967600445a08b330452164c2ca824d0ad615b477e85690ade03b403481d51669039e1d28b4906aa10040078b3b00222d041e883eb16660f1401640d39676132c5a340ad81a614bc05685530b4e15a42b680670652277a015c8eb002200ac5b28b5f04462d8a069c0ad07562cc42b585550aa615a427c85a301cd02b625685690ada11d204ec00f01390166008856f00ae4b7402c809117ba043c2788b84814b004404d8091189634cc22587c11709027e04f802c8123004404d809116c902760088206808b02745a380331675003e594800f03e6154c2aa83a509fe15a40228b110a5a0e7475240459652003c0f985530aaa01141d284ff023a00442b6806700ee14ac6488c9916a631646158cab18b6100404d85ae80d707cc594400f965215542a9806b233e2ca4007806b027e15a42b681f3014a00e4588814d262e02b406940a5965215a4007856b03e60404035813f014a06bc00885590b2a15b435b8133065e2c440a69317010a02b40578221166e2eb45d991bd02050406594800f00d602940d785550aa615a40808b4903e613fc0be8b3c827f15ac2b4813f000d04060808c7d035e15542a9856903e613fc60f817d8266048e2748b10820306bc2b585690ada040435b813f03e6001c0998b11029a4c5c04280af0442)) (q (ReplayFast.packedGroup 6 0x328c29d809115cd002600084b7076e12d2001c5690ada1792000c0150aae00040018005890a011a000c55900360004004855302e60b4400b40038002000c002841b092a0f3200dc175000100560b78000801f13a414a4009801200540088b410002154c2ac859523b605d40b98169168a2ce400782cb03d207cc10f801b1675005600880091682000c00089e9002a0cac5a181e903e605a40b78b4516762ce4821801b86ba2cfa00ac56d00ce00440048b410006001420d85950ad2164c0f78e77002a00740cf865b167e0f2c1228b3b168e2d2c03f822316660f4c45f40098ada000c002841b002216542b485930012006c03389e903de39dc00a819f048a01fc015401b8012005e00085590b2a476c007c56b0ad200364f380dd13a9002600180050022164c0f6854d0a6615b40338001000615a40b9816900164cb43fa8bbd020a2faa000c005000615a42b6932d00060014005800900020014001841b001e012429a80110ad615b42b78ca118a631d4646809b04a6101c05a85c1077a3bf402b80c900be00942288beb23ba00fa004c001001e05c40b3800d177a32845f58c8d020a002478d400d8006002c0024009801a1702000c00f000a000c00883a50002002400b8bb319063124640844d013603dc0b680ab1799005e0088557083e059c0b68481002e315c5d68c5317ba113424e8a92802f106c2ab8481149200a400885930a9a3d0c2e085e300162ef46508beb192e2f4408284030d3a0344158831f184d002600280030012002c63a4009800600141d2800900163202004c003000a003c1d28001002e154c2d3841b083e15ac2b4856d0012328c5e0844d012e04ec1b88a608013000c002800f074a000400b841b083e00442b585690ada00245d68c53089a025c09d8371007a297a004c00f0052000c00283a5002e154c2d38557083614d42b5856d0ade026c1298f43162e02e42e482210806195409e808f0012301423f84cb159d005e2a985a70ada107c20d8535002215ac2b48c571942320c63b8253012e2c5c09581be8003000c0088005074a003c29a81710002315c6418c771e861724314841702ca2fba000c0030a6a0014007841f002e154c2d3800102ca2f82000c0030a6a0014007841f002203c400d80290046314c04d82532472000405c40238006001420f85690ada038200dc3a50ad215b40708c80802f0e940088099002e3124640811102e2016c637924d0b91005e008801718a63d0c0b885c9249a31d200bc0110ada15bc24e811107b2180c53784b30b8e04dc06786050316004c5c2833102e22e22009c56d0ade03a2007c005000615a42b6800f265a2d3a007c003001715a42b6841f0bc9001600180112551000e0078003002e2cc429d8b2c80070044002820b000615a42b784b30022003c59092a3002e00142b585950ada002c1288013065e0b5c1a5827100960c4431285c51cd2015c0128029053218ac31b82b91e362f5c5bd8be3216a03a404281811859004e00b800f000a2c84001800b04a215a42b784b30ada1adc15882d50036004c51089ed0f3a0bbc0668fb8803715ac2ca856d0ade2f5c5f880390ed22dec85a80850442018c58b8c2d17c5004e2b784b30ada004c0338903151d004e2b487f503062be456e8081163d002e00892a318462f64005801300ae17042e485e30c52105c60d85690ade12cc2b686b705620b045d381051e4603e43fa87b908b63fa2005cbd9002216541a5801300ae172c337800b02ea30a2009c56b0ada15bc01080250052008c0138b83183e2d845fa80eb01d2105404293a31df9000e008800f16424a8c00b80050ad615a42b7804300260cbc16b833d0096000c60d825304e218942e28ea900ae009400d400384a209c431285c51e123aa402b8003004a00b45c482b3007f05945bc402d8ada15bc074816502aa2d6486d8b66803715b42b78b61005a2e0a009c011000a081c02180050ad615b40098c2b0036088435b808500721da45c1401b808600140098c2b001e004459092a30ada15bc35b80390ed22e0c074813702aa2d840118fc11d51004e0218011001e2c84951801704a2004c13786250b8a3c2401f85bc8027010c2b7856b0aa6155c11081db0026011402a801b0ed22c8a02ac56b0ada019c0488b0a808b15bc25981af1e0a15ac2b48b090ade0152021c011000a082a01fc2b10d6d00b60aa80e8802f00445934005800a003c008856b0ad215bc0168c51193a070403b8043008a005c0d98223161230ec1348e7705ae284200bc011001e005c95180050ad615a40168c9d0086011473485c90c5207cc62885950ada164c2b7803f049a091473b89e5032231c45c88ee501d205545f44043801e318c016c011002e00142ac85950b2615bc035802d0086088402c8e771d120ac416b89e505860bcc0398c5918222f041148b75082a058c1cc829f063901ce008856b0ad215b42b7807703220c140398bad170a0414074814b17b901ce2b585690ada15bc29d8b09144245bc5fe8b7f066203a40a58bd680b30164592801100ee15a42b5856f038206cc584853b164d01660088c591822088c6204043805a01ac008800f002e4a8c00285950b26010c19782d71cee091401f8c5918223104013824f25421ae43124043805a01ac0088017000a15ac2ca85690ada164c2b780431cee) (ReplayFast.packedGroup 6 0x4244244926b1ed614bc00a823b1392012476b8027104e060c8188337018235d408f8d94804f1de425440258042032c00b81c90706004400d824b05de1acc343830322ca10340128001003e3dac0e789c88043006400b86a30706004400d8039003e092c00b8195003202f417786b30be20694065842f07a20c0c1fa90ef00fa0eac01690a901ca020c01081191b4a33940138daa805b00440658017003208cc12580af24d60c3c10c813480570e0c793802b002e4a743518308802f000400b83831e4e0c2401581571e6500ae0008f99088e15742b291ac802f114c2a180110496005c4e480011ed601d200bc0010a86006c00f82ef0d661a1c01c83830022032c0238fa51f32108c06f813100fa0364511821124d611dc0ab81510606424400b840d09124d3445940298706365c21783d1060633841db83ab005e33246cc802787720dd2012c579092a1a82011c3831f32032c20a84952121006e0d2801b13bd007603c808708460d3a00dc00100223dac0d28ad9034a032c1c1824b1f4a3e64038846d017a01d408b84b3163223ac89c8a1c802306942cb851f00222c744ef8579064e428c14380fe80330e0c7cc804680230074095851b1592092c00d81ed0af6147c28b851b019610dc00c80111425007628f81490036146c1c1801c80230e0c0084019803607b42bd801f00ee147c28d80cb1c7206d400c8237041208140fc8230803b007c471824b11b607b417786b50ca21acc2f8807711663a1c0d780471f321d8405e8183230e134c08c401b8a3e052400f8023003a006a011c0770a3e052428b851b019604ac00b8065160d007603288ec803722cc46d88ad11da01d42fb880c802f04ac506812b05de1ad432886b10b76007c15884b315fe2c0c5548ae504d2099c73c907f230e028424f840f1fd2035c5254011802e04842bc801108923e6422385df076e15842b2805d040607ec00d83cf07a9006e000902f00ea086c0d6401185ae032c0fd8037003e006c2cb80130022055c21e80fb1a4d006e05e81210af2014417786b30be249ec4e487910232060c4cb4017802e006c7d2804680370004009851f0292146c16b801f00a20bbc35985f100fa0a6c05e8119003a01b200bc001002e006c28f81490b6a007630489e0803700042cc401785ae007c02882ef0d6617c42cb812f002600441db807d1e9e00547cc85df079d005605e81570e960462008c0350cd60a840ab801080270c0c1fa83b721dd0046993818d00d1002e0a98031039602544f04003819612cc03b806f000500260008e8a8007000c018400780ce10243f5400380ca0134583400180022ca41008001000600442c983b70aa200242b58569165215541da8553075e0e140038b3080070024009800b000615a42b6856f0fea1df42f2810d031e2fc2009cca30017000c59480010026002c0fd80148017004c59480010aaa154c95a8017001215ac2b4800b000d005e0048013165200442b585550aa615a42c98551002e13fc003401783f60002009c009000600041d683a90026006c00885930aa215a42b68431002e2a345fc853b180d006e00885930aa2000c6248c7f0a761da200bc56b0ad215b421884cb14f5004e00885930aa215ac2b48c53002e302a004c00316520004008856b0ad2164c00981fb0012314c6058ca3002a0eb41d48551002f326c640853b09962c2200acc27194615542a98569191a13fc091400980262ca400b856f000215b434d80af079207ec00883b7075e0ed40048c8518b2304464e8c2b17822f4c6488033014609440cc835107f60352004c56d0ad211d42aa80031652004c2a98001076e0ed41d783850b26005c15a856f0ad615a40e08f150ada0f243fa8009002a48fc2f64009801212da00bc001165207ec00185550aa616542b4859307322e541db83af076a0e140a68b10802700042ca85690ada15bc00b801301d205840c785e48027164c0088595002e09342b4856d00260a3200bc56900061fd42b5856d002e006c00e802316fe132c13c40238002115c2b4856d0ade13c41e48009096a179200ec00108ae16542b685930ade0e6427883c917e2041c5e040178002115c2ca85690ada164c2b783b3002e0e6427883688037000422b856d0ade2e2c27883c917c6041c5d9401780022ca40fd8457000600442b585550aa615a42b685930ade0ecc1d4855109fe051c58884bb09e20532009c01116fe2e141148b5680072ca40018179166215b4033800100a215ac2b781df002629f43f58943019a17cc08c401580020ed4000817900a200442b585550aa615a42c983b7075e15441c2800702320c12009c56b0ada15bc05340038ada019c2ca856f0006004c05e87ff02b605ac0044013800600040ba8b29002216542b685930012024c01c83c90731002659480010022154c2ac817521ea024a001c5690ada0024009801508ea15b403380010b2a15a42b7855702c2000c0a784810bca328c01c8052802b00242b6856908ea004c2ca80bd02b600245948015017a00042b5856d075a0ecc00e803901ba05ac4708bbd18422fac6508c8108a2475c203836e802700240008013002e0edc1d68003003600766548ca31922112c3e0401b8ada15ac2b4856f0289005e00485690ada11d459480090029000e0018b94802b000c008856b0b26314c64d849b0aa2))) (q (q (ReplayFast.packedGroup 5 0xc76c8141003202ec0044019849626f401089b3060e13b43c8801f12c1002600c802500120c1c8094025860e3eba00cc30702da0d22004c307069205b418383491a0a05d400483e70031008e04584b280434534001401f800603cc7d68457019a48fc2f6863902263c0415c401d88c21174537401b85920492007c163001d00662418046802f04b4023401581d20c2a008c0ef000500362b88002800f032c0748f1314062df2001c003163a000c4ef8933008d000e003800d0006005c034400d8002001a001c011008e001c001800d002a282c4e740158022005200bc0cb035e03f4001401181960044003803103ea06bc07e4015801a2c1a008c0070496000a003c007050a06bc1b98010800f004400680068023019c233400d80220034009c423008d003606e8011001a004c034801f0196005422380bd008e4bd4372401586d60562009c2a501b9004606e80670022003452682ef0d561a3401c8ff48023019c545400d800213b414980dd001a147c00880790026005400b83252081005e094812d038900567cb80468027000403389e08023004406e82ef0d56413c27640118002019c27682930ffd00360eb800c801f4244023400d801a13240c3400d801a037417786b50ca21acc343803905621324095807500da20343b088b30db2236c19a833708d6149c7bc82530c860232006c0b102f6045401c84c9019604e2005d051008d0006000933f008d000602380111f4a11b4005800d02a6003c00080c70346045c9da40018002108c1c18f9901be036454481d2801f0044006815313bd0036008800b2192005a005cfa508da0044007800b08a6004c03c80750019004e0058011001e07fc183812702b9002e0008011001e15f406583831f320724119801500163e1c28f88b500261eec7c2817680170044007800b002f2c7406e8b068017003c1c1801101963e6411992cf24c601842b1816f00162c7200ac00101963e6401d84c71f0e1a8a007c383001e3e1c7cc80cb092a0182007c0010022054c7d2846d08460e0c00a800f0a3e17849438ea3034601ec014801d022d003e0088153002a0c245888fa500fa032c1c18f99017a115c00b801b01e600640e082970c5618dc33d82bb001e115200dc0c31326261434888f4803300447d28015061211b40a989df00ea046c1f6893c802f038c49340158002108c06583831f32105424283e7002200540ab8598802b00040a984230196105424283c7212200ec26386a30b3e4aac4ef40118242011c00080cb002e0e0c00c8025007602cc03e84150042006c01580110072007c125819505de1ad432886b30d0e17c415883d10046) (ReplayFast.packedGroup 3 0x36000817b001a0b74537400d801a1292004c4ed0002001c06580bd0022033400780bf00122562007c001000e0334010817b0196008c0068183018a02f4156800f003e2e84425400f801200044d640078002003c0bd801f000d003e0138457001e02f400080cb09663f643db400f8f220026014800a8003002400d800f00020064009844307662f7c25a816f0009006e01280130886009c00091510035003e00c84ba801305a400740078012001a001c041000500a61448002804f409c001402588e2000a010c00913d9007e0048194803311bc00140158602005c17a400980060b8c01080cb0012005476180028013)) (q (ReplayFast.packedGroup 2 0x431d89b3000219340108003001619e4002400d8002002425980cd000e25cc53087ff017a3b2c4d98311000600161809147002a005c2b2815f16b60012004c4ed0012003422e80da801b0024003800114c2013c00e4009800e00240008a8a801302a414b4007804e115c003800909da00340008fd90041) (ReplayFast.packedGroup 0 0x70fee032c00880010966002400387ff001a00240668007017a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25863 : (runProg 6 (evenMask 217) (s25863,get4 s25863 0) p25863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [30] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 23] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 30] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h76 h79 h84 h100 h107 h110 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s25863 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4924,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1010 84),Z5632,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1990 7),Z6370,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3458,Z7669,Z3458,Z3458⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5043 u53 53) u117 117),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u121 Z1268 121),Z5780,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6614,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3759⟩,⟨⟨Z548,(R Z5344 u45 45),Z548,Z548⟩,⟨(R u126 Z1536 126),(R Z5856 u63 63),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2664 u116 116),(R Z7043 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R Z4419 u29 29) u63 63)⟩,⟨⟨Z775,(R (R Z5495 u53 53) u117 117),Z775,Z775⟩,⟨Z1746,(R u61 Z6115 61),Z1746,Z1746⟩,⟨(R (R (R Z3092 u58 58) u59 59) u64 64),(R Z7355 u28 28),(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩,(R Z4803 u76 76)⟩⟩,⟨⟨⟨Z35,(R Z4951 u63 63),Z35,Z35⟩,⟨Z1076,Z5650,Z1076,Z1076⟩,⟨(R (R Z2080 u72 72) u103 103),Z6422,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z3545,Z7729,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z343 7),Z5206,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1326,(R Z5799 u107 107),Z1326,Z1326⟩,⟨Z2472,Z6690,Z2472,Z2472⟩,Z3828⟩,⟨⟨(R (R (R Z625 u15 15) u29 29) u45 45),(R Z5383 u107 107),(R (R (R Z625 u15 15) u29 29) u45 45),(R (R (R Z625 u15 15) u29 29) u45 45)⟩,⟨Z1586,(R u61 Z5875 61),Z1586,Z1586⟩,⟨(R Z2821 u117 117),Z7157,(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4667⟩,⟨⟨(R u65 Z843 65),(R Z5539 u29 29),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1794 100),(R u61 Z6175 61),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z3257,Z7464,Z3257,Z3257⟩,(R (R Z4837 u63 63) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5002,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1118,Z5740,Z1118,Z1118⟩,⟨Z2177,(R Z6486 u116 116),Z2177,Z2177⟩,⟨Z3608,Z7771,Z3608,Z3608⟩⟩,⟨⟨Z444,(R Z5267 u63 63),Z444,Z444⟩,⟨Z1373,(R Z5817 u45 45),Z1373,Z1373⟩,⟨(R u121 Z2542 121),Z6759,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z4015 u76 76) u107 107)⟩,⟨⟨(R Z674 u46 46),Z5406,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1643,Z5986,Z1643,Z1643⟩,⟨(R (R Z2904 u54 54) u64 64),Z7231,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R Z4744 u76 76)⟩,⟨⟨Z895,(R (R (R (R Z5562 u29 29) u45 45) u53 53) u117 117),Z895,Z895⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z6226 u116 116),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z3351,Z7541,Z3351,Z3351⟩,(R (R Z4869 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5024 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5760 u63 63) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2249,(R Z6542 u28 28),Z2249,Z2249⟩,⟨Z3661,Z7826,Z3661,Z3661⟩⟩,⟨⟨Z485,Z5298,Z485,Z485⟩,⟨(R u84 Z1435 84),(R (R Z5837 u45 45) u63 63),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2612 u116 116),(R Z6936 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z4279 u107 107)⟩,⟨⟨(R Z704 u110 110),(R (R Z5430 u29 29) u63 63),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1700 65),Z6050,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2961 121),Z7277,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4780 u53 53) u76 76) u117 117)⟩,⟨⟨(R Z940 u20 20),(R (R (R (R Z5583 u29 29) u53 53) u63 63) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1953,Z6314,Z1953,Z1953⟩,⟨Z3415,Z7613,Z3415,Z3415⟩,(R (R Z4888 u63 63) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4930,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5637 u63 63),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1996 7),(R u61 Z6383 61),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3489,(R Z7683 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z5047 u53 53) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1276 121),(R (R Z5784 u53 53) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2401,Z6630,Z2401,Z2401⟩,Z3763⟩,⟨⟨Z555,(R (R Z5369 u53 53) u117 117),Z555,Z555⟩,⟨(R u126 Z1544 126),Z5860,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2671,(R Z7072 u28 28),Z2671,Z2671⟩,(R (R Z4575 u53 53) u117 117)⟩,⟨⟨(R Z782 u15 15),(R (R Z5499 u53 53) u117 117),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R u100 Z1752 100),Z6134,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z3107,Z7382,Z3107,Z3107⟩,(R (R Z4815 u29 29) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4969 u29 29),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1088,Z5710,Z1088,Z1088⟩,⟨(R u121 Z2126 121),Z6438,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3550,(R Z7749 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z392 1),(R Z5225 u29 29),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1337,(R (R (R Z5803 u53 53) u107 107) u117 117),Z1337,Z1337⟩,⟨(R Z2479 u64 64),(R Z6702 u116 116),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3858⟩,⟨⟨Z631,(R Z5391 u45 45),Z631,Z631⟩,⟨(R u79 Z1595 79),(R u61 (R Z5915 u28 28) 61),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2856,(R Z7165 u116 116),Z2856,Z2856⟩,(R Z4691 u63 63)⟩,⟨⟨(R u65 Z854 65),(R Z5544 u29 29),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1848 100),(R u61 Z6183 61),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7469,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩,(R Z4857 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5011 u63 63),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1126,Z5745,Z1126,Z1126⟩,⟨(R Z2188 u110 110),Z6502,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3613,Z7783,Z3613,Z3613⟩⟩,⟨⟨Z454,(R (R Z5273 u53 53) u117 117),Z454,Z454⟩,⟨Z1389,(R (R (R Z5824 u45 45) u53 53) u117 117),Z1389,Z1389⟩,⟨Z2560,(R Z6783 u28 28),Z2560,Z2560⟩,Z4083⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5410,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1655 u128 128),Z6002,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2920,Z7243,Z2920,Z2920⟩,(R Z4749 u76 76)⟩,⟨⟨(R u84 Z902 84),(R (R (R Z5568 u29 29) u53 53) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1919 u69 69) u103 103),(R u61 Z6251 61),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z3357,Z7553,Z3357,Z3357⟩,(R (R Z4873 u76 76) u107 107)⟩⟩,⟨⟨⟨Z267,(R Z5029 u45 45),Z267,Z267⟩,⟨Z1197,(R Z5765 u45 45),Z1197,Z1197⟩,⟨Z2258,(R (R u61 (R Z6563 u28 28) 61) u116 116),Z2258,Z2258⟩,⟨Z3677,Z7834,Z3677,Z3677⟩⟩,⟨⟨(R Z489 u76 76),Z5305,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1478,Z5841,Z1478,Z1478⟩,⟨Z2623,Z6976,Z2623,Z2623⟩,Z4303⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5463 u63 63),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1706,Z6074,Z1706,Z1706⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7283,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4784 u76 76)⟩,⟨⟨(R u84 Z945 84),(R (R Z5604 u53 53) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1962,Z6330,Z1962,Z1962⟩,⟨Z3428,(R Z7625 u116 116),Z3428,Z3428⟩,(R Z4892 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4937,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1044 u29 29),Z5641,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2044,(R Z6394 u116 116),Z2044,Z2044⟩,⟨Z3503,Z7700,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5051 u53 53) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1282,(R Z5788 u63 63),Z1282,Z1282⟩,⟨(R u79 Z2431 79),(R Z6646 u116 116),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3783⟩,⟨⟨Z564,(R Z5374 u45 45),Z564,Z564⟩,⟨Z1553,(R (R Z5864 u53 53) u117 117),Z1553,Z1553⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7080 u116 116),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,(R Z4595 u107 107)⟩,⟨⟨(R u79 Z794 79),(R (R (R Z5505 u53 53) u63 63) u117 117),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1756,Z6150,Z1756,Z1756⟩,⟨(R (R Z3123 u116 116) u128 128),Z7406,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R (R (R (R Z4822 u29 29) u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4975 u29 29) u53 53) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5721 u53 53) u107 107) u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2151,Z6450,Z2151,Z2151⟩,⟨Z3568,(R Z7754 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z421 65),Z5240,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,(R (R (R Z5807 u53 53) u107 107) u117 117),Z1341,Z1341⟩,⟨Z2498,(R Z6738 u28 28),Z2498,Z2498⟩,Z3862⟩,⟨⟨(R u79 Z638 79),Z5397,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1614,(R (R u61 Z5947 61) u116 116),Z1614,Z1614⟩,⟨(R (R Z2876 u87 87) u103 103),Z7191,(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,(R (R (R Z4719 u53 53) u63 63) u117 117)⟩,⟨⟨Z871,(R Z5549 u29 29),Z871,Z871⟩,⟨(R u100 Z1855 100),(R u61 (R Z6195 u28 28) 61),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z3319,Z7479,Z3319,Z3319⟩,(R Z4861 u76 76)⟩⟩,⟨⟨⟨Z141,Z5015,Z141,Z141⟩,⟨(R u7 Z1135 7),(R Z5752 u63 63),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,Z6514,Z2207,Z2207⟩,⟨Z3619,Z7809,Z3619,Z3619⟩⟩,⟨⟨Z461,(R Z5278 u107 107),Z461,Z461⟩,⟨Z1393,(R (R (R Z5828 u45 45) u53 53) u117 117),Z1393,Z1393⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z6817,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,Z4115⟩,⟨⟨Z684,(R (R (R Z5414 u53 53) u63 63) u117 117),Z684,Z684⟩,⟨(R u1 Z1663 1),Z6018,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z7252 u28 28),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩,(R Z4771 u76 76)⟩,⟨⟨(R u84 Z906 84),(R Z5574 u29 29),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1924,Z6278,Z1924,Z1924⟩,⟨Z3375,Z7563,Z3375,Z3375⟩,(R (R (R (R Z4879 u45 45) u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨Z272,(R (R Z5035 u45 45) u63 63),Z272,Z272⟩,⟨(R Z1207 u20 20),Z5771,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u100 Z2282 100),Z6582,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3707,Z7839,Z3707,Z3707⟩⟩,⟨⟨Z493,Z5317,Z493,Z493⟩,⟨(R Z1495 u125 125),(R Z5846 u63 63),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2652,Z7012,Z2652,Z2652⟩,(R (R Z4353 u53 53) u117 117)⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R Z5469 u53 53) u117 117),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1729,(R u61 Z6087 61),Z1729,Z1729⟩,⟨(R u121 Z3045 121),Z7289,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4790 u76 76) u107 107)⟩,⟨⟨(R u84 Z997 84),(R Z5616 u63 63),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1972 u110 110),(R Z6342 u116 116),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3437,(R Z7647 u28 28),Z3437,Z3437⟩,(R (R Z4897 u63 63) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4946,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5646 u63 63),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u100 Z2067 100),(R u61 (R Z6411 u28 28) 61),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3528,Z7714,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z339 7),(R Z5055 u63 63),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z5793 u45 45) u107 107),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2454,(R Z6666 u116 116),Z2454,Z2454⟩,Z3795⟩,⟨⟨(R Z572 u28 28),(R (R Z5378 u53 53) u117 117),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1580,(R (R Z5869 u53 53) u117 117),Z1580,Z1580⟩,⟨(R u126 Z2813 126),(R Z7130 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4623 u45 45)⟩,⟨⟨(R u1 Z814 1),(R Z5518 u29 29),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z6158,Z1765,Z1765⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R Z7446 u28 28),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩,(R Z4832 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4985,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,(R (R (R Z5728 u45 45) u53 53) u117 117),Z1108,Z1108⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z6466,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3574,(R (R Z7764 u28 28) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z428 65),(R Z5259 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z5812 u53 53) u107 107) u117 117),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R Z2505 u128 128),Z6752,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3868⟩,⟨⟨Z653,(R Z5402 u63 63),Z653,Z653⟩,⟨Z1634,Z5970,Z1634,Z1634⟩,⟨Z2888,Z7210,Z2888,Z2888⟩,(R Z4736 u76 76)⟩,⟨⟨(R Z888 u20 20),(R (R Z5556 u29 29) u107 107),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R u100 Z1865 100) u116 116),Z6214,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z3333,Z7496,Z3333,Z3333⟩,(R Z4865 u76 76)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z5019,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u7 Z1143 7),(R Z5756 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2243,(R Z6526 u116 116),Z2243,Z2243⟩,⟨Z3642,Z7819,Z3642,Z3642⟩⟩,⟨⟨Z473,(R (R (R Z5288 u45 45) u53 53) u117 117),Z473,Z473⟩,⟨Z1427,(R (R (R Z5833 u45 45) u53 53) u117 117),Z1427,Z1427⟩,⟨(R Z2607 u116 116),(R Z6879 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R (R Z4237 u53 53) u117 117)⟩,⟨⟨(R Z700 u110 110),(R Z5421 u29 29),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1692 65),Z6034,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2953 121),Z7272,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4776 u45 45) u76 76)⟩,⟨⟨Z910,(R Z5578 u29 29),Z910,Z910⟩,⟨(R (R Z1948 u46 46) u54 54),Z6298,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3385,(R (R Z7595 u28 28) u116 116),Z3385,Z3385⟩,(R Z4884 u76 76)⟩⟩,⟨⟨⟨Z293,Z5039,Z293,Z293⟩,⟨Z1223,Z5776,Z1223,Z1223⟩,⟨Z2334,(R Z6594 u116 116),Z2334,Z2334⟩,Z3715⟩,⟨⟨(R Z518 u15 15),(R Z5334 u29 29),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1499 u125 125),Z5850,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2660 u116 116),Z7023,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4383 u29 29)⟩,⟨⟨Z758,(R Z5482 u45 45),Z758,Z758⟩,⟨(R u100 Z1740 100),Z6102,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z3057 121),(R Z7333 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R (R Z4795 u53 53) u76 76) u117 117)⟩,⟨⟨(R u84 Z1002 84),(R Z5625 u45 45),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1981 7),Z6358,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3452,Z7662,Z3452,Z3452⟩,(R Z4901 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4926,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1013 84),(R (R Z5634 u53 53) u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1992 7),Z6374,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3471,Z7672,Z3471,Z3471⟩⟩,⟨⟨(R Z298 u69 69),Z5044,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u121 Z1270 121),Z5781,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6618,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3760⟩,⟨⟨Z550,Z5346,Z550,Z550⟩,⟨(R u126 Z1539 126),(R (R Z5857 u53 53) u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2665,Z7049,Z2665,Z2665⟩,(R (R Z4455 u53 53) u117 117)⟩,⟨⟨Z777,Z5496,Z777,Z777⟩,⟨(R u100 Z1749 100),Z6118,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R Z7358 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩,(R Z4806 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4956,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,(R Z5651 u63 63),Z1077,Z1077⟩,⟨(R u121 Z2115 121),Z6430,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3546,(R Z7737 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5218 u53 53) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1328,(R Z5800 u107 107),Z1328,Z1328⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6694 u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3829⟩,⟨⟨(R u79 Z626 79),(R (R (R Z5386 u53 53) u107 107) u117 117),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u79 Z1589 79),(R u61 Z5883 61),(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨Z2825,Z7159,Z2825,Z2825⟩,(R (R Z4677 u53 53) u117 117)⟩,⟨⟨(R u65 Z845 65),(R Z5540 u29 29),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z6178,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7465,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,(R (R Z4850 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5005,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1123,Z5741,Z1123,Z1123⟩,⟨(R Z2183 u110 110),Z6490,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3609,Z7776,Z3609,Z3609⟩⟩,⟨⟨Z450,(R Z5268 u107 107),Z450,Z450⟩,⟨Z1375,(R (R (R Z5819 u45 45) u53 53) u117 117),Z1375,Z1375⟩,⟨(R u121 Z2547 121),Z6760,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4019 u45 45) u76 76)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5407 u63 63),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1646,(R Z5990 u28 28),Z1646,Z1646⟩,⟨Z2907,Z7233,Z2907,Z2907⟩,(R Z4745 u76 76)⟩,⟨⟨Z897,(R (R Z5563 u29 29) u45 45),Z897,Z897⟩,⟨Z1871,(R u61 Z6231 61),Z1871,Z1871⟩,⟨Z3352,Z7547,Z3352,Z3352⟩,(R (R Z4870 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5025 u53 53) u107 107) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,(R Z5761 u45 45),Z1182,Z1182⟩,⟨Z2252,(R Z6550 u28 28),Z2252,Z2252⟩,⟨Z3672,Z7829,Z3672,Z3672⟩⟩,⟨⟨Z486,(R (R Z5299 u53 53) u117 117),Z486,Z486⟩,⟨(R u84 Z1438 84),Z5838,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2613,Z6941,Z2613,Z2613⟩,(R Z4283 u45 45)⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5435 u45 45),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u65 Z1701 65),Z6054,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2962 121),Z7278,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4781 u76 76)⟩,⟨⟨(R Z941 u20 20),(R Z5584 u29 29),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1954,Z6318,Z1954,Z1954⟩,⟨Z3422,Z7617,Z3422,Z3422⟩,(R Z4889 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4932,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5638,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1997 7),Z6386,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3491,Z7684,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z310 7),Z5048,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5785 u53 53) u63 63) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2406,Z6634,Z2406,Z2406⟩,Z3764⟩,⟨⟨Z557,Z5370,Z557,Z557⟩,⟨(R u126 Z1545 126),(R Z5861 u63 63),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2677,Z7077,Z2677,Z2677⟩,Z4583⟩,⟨⟨(R Z783 u15 15),Z5500,(R Z783 u15 15),(R Z783 u15 15)⟩,⟨(R u100 Z1753 100),Z6138,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7384,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R (R Z4816 u29 29) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4971 u29 29) u45 45),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5713 u53 53) u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),(R Z6442 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3563,(R Z7750 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5227 u29 29) u45 45),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1338,(R Z5804 u107 107),Z1338,Z1338⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6710 u116 116),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3859⟩,⟨⟨Z632,(R (R (R Z5393 u45 45) u53 53) u117 117),Z632,Z632⟩,⟨(R u79 Z1598 79),(R u61 Z5919 61),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R (R Z2872 u103 103) u117 117),Z7167,(R (R Z2872 u103 103) u117 117),(R (R Z2872 u103 103) u117 117)⟩,(R (R Z4695 u53 53) u117 117)⟩,⟨⟨(R u65 Z856 65),(R Z5545 u29 29),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1849 100),(R u61 Z6187 61),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z3263 u125 125),(R Z7472 u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩,(R (R Z4858 u63 63) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5012 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1127,(R (R Z5748 u53 53) u117 117),Z1127,Z1127⟩,⟨Z2194,Z6506,Z2194,Z2194⟩,⟨Z3615,Z7787,Z3615,Z3615⟩⟩,⟨⟨Z455,Z5274,Z455,Z455⟩,⟨Z1390,(R Z5825 u45 45),Z1390,Z1390⟩,⟨Z2576,(R Z6791 u116 116),Z2576,Z2576⟩,(R Z4091 u45 45)⟩,⟨⟨Z679,(R Z5411 u63 63),Z679,Z679⟩,⟨(R Z1656 u128 128),Z6006,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R Z2925 u116 116) u128 128),Z7244,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩,(R (R Z4750 u63 63) u76 76)⟩,⟨⟨(R u84 Z903 84),(R Z5569 u29 29),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R u61 (R Z6255 u28 28) 61),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨Z3359,Z7557,Z3359,Z3359⟩,(R (R Z4874 u76 76) u107 107)⟩⟩,⟨⟨⟨Z268,(R Z5030 u45 45),Z268,Z268⟩,⟨Z1202,Z5768,Z1202,Z1202⟩,⟨Z2261,(R Z6566 u28 28),Z2261,Z2261⟩,⟨Z3679,(R Z7835 u116 116),Z3679,Z3679⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z5308 u53 53) u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1481,(R Z5842 u63 63),Z1481,Z1481⟩,⟨Z2632,(R Z6994 u28 28),Z2632,Z2632⟩,Z4307⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5464 u107 107),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1712,Z6078,Z1712,Z1712⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7285 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4785 u29 29) u76 76)⟩,⟨⟨(R u84 Z947 84),(R Z5609 u45 45),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1963,Z6334,Z1963,Z1963⟩,⟨Z3430,Z7629,Z3430,Z3430⟩,(R (R Z4893 u63 63) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4938 u29 29),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1049 u29 29) u53 53),(R Z5642 u63 63),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R Z2052 u36 36),Z6398,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3505,Z7707,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5052 u53 53) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1288,(R (R Z5789 u45 45) u107 107),Z1288,Z1288⟩,⟨(R u79 Z2437 79),Z6650,(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3789⟩,⟨⟨(R Z569 u28 28),Z5375,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1574 u15 15) u29 29),(R (R (R Z5865 u53 53) u63 63) u117 117),(R (R Z1574 u15 15) u29 29),(R (R Z1574 u15 15) u29 29)⟩,⟨(R (R Z2692 u20 20) u36 36),Z7081,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,(R (R (R Z4605 u53 53) u107 107) u117 117)⟩,⟨⟨Z800,Z5506,Z800,Z800⟩,⟨Z1757,(R u61 Z6151 61),Z1757,Z1757⟩,⟨(R u126 Z3204 126),Z7418,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4823 u29 29) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4976 u29 29),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1103,(R Z5723 u107 107),Z1103,Z1103⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),(R u61 Z6451 61),(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,⟨Z3569,(R Z7755 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5243 u53 53) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,(R Z5808 u107 107),Z1358,Z1358⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z6746 u116 116),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3863⟩,⟨⟨(R u79 Z641 79),Z5398,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5954,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),(R Z7192 u28 28),(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,Z4721⟩,⟨⟨Z882,(R (R Z5550 u29 29) u63 63),Z882,Z882⟩,⟨(R u100 Z1857 100),Z6202,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z3321,(R Z7481 u116 116),Z3321,Z3321⟩,(R Z4862 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5016,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1137 7),(R (R Z5753 u45 45) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2212 u41 41) u59 59),Z6518,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3620,Z7812,Z3620,Z3620⟩⟩,⟨⟨Z462,(R (R (R Z5281 u53 53) u107 107) u117 117),Z462,Z462⟩,⟨Z1421,(R Z5829 u45 45),Z1421,Z1421⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6844 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,(R Z4119 u63 63)⟩,⟨⟨Z686,Z5415,Z686,Z686⟩,⟨(R u1 Z1666 1),(R Z6022 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2949 121),(R Z7253 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4773 u76 76)⟩,⟨⟨Z907,(R Z5575 u29 29),Z907,Z907⟩,⟨Z1931,(R Z6286 u116 116),Z1931,Z1931⟩,⟨Z3380,Z7583,Z3380,Z3380⟩,(R (R Z4880 u45 45) u76 76)⟩⟩,⟨⟨⟨Z290,Z5036,Z290,Z290⟩,⟨(R Z1208 u20 20),Z5772,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u100 Z2285 100),(R u61 Z6583 61),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3708,Z7845,Z3708,Z3708⟩⟩,⟨⟨Z503,(R (R Z5323 u53 53) u117 117),Z503,Z503⟩,⟨(R Z1496 u125 125),(R (R Z5847 u53 53) u117 117),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2656,Z7017,Z2656,Z2656⟩,(R (R Z4355 u53 53) u117 117)⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5472 u63 63),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1732,Z6090,Z1732,Z1732⟩,⟨(R u121 Z3046 121),Z7295,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4791 u45 45) u76 76)⟩,⟨⟨(R u84 Z998 84),(R (R Z5617 u45 45) u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1974 u110 110),(R (R u61 Z6343 61) u116 116),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3439,(R Z7648 u28 28),Z3439,Z3439⟩,(R (R (R Z4898 u53 53) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4948 u53 53) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R Z5647 u53 53) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u100 Z2068 100),Z6414,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z3530,Z7717,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z340 7),Z5197,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5796 u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2459,Z6674,Z2459,Z2459⟩,Z3799⟩,⟨⟨Z599,Z5379,Z599,Z599⟩,⟨(R u79 Z1582 79),(R (R (R Z5870 u53 53) u63 63) u117 117),(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨(R u126 Z2815 126),(R Z7133 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R (R Z4635 u45 45) u53 53) u117 117)⟩,⟨⟨(R u1 Z817 1),(R Z5532 u29 29),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1782,(R Z6162 u116 116),Z1782,Z1782⟩,⟨Z3254,(R Z7449 u28 28),Z3254,Z3254⟩,(R (R (R Z4834 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4987 u53 53) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1110,Z5736,Z1110,Z1110⟩,⟨(R (R Z2162 u46 46) u58 58),Z6474,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3575,(R Z7765 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z436,(R Z5260 u45 45),Z436,Z436⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R (R Z5813 u53 53) u63 63) u107 107) u117 117),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6753,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3875⟩,⟨⟨Z654,Z5403,Z654,Z654⟩,⟨Z1637,Z5974,Z1637,Z1637⟩,⟨Z2897,Z7211,Z2897,Z2897⟩,(R Z4741 u76 76)⟩,⟨⟨(R u84 Z891 84),(R (R Z5557 u29 29) u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R u100 Z1867 100) u116 116),(R u61 Z6215 61),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z3335,(R Z7524 u28 28),Z3335,Z3335⟩,(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z5020 u63 63),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u7 Z1145 7),(R (R (R Z5757 u53 53) u107 107) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2245,Z6530,Z2245,Z2245⟩,⟨Z3645,Z7820,Z3645,Z3645⟩⟩,⟨⟨Z476,(R (R Z5294 u53 53) u117 117),Z476,Z476⟩,⟨(R u84 Z1429 84),(R (R (R (R Z5834 u45 45) u53 53) u63 63) u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2608 u116 116),Z6910,(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R (R Z4239 u53 53) u117 117)⟩,⟨⟨(R Z701 u110 110),(R Z5424 u29 29),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1694 65),(R u61 Z6039 61),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2955 121),Z7273,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4777 u76 76)⟩,⟨⟨Z915,(R (R Z5580 u29 29) u63 63),Z915,Z915⟩,⟨(R (R Z1949 u46 46) u54 54),(R u61 Z6299 61),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3386,(R Z7596 u28 28),Z3386,Z3386⟩,(R (R (R Z4885 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5040,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u84 Z1226 84),Z5777,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2336,(R u61 Z6599 61),Z2336,Z2336⟩,Z3716⟩,⟨⟨(R u79 Z531 79),(R (R (R Z5336 u29 29) u53 53) u117 117),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u126 Z1530 126),(R Z5851 u63 63),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2661 u116 116),(R Z7032 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4391 u29 29) u45 45)⟩,⟨⟨Z770,(R (R (R Z5484 u45 45) u53 53) u117 117),Z770,Z770⟩,⟨(R u100 Z1741 100),Z6110,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z3059 121),Z7337,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4796 u76 76)⟩,⟨⟨(R u84 Z1004 84),(R Z5626 u45 45),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1984 7),(R u61 (R Z6363 u28 28) 61),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3454,Z7663,Z3454,Z3454⟩,(R (R Z4902 u63 63) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4927,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5635,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1993 7),Z6378,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3472,Z7674,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z302 7),Z5045,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1271 121),(R Z5782 u63 63),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6622 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3761⟩,⟨⟨Z551,(R (R Z5348 u53 53) u117 117),Z551,Z551⟩,⟨(R u126 Z1541 126),(R (R Z5858 u53 53) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2667,(R Z7051 u116 116),Z2667,Z2667⟩,(R (R Z4539 u53 53) u117 117)⟩,⟨⟨(R Z779 u15 15),Z5497,(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R u100 Z1750 100),Z6126,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z7377,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩,(R (R (R Z4809 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4962 u53 53) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,(R Z5708 u107 107),Z1079,Z1079⟩,⟨(R u121 Z2117 121),(R u61 Z6431 61),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3547,(R Z7743 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z387,Z5220,Z387,Z387⟩,⟨Z1331,(R (R Z5801 u63 63) u107 107),Z1331,Z1331⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R u61 Z6695 61) u116 116),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3830⟩,⟨⟨(R u79 Z628 79),(R Z5387 u107 107),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u79 Z1591 79),(R u61 Z5899 61),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2831,Z7163,Z2831,Z2831⟩,(R (R Z4679 u53 53) u117 117)⟩,⟨⟨(R u65 Z847 65),(R (R Z5542 u29 29) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1845 100),(R u61 Z6179 61),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7466 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩,(R Z4853 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5006,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1124,(R (R Z5743 u53 53) u117 117),Z1124,Z1124⟩,⟨(R Z2185 u110 110),(R u61 (R Z6495 u28 28) 61),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3610,Z7777,Z3610,Z3610⟩⟩,⟨⟨Z452,(R Z5269 u45 45),Z452,Z452⟩,⟨Z1377,(R (R Z5822 u45 45) u63 63),Z1377,Z1377⟩,⟨(R u121 Z2548 121),(R Z6762 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4023 u76 76)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5408 u53 53) u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1649,Z5994,Z1649,Z1649⟩,⟨Z2908,Z7234,Z2908,Z2908⟩,(R (R (R Z4747 u53 53) u76 76) u117 117)⟩,⟨⟨Z899,(R (R Z5564 u29 29) u45 45),Z899,Z899⟩,⟨(R Z1893 u45 45),Z6234,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z3353,Z7548,Z3353,Z3353⟩,(R (R Z4871 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5026 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1184,(R Z5762 u45 45),Z1184,Z1184⟩,⟨Z2254,(R u61 (R Z6551 u28 28) 61),Z2254,Z2254⟩,⟨Z3674,Z7831,Z3674,Z3674⟩⟩,⟨⟨(R Z487 u76 76),Z5301,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1443 u76 76),(R (R Z5839 u53 53) u117 117),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2619,(R Z6944 u116 116),Z2619,Z2619⟩,(R (R Z4299 u53 53) u117 117)⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z5439 u53 53) u117 117),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u65 Z1703 65),Z6058,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2963 121),Z7279,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4782 u76 76)⟩,⟨⟨(R Z942 u20 20),(R (R Z5585 u29 29) u63 63),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1957,Z6322,Z1957,Z1957⟩,⟨Z3425,Z7618,Z3425,Z3425⟩,(R (R (R Z4890 u53 53) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4933 u53 53) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5639 u53 53) u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2030,(R u61 Z6387 61),Z2030,Z2030⟩,⟨Z3498,(R Z7690 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z316 7),Z5049,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1279 121),Z5786,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2425 u15 15) u45 45) u63 63),Z6638,(R (R (R Z2425 u15 15) u45 45) u63 63),(R (R (R Z2425 u15 15) u45 45) u63 63)⟩,Z3776⟩,⟨⟨Z559,(R Z5372 u63 63),Z559,Z559⟩,⟨(R u126 Z1546 126),(R Z5862 u63 63),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2689 u20 20) u36 36),Z7078,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,(R Z4587 u63 63)⟩,⟨⟨(R u79 Z787 79),(R (R Z5503 u53 53) u117 117),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1754 100),Z6142,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7390 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R (R (R Z4818 u29 29) u45 45) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4972 u29 29),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5715,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2131 u107 107),Z6446,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3564,(R (R Z7752 u28 28) u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5231 u29 29) u53 53) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1339,(R Z5805 u107 107),Z1339,Z1339⟩,⟨Z2485,Z6733,Z2485,Z2485⟩,Z3860⟩,⟨⟨Z635,(R Z5394 u45 45),Z635,Z635⟩,⟨(R Z1601 u87 87),(R u61 Z5935 61),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),(R Z7168 u116 116),(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,(R (R Z4711 u53 53) u117 117)⟩,⟨⟨Z859,(R (R (R Z5547 u29 29) u53 53) u117 117),Z859,Z859⟩,⟨(R u100 Z1851 100),Z6190,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z3317,Z7473,Z3317,Z3317⟩,(R (R Z4859 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5013 u45 45),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1128,(R (R (R Z5749 u53 53) u63 63) u117 117),Z1128,Z1128⟩,⟨Z2196,(R u61 Z6507 61),Z2196,Z2196⟩,⟨Z3616,Z7802,Z3616,Z3616⟩⟩,⟨⟨Z456,Z5275,Z456,Z456⟩,⟨Z1391,(R Z5826 u45 45),Z1391,Z1391⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),Z6811,(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩,Z4095⟩,⟨⟨Z680,(R (R Z5412 u53 53) u117 117),Z680,Z680⟩,⟨(R Z1657 u128 128),Z6010,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7249 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R Z4768 u76 76)⟩,⟨⟨(R u84 Z904 84),(R Z5572 u29 29),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6262,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨Z3372,(R Z7559 u116 116),Z3372,Z3372⟩,(R (R (R Z4875 u63 63) u76 76) u107 107)⟩⟩,⟨⟨⟨Z269,(R (R (R Z5032 u45 45) u53 53) u117 117),Z269,Z269⟩,⟨(R Z1203 u20 20),Z5769,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u100 Z2279 100),(R u61 (R Z6567 u28 28) 61),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3689,Z7836,Z3689,Z3689⟩⟩,⟨⟨Z491,(R (R (R Z5309 u53 53) u63 63) u117 117),Z491,Z491⟩,⟨Z1485,(R (R Z5843 u53 53) u117 117),Z1485,Z1485⟩,⟨(R (R Z2634 u49 49) u59 59),(R Z6997 u28 28),(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩,(R Z4311 u63 63)⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5465 u45 45),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1717,Z6082,Z1717,Z1717⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7286,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4788 u76 76)⟩,⟨⟨(R u84 Z952 84),(R (R Z5613 u53 53) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1966,(R u61 Z6335 61),Z1966,Z1966⟩,⟨Z3433,Z7638,Z3433,Z3433⟩,(R (R (R Z4894 u53 53) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4941,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1054,(R (R Z5643 u53 53) u117 117),Z1054,Z1054⟩,⟨(R Z2053 u36 36),Z6406,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3506,Z7712,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5053 u53 53) u63 63) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R Z5790 u45 45) u107 107),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u79 Z2443 79),Z6654,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3793⟩,⟨⟨(R Z570 u28 28),Z5376,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R (R Z1577 u15 15) u29 29) u63 63),(R Z5867 u63 63),(R (R (R Z1577 u15 15) u29 29) u63 63),(R (R (R Z1577 u15 15) u29 29) u63 63)⟩,⟨(R u126 Z2809 126),(R Z7093 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R (R Z4607 u53 53) u107 107) u117 117)⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z5515 u29 29),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1758,Z6154,Z1758,Z1758⟩,⟨(R u126 Z3206 126),Z7433,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R (R Z4825 u29 29) u63 63) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4977 u29 29),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1104,(R (R Z5724 u63 63) u107 107),Z1104,Z1104⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),(R u61 (R Z6455 u28 28) 61),(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3570,(R Z7759 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z424 65),(R Z5246 u63 63),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1362 u25 25) u28 28),(R (R Z5810 u63 63) u107 107),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6750,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3864⟩,⟨⟨Z644,(R (R Z5399 u53 53) u117 117),Z644,Z644⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5958,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2878,(R Z7200 u116 116),Z2878,Z2878⟩,(R Z4731 u63 63)⟩,⟨⟨Z884,(R (R Z5553 u29 29) u107 107),Z884,Z884⟩,⟨(R u100 Z1859 100),Z6206,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z3326,(R Z7484 u116 116),Z3326,Z3326⟩,(R Z4863 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5017 u53 53) u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u7 Z1139 7),(R Z5754 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2213 u41 41) u59 59),(R u61 Z6519 61),(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,⟨Z3633,Z7814,Z3633,Z3633⟩⟩,⟨⟨Z465,(R Z5283 u107 107),Z465,Z465⟩,⟨(R u84 Z1422 84),(R (R Z5831 u45 45) u63 63),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2596,Z6865,Z2596,Z2596⟩,Z4213⟩,⟨⟨Z689,(R Z5416 u63 63),Z689,Z689⟩,⟨(R u1 Z1672 1),Z6026,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2951 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4774 u76 76)⟩,⟨⟨Z908,(R (R Z5576 u29 29) u63 63),Z908,Z908⟩,⟨Z1937,(R u61 Z6291 61),Z1937,Z1937⟩,⟨Z3382,(R Z7590 u28 28),Z3382,Z3382⟩,(R (R (R Z4882 u45 45) u63 63) u76 76)⟩⟩,⟨⟨⟨Z291,Z5037,Z291,Z291⟩,⟨(R u84 Z1219 84),Z5774,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6586,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3710,(R Z7851 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R Z514 u15 15),Z5325,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1497 u125 125),(R (R Z5848 u53 53) u117 117),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2657,Z7018,Z2657,Z2657⟩,Z4363⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R (R Z5477 u53 53) u107 107) u117 117),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R Z1734 u36 36),(R Z6094 u116 116),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z3048 121),Z7306,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4792 u76 76)⟩,⟨⟨(R u84 Z999 84),(R (R (R Z5621 u53 53) u107 107) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1975 u110 110),Z6350,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3441,Z7653,Z3441,Z3441⟩,(R (R (R Z4899 u53 53) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4949,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5648 u53 53) u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2070,(R u61 Z6415 61),Z2070,Z2070⟩,⟨Z3531,Z7719,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z341 7),Z5198,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1317,(R Z5797 u107 107),Z1317,Z1317⟩,⟨Z2461,(R Z6682 u116 116),Z2461,Z2461⟩,Z3800⟩,⟨⟨(R (R Z621 u15 15) u45 45),Z5380,(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨Z1583,(R (R (R Z5871 u53 53) u63 63) u117 117),Z1583,Z1583⟩,⟨(R u126 Z2816 126),Z7152,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4643 u45 45)⟩,⟨⟨(R u1 Z823 1),(R (R Z5534 u29 29) u45 45),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1787 u36 36),Z6170,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z3255,(R (R Z7451 u28 28) u116 116),Z3255,Z3255⟩,(R Z4835 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4989,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1112,Z5738,Z1112,Z1112⟩,⟨Z2166,(R u61 Z6475 61),Z2166,Z2166⟩,⟨Z3579,(R (R Z7766 u28 28) u116 116),Z3579,Z3579⟩⟩,⟨⟨Z440,(R (R Z5264 u53 53) u117 117),Z440,Z440⟩,⟨Z1370,(R Z5814 u107 107),Z1370,Z1370⟩,⟨(R u121 Z2535 121),(R Z6754 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3881⟩,⟨⟨Z663,(R (R Z5404 u53 53) u117 117),Z663,Z663⟩,⟨Z1638,Z5978,Z1638,Z1638⟩,⟨(R (R Z2899 u54 54) u64 64),Z7222,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R Z4742 u76 76) u107 107)⟩,⟨⟨(R u84 Z892 84),(R (R (R Z5558 u29 29) u63 63) u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R u100 Z1868 100) u116 116),Z6218,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z3337,(R Z7527 u28 28),Z3337,Z3337⟩,(R (R Z4867 u63 63) u76 76)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z5021 u45 45) u107 107),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u7 Z1146 7),(R Z5758 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2246,(R u61 Z6531 61),Z2246,Z2246⟩,⟨Z3649,Z7822,Z3649,Z3649⟩⟩,⟨⟨Z483,Z5296,Z483,Z483⟩,⟨(R u84 Z1431 84),(R Z5835 u45 45),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2610 u116 116),Z6913,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4263⟩,⟨⟨(R Z702 u110 110),(R Z5425 u29 29),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1695 65),Z6042,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2956 121),Z7274,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4778 u76 76)⟩,⟨⟨Z917,(R (R (R Z5581 u29 29) u53 53) u117 117),Z917,Z917⟩,⟨(R (R Z1950 u46 46) u54 54),Z6306,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3388,Z7607,Z3388,Z3388⟩,(R Z4886 u76 76)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5041 u63 63),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5778 u63 63),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2339,Z6602,Z2339,Z2339⟩,Z3756⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z5337 u29 29),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u126 Z1533 126),(R Z5852 u63 63),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2662 u116 116),Z7033,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R (R Z4407 u29 29) u53 53) u117 117)⟩,⟨⟨Z771,(R (R Z5490 u53 53) u117 117),Z771,Z771⟩,⟨Z1743,(R u61 Z6111 61),Z1743,Z1743⟩,⟨(R Z3069 u107 107),Z7338,(R Z3069 u107 107),(R Z3069 u107 107)⟩,(R Z4797 u76 76)⟩,⟨⟨(R u84 Z1007 84),(R (R (R Z5628 u45 45) u53 53) u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1986 7),Z6366,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3455,Z7667,Z3455,Z3455⟩,(R (R Z4903 u63 63) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4929 u45 45),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5636,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1995 7),Z6382,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3475,Z7678,Z3475,Z3475⟩⟩,⟨⟨(R u7 Z305 7),(R Z5046 u63 63),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1274 121),(R (R Z5783 u53 53) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2347 u125 125),Z6626,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3762⟩,⟨⟨Z553,Z5349,Z553,Z553⟩,⟨(R u126 Z1542 126),(R (R (R Z5859 u53 53) u63 63) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2668,Z7071,Z2668,Z2668⟩,(R Z4559 u45 45)⟩,⟨⟨(R Z780 u15 15),(R Z5498 u63 63),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u100 Z1751 100),(R u61 (R Z6131 u28 28) 61),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7378,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R Z4811 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4966 u29 29),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,(R Z5709 u45 45),Z1082,Z1082⟩,⟨(R u121 Z2119 121),Z6434,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3548,(R Z7748 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u1 Z389 1),(R Z5224 u29 29),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1336,(R Z5802 u107 107),Z1336,Z1336⟩,⟨(R (R Z2478 u46 46) u64 64),Z6698,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3854⟩,⟨⟨(R u79 Z629 79),(R Z5388 u107 107),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1592,(R u61 Z5911 61),Z1592,Z1592⟩,⟨Z2832,Z7164,Z2832,Z2832⟩,(R Z4689 u63 63)⟩,⟨⟨(R u65 Z849 65),(R (R Z5543 u29 29) u45 45),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1846 100),Z6182,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7468,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,(R (R (R Z4855 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨Z87,(R (R Z5008 u53 53) u117 117),Z87,Z87⟩,⟨Z1125,Z5744,Z1125,Z1125⟩,⟨(R Z2187 u110 110),(R u61 Z6499 61),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3611,Z7781,Z3611,Z3611⟩⟩,⟨⟨Z453,Z5270,Z453,Z453⟩,⟨Z1388,(R Z5823 u45 45),Z1388,Z1388⟩,⟨(R Z2556 u117 117),Z6782,(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R (R (R Z4035 u53 53) u76 76) u117 117)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5409,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1654 u128 128),Z5998,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2914,Z7241,Z2914,Z2914⟩,(R Z4748 u76 76)⟩,⟨⟨(R u84 Z901 84),(R (R (R Z5565 u29 29) u45 45) u63 63),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1902,(R u61 Z6247 61),Z1902,Z1902⟩,⟨Z3355,Z7551,Z3355,Z3355⟩,(R (R (R (R Z4872 u53 53) u76 76) u107 107) u117 117)⟩⟩,⟨⟨⟨Z247,(R (R Z5028 u63 63) u107 107),Z247,Z247⟩,⟨Z1191,(R (R (R Z5764 u45 45) u53 53) u117 117),Z1191,Z1191⟩,⟨Z2255,(R u61 (R Z6555 u28 28) 61),Z2255,Z2255⟩,⟨Z3675,Z7833,Z3675,Z3675⟩⟩,⟨⟨(R Z488 u76 76),Z5304,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1475,Z5840,Z1475,Z1475⟩,⟨Z2620,(R Z6957 u116 116),Z2620,Z2620⟩,Z4301⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z5460 u53 53) u117 117),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u65 Z1704 65),Z6066,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7280,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R Z4783 u63 63) u76 76)⟩,⟨⟨Z943,(R (R Z5586 u29 29) u63 63),Z943,Z943⟩,⟨Z1960,Z6326,Z1960,Z1960⟩,⟨Z3427,Z7623,Z3427,Z3427⟩,(R Z4891 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4935,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,Z5640,Z1023,Z1023⟩,⟨Z2038,Z6390,Z2038,Z2038⟩,⟨Z3501,(R Z7693 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z5050 u63 63),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u121 Z1280 121),(R Z5787 u63 63),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2430,Z6642,Z2430,Z2430⟩,Z3778⟩,⟨⟨Z561,(R Z5373 u107 107),Z561,Z561⟩,⟨Z1547,(R (R Z5863 u53 53) u117 117),Z1547,Z1547⟩,⟨(R (R Z2690 u20 20) u36 36),Z7079,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,(R (R Z4591 u45 45) u107 107)⟩,⟨⟨(R u79 Z788 79),(R (R Z5504 u53 53) u117 117),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1755,Z6146,Z1755,Z1755⟩,⟨(R Z3120 u128 128),(R Z7393 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R (R Z4820 u29 29) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4973 u29 29),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5718 u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2136,(R u61 Z6447 61),Z2136,Z2136⟩,⟨Z3566,(R Z7753 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z418 65),(R Z5233 u29 29),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1340,(R (R Z5806 u63 63) u107 107),Z1340,Z1340⟩,⟨Z2487,Z6737,Z2487,Z2487⟩,Z3861⟩,⟨⟨(R u79 Z637 79),(R (R Z5396 u45 45) u63 63),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1606,(R u61 Z5939 61),Z1606,Z1606⟩,⟨(R (R (R Z2875 u87 87) u103 103) u117 117),Z7169,(R (R (R Z2875 u87 87) u103 103) u117 117),(R (R (R Z2875 u87 87) u103 103) u117 117)⟩,(R (R Z4715 u53 53) u117 117)⟩,⟨⟨Z864,(R Z5548 u29 29),Z864,Z864⟩,⟨(R u100 Z1853 100),(R u61 Z6191 61),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z3318,Z7475,Z3318,Z3318⟩,(R (R Z4860 u45 45) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5014,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),Z5750,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2198,Z6510,Z2198,Z2198⟩,⟨Z3618,Z7803,Z3618,Z3618⟩⟩,⟨⟨Z459,(R Z5276 u63 63),Z459,Z459⟩,⟨Z1392,(R (R Z5827 u45 45) u63 63),Z1392,Z1392⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),Z6814,(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩,(R (R Z4107 u53 53) u117 117)⟩,⟨⟨Z683,(R (R Z5413 u53 53) u117 117),Z683,Z683⟩,⟨(R Z1658 u128 128),Z6014,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7250 u28 28),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩,(R (R Z4770 u29 29) u76 76)⟩,⟨⟨(R u84 Z905 84),(R (R (R Z5573 u29 29) u53 53) u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R u61 Z6275 61),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨Z3373,(R Z7562 u116 116),Z3373,Z3373⟩,(R (R Z4877 u45 45) u76 76)⟩⟩,⟨⟨⟨Z270,(R Z5033 u45 45),Z270,Z270⟩,⟨(R Z1205 u20 20),(R (R Z5770 u53 53) u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2280,Z6570,Z2280,Z2280⟩,⟨Z3696,Z7837,Z3696,Z3696⟩⟩,⟨⟨(R Z492 u76 76),Z5310,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1487,Z5844,Z1487,Z1487⟩,⟨Z2651,Z7002,Z2651,Z2651⟩,(R Z4339 u45 45)⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5466,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1720,Z6086,Z1720,Z1720⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7288 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4789 u76 76)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5614,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R Z1971 u110 110),Z6338,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3434,(R Z7645 u28 28),Z3434,Z3434⟩,(R Z4895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4944 u45 45),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5644,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R Z2055 u36 36),(R u61 Z6407 61),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3517,Z7713,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z338 7),Z5054,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z5792 u45 45) u53 53) u107 107) u117 117),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2448 u103 103) u107 107),Z6658,(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,Z3794⟩,⟨⟨(R Z571 u28 28),Z5377,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R (R Z1579 u15 15) u29 29) u63 63),(R Z5868 u63 63),(R (R (R Z1579 u15 15) u29 29) u63 63),(R (R (R Z1579 u15 15) u29 29) u63 63)⟩,⟨(R u126 Z2812 126),Z7102,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4615 u107 107)⟩,⟨⟨Z811,(R (R (R Z5517 u29 29) u53 53) u117 117),Z811,Z811⟩,⟨Z1763,(R u61 Z6155 61),Z1763,Z1763⟩,⟨(R u126 Z3208 126),(R Z7445 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R Z4830 u45 45) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4978 u29 29) u63 63),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,(R Z5726 u45 45),Z1105,Z1105⟩,⟨(R (R Z2160 u41 41) u58 58),(R u61 Z6459 61),(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,⟨Z3572,(R Z7762 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z427 65),Z5258,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z5811 u53 53) u107 107) u117 117),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6751,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3866⟩,⟨⟨Z652,Z5400,Z652,Z652⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5962,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2885,Z7208,Z2885,Z2885⟩,(R Z4734 u76 76)⟩,⟨⟨(R Z887 u20 20),(R (R (R (R Z5555 u29 29) u53 53) u107 107) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1862 100),Z6210,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z3327,Z7485,Z3327,Z3327⟩,(R (R (R Z4864 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z5018,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u7 Z1141 7),(R Z5755 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2242,Z6522,Z2242,Z2242⟩,⟨Z3641,Z7818,Z3641,Z3641⟩⟩,⟨⟨Z472,(R Z5285 u45 45),Z472,Z472⟩,⟨(R u84 Z1425 84),(R (R (R Z5832 u45 45) u53 53) u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2605,Z6868,Z2605,Z2605⟩,Z4215⟩,⟨⟨Z695,(R Z5420 u29 29),Z695,Z695⟩,⟨(R u65 Z1689 65),(R u61 Z6031 61),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2952 121),Z7267,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4775 u76 76) u107 107)⟩,⟨⟨Z909,(R (R (R Z5577 u29 29) u53 53) u117 117),Z909,Z909⟩,⟨(R (R Z1945 u46 46) u54 54),Z6294,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3384,(R Z7593 u28 28),Z3384,Z3384⟩,(R Z4883 u76 76)⟩⟩,⟨⟨⟨Z292,(R (R Z5038 u53 53) u117 117),Z292,Z292⟩,⟨(R u84 Z1221 84),(R (R Z5775 u53 53) u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2332,Z6590,Z2332,Z2332⟩,Z3713⟩,⟨⟨(R Z515 u15 15),(R Z5329 u29 29),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1498 u125 125),(R (R (R Z5849 u53 53) u63 63) u117 117),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2658,Z7021,Z2658,Z2658⟩,(R Z4365 u63 63)⟩,⟨⟨(R u79 Z754 79),(R (R Z5480 u63 63) u107 107),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1735 u36 36),(R (R u61 Z6095 61) u116 116),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z3055 121),Z7327,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4793 u76 76)⟩,⟨⟨(R u84 Z1001 84),(R (R Z5624 u63 63) u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1976 u110 110),Z6354,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3443,Z7655,Z3443,Z3443⟩,(R (R (R (R Z4900 u53 53) u63 63) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4950,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z5649 u53 53) u63 63) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R u100 Z2073 100),Z6418,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z3533,Z7723,Z3533,Z3533⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5204 u53 53) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1322,(R (R (R Z5798 u53 53) u107 107) u117 117),Z1322,Z1322⟩,⟨Z2463,Z6686,Z2463,Z2463⟩,Z3823⟩,⟨⟨(R (R (R Z623 u15 15) u29 29) u45 45),(R Z5381 u63 63),(R (R (R Z623 u15 15) u29 29) u45 45),(R (R (R Z623 u15 15) u29 29) u45 45)⟩,⟨(R u79 Z1585 79),(R Z5872 u63 63),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R u126 Z2818 126),Z7153,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4659 u53 53) u117 117)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5538 u29 29) u53 53) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1788 u36 36),Z6174,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z3256,Z7463,Z3256,Z3256⟩,(R Z4836 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4990 u63 63),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,(R (R Z5739 u53 53) u117 117),Z1114,Z1114⟩,⟨Z2171,Z6478,Z2171,Z2171⟩,⟨Z3606,(R (R Z7768 u28 28) u116 116),Z3606,Z3606⟩⟩,⟨⟨Z443,Z5266,Z443,Z443⟩,⟨Z1372,(R (R Z5815 u63 63) u107 107),Z1372,Z1372⟩,⟨(R u121 Z2541 121),Z6757,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z3999 u76 76)⟩,⟨⟨(R Z673 u30 30),Z5405,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1640,Z5982,Z1640,Z1640⟩,⟨(R (R Z2900 u54 54) u64 64),Z7223,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4743 u45 45) u76 76)⟩,⟨⟨(R u84 Z894 84),(R (R Z5560 u29 29) u45 45),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R u100 Z1869 100) u116 116),(R u61 Z6219 61),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z3339,Z7532,Z3339,Z3339⟩,(R (R (R Z4868 u45 45) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5022 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5759 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2248,(R u61 (R Z6535 u28 28) 61),Z2248,Z2248⟩,⟨Z3651,Z7823,Z3651,Z3651⟩⟩,⟨⟨Z484,(R Z5297 u63 63),Z484,Z484⟩,⟨Z1433,(R (R Z5836 u45 45) u63 63),Z1433,Z1433⟩,⟨Z2611,Z6920,Z2611,Z2611⟩,Z4275⟩,⟨⟨(R Z703 u110 110),(R (R (R Z5427 u29 29) u53 53) u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1698 65),Z6046,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2957 121),Z7275,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4779 u76 76)⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5582 u29 29) u53 53) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1951,(R u61 (R Z6311 u28 28) 61),Z1951,Z1951⟩,⟨Z3413,Z7612,Z3413,Z3413⟩,(R Z4887 u76 76)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5042,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u121 Z1265 121),(R (R Z5779 u53 53) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6610,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3757⟩,⟨⟨Z547,(R Z5338 u29 29),Z547,Z547⟩,⟨(R u126 Z1535 126),(R (R Z5853 u53 53) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2663 u116 116),Z7042,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4415 u29 29)⟩,⟨⟨Z774,Z5494,Z774,Z774⟩,⟨Z1744,Z6114,Z1744,Z1744⟩,⟨Z3071,Z7340,Z3071,Z3071⟩,(R (R Z4798 u63 63) u76 76)⟩,⟨⟨(R u84 Z1008 84),(R (R Z5631 u45 45) u63 63),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1987 7),(R u61 Z6367 61),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3456,Z7668,Z3456,Z3456⟩,Z4921⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25863 ok25863)
