import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s27809 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1035911486239457304) (lf 155653) (lf 155653)) (node (lf 1008894837821472912) (lf 1117015860944044060) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 97926090784102505085681668) (lf 87970057289736) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 61029808136231)) (node (node (lf 221195) (lf 100064887177270) (lf 221195) (lf 221195)) (node (lf 90067113590792198824411146) (lf 9150539922645040398388) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1044949476249747592) (lf 87970862596116) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 62129856716849)) (node (node (lf 14161207443) (lf 15704342539) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766673) (lf 119859250413626) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750363153) (lf 114359947362336) (lf 53331750363153) (lf 53331750363153)) (lf 3178765)) (node (node (lf 87971199107220) (lf 1008889886931681304) (lf 87971199107220) (lf 87971199107220)) (node (lf 12953559213) (lf 119860995244116) (lf 12953559213) (lf 12953559213)) (node (lf 122610245001371) (lf 130857453863016) (lf 122610245001371) (lf 122610245001371)) (lf 3408193))) (node (node (node (lf 1597579) (lf 116557292929052) (lf 1597579) (lf 1597579)) (node (lf 12013854883) (lf 102266124582956) (lf 12013854883) (lf 12013854883)) (node (lf 47833655337027) (lf 107761266884616) (lf 47833655337027) (lf 47833655337027)) (lf 1044962122311188646)) (node (node (lf 918813498284261508) (lf 981890281211904064) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 24741897609229) (lf 102266795671606) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314768067) (lf 122055723565076) (lf 129207314768067) (lf 129207314768067)) (lf 8121147479)) (node (node (lf 83417800140907063963435012) (lf 819738698689249304) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388643) (lf 7896161332227578953792) (lf 12282388643) (lf 12282388643)) (node (lf 5839167571) (lf 96768432144426) (lf 5839167571) (lf 5839167571)) (lf 3408153)) (node (node (lf 8043618172539877081226) (lf 900818886352863260) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691372719) (lf 8486484176279750525014) (lf 106115691372719) (lf 106115691372719)) (lf 53332690034719) (lf 3391829))) (node (node (node (lf 10000343173) (lf 1053936880133685292) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 126455380754476) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 6272568601973985820684) (lf 127008023109831) (lf 127008023109831)) (lf 61030076604459)) (node (node (lf 1695919) (lf 13690830859) (lf 1695919) (lf 1695919)) (node (lf 846773498580123788) (lf 8486466144289054965814) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 112713566560397) (lf 1228822) (lf 112713566560397) (lf 112713566560397)) (lf 17181671612)) (node (node (lf 47832447000599) (lf 7084360455804573614104) (lf 47832447000599) (lf 47832447000599)) (node (lf 846776247694688404) (lf 8265096218100487585864) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 186922681647172) (lf 108864805060676) (lf 186922681647172) (lf 186922681647172)) (lf 3309861)) (node (node (lf 4228112407) (lf 1053944574500093980) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028256) (lf 9150593986731289870426) (lf 175926223028256) (lf 175926223028256)) (lf 8265145767599913156766) (lf 3539297))) (node (node (node (lf 1237127) (lf 98963563118603) (lf 1237127) (lf 1237127)) (node (lf 11879637129) (lf 8486340042399976734772) (lf 11879637129) (lf 11879637129)) (node (lf 57729796874249) (lf 104463000387596) (lf 57729796874249) (lf 57729796874249)) (lf 1957999)) (node (node (lf 10805715081) (lf 117656804786262) (lf 10805715081) (lf 10805715081)) (node (lf 12819226791) (lf 105565599039546) (lf 12819226791) (lf 12819226791)) (node (lf 14027448523) (lf 127553684439066) (lf 14027448523) (lf 14027448523)) (lf 3195139)) (node (node (lf 7896026205551422750854) (lf 109961363914776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1414164371814629418) (lf 119860458373196) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 118211661586583) (lf 1949806) (lf 118211661586583) (lf 118211661586583)) (lf 3506485)) (node (node (lf 53330676293663) (lf 1117004865827602460) (lf 53330676293663) (lf 53330676293663)) (node (lf 5033730115) (lf 128658296356966) (lf 5033730115) (lf 5033730115)) (lf 1153045214430625952) (lf 3539321)))) (node (node (node (node (lf 548883) (lf 94567328481308) (lf 548883) (lf 548883)) (node (lf 1008911880453030032) (lf 16643981340) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 117111747289283) (lf 8560009900915381501960) (lf 117111747289283) (lf 117111747289283)) (lf 131407277777123)) (node (node (lf 1269899) (lf 864793392365174842) (lf 1269899) (lf 1269899)) (node (lf 129204227498147) (lf 119858847760436) (lf 129204227498147) (lf 129204227498147)) (node (lf 50033081278531) (lf 93468420816916) (lf 50033081278531) (lf 50033081278531)) (lf 62129454063665)) (node (node (lf 1220629) (lf 917515) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 8634085135074296856634) (lf 3691421747) (lf 3691421747)) (node (lf 123709085573321) (lf 8560054952304818077732) (lf 123709085573321) (lf 123709085573321)) (lf 3293453)) (node (node (lf 1269787) (lf 10201464856) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 8634085149367948017748) (lf 35738356244535) (lf 35738356244535)) (lf 990912328639266970) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 229383) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 109962706092076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687948871) (lf 8560181037701221892104) (lf 56630687948871) (lf 56630687948871)) (lf 66528037642343)) (node (node (lf 1187975) (lf 1116998269764829248) (lf 1187975) (lf 1187975)) (node (lf 3288702989) (lf 105565330604086) (lf 3288702989) (lf 3288702989)) (node (lf 8634058124478159274122) (lf 87970996813846) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2039929)) (node (node (lf 117108257235091) (lf 963853888912588824) (lf 117108257235091) (lf 117108257235091)) (node (lf 6863008549520194945170) (lf 117660629778496) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107586627) (lf 127554758180906) (lf 6107586627) (lf 6107586627)) (lf 3277083)) (node (node (lf 18143888187405) (lf 98963563118620) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575583) (lf 8634085150467459645526) (lf 12953575583) (lf 12953575583)) (lf 15101321435) (lf 3359063))) (node (node (node (lf 11074117765) (lf 837768495797583924) (lf 11074117765) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 9150638997438796218412) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486466157489772093574) (lf 84671790792716) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 129207851638955)) (node (node (lf 2214731789) (lf 1117004867103031372) (lf 2214731789) (lf 2214731789)) (node (lf 3288719399) (lf 8634058111277509328950) (lf 3288719399) (lf 3288719399)) (node (lf 990906280989769924) (lf 87971265249306) (lf 990906280989769924) (lf 990906280989769924)) (lf 16040845503)) (node (node (lf 84023517546408279848181766) (lf 810731503327019032) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11437512784544503578662) (lf 119860189937736) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 117112149942421) (lf 127556503011396) (lf 117112149942421) (lf 117112149942421)) (lf 3260711)) (node (node (lf 10805829783) (lf 963875879145439260) (lf 10805829783) (lf 10805829783)) (node (lf 106115691421857) (lf 136354072559706) (lf 106115691421857) (lf 106115691421857)) (lf 1585320401457250336) (lf 3285391))) (node (node (node (lf 9739988966106397196292) (lf 837769595577647158) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637815461) (lf 8043645206227906461748) (lf 15637815461) (lf 15637815461)) (node (lf 128106595147973) (lf 114358605185036) (lf 128106595147973) (lf 128106595147973)) (lf 61030076833839)) (node (node (lf 14027071633) (lf 1035947770123173978) (lf 14027071633) (lf 14027071633)) (node (lf 35737416622125) (lf 7822338323837052616762) (lf 35737416622125) (lf 35737416622125)) (node (lf 13893198023) (lf 93469226123296) (lf 13893198023) (lf 13893198023)) (lf 3318163)) (node (node (lf 18143619768329) (lf 116558433779736) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911276699) (lf 123158993305676) (lf 105015911276699) (lf 105015911276699)) (node (lf 118211594469526) (lf 108864805060676) (lf 118211594469526) (lf 118211594469526)) (lf 3424567)) (node (node (lf 35736342700049) (lf 1053958868151468060) (lf 35736342700049) (lf 35736342700049)) (node (lf 13624713411) (lf 136355146301546) (lf 13624713411) (lf 13624713411)) (lf 6913024035) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 100064618266652) (lf 1204357) (lf 1204357)) (node (lf 6644080675) (lf 7822230229749414133804) (lf 6644080675) (lf 6644080675)) (node (lf 117111747289221) (lf 104462731952136) (lf 117111747289221) (lf 117111747289221)) (lf 131407277777063)) (node (node (lf 42334217805837) (lf 12482723851) (lf 42334217805837) (lf 42334217805837)) (node (lf 6862972516324592599178) (lf 1008905280094470196) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410416455883) (lf 1212436) (lf 120410416455883) (lf 120410416455883)) (lf 811059)) (node (node (lf 46732801122323) (lf 16644137080) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959873587) (lf 12483166266) (lf 3959873587) (lf 3959873587)) (node (lf 123709085524113) (lf 127554355527716) (lf 123709085524113) (lf 123709085524113)) (lf 3293455)) (node (node (lf 85231410240267290920763402) (lf 810742494416699420) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356211743) (lf 128657088397396) (lf 35738356211743) (lf 35738356211743)) (lf 14832853197) (lf 3342661))) (node (node (node (lf 2483101701) (lf 136348770959388) (lf 2483101701) (lf 2483101701)) (node (lf 1315079681447600132) (lf 954857686519414828) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 118210990497987) (lf 6272559594774731063308) (lf 118210990497987) (lf 118210990497987)) (lf 16712016103)) (node (node (lf 1302667) (lf 954873077803057163) (lf 1302667) (lf 1302667)) (node (lf 97318390292621) (lf 112162400469046) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 90170020102166) (lf 44535388921869) (lf 44535388921869)) (lf 25233924200)) (node (node (lf 117110136316053) (lf 1116976278524887064) (lf 117110136316053) (lf 117110136316053)) (node (lf 169328347856916) (lf 8634085138372831739968) (lf 169328347856916) (lf 169328347856916)) (node (lf 14295916691) (lf 114361021104176) (lf 14295916691) (lf 14295916691)) (lf 3440925)) (node (node (lf 1279038238836817932) (lf 12214255644) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819325103) (lf 136353804124246) (lf 12819325103) (lf 12819325103)) (lf 15101321423) (lf 3490139))) (node (node (node (lf 13221798021) (lf 954862086109429812) (lf 13221798021) (lf 13221798021)) (node (lf 15503581351) (lf 100067638165556) (lf 15503581351) (lf 15503581351)) (node (lf 57729259987013) (lf 87970325725196) (lf 57729259987013) (lf 57729259987013)) (lf 129207784521898)) (node (node (lf 3288473609) (lf 14228185172) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 126456051843126) (lf 4228243495) (lf 4228243495)) (node (lf 990906280989720716) (lf 93468823470106) (lf 990906280989720716) (lf 990906280989720716)) (lf 15973728446)) (node (node (lf 118208171548823) (lf 819738702581776408) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015642742935) (lf 128656283091016) (lf 105015642742935) (lf 105015642742935)) (node (lf 117112082825364) (lf 130855172161606) (lf 117112082825364) (lf 117112082825364)) (lf 3244331)) (node (node (lf 12819095707) (lf 954873077803057180) (lf 12819095707) (lf 12819095707)) (node (lf 869299194305052832) (lf 1117012562409291866) (lf 869299194305052832) (lf 869299194305052832)) (lf 141302345490593) (lf 3391859))) (node (node (node (lf 13490004101) (lf 963870384875814966) (lf 13490004101) (lf 13490004101)) (node (lf 127555161342116) (lf 109963242962996) (lf 127555161342116) (lf 127555161342116)) (node (lf 128106595147913) (lf 114358605185036) (lf 128106595147913) (lf 128106595147913)) (lf 16040943823)) (node (node (lf 1812111379) (lf 1117012563415990362) (lf 1812111379) (lf 1812111379)) (node (lf 11215908654132681342992) (lf 8265096210403906191418) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714439) (lf 114359947362336) (lf 16040714439) (lf 16040714439)) (lf 3514795)) (node (node (lf 1261025489527685128) (lf 117657945423896) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 855787295844221082) (lf 13691125836) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1558297154224275530) (lf 122058944790596) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3440955)) (node (node (lf 106113677910169) (lf 1035945568885194780) (lf 106113677910169) (lf 106113677910169)) (node (lf 14161600707) (lf 6051162634893771505672) (lf 14161600707) (lf 14161600707)) (lf 15504007363) (lf 774702707851493400)))) (node (node (node (node (lf 1335431) (lf 105562444922908) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 100067101294636) (lf 11476967587) (lf 11476967587)) (node (lf 954873085387358340) (lf 1114120) (lf 954873085387358340) (lf 954873085387358340)) (lf 127008828350631)) (node (node (lf 112709673787525) (lf 102263641997370) (lf 112709673787525) (lf 112709673787525)) (node (lf 1417261) (lf 12080513076) (lf 1417261) (lf 1417261)) (node (lf 129207314784459) (lf 107762072190996) (lf 129207314784459) (lf 129207314784459)) (lf 1859763)) (node (node (lf 29139004465157) (lf 128652189499498) (lf 29139004465157) (lf 29139004465157)) (node (lf 12550840499) (lf 9150639005135377612858) (lf 12550840499) (lf 12550840499)) (node (lf 1008921229322190992) (lf 114360350015526) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3211543)) (node (node (lf 837756402512576650) (lf 1053936877918584860) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691405495) (lf 1053958868554301524) (lf 106115691405495) (lf 106115691405495)) (lf 1008927827197329612) (lf 3244363))) (node (node (node (lf 4630618117) (lf 837764098019508268) (lf 4630618117) (lf 4630618117)) (node (lf 11611185285) (lf 981879284283686956) (lf 11611185285) (lf 11611185285)) (node (lf 127008023060679) (lf 7453151215494289850380) (lf 127008023060679) (lf 127008023060679)) (lf 1925227)) (node (node (lf 1433735) (lf 13422362635) (lf 1433735) (lf 1433735)) (node (lf 103915728511117) (lf 8634031089679745056822) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388872717) (lf 93468555034646) (lf 44535388872717) (lf 44535388872717)) (lf 17181909224)) (node (node (lf 954862087250813074) (lf 94568200896536) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 103915996881045) (lf 136352327729216) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698569923) (lf 130853695766576) (lf 14698569923) (lf 14698569923)) (lf 3326241)) (node (node (lf 4228128799) (lf 954865381221548060) (lf 4228128799) (lf 4228128799)) (node (lf 7084410014100092207262) (lf 123159932829786) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 14967070927) (lf 3408225))) (node (node (node (lf 188423) (lf 12080701492) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 7822257255745224917044) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 7453250294686092181516) (lf 57729259986953) (lf 57729259986953)) (lf 876589)) (node (node (lf 9731940489) (lf 981902375571374166) (lf 9731940489) (lf 9731940489)) (node (lf 16040468655) (lf 1035927977370370102) (lf 16040468655) (lf 16040468655)) (node (lf 5302214727) (lf 114359544709146) (lf 5302214727) (lf 5302214727)) (lf 17249018081)) (node (node (lf 6715326495144419672198) (lf 7896071238244798824472) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 104465886920854) (lf 116561923440716) (lf 104465886920854) (lf 104465886920854)) (node (lf 52232641372183) (lf 1704016) (lf 52232641372183) (lf 52232641372183)) (lf 3309873)) (node (node (lf 14966841503) (lf 13690830876) (lf 14966841503) (lf 14966841503)) (node (lf 1153027620231053472) (lf 136354475212896) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 1013431976714698912) (lf 3424633))) (node (node (node (lf 13490135177) (lf 12214951990) (lf 13490135177) (lf 13490135177)) (node (lf 127555161325704) (lf 8043735278220454035508) (lf 127555161325704) (lf 127555161325704)) (node (lf 1044949476249747652) (lf 84672327663636) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1076488969238724782)) (node (node (lf 12013707411) (lf 15436144742) (lf 12013707411) (lf 12013707411)) (node (lf 106114751783085) (lf 9150539925943575281722) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750395977) (lf 7305793446681575456800) (lf 53331750395977) (lf 53331750395977)) (lf 3211529)) (node (node (lf 88520954929289) (lf 8634058094784834912280) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953559227) (lf 9150639015030982262860) (lf 12953559227) (lf 12953559227)) (node (lf 122610379350219) (lf 127556637229126) (lf 122610379350219) (lf 122610379350219)) (lf 3277119)) (node (node (lf 123705863905425) (lf 14630469660) (lf 123705863905425) (lf 123705863905425)) (node (lf 8338874188302428700867) (lf 81372987424776) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1053968771877191842) (lf 900803497418096664))))) (node (node (node (node (node (lf 286725) (lf 83571944325144) (lf 286725) (lf 286725)) (node (lf 1008911880453079192) (lf 15435874332) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 11953832472922519257092) (lf 7231844327605877866504) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 108203214782563847118798918)) (node (node (lf 352267) (lf 1116992772206690358) (lf 352267) (lf 352267)) (node (lf 90068884478223274941366282) (lf 117659824472116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044949476249731208) (lf 8560009907512451268628) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 7584161873)) (node (node (lf 12013756563) (lf 15704612970) (lf 12013756563) (lf 12013756563)) (node (lf 12953460881) (lf 8634058113476532584506) (lf 12953460881) (lf 12953460881)) (node (lf 101553901283135817486237712) (lf 8560226086891635212320) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3195149)) (node (node (lf 84122707067016) (lf 9150593950447406153752) (lf 84122707067016) (lf 84122707067016)) (node (lf 12685058221) (lf 981901274516242516) (lf 12685058221) (lf 12685058221)) (lf 999920078253867210) (lf 3440961))) (node (node (node (lf 1335443) (lf 116553869918219) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 8633913990591875072044) (lf 15235080355) (lf 15235080355)) (node (lf 47834058006599) (lf 8560172030501967134728) (lf 47834058006599) (lf 47834058006599)) (lf 1071984270166769830)) (node (node (lf 918828891447050372) (lf 12886007872) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3020251149) (lf 8633913996089433210934) (lf 3020251149) (lf 3020251149)) (node (lf 8043708269824413548682) (lf 127553281785876) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8121147447)) (node (node (lf 83418980732527781374738436) (lf 837753097467166744) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282388627) (lf 8043735284817523802176) (lf 12282388627) (lf 12282388627)) (node (lf 6107603027) (lf 8560081977201117233194) (lf 6107603027) (lf 6107603027)) (lf 3424537)) (node (node (lf 18143888236565) (lf 981883680853491740) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691372703) (lf 8634058128869695373398) (lf 106115691372703) (lf 106115691372703)) (lf 12913153249393488019486) (lf 3424597))) (node (node (node (lf 11074084997) (lf 94567329038380) (lf 11074084997) (lf 11074084997)) (node (lf 30239724199971) (lf 128654404042796) (lf 30239724199971) (lf 30239724199971)) (node (lf 7896134315035445444742) (lf 6493929530858903093260) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 131407411962059)) (node (node (lf 7600842271574581133446) (lf 13691347020) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 846771849111306380) (lf 963870383332311094) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510062301381) (lf 127553416003606) (lf 121510062301381) (lf 121510062301381)) (lf 17248936159)) (node (node (lf 84022336846697872777953286) (lf 8043591147639215128600) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103366241058964) (lf 116561655005256) (lf 103366241058964) (lf 103366241058964)) (node (lf 186922681647124) (lf 111063828348996) (lf 186922681647124) (lf 186922681647124)) (lf 3162407)) (node (node (lf 6375596055) (lf 102262098051100) (lf 6375596055) (lf 6375596055)) (node (lf 1441187619047604256) (lf 126458467762266) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1843297) (lf 3309923))) (node (node (node (lf 1368199) (lf 98965375549492) (lf 1368199) (lf 1368199)) (node (lf 15637815463) (lf 837768494254080052) (lf 15637815463) (lf 15637815463)) (node (lf 12101532530700077023300) (lf 107761535320076) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 62129856929895)) (node (node (lf 11879456905) (lf 117657073221718) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 864793390553235514) (lf 16040452263) (lf 16040452263)) (node (lf 14027448519) (lf 90170691190816) (lf 14027448519) (lf 14027448519)) (lf 3227907)) (node (node (lf 1253401) (lf 112160387203096) (lf 1253401) (lf 1253401)) (node (lf 1414164371814629402) (lf 8486484170782192386124) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122609976533143) (lf 130857453863016) (lf 122609976533143) (lf 122609976533143)) (lf 3522869)) (node (node (lf 35736342732825) (lf 981901273039798300) (lf 35736342732825) (lf 35736342732825)) (node (lf 6644342851) (lf 15435956326) (lf 6644342851) (lf 6644342851)) (lf 1859683) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98965106622492) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 126451354222620) (lf 1335331) (lf 1335331)) (node (lf 117111747322053) (lf 6272631650169745866760) (lf 117111747322053) (lf 117111747322053)) (lf 128108608643271)) (node (node (lf 1400971) (lf 900822189115768890) (lf 1400971) (lf 1400971)) (node (lf 129205167038635) (lf 981883682330198068) (lf 129205167038635) (lf 129205167038635)) (node (lf 58829979639883) (lf 96766955749396) (lf 58829979639883) (lf 58829979639883)) (lf 13577312605488242360368)) (node (node (lf 29138736029715) (lf 1138800) (lf 29138736029715) (lf 29138736029715)) (node (lf 3959857203) (lf 9150593969139103825978) (lf 3959857203) (lf 3959857203)) (node (lf 123709085556937) (lf 8560081973902582349860) (lf 123709085556937) (lf 123709085556937)) (lf 3162383)) (node (node (lf 50029859676187) (lf 136349643374616) (lf 50029859676187) (lf 50029859676187)) (node (lf 35738356244527) (lf 1008922872280514644) (lf 35738356244527) (lf 35738356244527)) (lf 999919527894007962) (lf 3178821))) (node (node (node (lf 1089541) (lf 229387) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 112161729380396) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 114358336749576) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 62129454243913)) (node (node (lf 1302673) (lf 1116998270033264704) (lf 1302673) (lf 1302673)) (node (lf 3020201997) (lf 8633941017687197483062) (lf 3020201997) (lf 3020201997)) (node (lf 1679437) (lf 8560009908611962896406) (lf 1679437) (lf 1679437)) (lf 206716307161192)) (node (node (lf 117110136283283) (lf 10200776728) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 8634040102376557953088) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 114360618450986) (lf 14430150867) (lf 14430150867)) (lf 3293467)) (node (node (lf 10477894764999764770828) (lf 1116991671687872540) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 105015911309487) (lf 126458199326806) (lf 105015911309487) (lf 105015911309487)) (lf 123710025162959) (lf 3359067))) (node (node (node (lf 13221601413) (lf 837768490630152203) (lf 13221601413) (lf 13221601413)) (node (lf 12282290339) (lf 1116987273641852972) (lf 12282290339) (lf 12282290339)) (node (lf 8486466157489704943750) (lf 7453178237092054122508) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 130857656139978)) (node (node (lf 3288473613) (lf 963886877550231636) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 123157516910646) (lf 4228259887) (lf 4228259887)) (node (lf 936861435992506508) (lf 87971265249306) (lf 936861435992506508) (lf 936861435992506508)) (lf 17181819102)) (node (node (lf 100615582834835) (lf 9150395792063801491480) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512784544503578646) (lf 123158724870216) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510330671253) (lf 114362497499206) (lf 121510330671253) (lf 121510330671253)) (lf 3309863)) (node (node (lf 12819112095) (lf 12885426204) (lf 12819112095) (lf 12819112095)) (node (lf 106115691323553) (lf 8634112174264247173210) (lf 106115691323553) (lf 106115691323553)) (lf 193520556703776) (lf 3457393))) (node (node (node (lf 9740205138888510980100) (lf 864791193073483830) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637717129) (lf 8265006135112823734324) (lf 15637717129) (lf 15637717129)) (node (lf 110514274869385) (lf 1146892) (lf 110514274869385) (lf 110514274869385)) (lf 16040943847)) (node (node (lf 14027202705) (lf 1035947770391609434) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446959) (lf 112162668904506) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966972619) (lf 104464342564896) (lf 14966972619) (lf 14966972619)) (lf 3326211)) (node (node (lf 18143619751945) (lf 8634031073187070640152) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911211163) (lf 9150593979034708475980) (lf 105015911211163) (lf 105015911211163)) (node (lf 122060220711062) (lf 8560181070686570725444) (lf 122060220711062) (lf 122060220711062)) (lf 3522871)) (node (node (lf 53330676293657) (lf 116555749425180) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161584323) (lf 16643981424) (lf 14161584323) (lf 14161584323)) (lf 7181459523) (lf 83571943604235)))) (node (node (node (node (lf 1335429) (lf 100064886702108) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 98967589650476) (lf 2886000675) (lf 2886000675)) (node (lf 954875284611965122) (lf 107761266884616) (lf 954875284611965122) (lf 954875284611965122)) (lf 128108608413863)) (node (node (lf 80999653353768227677749252) (lf 12483387450) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633859947400709554314) (lf 9150593965840568942644) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129206509478091) (lf 104463537258516) (lf 129206509478091) (lf 129206509478091)) (lf 679987)) (node (node (lf 29139004497941) (lf 126452897808486) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959840803) (lf 136351925076026) (lf 3959840803) (lf 3959840803)) (node (lf 1008921229322191048) (lf 127554355527716) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3178773)) (node (node (lf 85232590831888008332066826) (lf 918828887084204060) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96111964126363120197550110) (lf 14227996756) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15101305045) (lf 3162439))) (node (node (node (lf 4630585349) (lf 810742499986800684) (lf 4630585349) (lf 4630585349)) (node (lf 11611185315) (lf 117659287601196) (lf 11611185315) (lf 11611185315)) (node (lf 127007083520195) (lf 81373255860236) (lf 127007083520195) (lf 127007083520195)) (lf 15638257865)) (node (node (lf 1433739) (lf 963880280480464968) (lf 1433739) (lf 1433739)) (node (lf 103915460059277) (lf 918834387058524214) (lf 103915460059277) (lf 103915460059277)) (node (lf 5167996997) (lf 90170020102166) (lf 5167996997) (lf 5167996997)) (lf 17181909224)) (node (node (lf 117110136283269) (lf 6641602569237720039448) (lf 117110136283269) (lf 117110136283269)) (node (lf 1387137825643986964) (lf 126456722931776) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698602707) (lf 1441840) (lf 14698602707) (lf 14698602707)) (lf 3490077)) (node (node (lf 1279039888305586188) (lf 100063074762780) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819325087) (lf 1035945569556414550) (lf 12819325087) (lf 12819325087)) (lf 15101321375) (lf 3211615))) (node (node (node (lf 7231862348606289805445) (lf 963869285364187188) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503646887) (lf 8486322028001467220020) (lf 15503646887) (lf 15503646887)) (node (lf 40136939708425) (lf 87970325725196) (lf 40136939708425) (lf 40136939708425)) (lf 1071985919098699946)) (node (node (lf 5435957257) (lf 14227767307) (lf 5435957257) (lf 5435957257)) (node (lf 11879702699) (lf 128655075131446) (lf 11879702699) (lf 11879702699)) (node (lf 1695823) (lf 96767358402586) (lf 1695823) (lf 1695823)) (lf 2105593)) (node (node (lf 118209782161559) (lf 102264782405656) (lf 118209782161559) (lf 118209782161559)) (node (lf 104465887019174) (lf 13422690376) (lf 104465887019174) (lf 104465887019174)) (node (lf 990909030104334484) (lf 114362765934666) (lf 990909030104334484) (lf 990909030104334484)) (lf 3309867)) (node (node (lf 14966579355) (lf 1008916274136809500) (lf 14966579355) (lf 14966579355)) (node (lf 1153027620231151792) (lf 126458870415456) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 123709890896033) (lf 3252619))) (node (node (node (lf 10268844169) (lf 981884783653765174) (lf 10268844169) (lf 10268844169)) (node (lf 1044931881714614408) (lf 112162266251316) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 128107132035269) (lf 127552744914956) (lf 128107132035269) (lf 128107132035269)) (lf 16040943791)) (node (node (lf 1812127763) (lf 1117012563684425818) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914795126800) (lf 116560715481146) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040845519) (lf 1310752) (lf 16040845519) (lf 16040845519)) (lf 3547567)) (node (node (lf 1261025489527668744) (lf 8486466127796380549144) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 855787295844155546) (lf 136353133035596) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1558297154224275482) (lf 127556503011396) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3506491)) (node (node (lf 123705863954585) (lf 1053959967663112220) (lf 123705863954585) (lf 123705863954585)) (node (lf 15235342531) (lf 6272523563778688778248) (lf 15235342531) (lf 15235342531)) (lf 15504007331) (lf 810731504870522904)))) (node (node (node (node (lf 1597575) (lf 109960223064092) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 8633895976193365557292) (lf 12013838499) (lf 12013838499)) (node (lf 954875284410613892) (lf 127552476479496) (lf 954875284410613892) (lf 954875284410613892)) (lf 131407143297191)) (node (node (lf 112711552868493) (lf 102263910432826) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131685) (lf 136351522422836) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410416439491) (lf 108861583835156) (lf 120410416439491) (lf 120410416439491)) (lf 1728691)) (node (node (lf 46731190509573) (lf 1117021359777448042) (lf 46731190509573) (lf 46731190509573)) (node (lf 12148170915) (lf 1116994970223247418) (lf 12148170915) (lf 12148170915)) (node (lf 1008921229322158224) (lf 1359910) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3227927)) (node (node (lf 981871590588432522) (lf 94565516541980) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691405487) (lf 9150639019429028773972) (lf 106115691405487) (lf 106115691405487)) (lf 1826911) (lf 3359055))) (node (node (node (lf 2483200005) (lf 963864887317676076) (lf 2483200005) (lf 2483200005)) (node (lf 12148056197) (lf 123156845821996) (lf 12148056197) (lf 12148056197)) (node (lf 118211393151171) (lf 7674512144379207122956) (lf 118211393151171) (lf 118211393151171)) (lf 7449960491)) (node (node (lf 1695879) (lf 13422911560) (lf 1695879) (lf 1695879)) (node (lf 103915460010125) (lf 954863184077553718) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448781) (lf 104463671476246) (lf 5436448781) (lf 5436448781)) (lf 2105565)) (node (node (lf 954862087049461892) (lf 8633850929201975492632) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103366241173668) (lf 112163608428616) (lf 103366241173668) (lf 103366241173668)) (node (lf 14698569875) (lf 108864402407486) (lf 14698569875) (lf 14698569875)) (lf 3178789)) (node (node (lf 6375612447) (lf 1008908577555300380) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 8486511200076538052698) (lf 1581121) (lf 1581121)) (lf 14967070879) (lf 3440993))) (node (node (node (lf 319495) (lf 12080021515) (lf 319495) (lf 319495)) (node (lf 11879637157) (lf 8043618184630142189620) (lf 11879637157) (lf 11879637157)) (node (lf 57729796874309) (lf 8560054939110678544396) (lf 57729796874309) (lf 57729796874309)) (lf 925773)) (node (node (lf 10805715085) (lf 14362001415) (lf 10805715085) (lf 10805715085)) (node (lf 11745452199) (lf 1053942375879884854) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 1261594) (lf 6375989323) (lf 6375989323)) (lf 17249018049)) (node (node (lf 7895918115861830975622) (lf 105563317338136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 855784546461073558) (lf 954875278705459276) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12618104422856248672326) (lf 127557308317776) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3375413)) (node (node (lf 8191210140627843104918) (lf 1035940071326973980) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1153027620096835744) (lf 1035951067114553440) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 1153045214564941984) (lf 3449251))) (node (node (node (lf 7379382255801213173892) (lf 1035927978913873974) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 8265096207105371308084) (lf 1400875) (lf 1400875)) (node (lf 936859236700815496) (lf 84672327663636) (lf 936859236700815496) (lf 936859236700815496)) (lf 7584210993)) (node (node (lf 14161191059) (lf 15435874315) (lf 14161191059) (lf 14161191059)) (node (lf 12953460911) (lf 117660227125306) (lf 12953460911) (lf 12953460911)) (node (lf 62127843418185) (lf 8560172043696106668064) (lf 62127843418185) (lf 62127843418185)) (lf 3227913)) (node (node (lf 88520954912905) (lf 9150566928849641881624) (lf 88520954912905) (lf 88520954912905)) (node (lf 12685107381) (lf 1117004865827897420) (lf 12685107381) (lf 12685107381)) (node (lf 122610379350171) (lf 114362765934666) (lf 122610379350171) (lf 122610379350171)) (lf 3309887)) (node (node (lf 123708011454617) (lf 15033171996) (lf 123708011454617) (lf 123708011454617)) (node (lf 1613893) (lf 82472499068936) (lf 1613893) (lf 1613893)) (lf 1892455) (lf 954846692946640920))))) (node (node (node (node (node (lf 286727) (lf 1116976279532273688) (lf 286727) (lf 286727)) (node (lf 1008911880453079184) (lf 15704342556) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 112713432342723) (lf 7305631303900850290696) (lf 112713432342723) (lf 112713432342723)) (lf 108203214782563847118798886)) (node (node (lf 614411) (lf 1116992772475125814) (lf 614411) (lf 614411)) (node (lf 129204361732267) (lf 8486466143189543338036) (lf 129204361732267) (lf 129204361732267)) (node (lf 1663051) (lf 90169885884436) (lf 1663051) (lf 1663051)) (lf 7584161841)) (node (node (lf 14161240211) (lf 917511) (lf 14161240211) (lf 14161240211)) (node (lf 864788446912544912) (lf 9150566947541339553850) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912858317001) (lf 127554087092256) (lf 114912858317001) (lf 114912858317001)) (lf 3244301)) (node (node (lf 87971199107208) (lf 126454038577176) (lf 87971199107208) (lf 87971199107208)) (node (lf 864795044787683500) (lf 9150566961834990714964) (lf 864795044787683500) (lf 864795044787683500)) (lf 999920078253867162) (lf 3506497))) (node (node (node (lf 1597587) (lf 117656804573212) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 837764096207568940) (lf 12013887651) (lf 12013887651)) (node (lf 56630687899719) (lf 7674737322161552801800) (lf 56630687899719) (lf 56630687899719)) (lf 1071983720075411622)) (node (node (lf 81605370723245044590002182) (lf 12885426187) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 837769593765707830) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634004080183119200394) (lf 84672461881366) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7986798679)) (node (node (lf 83418980840616371656237074) (lf 864774695634042904) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12550824099) (lf 116561118134336) (lf 12550824099) (lf 12550824099)) (node (lf 6107619411) (lf 108863060230186) (lf 6107619411) (lf 6107619411)) (lf 3490073)) (node (node (lf 18143888236557) (lf 1008905279020367900) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575607) (lf 981902374027870294) (lf 12953575607) (lf 12953575607)) (lf 123710025195735) (lf 3490133))) (node (node (node (lf 13221568645) (lf 1116987274916986924) (lf 13221568645) (lf 13221568645)) (node (lf 56628540203047) (lf 11543642156) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486430125394151096454) (lf 82472767504396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 131407411962027)) (node (node (lf 1187857) (lf 112159246647372) (lf 1187857) (lf 1187857)) (node (lf 846773498580074636) (lf 119858981978166) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912724033677) (lf 127553416003606) (lf 114912724033677) (lf 114912724033677)) (lf 17248936127)) (node (node (lf 84023517438318590189256710) (lf 8264952076524132401176) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 954873079682203720) (lf 1499191) (lf 1499191)) (node (lf 1531270608053633044) (lf 114362363281476) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3211559)) (node (node (lf 6375858207) (lf 1116994970222805020) (lf 6375858207) (lf 6375858207)) (node (lf 1441187619047604256) (lf 128657491050586) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 193520556818512) (lf 3342691))) (node (node (node (lf 1630343) (lf 1116991672695062580) (lf 1630343) (lf 1630343)) (node (lf 15637733513) (lf 9150422829054728552500) (lf 15637733513) (lf 15637733513)) (node (lf 12101532530700077006856) (lf 108861046964236) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 62129856897103)) (node (node (lf 14026940553) (lf 14630469643) (lf 14026940553) (lf 14026940553)) (node (lf 16040583343) (lf 9150449853951027707962) (lf 16040583343) (lf 16040583343)) (node (lf 14966989007) (lf 91270202834976) (lf 14966989007) (lf 14966989007)) (lf 3260675)) (node (node (lf 18143619768341) (lf 9150503878454858579992) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414162721943142426) (lf 8634058123372137234508) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122060220809414) (lf 127556100358206) (lf 122060220809414) (lf 122060220809414)) (lf 3359031)) (node (node (lf 53328528777241) (lf 1008922871206674460) (lf 53328528777241) (lf 53328528777241)) (node (lf 5033746499) (lf 136354877866086) (lf 5033746499) (lf 5033746499)) (lf 7181492323) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 98959536390155) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 128650377510940) (lf 2617548835) (lf 2617548835)) (node (lf 112713432342661) (lf 6493992579054663139336) (lf 112713432342661) (lf 112713432342661)) (lf 128108608643239)) (node (node (lf 1663115) (lf 963872583899070522) (lf 1663115) (lf 1663115)) (node (lf 129204361715875) (lf 9150566944242804670516) (lf 129204361715875) (lf 129204361715875)) (node (lf 99740291179273090748661770) (lf 104463537258516) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 974931)) (node (node (lf 29139004465171) (lf 16644104312) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187619) (lf 126456320278586) (lf 3557187619) (lf 3557187619)) (node (lf 114912724066449) (lf 108862657576996) (lf 114912724066449) (lf 114912724066449)) (lf 3244303)) (node (node (lf 32437539397651) (lf 1053925883205468184) (lf 32437539397651) (lf 32437539397651)) (node (lf 35738356244511) (lf 9150593983432754987092) (lf 35738356244511) (lf 35738356244511)) (lf 15101305051) (lf 3227973))) (node (node (node (lf 872488965) (lf 1138716) (lf 872488965) (lf 872488965)) (node (lf 10773132750418740527108) (lf 116559775957036) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217821735768159698950) (lf 8560226073697495678984) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 66527500755017)) (node (node (lf 1433745) (lf 954873077803057159) (lf 1433745) (lf 1433745)) (node (lf 97318390292645) (lf 864791191529979958) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 6272631657866327261206) (lf 44535388921925) (lf 44535388921925)) (lf 206716307161192)) (node (node (lf 99516071190661) (lf 1053925882802176024) (lf 99516071190661) (lf 99516071190661)) (node (lf 29140480991253) (lf 119859653066816) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698586323) (lf 127554758180906) (lf 14698586323) (lf 14698586323)) (lf 3375389)) (node (node (lf 1279039888305635348) (lf 837769590141796380) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105015911309471) (lf 128657222615126) (lf 105015911309471) (lf 105015911309471)) (lf 15101321431) (lf 3391835))) (node (node (node (lf 11074183301) (lf 837768496066019380) (lf 11074183301) (lf 11074183301)) (node (lf 15503515811) (lf 6863008549512073887796) (lf 15503515811) (lf 15503515811)) (node (lf 1646665) (lf 84671790792716) (lf 1646665) (lf 1646665)) (lf 130857656139946)) (node (node (lf 5435957261) (lf 1008922871206674439) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 8634085132875273601078) (lf 3154468903) (lf 3154468903)) (node (lf 990906280989769868) (lf 90170288537626) (lf 990906280989769868) (lf 990906280989769868)) (lf 17181819070)) (node (node (lf 118207768879251) (lf 100065759117336) (lf 118207768879251) (lf 118207768879251)) (node (lf 11437512780695877238806) (lf 9150593976835685220424) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 120960574963908) (lf 1622086) (lf 120960574963908) (lf 120960574963908)) (lf 3162411)) (node (node (lf 14966595743) (lf 1053947873035026460) (lf 14966595743) (lf 14966595743)) (node (lf 106115557105825) (lf 1035947768579670106) (lf 106115557105825) (lf 106115557105825)) (lf 123710025212113) (lf 3482023))) (node (node (node (lf 9740205143287027277830) (lf 900819990092513334) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15637815433) (lf 105565196386356) (lf 15637815433) (lf 15637815433)) (node (lf 128107132035271) (lf 127552744914956) (lf 128107132035271) (lf 128107132035271)) (lf 131407411994831)) (node (node (lf 7674638256168252833928) (lf 1053962168632688730) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35737416605713) (lf 918836586081779770) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040714443) (lf 107762877497376) (lf 16040714443) (lf 16040714443)) (lf 3449251)) (node (node (lf 1261025489527685140) (lf 954846691403137048) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 102816351084699) (lf 126457528238156) (lf 102816351084699) (lf 102816351084699)) (node (lf 999917328870719638) (lf 114362363281476) (lf 999917328870719638) (lf 999917328870719638)) (lf 3359035)) (node (node (lf 53330676293649) (lf 1117009263874179100) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235326147) (lf 1053968764158951526) (lf 15235326147) (lf 15235326147)) (lf 13060772241828601151522) (lf 117656804573195)))) (node (node (node (node (lf 1597573) (lf 102263641554972) (lf 1597573) (lf 1597573)) (node (lf 3422871587) (lf 810742498443296812) (lf 3422871587) (lf 3422871587)) (node (lf 7822338331541218279556) (lf 108860778528776) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 131407143526599)) (node (node (lf 81000834017446539126980612) (lf 1053944576715079738) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633913991695816810634) (lf 126455917625396) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 120410282221763) (lf 7453367392674450538516) (lf 120410282221763) (lf 120410282221763)) (lf 1666396739890462770)) (node (node (lf 46731190542357) (lf 126453166243942) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959840787) (lf 1035930176393625658) (lf 3959840787) (lf 3959840787)) (node (lf 8265082710607389065360) (lf 104464745218086) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3195157)) (node (node (lf 85232590957989897410068490) (lf 954857684640038940) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732417495893935505438) (lf 136353669906516) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 15101305037) (lf 3424585))) (node (node (node (lf 1409392645) (lf 810742494416699403) (lf 1409392645) (lf 1409392645)) (node (lf 12148056227) (lf 963864885774172204) (lf 12148056227) (lf 12148056227)) (node (lf 118211393167559) (lf 7010429357724455305228) (lf 118211393167559) (lf 118211393167559)) (lf 16712016073)) (node (node (lf 1695883) (lf 13422362631) (lf 1695883) (lf 1695883)) (node (lf 103915728511141) (lf 8265096208204882935862) (lf 103915728511141) (lf 103915728511141)) (node (lf 42336231399437) (lf 8560036930209727168534) (lf 42336231399437) (lf 42336231399437)) (lf 2097401)) (node (node (lf 810731505810817156) (lf 7527046284777389129752) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 169328347742228) (lf 128655746220096) (lf 169328347742228) (lf 169328347742228)) (node (lf 14430134467) (lf 114361021104176) (lf 14430134467) (lf 14430134467)) (lf 3522845)) (node (node (lf 2214846491) (lf 864793387331960860) (lf 2214846491) (lf 2214846491)) (node (lf 12819292335) (lf 1053959968065929302) (lf 12819292335) (lf 12819292335)) (lf 14967070935) (lf 3318163))) (node (node (node (lf 1105927) (lf 981883683873701940) (lf 1105927) (lf 1105927)) (node (lf 127005875298467) (lf 7084387492795500675124) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874311) (lf 8560027917512914272268) (lf 57729796874311) (lf 57729796874311)) (lf 925803)) (node (node (lf 3288604689) (lf 14228217940) (lf 3288604689) (lf 3288604689)) (node (lf 11879702695) (lf 12214730806) (lf 11879702695) (lf 11879702695)) (node (lf 5436465227) (lf 104463939911706) (lf 5436465227) (lf 5436465227)) (lf 2105569)) (node (node (lf 118209782145171) (lf 8633913979596758794264) (lf 118209782145171) (lf 118209782145171)) (node (lf 104465887019158) (lf 136352864600136) (lf 104465887019158) (lf 104465887019158)) (node (lf 120960574849172) (lf 1654858) (lf 120960574849172) (lf 120960574849172)) (lf 3178801)) (node (node (lf 12819095703) (lf 13422362652) (lf 12819095703) (lf 12819095703)) (node (lf 1153027620231151776) (lf 128657893703776) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 141302345375905) (lf 3375481))) (node (node (node (lf 110511187435657) (lf 12214919222) (lf 110511187435657) (lf 110511187435657)) (node (lf 127554490237064) (lf 918833287546896436) (lf 127554490237064) (lf 127554490237064)) (node (lf 114912455598217) (lf 82473304375316) (lf 114912455598217) (lf 114912455598217)) (lf 16040911055)) (node (node (lf 10134659219) (lf 15033491552) (lf 10134659219) (lf 10134659219)) (node (lf 91882494649641645491191824) (lf 8634031091878768312378) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1712209) (lf 127554087092256) (lf 1712209) (lf 1712209)) (lf 3383707)) (node (node (lf 88520954929301) (lf 8634040080386325397528) (lf 88520954929301) (lf 88520954929301)) (node (lf 846779546229620890) (lf 1035940071998275660) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1558297154224209946) (lf 114362497499206) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3162431)) (node (node (lf 123708011454623) (lf 117655261069340) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161633475) (lf 6493884492663606050824) (lf 14161633475) (lf 14161633475)) (lf 15772442819) (lf 819738704125280280)))) (node (node (node (node (lf 1204363) (lf 109960491499548) (lf 1204363) (lf 1204363)) (node (lf 15235063971) (lf 819749697698054188) (lf 15235063971) (lf 15235063971)) (node (lf 954875284611965060) (lf 7305793433487435923464) (lf 954875284611965060) (lf 954875284611965060)) (lf 1071984270166999238)) (node (node (lf 112711552835717) (lf 1116994971229945914) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131661) (lf 7822257256844736544822) (lf 26941055131661) (lf 26941055131661)) (node (lf 129206509461699) (lf 7674755343157132083220) (lf 129206509461699) (lf 129206509461699)) (lf 15168323762)) (node (node (lf 46732801187861) (lf 136348770959472) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 109964048269376) (lf 12148170899) (lf 12148170899)) (node (lf 1008921229187940496) (lf 130853024677926) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3277079)) (node (node (lf 981886983952621706) (lf 837768490630152220) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106115691405471) (lf 1117009263874408532) (lf 106115691405471) (lf 106115691405471)) (lf 53332690034775) (lf 3178833))) (node (node (node (lf 4630683653) (lf 11543085067) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499013) (lf 8634085127377715462188) (lf 99517413499013) (lf 99517413499013)) (node (lf 127007486173379) (lf 81373255860236) (lf 127007486173379) (lf 127007486173379)) (lf 7181459499)) (node (node (lf 1433759) (lf 1117002667811340360) (lf 1433759) (lf 1433759)) (node (lf 846773498580123812) (lf 9150539923744552026166) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 114912724082885) (lf 108861718052886) (lf 114912724082885) (lf 114912724082885)) (lf 2105533)) (node (node (lf 954862087250813060) (lf 774702706307989528) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103366241173652) (lf 9150503904843137646664) (lf 103366241173652) (lf 103366241173652)) (node (lf 8043744303020015894674) (lf 1556542) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3195173)) (node (node (lf 2080595991) (lf 12482723868) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 8634085152666482901082) (lf 35738356162593) (lf 35738356162593)) (lf 14967038159) (lf 3490145))) (node (node (node (lf 581639) (lf 12080734260) (lf 581639) (lf 581639)) (node (lf 11208532105) (lf 8264979113515059462196) (lf 11208532105) (lf 11208532105)) (node (lf 44535120437257) (lf 96766418878476) (lf 44535120437257) (lf 44535120437257)) (lf 925741)) (node (node (lf 11879456909) (lf 14362402902) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 1116992771199991862) (lf 12819226795) (lf 12819226795)) (node (lf 6375989319) (lf 127553684439066) (lf 6375989319) (lf 6375989319)) (lf 17248821441)) (node (node (lf 7896026202252887867526) (lf 8633941001194523066392) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1531963) (lf 117661435084876) (lf 1531963) (lf 1531963)) (node (lf 12618104422856248672278) (lf 1818718) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3391797)) (node (node (lf 1318945) (lf 1053954470104891420) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 1053965465624068192) (lf 1597507) (lf 1597507)) (lf 9445746397716005126304) (lf 3473785))) (node (node (node (lf 1138699) (lf 1053942377423388726) (lf 1138699) (lf 1138699)) (node (lf 58827831877675) (lf 116560312827956) (lf 58827831877675) (lf 58827831877675)) (node (lf 8560226109437932765320) (lf 6272613642368306118676) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 62129856913489)) (node (node (lf 10403111059) (lf 15436177510) (lf 10403111059) (lf 10403111059)) (node (lf 12953460909) (lf 8634040099078023069754) (lf 12953460909) (lf 12953460909)) (node (lf 62128917192781) (lf 108862389141536) (lf 62128917192781) (lf 62128917192781)) (lf 3293449)) (node (node (lf 720660063086346376) (lf 123155503644696) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12685107373) (lf 117661971955796) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066955) (lf 127557308317776) (lf 122610245066955) (lf 122610245066955)) (lf 3350935)) (node (node (lf 123708011454609) (lf 1053965465221333020) (lf 123708011454609) (lf 123708011454609)) (node (lf 46734143692867) (lf 82472499068936) (lf 46734143692867) (lf 46734143692867)) (lf 61029942616103) (lf 963853892201398296))))) (node (node (node (node (node (lf 286739) (lf 1116976279800709144) (lf 286739) (lf 286739)) (node (lf 8265006124671624741008) (lf 917532) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 117111478853827) (lf 87970057289736) (lf 117111478853827) (lf 117111478853827)) (lf 108203214755541699262988326)) (node (node (lf 1155211) (lf 864793392096739386) (lf 1155211) (lf 1155211)) (node (lf 102815948431523) (lf 8265123228703135580212) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829979623499) (lf 91269397528596) (lf 58829979623499) (lf 58829979623499)) (lf 7583965233)) (node (node (lf 7748434236364146507923) (lf 1106032) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 123157785346106) (lf 1466419) (lf 1466419)) (node (lf 123709085573325) (lf 93469494558756) (lf 123709085573325) (lf 123709085573325)) (lf 3260685)) (node (node (lf 87971199090824) (lf 128653061865496) (lf 87971199090824) (lf 87971199090824)) (node (lf 1564735) (lf 123159530176596) (lf 1564735) (lf 1564735)) (lf 999920078253801626) (lf 3522881))) (node (node (node (lf 1597603) (lf 119856096296988) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 105564659515436) (lf 15235113123) (lf 15235113123)) (node (lf 56630687883331) (lf 108860778528776) (lf 56630687883331) (lf 56630687883331)) (lf 1908841)) (node (node (lf 1187979) (lf 12886040640) (lf 1187979) (lf 1187979)) (node (lf 3288703013) (lf 7896071254737473241142) (lf 3288703013) (lf 3288703013)) (node (lf 8634058124478226456714) (lf 87970996813846) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 7986667575)) (node (node (lf 99516071190675) (lf 900803493189877784) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550824083) (lf 8043744292016778559552) (lf 12550824083) (lf 12550824083)) (node (lf 5839151171) (lf 1392682) (lf 5839151171) (lf 5839151171)) (lf 3244315)) (node (node (lf 15944730714125) (lf 12080021532) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575599) (lf 123159664394326) (lf 12953575599) (lf 12953575599)) (lf 123710025195727) (lf 3539285))) (node (node (node (lf 10000375941) (lf 819754097288069172) (lf 10000375941) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 136350985551916) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8486466154191170060422) (lf 6272586616372495335436) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 131407411765419)) (node (node (lf 1140957193) (lf 112159515082828) (lf 1140957193) (lf 1140957193)) (node (lf 3288719403) (lf 8486484158687564480566) (lf 3288719403) (lf 3288719403)) (node (lf 121510062301325) (lf 6272613645666841002010) (lf 121510062301325) (lf 121510062301325)) (lf 17248805055)) (node (node (lf 84023517546404981246148614) (lf 98966247473176) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638307581975) (lf 117661166649416) (lf 34638307581975) (lf 34638307581975)) (node (lf 186922681532436) (lf 1605700) (lf 186922681532436) (lf 186922681532436)) (lf 3227943)) (node (node (lf 10805829787) (lf 900825483422728220) (lf 10805829787) (lf 10805829787)) (node (lf 175926222913568) (lf 14630649946) (lf 175926222913568) (lf 175926222913568)) (lf 193520556818464) (lf 3457383))) (node (node (node (lf 1122313) (lf 837769595309211702) (lf 1122313) (lf 1122313)) (node (lf 11879620745) (lf 7822284277342989189172) (lf 11879620745) (lf 11879620745)) (node (lf 114912455614661) (lf 111060070252556) (lf 114912455614661) (lf 114912455614661)) (lf 61030076833871)) (node (node (lf 11879587985) (lf 14630871130) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 109963645616186) (lf 1450033) (lf 1450033)) (node (lf 16040730831) (lf 8560036935707285307424) (lf 16040730831) (lf 16040730831)) (lf 3293443)) (node (node (lf 13745439023113) (lf 8043735262827291246616) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911276715) (lf 9150566957436944203852) (lf 105015911276715) (lf 105015911276715)) (node (lf 122060220809366) (lf 7674737355146901635140) (lf 122060220809366) (lf 122060220809366)) (lf 3408183)) (node (node (lf 53330676293661) (lf 14227767324) (lf 53330676293661) (lf 53330676293661)) (node (lf 13356277955) (lf 15704391786) (lf 13356277955) (lf 13356277955)) (lf 6913024067) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 98965375057948) (lf 1138821) (lf 1138821)) (node (lf 2885984291) (lf 7527082324569524437036) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853765) (lf 6494019600652427411464) (lf 117111478853765) (lf 117111478853765)) (lf 131407277777095)) (node (node (lf 1155085) (lf 1008908580441292858) (lf 1155085) (lf 1155085)) (node (lf 129205167022243) (lf 123157382692916) (lf 129205167022243) (lf 129205167022243)) (node (lf 113813212455107) (lf 114359142055956) (lf 113813212455107) (lf 113813212455107)) (lf 974899)) (node (node (lf 46731190509587) (lf 16643981323) (lf 46731190509587) (lf 46731190509587)) (node (lf 3557187603) (lf 128655343566906) (lf 3557187603) (lf 3557187603)) (node (lf 123709085556881) (lf 1343524) (lf 123709085556881) (lf 123709085556881)) (lf 3260687)) (node (node (lf 50031738724379) (lf 1116976278525575192) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356211759) (lf 126458065109076) (lf 35738356211759) (lf 35738356211759)) (lf 14832853205) (lf 3293509))) (node (node (node (lf 1409359877) (lf 136348502523932) (lf 1409359877) (lf 1409359877)) (node (lf 1315075282931302404) (lf 8634031084182186917932) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 113812943986883) (lf 127552476479496) (lf 113812943986883) (lf 113812943986883)) (lf 66528037642313)) (node (node (lf 1695889) (lf 954873081225707592) (lf 1695889) (lf 1695889)) (node (lf 103915728511147) (lf 109963377180726) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436448843) (lf 6493992586751244533782) (lf 5436448843) (lf 5436448843)) (lf 25233924214)) (node (node (lf 117108257235077) (lf 83570400133144) (lf 117108257235077) (lf 117108257235077)) (node (lf 169328347856932) (lf 123158187999296) (lf 169328347856932) (lf 169328347856932)) (node (lf 14295916739) (lf 108863462883376) (lf 14295916739) (lf 14295916739)) (lf 3391773)) (node (node (lf 1279039888305635340) (lf 900819985864507420) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819325111) (lf 14362214486) (lf 12819325111) (lf 12819325111)) (lf 123710025162911) (lf 3440987))) (node (node (node (lf 13221666949) (lf 900818890580885556) (lf 13221666949) (lf 13221666949)) (node (lf 12282355879) (lf 7084369478396991160372) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453701) (lf 6272613637970259607564) (lf 44535120453701) (lf 44535120453701)) (lf 130857655943338)) (node (node (lf 2214731785) (lf 1008922871206674443) (lf 2214731785) (lf 2214731785)) (node (lf 4228243499) (lf 9150593966940080570422) (lf 4228243499) (lf 4228243499)) (node (lf 990904631520952460) (lf 91269800181786) (lf 990904631520952460) (lf 990904631520952460)) (lf 17181687998)) (node (node (lf 100615985504407) (lf 8633895965198249279512) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642841239) (lf 126457259802696) (lf 105015642841239) (lf 105015642841239)) (node (lf 120960574963860) (lf 127556637229126) (lf 120960574963860) (lf 120960574963860)) (lf 3195179)) (node (node (lf 10671579287) (lf 105560632983580) (lf 10671579287) (lf 10671579287)) (node (lf 141300197630113) (lf 1053962167089184858) (lf 141300197630113) (lf 141300197630113)) (lf 123710025113761) (lf 3359091))) (node (node (node (lf 10268778629) (lf 954863185621057590) (lf 10268778629) (lf 10268778629)) (node (lf 96768164659336) (lf 9150449850652492824628) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912455614601) (lf 108861046964236) (lf 114912455614601) (lf 114912455614601)) (lf 131407411994799)) (node (node (lf 1543675923) (lf 1053962168901124186) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446957) (lf 9150503897146556252218) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972615) (lf 108862389141536) (lf 14966972615) (lf 14966972615)) (lf 3482023)) (node (node (lf 1261021641035644936) (lf 9150539907251877609496) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 855787295844221098) (lf 128656551526476) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1794139) (lf 8560226106682844512324) (lf 1794139) (lf 1794139)) (lf 3391803)) (node (node (lf 87046200935750735069642768) (lf 14362001436) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13624729795) (lf 1117021358502314090) (lf 13624729795) (lf 13624729795)) (lf 15772475619) (lf 83571943637016)))) (node (node (node (node (lf 1204359) (lf 102263909990428) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 7527091331768779194412) (lf 11208532131) (lf 11208532131)) (node (lf 918844288368394372) (lf 114358336749576) (lf 918844288368394372) (lf 918844288368394372)) (lf 131407143526567)) (node (node (lf 95117487743109) (lf 102262098051079) (lf 95117487743109) (lf 95117487743109)) (node (lf 8633913991695749628042) (lf 128654940913716) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129206375243971) (lf 7674728321559367811092) (lf 129206375243971) (lf 129206375243971)) (lf 1859795)) (node (node (lf 46732801155093) (lf 128651921064042) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282405043) (lf 1053944574903140410) (lf 12282405043) (lf 12282405043)) (node (lf 941365585509941392) (lf 108862791794726) (lf 941365585509941392) (lf 941365585509941392)) (lf 3162391)) (node (node (lf 120409073868947) (lf 11543085084) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732412989545260630046) (lf 1035944470044786772) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 14832804045) (lf 3457353))) (node (node (node (lf 2483134469) (lf 810742500255236140) (lf 2483134469) (lf 2483134469)) (node (lf 12148121765) (lf 119858310889516) (lf 12148121765) (lf 12148121765)) (node (lf 127007486189767) (lf 7231790286609372577804) (lf 127007486189767) (lf 127007486189767)) (lf 136355080093896)) (node (node (lf 1302663) (lf 13422878792) (lf 1302663) (lf 1302663)) (node (lf 97318390243469) (lf 116560447045686) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167996941) (lf 6494019608349008805910) (lf 5167996941) (lf 5167996941)) (lf 2040040)) (node (node (lf 954846693886673028) (lf 7822194189957278826520) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 99517816152213) (lf 12885819456) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 127555160834096) (lf 14430134419) (lf 14430134419)) (lf 3244321)) (node (node (lf 2214846487) (lf 918836583665713180) (lf 2214846487) (lf 2214846487)) (node (lf 12819292319) (lf 1117010363386036310) (lf 12819292319) (lf 12819292319)) (lf 122610245099679) (lf 3342687))) (node (node (node (lf 73735) (lf 12080021511) (lf 73735) (lf 73735)) (node (lf 127005875364007) (lf 7379535397975390371892) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 93467883945996) (lf 44535120453641) (lf 44535120453641)) (lf 876621)) (node (node (lf 5436219409) (lf 1117009264881107028) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 136351656640566) (lf 12819243183) (lf 12819243183)) (node (lf 6376005711) (lf 108861986488346) (lf 6376005711) (lf 6376005711)) (lf 2105537)) (node (node (lf 118209782210711) (lf 837753101091291160) (lf 118209782210711) (lf 118209782210711)) (node (lf 100617260679318) (lf 1117002666804641864) (lf 100617260679318) (lf 100617260679318)) (node (lf 1761367) (lf 127556905664586) (lf 1761367) (lf 1761367)) (lf 3211569)) (node (node (lf 14966579351) (lf 1035937872303685660) (lf 14966579351) (lf 14966579351)) (node (lf 9445602264933595480224) (lf 15033303136) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1153045214564942032) (lf 3408249))) (node (node (node (lf 13490069641) (lf 12214255627) (lf 13490069641) (lf 13490069641)) (node (lf 127555161342088) (lf 9150503893848021368884) (lf 127555161342088) (lf 127555161342088)) (node (lf 128106595131529) (lf 6272586620770541846548) (lf 128106595131529) (lf 128106595131529)) (lf 16040911023)) (node (node (lf 10403094675) (lf 1117015862219309152) (lf 10403094675) (lf 10403094675)) (node (lf 11879702701) (lf 954865383100809274) (lf 11879702701) (lf 11879702701)) (node (lf 53331750412361) (lf 8560145022098342395936) (lf 53331750412361) (lf 53331750412361)) (lf 3178761)) (node (node (lf 84122774184073) (lf 119856968712216) (lf 84122774184073) (lf 84122774184073)) (node (lf 855786745484361882) (lf 1053954470507790412) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1558295504352788506) (lf 8560226107782356140102) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244351)) (node (node (lf 106113677861009) (lf 1008926169741606940) (lf 106113677861009) (lf 106113677861009)) (node (lf 15235375299) (lf 76974940848136) (lf 15235375299) (lf 15235375299)) (lf 15772442787) (lf 837753102634795032)))) (node (node (node (node (lf 1335435) (lf 116553869918215) (lf 1335435) (lf 1335435)) (node (lf 11476983971) (lf 7527109346167288709164) (lf 11476983971) (lf 11476983971)) (node (lf 43435608825923) (lf 7674728314962298044424) (lf 43435608825923) (lf 43435608825923)) (lf 1071984270166999206)) (node (node (lf 774698310208405636) (lf 1116994971498381370) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288703019) (lf 8264979114614571089974) (lf 3288703019) (lf 3288703019)) (node (lf 129207314800843) (lf 114359142055956) (lf 129207314800843) (lf 129207314800843)) (lf 8121147495)) (node (node (lf 46732801122309) (lf 774702701744455704) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550856883) (lf 112163071557696) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 127554489745446) (lf 1728595) (lf 1728595)) (lf 3293463)) (node (node (lf 981886983751221386) (lf 864790088797028380) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12953575611) (lf 119861129461846) (lf 12953575611) (lf 12953575611)) (lf 53332690034767) (lf 3375445))) (node (node (node (lf 9463472261) (lf 11543863340) (lf 9463472261) (lf 9463472261)) (node (lf 810742502000967812) (lf 1008900882047959084) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 127008023044291) (lf 6051207673089068548108) (lf 127008023044291) (lf 127008023044291)) (lf 7181262891)) (node (node (lf 1695903) (lf 13691314252) (lf 1695903) (lf 1695903)) (node (lf 792728653582860428) (lf 117659958689846) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724082829) (lf 114359276273686) (lf 114912724082829) (lf 114912724082829)) (lf 1810621)) (node (node (lf 1237015) (lf 6862999526919656341528) (lf 1237015) (lf 1237015)) (node (lf 99517749035156) (lf 8043735289215570313288) (lf 99517749035156) (lf 99517749035156)) (node (lf 1744981) (lf 122058542137406) (lf 1744981) (lf 1744981)) (lf 3227941)) (node (node (lf 4228112411) (lf 1035930175722176540) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 1008926170815397978) (lf 175926223028272) (lf 175926223028272)) (lf 14967038111) (lf 3514795))) (node (node (node (lf 1122439) (lf 98965107114036) (lf 1122439) (lf 1122439)) (node (lf 15637733541) (lf 102266661453876) (lf 15637733541) (lf 15637733541)) (node (lf 57729259970569) (lf 8560081960708442816524) (lf 57729259970569) (lf 57729259970569)) (lf 630829)) (node (node (lf 14026940557) (lf 1053959969877868630) (lf 14026940557) (lf 14026940557)) (node (lf 16040452267) (lf 7822284280641524072506) (lf 16040452267) (lf 16040452267)) (node (lf 100949364644900102929465414) (lf 104463939911706) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3162371)) (node (node (lf 7896026205551489900678) (lf 864774698855563288) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 34638576050203) (lf 963882477960216652) (lf 34638576050203) (lf 34638576050203)) (node (lf 12618104419007622332438) (lf 1900648) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3424565)) (node (node (lf 35736342749209) (lf 112157702848540) (lf 35736342749209) (lf 35736342749209)) (node (lf 4765294659) (lf 1117015860944175200) (lf 4765294659) (lf 4765294659)) (lf 1153045214564843680) (lf 3506553))) (node (node (node (lf 106507) (lf 100064618741814) (lf 106507) (lf 106507)) (node (lf 58827831894059) (lf 954862084565925940) (lf 58827831894059) (lf 58827831894059)) (node (lf 1044945627757707400) (lf 87970862596116) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 62129856913457)) (node (node (lf 12013723795) (lf 15704342535) (lf 12013723795) (lf 12013723795)) (node (lf 11879686289) (lf 963872582355566650) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192777) (lf 8560181050895361425440) (lf 62128917192777) (lf 62128917192777)) (lf 3326217)) (node (node (lf 720660063086346376) (lf 8634085116382599184408) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953559221) (lf 8265123246295321624660) (lf 12953559221) (lf 12953559221)) (node (lf 122610245066907) (lf 130855843250256) (lf 122610245066907) (lf 122610245066907)) (lf 3375425)) (node (node (lf 864779649745617040) (lf 123152819290140) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 46734412161093) (lf 84671522357256) (lf 46734412161093) (lf 46734412161093)) (lf 57731273252903) (lf 10201653272))))))
set_option maxRecDepth 524288 in
private def p27809 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a72dc0f300b2396a6f3c08b1bcd378e0458de29bcb022c6f24ddb809a376a6ccc0e51b31128e04684a28147021c05144a5811a129212cc06304b10a5e04582968523022c148429381160a4a14ac08b0529365e0458d96888b0194222415980c205620afc06102bd0586030816080f7017c03d40a1810e028204fc087013d0576030815c82b701840ad4d8d811236320cdc089033506660448198833f02240cf444780ca111a224c0650891110e03284429b730fbc6dc4d8580c63612753c6d50d813a961728e728e93072403081750e913a8e2fa80289d4301840e4817902b13a1e1c182bc8eaf1cfc3a8474f8eae1d3a727c1bf00b60d1c743477b87b20e5a225c06508951dde074851687b31ed43bd439385a2016c0df839307b2393a3a3c6bb0d7e0f4a1ecc7470fa61dda1e8c3d90d7a0f4239fc7d30e7e08ba74fc0ef02ca050a74ec02508353a6e07b80289d33052c083470f887215a223ac04508e9092602d8248814b1c3c0524e9781d6138c0614e9581d63a4e27280c29cab002c72a87049ccb399404a4e9185f6030a747c7930ded11f6202847c894f0234253470d814a1c340a244a9811a12a2746c06305aa030a37ec3470df9397e72f84a88f3b00b404a45038f3a140a72fc01b018539563e986e28e17029438587e30dee01aa728c70b01491f4672882488f931f9c3e8869487270d7c1c9406d80ae01b23a5c169019e0b2437ec0570dfa1ed43a58247000e000c72a46fd80ae1bf438f8e5e8ef31f243bc47278e361c9a3a9c7b50ea5395e0458e568f1b1f4c3c64e659cca0292745ce81078d3a2637d87049d0f03cc0a1428186be0a02742c5250b3a15ca741c08305011dbe3f3876e9cd31d4c3da8708856f021c06e82b71cd13a063ec878293d33a04089811713d13a064b5811d125939fe2918e3c8de31bc43d24e158a3a171a3d6c7e70f591db670a876c8fb31f6c3ec47118e2202923d0c7e70f4139f618583308eff0efc3bf876c9cf7096c1a94e799c5e0cba73bc30b065d39d606d87ca9ce7139c0614e6381b2398a738c30b1ce11d363f1874c8df71f4c37d4e71865e38241b14e6f8fd21db2736ce2f0d59370e0208dc29cd70c2c718ce310d591c0e3f287029c9b39341794e698092027a733c7e50e9d398602d8e609ccb1c2c3f187009cc7021c01f809e9cc3084c1244e5f80d200040a14e5d8e061d5e3f287568eb3023427080c28e371f4c38d470d8e361f4c38646e98dd21d623e5c0870f951c5e3f187169c9701a40528e4b0ded1ca63e487289cb706f40a14e5985c20d5a3a1c7e30e85395e10c82968f271f8c3c9419d811206723a4c0f502b11c7638e87c90e9139560a180691ca71c5c3f186f68e2b1f9438a4db7811a36da728c74b014a1ba438841a181120682727c213048d068607e81a09c9b02943aa8e4b8fc61c2a3e5c047013d1bbe37787ca949719545254e4981120682723c15306420d52722c4ff0c5e3782721c40b0ed7165c2a646f38de61daa704ce090ed9390611082230d3938fe27f85c49c7b150c71dc7a50d5e1bc637887de9c2701cc0c247ab83ca171a37ace130dea1db43d583630d2615ca71cc15306ad38de34f862d0d5538d60c781ac9c671e9418586f10ec20cc26facdf50ed938c61988e2f8fae1d763f3875c9c5b1f5c35746ed8fb21bb43c183be9c570b9c1df4e298a42150a713c6a5084a156a712c3170679388e37887bd0b8d388634983309c3f086c014477f8dea1dfa70ec7bd0de2386e3c283c09c33148c2b94e1783d60f0270ac6f51c271dfc1e04e1187820d2c707c77f0ecb1fa43b24e0d8f421f9c3dc4e0b83ce0f02701c37b1c051d7e3af83c10dda1e0a704c7e90eb5381e18483309c0b01e42404e0386323806098833c9bff16443604dfd82820d2a6fdc7310f471f6c3d14df981d20f6a392c6f10e491e7e3cf8df78fd21eaa6fac7e90fa937ce0c789969be31bb43b4834a8f531fa43d44def9bd21a726f6c7311bd71f6c3af4de9804600942fc4de7844e0b7c149455d8d4e05042ae4de585ba0a426f1c2db0525378635585c50a3b1f643ed87ba8a27144c057851c9bbf14842a04ddd86e20dd4045821905ba0a4a6edc33701f204d26cfc3ef1b3d376604684e907de12a26ebc37f067537560ba8dd381ea04d26e8cb7316e218a45b64dcf985611546134dcd85e61d0c3f187548eeb0df41ba439589de075c2b185c085eb0b2c17a83950eaa1f8c3ba4dcb8dae37261c086c09b8f02bc05f82009b8b15a46d74dc380be03840bd807a9b831f2438e4dbf888a36f6305869c9b770dec18c833a843b02d405d80288437086c10e869c9b73019427484429b6f13ac2544db581f614f26d9c595099936c634b85669b5f07342e046b98db61ae26d6c0e1039205e41004dab82ea36a607a81369b4f16542684209815202dc1024203841202ac1014da5817a08126d1c3cd1b43039c1824d9f811a13a425145d58baa174c3604d9b811a0fa46cd4d9d89c6019423383e7088936662718d9888df017c271846f088911d602f80e508ea01ea6cdc4bd09c2128a6ccc46f0a35365e10f82909b2b1a6c6c9c25306ad364628485110185363e35086ae9b1b04140cd4d8b8d461aba6c4c52f0a6200a26c3c31107120d826c2c21f05b609626c1c59d0a4a15c25b5c4fb09fe2daa231c42508c5) (q (ReplayFast.packedGroup 6 0x1bac3734873810e3e84413c08919bd204e434882710e61a8c188813f016602c404383b911420e247d6834b186a0d8c3b78766901f203c434813f010e02247cf88131f760e1c7d74fbd810e02246648c49035231e27ddc3110de71a8c1a586af0de61f827dcc26707b537c60c783631be21dc2407c0b1003a21a40ac813f016604243a48fb1070e0ee436b8fb9026221e43e38fa9101d3ee600e800f1e7604ea7dbc5ad0bb53ed628d84cc911f1d2400e80b102c221cc413888f11413ece29985889f633ebc43447c78d460c4419887c706953ebe045808919b6349c1af8d3c9f5b1a8c18883891c2121a643488168de31bc42a14fa586621d8c629c7e11b1521a643486d710d23e9462988391ec30e047b04fab8d7e0f6a7d4c0870112336c63581a519e53e963a4808701123e7a629c65d113530d60d181a5186922260d38c5290d32224434801d0162058405983b91f4a223a7d3c5330b6a162a7d2c0b1003a058405983b9014e3b3c1024fa198c2069c646488f810e3e847d18389111d3e8e63081a519d5223e767888f03ce33ca7d0c089199233540f383891d9e223a7cfcc9119b6069c63542ab8eba0aac19a4f9d844a089c34e4f9b8b3a1eb43dc85c69f3303ac28c4ed387ce3b4a7cbc0f30e193e5625284a91f2716447ab4f91825a0d0a7c7c0e71f1b072c0614f8b81ce07340614f8989e211227c3c2d3055a3e1610c82909a5f33bc6978d3b03960b5c1e583b89f07010c03d4f818c5218b45a94f7f886200a27bcc0611ef13df67b980c301120dd261bc4b1095a30da7bdcf1b1b153de6032856a9d0713c43654e69853a024c7348e829eef16b42b34f759d12024a7b9c08b05ba030a7b8c64d1bb11c3602c870c9edf01440144f6d8daa1b2a7b5c5f10d391d3e180838101360b02178c2c705e21d3c7414e5d812a39741794f69839e03f40b04e9589d23a527b3c1d106d60b741dc4f659bd61e0a7b1c399063e0dba20ec1fb0b2610727b0c2fd07b53d7e11b833a9ebb1b6c3604f5b8b261b027acc5930a993d5e2998584827b03dc0cc4139827a004409c4f558a5a390a7a9c52d0a993d4606f85189e9f1b6c35a4e9587de111220ec5e10bb60f6c74a83d48827104c00a841c9e9b163c296854e9e9712647724f4986320dd27a3c52d0aa53d160a9856c9e8714ac2a84f418dba175a79fc079030d3cf6295854e9e770dfc3604f39862e0cfa79bc37f06793cd63b88deb1cf93cce0a983549e630a2c3ba4f2f8b2212642c14f2d82a6159a795c07909053ca63dc87bb0f421f642a1868d0d5d3c9e0f585ca9e4b0cc434786ae9e471a0c2e54f2183ba176a78fc37d0d813c7635086af1e373a041e04f1985ca19e278bc11d03613c56737872c9e270a2c3264f1185160dba787c30b06c93c3617e83d29e17020403f8f0983ce06ba783ce850f5e3c163ec86ae9e07148c2bb4f01810e036c0614eff8d7e132277ec5910b113bee02580a09df3129c25483e91b4d3b160748ec49d1f3a3c0354e93839a03a47494ef78352024a77ac5ef0c9500e606584b500721f0a779c03f01413bc616c84e70cf13bbe04485b10b52030c776c01703353bae29985829dd3073c07e81988bbf15fc6c645d98bbe1aec2ec4ee782060c640cc4ee58a6616342d285829dc703dc770c1c703313b7e0cc819d020a160a751c5f71d453b7630a869c9c9f17e434e471d8b5a175a1f8c3f307e21a72123c3471c9e1c74123422d845a1d0438f43cd879e0f343604edb8a56153276cc5230ae13b5e18b833a9dab13bc2254ed388d21112768c06103aa030a767c6d50b5a1b3a766c1d702b13b2e33886ca9d93031c01680689d8f030428a4ec58b9e0812761c6d70d993b062cb86c09d7f0e740614e9585ae076474a4757841e1d5c1414ebd826e04f407c833a9d7717bc3284eb98a56390a75bc0f502c13a960ea80611d493ad61f584189d6713bc2214eb186160d82757c5970a9d3ab627184429d570aec36044c781be131c0504ea987ce105274fc027082d140e3c485029d2f008c11f47278d8e1b020c9c1450e4e064a732c6510bee08fa72dc21b047d394e27883e7088939461dc82e50d9536fe271844a8fd307543f3c0f502b11f96362864e8fc7012406d82bb013d1f6e01180ff067a08fa3e9c3e708310fb6074820087d70fb41f5869c8fa301a47298e5a8f9f1b4c35a47cd8daa16b436547c78eca1d6a3e2c0e90a291f0e03f8e648f7f016c3e847bd80ca36fa140c08305011ede0db8e9e8f3b019474b474b836e1d2a246c07f0f3901ae02b806a80d3015c034419181020642123c05b048d025603f80948507020c14141938102064a0cac0810329024e03f809288570214246405d80ba10aa216c05d0859051602c8144828f01640a3414980b205220a1c05902851e563ed87948ed31f6c3b447238fb61c8a397c7e70e5d1b8e3e986e28f131f8c72846df8fc61b7a3c3c7890f0d1d8e3c487628e6b1e2439a47b58f7e1ef23d8c7bf0f611e963df87a48e671efc39947978f9a1f1a3bec7cd0f2d1a563f4869489bf1fa426f45ed8efa17b23cdc77d0f6d1e463be87908dd71ed437547418f6a1d02370c7e50dc11cf63f2873c8d2b1f3c34a45ed8f8a17b2375c7c30bd9137e3cd84de80171bac00546e78dce002a372c6e500151b8e371800a8dc31b8400546df8dbe) (ReplayFast.packedGroup 6 0x2dd67d686b0962b2b6c60a4ae38b223cea56dc45708ba350256cc06500c22aee2958568955b017c60c487f8eba0cc243ec87d0caa21fa552c34719ed20864108fde9417018c03083af063e0d6a4fac3470fe9200640087f9084a1ff24d9c06300c20c5c1ab4957817602a428d495180c601841d283588f7f0b243df41bd837a06fc70849179c1e0f0248ac6970d3608a2489c29705260c7c3ccc37d06e100fe01f80d900f51e363c687988e530874222470789e21112371c5ef0ca515fe33685ef0c390a0626083e90945064637187510505001e2bf8e4880070d7c14e800303220004003891280071cac39487530e0e0a04001809292270b1c73448998a6a22061fb869c82eb05d40ad4193837a03cc0d18165032515be0f584b39e361ac2253c69f0d461a3436a856f1d9e1f342d6838705ca129c2598913069e220458a889b11322a945718af70cea19ac1db80c3162e195c576850f0bba07740fc89c3122e255a440c56f1d9e1a8c1d789b30ade1a8c34f8ecf0f9a129c2d684b312260d3c1d78abb0daa0b9444083b310fe2b6433a80c3155a0e1c34689151566143c2ee81dd03f2254448bc1150782150c3d18782922b1f3432b8ada9227165448983af15b6195c5594913962a2bb43358657162d12ce40c839f1549129e34f8917141615bc76787cd05ca1a7c48b89150d46129c56d83b712262fb433880c313ea2f341c385ad0daa1a3c346818f06c61dc43b987a30e661ec42bb848509662e945da8b7489671a7c34685930b2a2e5c2598b74922f15bc76786a30d3e1f342538adb076e27d41c3868f0d1a19d43358bcf141a063c1b187710ee61e8c39987b10aee245c2c9859517322ddc259c4b30a81245e2428ecf0f9a0b9448b8919018616b436a8ba516ee2ed628785dd1e0236ca5d2c4b71e4206ba253c35d0ade3b3c3e682e50b5a1b5434f86a3094e2b64440887f0cea195c5598595174a072c2ed4ba58b2a0ee40618aff83fa143c2ee44a7894e1654462c65716e1129e2b787cd0b5a1b5425384e70bad129e2b7834f1d9e0edc31c89f50f9a0b942d686d5094e23140078021010e195c46385d71f46133a462c6d50ade3b3c2d687cd05ca0edc57f85d70ade3b3c3e682e5118a030c2d686d516bf03a42ed48c58cae23125adc65716b5277e32b89de95ff175c2878f790185129e04684a9094e006c061850f0bba3c0477c49f586ba15bc2d6858d0a6627d47ab4adb95b219ac56d4a3589da190c1fb84a493eb16b4471cee90acd0d3e2d687cd1d9e1b5463e8fb71f7e175c3a4834f0a5615942a68edd1b3915be36a869f0d421a8c56188e111c62ecc2b78ba50b521b3c36583b5076e19d433580c3176a1634350865716be143c2eb456f8d3e1a845d986a315861a3c3468a35070e0ed41db83af0ade166c4fa8afe8adf238c47086d50d9619d42b749f593ea0d8c7eecfdd0ee528d6350869f1766238c47086d50d9e1b342d985b10cee15be33580c3176a195c5af850f176a15bc32c8a3501363be46d949f5831e27d27b1c3791ec53f867f08fe31256045c4f34fe3822604744b44fe1928e269c08a8a7c9fbf1fbc3fd811d0fe520867ef880b022e20827efc115022621427eec7b10ae53f6e1bc86c09fb31a7c3554fd78a561a727eac6dd1b9136fe23f8dbf0905331e346868f198d20661d288189fa714b42e785851dc63d327e8c1cb1ee53f3e24c84ce9f9b0c7409583409f9701e40c14e9d80223a727e4c08d01163aea7e3c83f010e022c17e8fc5846e0afa7e1c23706853f0608a8e2898af0a9462b4fb5816a029c04680871f693efe2958f769f7b31241508ccc9f7707ec1ed4fb18a1617827d3c079030921ce04680870042003c7d3483f90e620fa619cc7f18f206946194c318b1a30c27d7c18f19b53eb63eb875d1cf93ea608b8ee49f4f133c2668fa38a1610627d0c11d1dcb0cc4750c7630fc21aba732cf290b8d37f61848113066137c6295870e98fb164c79e4c4f8fae1d7473b486384fa218a618c08d011216a42c348638116218c61881a5034e31f2618c863010e022c61881a3189d337e291854292070234044858f12051a9e3538dfc99ab1d843d28e28998f150c1988c778ec61e9a61ac08701160b02481c52d0b1121a6043808b05851d9e481876690331b5c367476790321d9c434801d0162058405983b918691826304869c986b1f3c41880890f8e23cc0c78cd48ed30e0c3b449038dae1d9c35a891d111e1974422488f8702021c045882690e719744854863810e022c0448c47198e06a463b483784fa331a3b3c76710330e1c7d848138116021c35f88268ecf20b43b387491f51203e32d88c28f8f02340448fa68ecf203c3b38869102621e435f813f011a021c045886307960bf441b86510d320cf440c87c71f7a068c4444863803a1afc35d80b3011a021c007808b003e0b041ed88371d4219442f7869904b20cf4732826e906f20dc48c865d108120de32a86591085209e17e82c09027204c439481990c6197441b48138d7e1aec3a483d49013240c32a890a8ecf1d9c43c4769846e0b0a3b3c80f0d7e21a409f808701160c44351881310320d2c3b387690ede1e0c6c383bf05ce0a7c1608808902702c405983b910d200740b080a7011a021c61a88131dca08147d188269027223c4094c358d460c4409f8df09143))) (q (q (ReplayFast.packedGroup 6 0x368e6d18184a027172c28e86b0a0233c3c7048e76a01f1f7c3f087b50f0e40362e58687078d402e2128602a0130bf416250078a16175a802c11d1c7b1a8471e50038caa2eba800c50d081a13424fac9f51b153ffe184811d1f493ff60f38f7a9ff700bc4274ff98caa2faa7fbc2df1cae0b127fac1e512b53fce017881a915f00bc4574ff183ce06b27f7c6330c453fb603c817e85b73f94506421f843e0b6c14b4feb8caa2cda7f4c23905893f9e17f82c49fcb19545034fdf8caa2f5a7e9c6551725388671085429f9f1f643984eef952e195454c40038596000a3edc0f50fb531962768c649a2f074c7774b7789ea345a04ac03701291f8e22c87e28df71bec5bb4fb78b223f3a7c7c2d71f1d3bde36a8fb6806b00d477b458183a61602439c59510e505d60e481749c030dfc7004ec5839a3b12246c0c709193ade36b8eb69cd30c64734400783a6001a7dfc6d30d651b6636c86b49f5b074c2ef44c7808e131a6f3c6451bcd365e16d8d969f4722447cbc08101063c3a7cac4f31eeb0b7c0614f2185fa0f5a779c31f06a53b7631886b69d6f0e943664e6986f60dba6f1c69b06ad373e18c837b06e1368e0af8eb7030d35c627682df0c8e19e26b5c5b51ead35a636a86ce9acf013409d4d558c522c326a0cd571ac619046944d2f8c522f82462c8c51a5e196c5b74d2f97ce231632a88c4911319745cc41a9835222246654d258b26153a68cc62b0c5e2f9268bc457107517362e68dce9a1b1734617480194e22d0c08e89d48b9b17344004cf196aa3e045a74c1f805a307a003c105000d335e06c8ef2997f010407a8177026d32f629685849943074c09e4c9b8d3a0fac643c5f3005131d61f38eac98cb191c7ca4c4d843e378a60fc0c71eea01a260ac5f5092e192a556c21704b11ede14582bc8e7f012c04f47058e7e1c12386c5970aa51be629185408ddb1bb435845818b02066a211c1b701aa1c320d4c1a903463132210c3c1070e1b3a19cc3c70b961ed43c24247816e02a40ff402f848e017c017824302ce3062121c0611981015638d8144805f017c60c802f018e39a4229844d017602a464d851718d613146a3402f848e00bc0348c9b067201540308cc100be39a41238109089a01840c189570b9e3de46ae85590ff9015637b87170df2091c0178e6902121134031806100be01540be87eb084233cc6608d1b155a1edc0db80ef1aaa13641f282428843017c123810900c205f43f586f70e2e1be47348457005e018c02a8cf1197e34643db81b701de051421084230487090c3704bfb838615640a2424384861e2219cc3391cd12ab600d800d097a366c20acf4d0829050e0e1814291b30bbc1e3483b9076117422f8d769077359c2308d6a8dfb031c0e086fc904b164426647ed8b2e14ac2a947e388aa307a04ac2a50129169634d856c848f326c123844d00ca017c6488c191a9a31d419cc4531a8d0b260f385ca848f091c64d42b589ba01540e185590fda000606882c90f121c3437b800100d1091e22680bb0152146c5568065048e16942cd8f79089a018c030805f00aa006c0068c911a9a330468d8d3309ba114c65081c30ab20b240688d470d7a1fb42ed878904de1c043f18339082e31ac14c84ab09190abe32e883a848f32442d28d4119361af4173859b089a02ec05c80b7015201940318061104a146c2ed81dd079a368c0ff82af06fa0ad415c81631dc6236465e8d171a1a34946328cd70062083416680c70fa2091c1a28d2e91b3018c03084dd1982346c6358d2719b6070c2ac807f018e321a412c6bd0b363de422680bb017202a4032806100be005c0068c1517f6156428d85db1b4620941c1837d02763f4c771888d11b2063c5ff4d418b4a017c60c8c9b089a02ec05480650a363534650cc9b0b363de4030805f198215642ea81851a821ff264dc065155a35345d2c4571ab12dde6b4845f1af11bee22984591ae5173622b84591af916962d28ba5155a39a422b86fb1ab2113422b84530b9a1b5405c80a900c2017c00b800d0d822ddc0c28c9b060a0dfc09a4c9b802e00341c181348b9b32846b885cd1ad91bee5568e6908ae35645568e6908a6351c6998ba50df62dde2e78d5c8df72ab45bb8c9b098a0a6437d4c9b955a326c7768edc8673003400c8339047d3bb632e89069dbb113405d80a90a2e1bee2558c6b01a2018401680950e0a1bec6a080689cd301946a64e61859a3982724c66b1de935d6067802d0fa1328600d800d0a96165420a4b77889a2dda64fc2a51c99326e054800d013d32663518c939cda381a643c2cd1f2d31d600d800d0986152c20a4adb95b6351261ecea11cf92e965d288f493eb1f5c3ae8e06900335d42308d788b4b019464d8e49089a16944ab8457193d16962268e4908a6115c2d28ca1193e0194031806100be17342e78c99190e31d4640817f02d220045f6854f0d2e1a6c31286c919260d6c4fa4b77817602a428b45a5994231f42d28c9f00be018400d800d0b9e326463a8c8102fe10540b484c516ee30f463d81a50fdd392602f8bf8974b170c5d24c1f88a2307a708c6970ad11bf616886fc9b3b1d7419a4cf78b2e3cf25d2cba5089a02ec0548cf69a8333040b48cf299ef146c6ac4bed8036003420c4bcf82d231d25dac4990c952e9627f89068f7f08343df4b979c2a1ac25bbc0b71dd9) (ReplayFast.packedGroup 6 0x110a8bbc1e31bf51ace020807a8c6318c43594f5f87063d7a8bac6770d9945ce115827b057d45c636a8ecf0f9a3bdc1d483a709ce1afc06180eb07b545be08e8e7ca2db0e0c360516b82c245a618e833c9c5b1a84716516783960b942eb916581d239ca8b1ce3522c337b473e50b18d9a0b7c85883730206066a8afc1fd22ad3c6e78d86aca2bb0c2c772c1131dc912462488582a2b71b547ad4dfb8a4604542a18dfb1c69456616c8f8aa2af0ea41d380c2a0db01e40a9818297df41b45f7865b16f145566488c1902ce33028a9c64d1b2e18928a8c087011a133a613c089011a162237dc6fb1842309c617514f82aa15a48988566a29b05541ab514ba24634328a4c14b06ad42ae12990aaa28f2fe42c451458ece0612001c0cb0005450e34c8354a283092c114513f8a6a0fe2694c3171ed534466888c6d054234a2690c29b077d341e044808b06e9315e6908c571a0d2fe60468bf885a70b4c14845158156145289ecd0f18d60a94699513b839e056a89cc319067932060e780fd02b12fe61f48028979f2ff46408bcf17f10516077814497fb44e45fe816b195144e60b28167180d44de16e8296a26b0fd4251513386ae0d4c0ea815aa26313bc2224c2788a2309a897d1230d3944b61f39126a2570d5c894c1010d39449e18d831d0051448e1909122a24b075c0c25123864600a2890cd2d1aca0d7c670400180b6000288fc4f90b95447629b83230d39446e0a98358983f306460f8c6aa2331a6c1a951179a7a34cc1de8cf2a22b055c2b6511381f203ec34e511186460d4a54fc30b06122a7a887c0ff0ad13afe27c83ff1ad90e6e1cd8ebea21b003400d805f00ca106c23f4fa782a63e9a6dbcdb31df2123c6db4ecd8ad23b342b24aab955625740a08b2aa21708ac137510984960d5a883c3e7088d44162768e5ea20709dc7c18270a2031b7479d50ff8282330287ed0f50675402e1c38f7a964f148c2908b268cc7198c805471d8daa1c72858c3b121620dba87dc50f0a0e030a87cc69d190f17c464350cf8be6433a87bc4090aa543d611a823b005143ce12985f108661882878c5351ed543be0848e28a1ab01e423f50858b7a1b2a63bc6a32109151663b8544a12f43543ad4ef3863e425c7794e5f811a397a876c2ef218d290e52186550cb229127b2cf6506611c863ae8720a1d713cc36750e9885e0fe2873c5bd086a15aa820c5052081439631a8fbea1c718d435950e18b3a171a783c6a11e0d145605f8514a1bf13cc2e050dd8202057286dc0bf0a31436629a843107f1435e29a869ca1ab37dc2b950d383d6171a2aec5250b3a1572052c2ed05d20292868c5332155433e12686208f171b7c3c58402a19b10e430e50cb8ae643262cd86cea18f07ac1e34e3b8d4638ec37c50c582a60d6a861c3090d460d22860c7490acd42fe5e0852317192ef632a8bbca17b00bc3fc50bb80be061242fd0b306dd20ce419865d10bd42e61b88373011642ca85bc08901160dca85ac4f31b5d42ce192832700512a9e35186a1154d413e82784cea1630b7c36650af86de42b66f3869c94971b5c1cf86ce9493292432c8a4aa157188430f90a989e2110a853c6310d71429618f83af06e1428e18f83af06dd42863c083c69ea7163c7a94a4997de1974524509f97ce18bc5a84a4397ce19745214e2f9c5e0cd284ec1e70b8d286e50d8dfd1275426e2f9869ca133011c06e809ea12f31341b7505f863e417c07b8374a12b0dd41b882dd0525424e18f8fd69d03079c74050918d320dba847ce150d5d423602784169c371ccc70d47bf81aa1efa845c58f0a5a4226028804d0aa5421e18f8376a0b34164355508586121f24716508384a63bca840c1172051417e18f837520be066a529c69f14a538ae1c38e2a911328b44448659145941fe05e81fe9cf339e46c5507d811e06ca051c25306a5012602480a2a0f707ec2ed507986120cba440c3f5110141d627680c296df41d45b7507786f20c7c1cc837096df290c32f8b6ea0eb195c32c8a2aa0e70474814507180920282837c2e7057940a6663902887871cd43c381e706fa1dd41b78189070e3c241e1808f05ce0b02836c65716e50fde1fb85f8a0d704746638d9ca0d309e466b82c4a0cf0ebc3675065863e3daa831c3ef09d21292830c65713b1417e18f83ad06dd41761b781d1033539e61848e78a0b7195448444bd8b2e12f4270854d0a5e14b425450598fae1eb46c1505789c2146a82ace7d06620c24550505383ce41460f1897ca0130e048044aa38d621f5c3ae8e7d06620c245514d9d9b3a1aba717ce2f0d61413e25484e109a13fd67fa89caa09b079c496504b8b8e147628e86aa9d3702342a6854f07d23a6a7aec3811eb9412607b81349dc73b8c2ed4ff99ff22fa2823c1e7208b0e247bd48bd805e22f2821c3870691410628680c2a07f14d40144e8b9d161aba81ec1171cfd40ee1d786d0a0731b5c365503789da0b7c14b8027095140d632a8b9aa06714dc01450318d2e1592817c1a3078140b61aa902b839e03f40cd50298d5e38863eb875d0f423882813c0e90a35409673c86b08ebf1d7c70350238fb21ac2810c1891fe1407e0f381b29b3b36743eb501d80520c9c686c5370d3917362e68d0ca037381c80ccf65078d3a061e38e810d5940162909004a02f045473f4e3d8a4238f280ac6551621)) (q (ReplayFast.packedGroup 6 0x75c0ad4c9d85360bca64bc4eb2429310e0a7835498573cd48c14c219856308422b8d6c9857113c2298c2a987f0cec712804d026d2ab64b189d916c22d6458f917715d528462958566932b2ab413c477586fa1dd24c8c99105420a6c6214991987e0a74657493789ae140a499d12306a9247e48f8933132a045c4c8493382260454508491f926e247c08e8932987706a463f4c37986e325a61ccc39193a12d461d4c39897212b461c4d7580a2106a673c04702750b3e16785028eeb1dd40e8836e995707cc2ec47c5a26a128c91f869c8ba7174c3e24c8f83e6176a2bdc1d30af60672552ccab154a339a645c1030331321679d813898b343d419f416982d235d2611c457089e308a623c027083130ce0f38e3497eb094c13b48fd89fa172a3b4d1a917ea242c31488fc84fb362c6fa8d86812309f40484487810e022c3b44091811a021c0458089012231646238487031e2252463c1a91865203e40788c685e3323c6428c8b1912035c1785247811a021c2665245810e022c35e82c2a4870de468351a99f922022371c08d01161b8a606c6990c392fd68d489109077189c22c883a97e7022c044831f0ee92fc65f98c0d17e20a6c5fa4c0d853a0a846065087811602241d790869e9302340458650904f021c045883f0702209a786c3811e19303e129862118171a641a94919811602241be83729137022c044837b1e91210e421891904fa226a5f9cbf318160a9460752038bde480a920c5330b1548fe01380250651472e1bf8fcc9dfb009429c8efd2396160a91ec37d05620b5c1ba81d1018542e61be90b9050e217a85cc029032e42e291dc28b06fa032491cc2c301ba028291bc383046e0af291ac5b50d9548ce3198db8a46309840be4e899d121232917c0e11f0548b6249864aa4572a543148a98a3ab10d42b44215841a08541974e6d8d4639b483c44bf897e037c8ea4b41968204744e9522996d2196c5eb40d988fe120406c84c5898a3bea913c6871725487e90f8a82a44b07cc2d785daa4471a8c78d49ed8c5226224d5c9ed022e26aa910c629171d487e08e89ee81b3037c06c8480a43b07e42f0521b8bde193290cc5ef0cd61932837c3891b0e0efc13d906ea42f07642e0521587ea15f42545213a22600a2908c35306ae07548958fd702b5483e36b920d87020e94786520b875e420a904cefd1942160a903c5ef240d481621c9204a40f10e433592058c661872901c66b0c393a7e0098e9ea40319ac75b51ff81c208028fec1091e79452e8a58028a2b313cc8ac51fb8b7e1b3a8fcc4f309d63bd28fbc66b0c3d47d68918c9a9c7f14cc89a46638d9e166c71f462b8c56198a8f9c30d066147c629591ef82a615a26f0c6a10b3a37823c6c58d033510ae35f82c087c30f84215878d080547b62958f2ca3d731f42c991e9809e15322c0c28b06e60dbc34c81030b0219428b2c08b05be4592035c0c700d543ae8758678a3cf0b7c14b51e589c611223bfcd8707121dfa5afc6d722ae1b3a3a0c5970aa91c165af85d6812b00dc152870501291c263a08708a3c730640b48cc0a3c3008c09a51df8042105a8eecf3b0269476e7ce8290a3b307441b58edea3af3e746f251d589c2145a8e9c65d1451474605580bf0a2d473e0808160a38f00448e351cd86220d8a8e5c1d3033147260eb815e85e3083c14d82f0a38f009420b51c5804e009419483eaa387139428b513b856e0ac41144dd381fa44ea4e4c0411ba5256627483ef089524a64ac81eb03ce24a24acc95903ca2722303c6290c0d470602c805b069946fe01f826ea37b126477e51bb8b1a16a42c251b981ea05728dbc1d502bd46d608b887ea36737b471a51b18b1e35aa8b8c1fb0b5a45c42ec51af82a606128d6c1310685443e887869ca357014411f51a98c4e3efa8d3d1270052049c19e51a586f60d028d1c1091a4946862f8843f0c4136ae18b837f1dae389436b83a51c0201341aa8dab07a9467e0988550a33b1b2c2da919b89d6128a8ccc69b0acd465e2cb84d0a3270b9c13b518d83e20e8c1e8518786fe3b5a7a8c5370ad13b4e0288bf88c0312fc7a845fd8c0217f46a7470b840207fc2ca83cc89b3015c38543e58c263b4a02ec4d907ca0172885c2950522089c32550c9a31a1e0265ec58f1979388e173910a9abb07741e58bfda192171a408c8dd1022461c12148a999aa39f2443c387219121ae2cd85c6902323d405b80a91aba166c3e78811040e1ffc030805f17fa21ac5058859110e22a444e81eb1cfa388c3b048879b1e465c3ef87b521a6221a435c86b03d633ca408cd5d0b361f3c47a89510fea220c6c787df0f6a1eac4084d5da32635728cbc6a11879200e3f8865d100546562f78f12a32701940308d4d0ab233028c8c3892305463e03280610ad621c2302c2450c0946363b79182a317063c7425189823a381a8c3c1410ffd46161848ee4a3070c2c1b1518189ea11ea6b7c4531add38de70a8e36a2ff1a641ab517d86161a5289cc58f0d811bc637886aaa1e70c441c48348a14302841624f1186fa3c42803c595200d05160b28144a06f18cc87947b78c8e40da064c37d0f6d02560658094806b032401a441d86f644e20bac0f502e90d3e2c9834e837b06d40de41b78dba10720a2c1b70289406680c8e7c85570aa415590a085f30c0417c80c2a2f7164c2f051798be2) (ReplayFast.packedGroup 6 0xed42c184ed1dd2190c30a856ca5c345840634af78ec21c943da817308c2172a4ddc1eb03c626ea4e1c9c315ed2bd657a8eee9387270c08e8a6295eb270408e8af491c714cc2da88e2a5bf2bcc8c489bc8c2b185433c49fd93fa262296ec09d02694b6e0e8927493fb19544c349d384c6087c15f4981a09a2cc44fe81e312fd257e4c0895f03ce24ba4e3c927138e07ac4e952d98a66238a96bca350b054b5629985b51ad61b3c34e81d119154b4e4e5811d16494b465038a99172641cc5f54f578b6a3d5a967ca051dde2fa48398b909eaf14cc35f837d11c7238c7ab52cd94be2bcc4de907316254b2e34d92489d0716f474152c98d321a6c7ce821f23ce187a93fc3250d36019477e90b324fe1542656ccad0b1149fe193831f009e103c0228443017e05840c151f58206067a77ec129025e00a2611c14b23e903f619180fc88ab11546114495892a3bf22c0c37d0b0147de0fd8186a1a31a5c8684003837e000a02bc0eb00ad1e4e36e879291d3170c474423d870608f287bc59721ed27260bb89c8a3d717bc8fb406b805a01aa300c4e10c012bfe2ca8afe898b1b5493f41cf8a5647aa0d0c1cf0341037e06f84c4a1630ec4858512b864644aa868c53921a11f6e00887da9f6316547d8509b8642426a57fc6dd15fd400604c900098eb36e463a84cc9eeb192c32884f11ee926564ca82769df7036c77d4e1f809a387a963c1f107a1352e02583e90982105a64fc0cb193d30866108b15962a352a223c699088d413682681e503d62732826d04d12b90ce60f38338a58b165c78f52c387124ada960c5e90f152e8e0a08ba2a57f16446e5529b8dae4a6a95ec59b2095385670a8d8ea57718cc24152b9825e103c2a852b786221a9a95ac4070a994ace12782530cf14ac62ca8ea6a05b429418f83af20594abe1298358a55b045437852ab8b2a3c7a8a3c5930bad41ee1c491cd03463dea725cecf1a121f325fdc1151c791e4e2c9907a8ab30ed4366442d813636da122c69b063e0c840cc9146818f04740d64069882610640258db280af139c28d4009818e00b403486f70e2e1e4c03f8057038613745fd85591c9600240a4824508593b8618f81031dc14aa68d3812d1c494a9e24c86bb0ca2193c34b86c30b0548262dd92090b0e07443684f679ece482635d86ca9ecf161c2c18edf0d2e292c81d86d11ece194a620c5ef0be60a5a4c8c499241214ec09b804f008e3eda152c2a513223102860d0c10bb54a962b480f51d991c860a08720a5470a3c114433386160cca950c26f05c30b8412c529f831e078c1c48e351e2a473294ec3a516c54a6e89686ce9c1f383c1a45299873e44b45255297870e473294ac1f725114a4e761864d177f0e1c5df52918b6a14cc797528fa4b61a5c8de528d80b2015c0b8528b9816187a944c30307b54a1e0268274a50b148435086f0a50731542fc8de9002604d2940c52d093248242a9470b81ce1c2a93fc5b124fb19d43654f7f8ace15940aa8f7ea25b1b5c1ea83d322b21b3265bc065225932b60cc819f03a6160a152c08f132232b41528cb6a4f70fc422152798026008c09b507f815a41fa93bc04f1d693f6e36e8fdaa4eb39443674e8f89c2128a02ec4531d1e0172939c0a701620812938c24b1c7140fe07d903e9c2707dc709526d8b561764271856a98b3164c098854f0d3614bc2988c589a33011c0504721822605b43908e06888f0fc422342818ca20b0c276828099e333c468c926d24df18b45f1526d9a322faa935c0790c6609e2934c28b06fa0b0a933c78d1d4d03f61cc907701fa0d52932c38903c6488a912c52b0a5e42aa83ac383224e0d027f7c4110e193b5e1bf83429cf70dfc8c3804d1c49317e18b812d067d316e18b8f32979b14ac79e91f10a9a04bc094843f23e92f2e4748bb8977f09ec1b04bbd83c612ca474c6a111d21f345cf4bbb84a63fba5d1c6b102da1c943ef4ba18d7a1afc9124b658be210fc30e4ac7862e38e2476c383046e3b5a3dbc2bf058a1afc1be87b7099923a65638bbf11d223b45de4b6386fe0c5c8c38e7b07a52b2626884cd07d212a2477c3a51d9d23b647685950caa196c5b248ed8daa19d433b86a10d46195447788ed17462b242d68ecf076e1c140614ac791d21a7c5e58655177d23ae0578ecf076e16b440c85d921ce054c0ff48e98d421a7c351866b0ce619c44758bcd158e2eec4748ba10b5a1b5476783b70186316c32d8b630b2a175a62dc69f0a1e196c5b14bbf894e2efa62ac025002a04d253fc115022e26924d4ca7f022a045c4d44a7f93d6044c53f49a39346278c0898a789347045408b89a2853b023403182e320e90a6e14e8c5f18aa0a6c62d52638a16369a3aac65b1ba11c0634d835489f717bc31b42f38e021bdc3aa848d00d613ec1795261a3c633ca92fc59122d946d620587409c5b0c248da8e2ca4bb0a2c328525b8932194211ec23d02660d0292cc6bb24af13242678f8d81be027a691c0f70335342e26b81c50f1134261728f8c853b0a7469182a11a150a76152829d1a1149561bf8e24a4a7124c77a51a586324692928c60f0c6d39ce0758e72894b12a425285910b09493e14b87990525493630c869c8c2f185c34e524b8c8a1a72739c2d91ce549267ce8296a42b193490a512983aa05827b7c0ff22513cd602f80e3018537d61f58f6e995f)))) (q (q (q (ReplayFast.packedGroup 6 0xe0c01a812514a112268fa819d205602fc0e9911503a24b54222441fa24600a42fb8fd687fb195c53941ef801e477a086c8870ae500d601a8381021a078629f92d28247313c358410d83260e045928035821a042409286bf1e7a047455b810d021200d435f8f3d20da3f8a08fcb5b1731043635f81091e7a04344f341198f721e040f581191c2d043608b8035024a04244d8906d125500d601a811d1eae27e401a811d023e044435f81091e7a122c18586a90a46048c35890250fae1dbc3d08f970df204341fe81e114060e0c0f782c7a59e4b420f7c6bd0cd61b345df921a83c31ac43eb82990d3e1f2410888290dbe1cec11741238d7e042479e89b5021b0e0c40040358d7e042479e810d13a200d431789ea806b00d435887e10f0e1f7c3da87d70ede122c185902500761f547ab86bf02121c6c79e810d1046274440f89e302c60a640dd81e103da07bc1c3918306c20efc078820f058e048c389874d0dbe1e2431d84890b3e13dc20f84de83df1af433189ea83771ac43ef87b50d7a12cc08cc8870b8d043601a8f570d7e042479e86bd03ce043459f81190d6212cc3ef8387035f1ed45fe41198c5e2e0a086c48b006a079c08681190d7e042479e86bd0532063c38f838707160e340d781bb116222b4367859b09aa14a41e387371e1106ee0f3818f0e3e0e2c31781bb1cee1d843ae87330f6a1e04784911f078e032c72e41bb83ce063c38f838b070e0c2c35e81bb0d5e1a340f787b917f907be3b787ad06ca26742bb41bb83ce0c2c3eb87df0fc21cbc3b787b50f0e3c241b2911f078e083c04a41af83ce0c2c35890250fae1f84115872f0ede1e1c7848365078e023c97440358d7e042479e848b0e3a3d5c01a81af16fe063c4f241af8e3a064608e89fa806b1c7435f81090e363cf47ab81630916155c35e8035070e064408e89f70a461b3c2cd85730f5e1f6453141918916155c7ab871d0e36058c35f81091e7a2d0401a838b070e04941be86bd13ca2ad408c810d23f61b340ce819103ba0ef40a9911b2462334a01ac29923061c7c3b887730ede1f6439987b10f021abc1df868d179603542b985770376136c2d187b30f361c0c39c803503de3c5c5c3419185323d5c38e8b7f119a233c4f2818f0d7a1b3c2cd8529061606bc047863f078e1e043ae876f0f5a064231fc2e70d7a1b3c2cd871d13ca3d5c5bf818f06fa18fc78790110ee21dcc11587d90f620afc2b982df0a3e1a3492486ad0cd61a143168bda8c7f0b9c13d82bf045639dc3ad87631bee1f842b9868d0d5a1a145c5452986161cc43968deb1bee39bc0c8ce770ae615d41b285290c7e083c0c8499d8c7e1d5a39bc2e70b3627447ab8b3f031e0c2c04787370b921ee43ae876f1cee45cc1b247378d0e2d1226ac1e70f021e1439787ad0f6a3c242ba85c9019a135238fd0c907811c6e24582990e361c7c39b81eb133a295c259499d933a298e3588a5793aa26d63178a06933b0e341c581eb0fae1f7c3f0876f0e4a1ed43c38f97251a172c2e383c701ae135c3438e4c8e6f24ac38fc71b07021c74101848b024a3d5c1be86bd0226079c4b0871f0c5a38dc44384b28e3f25dc0c781e7129a261438f85ef13f91c7e88e819f19911c6e38e897d0e3a044c4fd448b82121afc79e848a8dd30df41c1871d14ba267452b81e714c6108e27f862f2025049621181250a7e122e1be86a907064b32211c6bf06fa049408484231e7a26e2211c6bf07020df41c181250846042438e86bd1e7a2bc40f383451b163dec3ef83870f6a47ec84e859b24e9108e08489b514aa047479e8ade824b0e0c1c081250846122c08e8a6c89170e044e544238702049408486bf1e7a2c920c9c6bf23f9049618886a30aae0a641c4871b1b163dec37987d70faa1f840b280ef028a1dbc3d687650f0e1c6438f8d87239a0d241df8e670e2a1ba404181a303260b3410980d508460a0c24585710caa148c64e8e7902491c6e2ab83890622362c7bd86f30fae1f840b281bb01de05143b787870e36361c8e683bf0e6e020c16381a303260354211859f03dd1c761be83810d7e1af438e8ef69f3f13b425149c594ca3e7c4e24ef78b5a1b3c77b81cb24e945960f183c08e3b4bbc5d081530d7e1af42d686cf0f9a1c7477b83b50e0a3de4796856b1b624594278875926094c1e0c78b85023a2a32974c27b25d14c163288d950cf1259e0c78966820f055408353038cb62baa980c5ad23313966006801700be396297dd11d1fae04d497d9122a5ff2c7c97ec65b166d38468988e10a5f70f9c8f852e1831e047497052f98cde3bd284bc18f212e39f27eec18f0a463f748e652f7813a103493152f59b3e44d42b449338166448c4994f9f823a2be254eca4d135a047454e4e598276060a60fc5ad1ca1268e7cf8c1e834f08cc11c80288007069c00149339cb224ca4b3c9a312ce04744a152f38a563d6226ac4bb09aa1f0a978c18f022645840d652ef87021afc35e85ad0e0a176c0ff8f25839647ea719c3c10f021e0c3ae87d91e492a0606d81fe935738cc66f494b929626ac08a81131501252e4b78931023a252a976c10920d94bae72090c4a5d30b9c15f52e787124732972c6bf0d7a16d46b586cf0c2a4b6a31dc63b05054b8e54789a703ce29b296ad24d06b54b3e32a92ce8c2b14cc35f86bd0b6a48d46b586cf25aa) (ReplayFast.packedGroup 6 0x1c7454981e709121bd2245c1d30339122635e83870d9a064e3358eee821b0e04002810516720414002837d021a2c4a08cc75d0231043624581930e3a00147ab8105006a04340f38489006a3d5c38e8005020a064c245810d045b4584619410d91ea23dc5e0818f096e2b3c086822c896f381c70492e68917064c38e80051eae041401a837d09162c2c5828af909761e0425b44bb8f42337a25bc1e706fa1af41e083870d9a2c6c33586551631122e35e8e7d0eb61d846fb8e6f0e6610840c78bc103ce122673e875d0f021d843da86bd20320f041c386cf17a2166c34385c88843460c7f88387178242fc86541938e3a00147ab8105006a0e0c1be86bf0d7a042408e82bb03ce064c4e293070e3e0e1c3668b9d0cd640d215dcf3d171908b673e87610e66414471a417387121db4973410d8d7e2f32082c6bd0c6100d60028edd141100160868173020a001401a822d16e906a629581a8845b18bc1c08b36841f0f9c7418444835315348f8822d23d9043635e8f57006a0414002820f035239f43ad8e6f1bee0c2c61e868d1796063c0868362835339f43ae87810ec21ed40d4420f820a00d40028e7d0ec61f840b989b50d6105ce0828005006a1c741c183810d7e1af40b9820f1cfa1d843da84210912122c15d8edb1e7a2b64207852b136220b425781351256008c0f5886b1efd12be56c8eb9080e103c094841f11890aee2958e7d0eba1e047f9881d135e12bc70b82bb124d12be40e8ff31cfa1d843da83870d9e166c61e85c70d3e271c5e689d6891739f43ae87810ec21ed435e81a983ce06a2244c105006a00141078e7d0ec21ccc0b98f57091630cc244448b806a041481489e689131af48148e7d0eba1e043b087b513c6079c7059019070e1b3c2cd85c90d0e2e0a107c173020a00d41c09029164a041401a80051cfa1d6c7378f5707020c2c1c186bf1db63cf456c84211552272c59688a701a6063c4ad8363070e083a210c30b1f49048656c8edb024247c4939846b235d0aee8f891ed035e15341f3909b226105ce0828005061600d438e8f570d7a27ec5a58bb9031e39f43ad87611bee39bc399836303620e1c367859b0ae615d429184b7170e3ae45b4400586fa1c7458382bb02e600d40028104859f3654387400586fa40a400289b8857705cc1be8105006a0e048148ade845b0f9c898417387020df40b98ae0835f14ac79e91f11dfa0f9c2a6417386fa1c7408280350d7e1af40b98815102e14ac0d789bb12463cf4094812f0a9a08b43eb875d06620c1c18490f9135a47b48f883eb2262107c118ceb9118908b640a88170d5e362c34f89ad179a26fa0d7ce33070e08b419881af0ec108b634786af035e1f7a0b9c105006a00160f38005028f0f1c74587810d1e21fa002c1e71c660e1c35e8147000a0cd41188760800b1a140f38e33059605cc357868f06621d8439987b5035a06cc785909d0b9606fc26b84bb193e001404a41738fae1f7c397875d0f6a06cc8f985cb097602520a3c1e71c660b2c1be82990d6238bc3eb87df0e5e1ed40d681b3213a172c0df80370196135c34384bb112e1f0a092d3031621041601a871d1eae0e0c1be83810d7e1af40928147020a297452a8a5b045a29642958f3d0a9a079c15d83c11ef61e1452687b502e647b215dc84d10920e1c1078a4d1b161f7c118c6cf0f6a05ca116c1e719be3ca484e87a70b361e1c21041058e3a0e0c0828a8e8377386c71a41059eae0e0c54486bd07020e0c01a8125028e06ec0f38104841f04bc29591f125f60f9c34c92eb1df906ee0c78e350e621cb439a87330f4639bc3e0878519be06a453385c70b3647b452792970d9d051e092871d1eae0e0c1c0803506fa1af40a3893f128625144a0818f03ce3fc439a87330f821e140d4c3c1070e1b3c0b9c59b2139051e092838307021c741be86bd028e297452a89bb02e61e0c3dd83c1110e1eaa0b9c37d0e3a0e0c0a3838114aa26ec7ab8a5b006a1f6439187a30d5e05b466f86e90d3e04fc52c8df114c1051e092871d1eae0e0c1c080350d7a051c5358a8703c6063c71a87310e5a1ccc3ec8df70f0a0f041e383870d9e166c2b9868d0d5a1a145484147824a00d40f280d31eae0e0c1c08a69037604940a383390d0a2a2a0a3c3831eae1a0c54540d383ca063c71a87310e5a1cd43ec87231bee39bc3e086af0d624a340b987ab0b961a34347868308c2034c2d0859f0aee0d8c1b28085095e0b3a090c52b1e7a3b6c95c840725f63bf489182231c7104161c1838114d900d626a81930e3a3d5c1c1803509160df41c084db020a048410184df024a259c66581e503ce2502092c383134d048626d812503ba0482092c4d506fa3d5c0828383006a122c0928cdb031e2a22082c19f020a00942444125806a0e0c38e8381133e26844d289b5037504861be8f5709aa14a40a98163006a0e0c26d81250aae04844d382990352068c15982bb194a334466680ef028e00ec107822c824313540a9810902fa0df47ab852902c60e0c0c98035091604942ab8299194e332407781470e321c5439e8121070e168c0c781a914f20aec08d823119c5168e01a83830702267c4d089b50965048665380ef19920424675835906be09746748ce3056600ec61d81208a5347d40ce81d11e65136e0c984db07063f8226fca7b14fe251226dd2ed09ab)) (q (ReplayFast.packedGroup 6 0x194031806100be1fac10387f5194e33bc6728c010d46362c1a3908f0fc213740e1878700020f124cfc8a3128607740f388af0fdd260e4028943017202dc030805f1b1e14843eb87a10a8604244c181dd02fa1fcc3fa841d19820ee44a249839b1e1f5c3d08ddf07f61f7c3da824700ca017c8c085ca900b018402f88050212060c4c1499d90fe423a4c1c32b0a7e2082068c0cf01a23a2a402d029100925ee0308e58900b24fc4a1832b0a7e018472c880492df018c02f897a9287018402f9261016e02a40b181fe9283018402f9154848f091c4ce48af80c242ea123c0b70152091c0ff488b8d360cf2123c0b7015208140308063048e0d641c381dd114624fc45e802f124e267a123c247115e077449f88bd005e228c4368209005e362c4b78f7b0fae3fec1c383890f42222c767841d21de22ca123c1dd005e091c43689831081091e12383fb00c601846f18f590411091e451893f117a00bc032806300c2250c1ac8387133a0774123894123e2267a4a0c01b001a2502123c2471339267e78e88b2933b018402f818524c242f24c1c109127e22f435188a300c6017c0988ffb12f70c24718901b0c4e464a4b7c6a30d5e1f5c3ae806300be0c241978e231d15250e0178943115e2b64459886d114602e405b806100be259c1c383b90486050485e8e03030606147fd810903ba1d7a4b3c061129333044a2cd3d00c60d1c68d49438036003429f89418832351a49fd0e5005e22da497c10919bd249e03080631bc601942d68f44924716b47bc48cf80ca018c466c5ef0cd61892458cbb50d2e3cba456c28f06e922662968d8c912f0de41cf90b7253121fe35086a310e121ae522865f16e121368ab929a88ab11546168d6f1aed19f6098867d1083017c03081828cfb04c476b8e010d3615442a785971c060c7433e8ed30e461a6434d8823918a207e325865105be476a344c2dd259511565bb8455185119f618d8e00857f0c8c79942558cfa1a2469c4223843e0af2110d09f17d1032e0658c6901ae3172065c0cb019a34c20b0c2210446094c23583e70442088c12a8443017e058407f91cf2499095623582610442088c1f3804504ca097402f8441057e207c03d80ab0fcd088e235804507ce441c2228561018202bc03d81531c820962110c46b008a0f9c12a8823220e111406082590442088c7eb8c469047208c235825504c201141f3826504ba017c30d8419057e02d406080af017e13bc220824d1b1249346c48efd24fe34940c0854f103a1d1c10242bf87ce106430d84430a56207c0948e4100522fe404580870ed21b8c15f829b1a822102411c46b008a0f9c03d80a7015e11142218619049a19fc40fc41919ee105a40ed03907710956235804504aa01ec022846b04960f9c1298729220e14dc8988f2c84ab0f9c235804500be029c0579123088a110c12a86190f71205e03f80851895205634e857d8afa13ac89a47c586fa0dba3e1cd890aa51ee686b914a8f6719545f447b19dfa15423d3c52516451e8e3b685c087eb02341fa92a88f371b548ba47898d3a14e629d85388ee71c3c29a90328a7314e401447719ac21a0469943f587ea34a23b6c6d50d991d364ef8a0c8e7f17840e685d68e7b1b546b491670bb51ce6721840b0a16401c2978ed508f513b692e84ed1e251cde125826e8427084c16682828e6b17dc144864c8e5b0df414582c08e470e0c7e1471d83360dda38dc08b1f290da60e8836919151c5605580bf0a351c4e381852b0ca23e7486c8efc8e0717d42fb8efc8deb4bd48cd81530bea226432683670f891ba662786aa8d1b0e7c1bc836e80b738446d8405980b2016c65a467f80be010490946638a66159a31fccf10c7718dc6af463180f218da2d1c9a9125e04744a445299afe19fc69a44db83aa056225dc6cd22b21b3a25bcc8b23ea02dc2c88495224d12be075851a884320641d2912c800f001c650857b0a9d0e36266873f09910bce5b9865f148d043635e866b22ea43ec08680c2857708ac73b4173851217dc8a0414980e609ba08cc3b522e904167ac85551e56031e2988134818b0c8c74c4035851217dc114402d800a12ec504871d000a3d5c25d84db020a00d41be802d16161afc0628b8d018e042415d40c79782063c47b84b71cfa2b3c3b087331c6a078c2578982818b2f040c786bd0a7e04748b7875b0ec237dc7378733084100b67ab84bb000a2f24016818f0b4500b6082802d023a136c0f380051eae12ec1be80c70e6237ac3d18cdf22de2c12016c4db03ce00147ab84bb020a0df408c8b8515f2063c26f837d1eae001425d896f0702136c57c81730a52054c1a281050e3a155c35e82990e3e3324652838d07163c9410280e101b603a40a480c505fe2ffc6248cd90e2e334c01682f282e705cc55e411989b600147ab84bb020a1afc2d181191e7a04245e4818f096e2b5a08cc5a309b61c740028f570976041401a838307021afc090811912f608b68fe822c82331af408981191cf9168e1be84bb000a2c4a257c52b03523cf4257854c824304840d445759c1e0f0226fc1130459136e1c0800509762ce226ac1e51bf5041608284bb8d7a1ad2244c18f02e5064e0c792e6821b026c35f8ac8820b00141c18a9a806b0e0c35e810d006a166c0c986ca806b0e0c002810506fa043453280351eae2a340c7838114de) (ReplayFast.packedGroup 6 0x1e7c2b8442180021082331c72304f2370c1ed462ba406367c724457da26a15f476545998e7a1f322a3cb3b0cb62d4a29dc28b212249721b5c51d06d646f228ec4990d92193a281cf2f0d2e1202261c109234912062c8849924b647642c344738b1a16a434b85830c86091a200c69d079b000475143c5800216a4618873d048d0d1e09380ba855f19ac8ca42478b523db2121c13f0cc502ee00090fc816f000411a90f50bea1e22054c3b100cb19cc36640638cd61b2a030c59109323cbc2c3853b0331017e2da8566805f38742e5401988121daa00bc0eb1d1900367b7815a80031f3c00040098bca18aa000c00100120bf400c880300c2017c9308019002e00340178001128204dc05b80a90a8e0802017ceed001a005c00c81350012000417e89410fe1006e1ef84008033091c47a801b121a006431380090002018402f82fd005e01943ef87b500c602ec0be4063821201943eb875d001a02a404f81630002018c030805f11a204c44a8887f055e090c1cf8d3d1a36306466086fd18d50abe73588328487219c7038848805f002400c826900020bf4123801b121a189c03287df0f6a1f5c3d0853f0002090c0848ed7005d090e71482af11c101960008951068d006e000806100be090c47a890d0032189c032806100360f14457856b03ba4af21e2c9b30d461a7c1e2887a80372b644bd401980120004032806100be006c00680190cfa06141e684190df622da1e6c00100ca017c240847f221a130c1e6401980120004031805f001a006417e823f04e90ad61bf86dd03f60f5205dc6d71ab900be00086d711ea357415a40098ebe24342818009002e003428e80bb026a2b644088593005e11cc2aa40bb8a3a140c0048001017602a4031805f001a00641378247047e0e0436b8ec10a311476281800d002e04ec030805f1cb2455441087f320521fea281c0090a0600041bf86dd0baa0f6a281c009121a23d43af862700020dfc27a89570e9614742e581dd09bb1b5c1ed400989ba1664000837f017602dc00d80090f06140c19e841d0d361a6477391bb0fd6128c41147eb80021f662ca91008f0700042a3c6dd0b263cea26ec599121a1374000806500be23d423d848107f6189c3a58547081619f4030805f0d561f7c3da89070ffe22fc8f188fc8a8f18cc313878311a2018402f86ab0fae1e842a3810922aa1ffa3a5c9b30e951e0e313806100be060c08488d10a8e1e943ef8fd911f11d7e031805f04ed1d2e351869f0c6621ea2ccc8590b321d2c000920f10e91d2e031805f001a006411f826e8b33243426e86a30b321f5c3ae8309065e08ac031805f04dd1666032805f0d5a189c24044dd89ba16643af88bd005f31f402f800123ee164c3c18001005e42f47fd88b30e962544436474b8d4200bc3a54783a20200023afc4dd0b32164c00086dd002e00342f081fb23b91d2e8c2881a8b33137456c859909ba0004032806100be006c0068841102245541bf833d0ff21a6c610854f0b2e105a2ccc8bd09ba0004031805f005e09bc1158599109e254473c886c8b3302dc054806100be04c410092610ff1140e0008017001a1b7409d813706fe3eea26ec8b700ca017c5f68c20822f045c61e43c5919e21f21a3c87f0d550ad6030805f002e003409d817d1021081e103834080130004031805f05fa0022123c00100c2017c121c1fb030908262cc86c0840f1a6c69241c38b1e3d1a0ddce4d0cbe140a06cc1ff0bc102e61c48d211b0d002611b826e8003250c3ff80d900ca02e4000800923e22372004c1c30002002402f8061030a21040848ad910fe0822004c84102622162000c0b9038600044658927001102e602f8061030a077442081091146070c05b8063056a02e4098880b0486081c42383591bc6282c1c3813d109246ec0dd8854840f0774451900b128902e60008851136621bc4b381dd048e228c05c80b7070e0ee4911837b0c4e081a15ac1c30d42017c030818510820424104c8a303ba018c030820906b20e1c1ab83c1060e3d92104c875114607744b741c3800224fc030805f11ae21040c2813103ba219410481c311060ad41c38948856b0424451893f0ebe220a0e1c82f0262219408480b700c601846f18a0b027a22748dd8e7d236623c2000c93f0002243206cc209115d00064028943114602dc0318061002e000447a80d90fe6070c1c383590fea0e243fb837b24ce373a0e1c8f50a7e02dc031806100be005c00689230ffa363c78e87d70fc21dbc3d08787026e1fbc20e87f703320efc71481a317fe4b9c667874b1949036600088f50a7e210408481c31c7a00264bd805f00c2061400483871ad20e1c45180b9015203644388389111a345c6e740d9870e3b3a004c1dd1286091c451806500c6018402f8347197634ec68a8c11056a189c06c848118c23b140048d3e856b0f043c187d905690d1e45181dd07821e0c3ec8247017202dc1dc837b040e189c15ac6ad244621fc2d6918e840f019402f85d50901070e29f89b312f5000640289430002070c0ee88af13661fca0e1c5c3016e02a40e1820719e5070e030806300020d641c388051146070c4d98f1d10a500062e1899f0002070c43f899d1286228c032806300c2017c1048ca719de339460082b51d15070e03280610ad621042cd81091cc900064cf89830b86228c4a180b70152))) (q (q (ReplayFast.packedGroup 6 0x2e4c3148b8f11da094c8f592ce938b274447689c493ab2f5c314831517a5274635488ed259e3bbc4e3d073140d271631386a925a218a418a89bf952a41cc50149b3883a0c646eb82350476199443e89bb10ea17bc0958127136526ee43e869c937314d443a49b583fa4a224d9c31906f2375c11d8ddd083a26be07b8136935b125c92c47718ee235624d2c52b0b26430463e49a183f60f424cfc5950bc126762c98fd493070bf48df90088cdf1b747dd466d8b2a45b22bfc66d0cde030a274c66d0afe13a477a46638cc63bd24bdc5b3191d25be28f91a292af063c783494983d64112390c1e50e4124fe36b83628a8f43ac36640f181e22d4a141d295109903c614180f10a8e474c441c5971b950a0e1418b1c8da748740614283910603c4369893f0505220e44180f105061b5449fc95716a50a0e1418b1c917714ac43a42838f9e0a0a446c7eb0a9d100e2c788e28507100c141888392922d4a3f7c88303511cf639e86ca850703c44b3834f15ce22ec4ea8b551692063c4468a710a8e0a0c3f7862719e2131449f47ef81e20d3c5a385250d4222ec2c986d50d5a1fbc3eb83870f5a15cc366859b0e79223644680f088072d4c201894993aa25245a586850d060ce2201c0f1069e100a4b3c5930daa14b47a691bb0b523b8a4b0c0b71de5255e2a392c523a525463428e8a928b00341ac440395ce2d545a98b1d13aa2d1c4b08d8f0d42078c4a287e11d161e1c17783c114520e24201494996aa2d4c58e89d516961ac40f3900e928b2d544ea8b4712c229c4350915c927f19ac49f49439fde00a24a0c2f705fe030a49fcc150886480a499c0ad1b49249e33586d0924702bc05f81fe897716f406142a1988a32c41508cb8896b1b5c1e584ba89630f3432944ad896a248c25884ad18c5248e6a184b918cd12d66348d53096a351248bc3030185243641f884e920f16f493e48fd8d9e42d436648f9a38a105a3cdc3b50f3523d61c481eb122e4ada478c4991c91238631b88dd84ea09c4071807a91af48fc93d48d18d2e4892467c2711e6a09d2389d279068115c63899077103203f42d9819a81e303c444b85709197437c36648558606215245fc1fd0bc11c4e2d48a4a8003000438947c380021f0a38dc0010e352136000884c8f1300043c44539800214e244bc001112d1cf6000873c8f7300043dc43f580020fd23d8c0010f611dce00087728e07000438141af800206ba20fc001083d22f60008e1e8977000425d410d800204320d3c001034d22e60008efc916f000449948b58002308a459c0011ee922be0008e4a848b000412248a380024a6a44ec001253122360008c58910700045e6487f800241d243ec001207d21ee0008c8690eb000487c475980021d62438c0011be921be0008e7290db00046844867800248f2432c0012171217e000912e90b3000480e485580023a42429c00116bd2146000885e85f3000417c484f8002455a424c00122bd211e0009170908300048d3483380022fe21cdc001073520be00091269043000487d481b8002448a408c0012081202e00090f4900b000485948038002326a400c0011d351ffe0008fd08ffb00047c547fb80023dca3fcc0011ef91fde0008f8e836f00040db47f580023c023f9c0011d25030e00080c28fe300046c84029800200a23f5c0011b111ebe70690e08f3f0ebc76745718ae22d0a3c7c1e711b115c63e785708b3300042d685988f0717d486b45718ae203c45aa8b53163a2d2c4ea907314e20dec18c91d30caa2d4414590a30786314c557466586323d7a2b8c5470ae216b43e680010b2a22ec39e45718ae219942a3859116aa2c745a38b4b13aa2d243a9c1e70d23438434887ba8ccb15c42ca85468ae3151c33280f116aa2d4c58e8b47169627542b886a103ce3c143dd90e123a619545a4916d16a20a2c95346918d423c12332c0f10ae20dec75346639b7218922b8cb55168e200471e40f196862d4c07885710a8e198c2c88f5d23a5198e5a991d301e2151c2c885710da62b9c92f86c114e2200497288a9168d161e76f85868ae303c45a985470b2215c46e591d28ae32d545a1857114e241cc4ea4571963a2d4c5aa8ae70ae22d2c3318aaf11da474a331c3891ef6079c4ea457181e2151c5a986d524be474a201c8ed155d0f862f7915281e31f3c078411ba3a62d4a078cb4301e2046c3138ae716922d4c1f08a7123a61b5c1c082fd07b6077497089d487c31b5c8e9836386fe0bf411b8662823703c42a38b4915ce2d545a9865523a60e0429188bb095610849588aaf13aa2d2c351818f0de21aac08d87d70f421eb437c8e191e06167c1f040f1968603c4141cb530caa2d42078c54716922b9c5aa8b53163a1fac55780f1169e474c1418627062b094c8f542839c92121429182830b3615c481187ae8507000433587351c92125c45d80631eda1b4435e8b4b070e15bc4b092a914e20c2c3cf86b081e32d245738b5316aa148c45c88b50c7212ac7c0869f0de21aac3eb865d0f421eb407886f90cca00f41f087830aed03c634f85230de21aac3eb87dd0ede1e843cb86f9007a0c5434885e90bce100c960878f01e21d4c1b1836507160a0a18ac7c90c060c5418983df0f151fbe185879f0d591fae5aa83110712362c3cfc7d70ede0d8c3c1c18f13a91d7e1bf84208e97395c16046fd8df2) (ReplayFast.packedGroup 6 0x29603680650002189c354834f062a28a4968406d80ca1aa406880a519e204340368629130a2e3c08a8c9105d204e20c5c1e312a104360528769000201943548cf102a601e48d781f921ce22ba068c6291406029631780f100ca000431384391d9e16b4818856b06a21882032c0010ed203445038baf00ca26240528b370ebe20642b88a990b3616a45888113178e149484b40a58002034436a8baf00ca26240868be30d42281c4828909068a1da46c78bfb03c61f5c3ea87e117263a2c3d687a90f0e164c1e083c50e7a0b2c5e3859b0a4a15cc2ad818f031610a458883971e3e1de40528a4480cb1aa40868cf101a2189c03c806525a20c5c0cc83eb0d190666313807913a227143b489e5033200a2346c3f108fd019606880010d52043467886d500f21da42c987390e7a37442d886570da62f9c1da80648333049c7e5410d81a22ebc50380010ed206644c4810d0dba13143cd875f074a206475b8a990b3616cc2d4866b0226030c5e381fd0a4a425c588831f0d1a0de44898c4d05f20f5a086c0d1175e06644c48a0700021da459b8d8f03c61f843c383c1070e1b542628d690d9a16cc2d4866b17ce195c5b88a43021a4ac212bc12b0051066600087690c4e06640fd8257098a0e9440c83d10b66245a0ccc0d1140e000431389f704a6482c4b08b1103322f1c0cf8fae833316342d490d11ad216141db819881a300043b4862901a2280c5d586a10eaa2614450875f0ae22a548ae8d54914318a40688bab0eaa261400086d50d42280c5998bfb03c62e3c745859305de0f145208bc311da228454a4755800218a40688bab14061d545c79005149d1d563548cf100f21b5439c8754949f2a54174c8ed05d103460008769098a1e6c06883a5103216cc0618a0b83fa0c0c1e840d18c4e0c540688a4f0c4e0c54000862f01e21e6c1298913098a23443b48a0b1dde0c5c1a98357226627ac6e980f517ea09d415b87f7118d282e3508a0a92271b5418f83af20ce0d6c2d98dd302b60ddc0118912941727f48ae8a0a949f18bc07889f780021e6c36a89f68da71b544bd87f10da529362c683c493ef1da43138253206e01e44b08bf504ea069c1828da1101614440c38f2b0bc2152c6b342578742095c4fb83d09497101c45c49f785ae0b6494549618646452239ec6d50e7922863148bab0d421aa46788627207a2e3c32d8dd10816142c7218479228e14bc76a46f78caa2e4208bc117207a2c0233bc6770cea030a2b1d08b1cb506fe01d8d8f0fae1e8435085210222377c32a87c907c6084445040d18caa2eb2036ceb90ea90006000806d17ae26fc3148bd30242158c06841218732420a068c62917a62cbc5478253206e27ec18f862706ae03444be820303c6044c63f80f513924a1c09a40d18ed2189c03c814b04ea069c0df406d80021da40368379084101b60008121140e482c5f1869f0d5233c459b81e700da080c679406d940e1134482890902c601e40f38e8b0d5e30643ef87e101a201b43da87870dee172c84e8e0b0596342a4abc3af12c240b2090c001024218a49058a0282430004314812111da158c1744121800218a409083991ec6420c32e865514820a2c6974121800218a44ab81210d5233c4314865d0caa196c5208d2f1ba20df414591b51eaa417a4abc6270caa1a0c342831506722cd22b0c5610d39158e6dd823b11da0dec18f87690c4e094c1ab87db017621ec1f88620800300042b188d19fca28122b1c56311a22f5c3148bd291a31aa42b18cf1000222d45148a4a916b195469745638002158c4fb8b1117ae2cdc0f38a29126e2a64525830b16a6231446888b5131123460898af7066122d62cb862711a2426c1298769035e255c24a88b92156154c7f78699116a0d5a525c937118a3ae47aa895693ef18bc4fb80f0945323b452149f7800240dc12987690c4e27dc4f58bf504ea290c17b82ff034e030c1db911093d727dc81b825300e201dc40d835306ae0ed476845638ac600044f54a0b8caa2c3a4fbc4370cea2eea4f2c7690c4e01e44e289e493d740dc12987690c4e1b5c1d288191d6e10848ba8c0f255e0d4c88c911109e61afc0eb83951036030c656900120c5158e12987690c4e0e9440c8421181e4abc88c85630d7e0e547748db90b1127964e8814b0051278e895913293ab384c06149d1849608d413a49c58476317a000c6a90c4e000418a8cf08f73206c3dc49bf969618bc5eb47538cba265a176cbd7037f197451d4121937e2e3a000c76913a206fc0008eb70cd6483c21086bf05da281c4358eb908164a044ab400193a206fc00086a90c4e277c3a98dd10cb6197c522400193a206fc00086a90c4e0c543a98754800306fc47689d10ed2189c5888a0715320c2c18a875317c61a7c7728989000214b47a68f5325721c0c203885e8003281c54c8b1106162f8c34f8ee51312275409091f120da367c2a58000837f1da40df8eb70ebe19ac90782ed126f281c5c99073153106fe4e8844d0c4e27144ef82ed148a197c0df42ed8c520ba632e8a40837f24244828b37140e2f8c52281e70d3e423c74586af05d20bb415487d70fbe1f8439787b50f0e3c242e583c1037e24da4efd1eb13af365c90c47538b2e3ae4205928113aa18a45998a0317861d4c5d549d5940e255e5888baf12ae2f1a4e8c62713a927164e286a90c4e)) (q (ReplayFast.packedGroup 6 0x2d043b48627118a290c2858f5f0e463cac702812d196d299636a82428a1316b4564850914c92d0616d8b41000a189c5a584838b262314285840b1eaa120c23c4b4b80022b543518b4b13fa2d3c7ef8bdc969f1abc3ef87250fae1cbc002844d03ca4a3459b81bb9e1606ea5a5c2c916820dfc5a4c6d716852d1e5218b4586fe08dc17e86651ebe4b2415e4b439d822312121c4c504852d065a082c906fe290c11b87232012011c75e4b41859200045218383046e2cfe4fe8b3705b6078c56a86a31646045459dcfd317312c8e3578e8b0fae0b9c397907d058911f623e8004868f0dec1a3841c963b07ec15a8b1b9b4607540c2447d918a142c23e4b1985921806002860108fb01e43b48627118a290c1c18f5f0e460c6c0968841086611f2300c0050c020b22582c4e509ce1b2a557c23b025a3b5a300c7690c4e23145218383046e19947af87230d361a6418d831d259204b401482c30866101430083f885930b247774a59940e18a45014511918a2abc52144839bb21322164c511000a296431382c90b26120c082840b11892bfe143822895f31b740fd8fb095ef2b545c989891c5a2eba288c2c70a2223142cb8a430d06372c5604a5994b2144600282c700022b82284c5090a222b22578c00115a90b261648a4295cf0e0417e866e9107279c71489ee859323141648883058d2b8654c8ad513ea231456fc10923692b660f285ca94b3195452c4a9389ca139c40e42c985922a4c00242c9858e231416484f515831a1432a8bd5166a0ce450242c989ea00040028eb915822cdc35787df0f6a2f5c1648a06959f231c495440d88721da431390d5219e10142068029029a1dca564cecf1e321f32288c51108723b3c2d687cd1d4a15aa561c6a10d462afa560c6a10d462b0a55ece430a5e36fa55ac18701ea0612557c40b0b2e390c8da8f550a5e14c496e904e9527142c4624a9180022ada163c6a9058d2a3620584d095171fac54381350052101c3e14a878a9e4ad445c4a7f83aa1b3a53dc5bf0d9529e6351869f15a129d673b90791541088e111827294c7004c11990a094b32e448398a0494a71a8c52945018d3e14024e8c36903a204f419e49bf881e101c417493f8a6a3b32482c69b063a3b32389c31b0e2510de21b85c0913b078c0d945018d421a8c5604005800a03c227bc58d14c50e3e4e882bc800b0014317926e836f036c160400581e2290c002838f0b2618bc00081b7166e0d8e5038ad51b161f5c3b7875d0daa45b478f8a991622415482281a3232106de0008ad5094e1da431383810dba06dc1b18a7515310e462d48390836f06dc4c4439186d235a21c7c62f00022b544df8a43113a2cdc14c89051212281c13fcd8b0fc21e1c3ef87b50d46382c0f3838f07223a2c2e5850109ee39320f6cd8b0fc21e1c3ea87650d460e2413e904521e60efc13f8e6103da373244ec62f0ed20e0449f889d162124fe317800115aa1a8c3138005127e1abc3ea87650fae1d7454c830905fa39dc1158a59131229d68c28a0694b31da4313827904e201bc120824d0fd60d241c3874707a205ec2a7483b807e09ca3f1c83b0fc6307422d8c24938f14ac2cb8019137722e479e49178d46461448b46f39d9e16b457f884e800b000400280f10c5e2ebc5c98ad50de62cdc6c587d70fc21dbc3d087871486271c54c8383046e41bc58884c31c511bce078862f0c4e290c49f89368487228c4268849251105c68b7811d19a90016078862f0002189c521800517262b543518a75046e1bcc49f8b371b161f5c3f0876f0f0e05c436a8243063246940848e7f178e14cc2c6925f14b21a72121cb3715aa41bc58841718c5e000456a8d8b0fbe1ed43928989172626fc86981eb0b36172c22d84611c7605c41218bc68de703c4317800115aa00143b489bb14e22c447af8b37140e0c44822838903ce1bcc5eb813f260129d64e38a9894e31b5c7869295120e213a537c6a306123ea2535c0ad04a2440a4ddc3191b76107411a823b024e21ec4dd4a69887e20ba533c25d06ad299649185d894c71a5c2d492d7048d298617f807304f129761db8c4294b7444c09b411f96b2196c08f46d38da616c439e4a59949e28d491a4a578a6e453a52ac5ad0bb9293e2da8eea9497197c53a4a2987320f424fbcf991bf214624f5c9230bb90e8e1d1814f06b127964ac84ca93a341c4160416b983232440b58cf2840b02bc05f820492a30edc2d986ce8cb3196452049178cae258a489cde92239135e7a68a4b1ea506ee35787e10f0e1f7c3da81eb0f56172c74583c109ae035c0e282cb037523ae04782c0917f2eac7148b8e8adb14ac2b648af997a13ac400417582ea0d62450d10b0c9d21b60fd917a900314b42c78589995a03dc2c447798fd61a722c1c6970b05076e0ab81da8eab14b434e4739881e014a346c1990051120e2078483008215522b8c3b501850eb602382c487570eac1d680c28ac700b4161455b8332200212bc13304ad13ce2cb83c50a9e153420488b8878b165c29787eb117210442aa43518be61a5c2f888b90a9d0ba6311861f09de45e20ccd1e90a9d0436768818481a314b42b140a58fe222fc061406d903213cc75b406593d609d2000c6a90ed20004032806d014a33c45f1869f140e0d3c76785ad0f9a29345c983b7076a2f1c3f890170bb223ac4c481f910d9) (ReplayFast.packedGroup 6 0x2f405f924f094a19e46a04165a1fe057c8dc81c902d5042e2858f590d7a3bfc64b91468063062c521800502ca18ec085823d0062195457040319fd608dc1c185010d561f743cb84c30fc21e1c3eb876f068210a4018906f1b76254a018cfcd02ba1aac3ef87250faa1d94961803112562e8c08491a5202900c60a0844d040e32cc0848ba302de078c0ef81e9006220ac26c44298bca199c21486028683113428086ab0fae1cbc1a089ef12e2236c5d386550375130e2f286690c090d062c98b30847b08f4288863a847b0e0c11b8fcd02ba08f45558b3f04062604654423d82ca18ec11b823d0706140400286ab0fc21e1c3ea87a90eca1f5c3978b3f13024114261834102120f041c38658868346941a08955112a17ac2ae89bf03862c0a32cc005174625544bf90211b9d130e002892d0986270211ec501000a1aac3eb872f13e625d446f8b2b177a49941c38afd1b9e39a418c91a503123614143823d0212095c7f88b53080e3d645d4410b82ca00145f0810b16961962085c5010d561f5408589f1150a27344b94b4b82ca2ccc00281650a021aac3ea876517c22d4411b8a03130a2d2c0f184c296a71fac143891491f71aa431f410b91f626140858a9496a319545d94b4b930a2eac9618b0c968f0af41628d85237d042e73c810b13e92d16101898119e527fe4958cf2939f273c0f589fe8c77059400286a90c752d06101892b1a092cfe1c1915a966327bc4b89265162a2bea261c4c31745180634d8600868f0c641a34a558daa29524d9c89b136525ee36a897a841f083c8834ad389d6485226bc90309ad21b636e886c8a770df429d4acd8dae4a7224ac5910929254636a8950902f020440b468986ce1a22551c52f21ed0a06140864c848b0c8c12249918b22264250dc317187d219e043886680bb02f48584033806601724e6c6a3230924662c8928090cb1af464246078d3e181a428c91910c91a9685b885080131a94004418b83162b52085c03b0eca0c248e0810a82cb06fc0b2813912f33f84648495d8c66357a495c92b20a63fd4597492b939624ac0f589fa82cb059452147a7943626620b2c00502ca1e9c1018cf30d621f543b2895d13fa3f7c0f28fe492bb41345d48acd16122cc4961897e8f4f00140b286b10fae1d7459f87a720aa27f40898fe48f4f00140df86b115461f543b287d70ede2b4c3d389cd12aa25744968979031e46424e6c11313e6273496189c0967f06fc7774aa3800a2a8c777416586fa2c840b286bb168505961018cf3167e32442a7853102ba33040b289fc967f06fc1018cf302123bbc4fa8acb155207ac4a64b2186fa456a58cc94d022626c258ac37d1d4d183613c860d04dd0b6e0278ebc843f46e40ae831d1e6d06fe2fd8a43070623b416d8665118a087c958829915fe06fc56a4aff8caa2c3c5028b3515a6411c5ea421f9ebe1c8c332823705fa3a1c10f868904de05ec1e84af784a20bdc1374adb8daa3b3c2d68c1f03aa466216dca430cca0b6a4e9c09b1fcd227600a809d009e413a401cc811b610b6e521823715ee18cc16d872305fa2274023804113a609ba16dca43118a0b6c40148ff8d3223fc4174803846e0e0c3918f5f06363af404e8297858a0b0c17b829685b7290c462848715ee18cc078823707063f342cb82db0a560d3c40187ed021204cc43d88bb0c02125421f83f9091e227417f82f704da12bc72f85bf0ada04fc00286b1162a1f7c4fe872502de114c56d489d846e3a1c10f8afe85b723142cb8a43090e23b411b8383000a4ac440187411ea61dac084852f209e023c35887d70e5e27f458c8b37113a0b6a58cc655175a2cd45878ad311ea2f5257fcf5f046e09bc01f807b1f8a02b49654af794862d1452188c515ee23b411b8383000a4ac41018d05167e19544c043918d360e448dd4af79486231443fc4870e463d7c099869b003220ba401c3831f9a1024208882f1006152443f4ac1887214ac7664a978cea2132537c69b0a6214bc405833e877b34141de8d64927f16f45a7477990f61de247fc43f0c4922d618b825306ae0554878880a908308ec02783428ff31a6c87b86008f4f1b5429685a923764b6c6b447458dae241c5a746f784ae202c1a146a786323ad493b823b23491a56012843f127d180618d82571fde20ba2f5cb3117524b0c58445298daa3bda1d8c3b307621fe2293c7a71641120e417884088fb0dfc34d85310a5e02ea206c40f080e095c3f58d24869b10e429592a51e850b4617e827885933b0c2de884e84ab0954294422395ee2a620f6c24d15fd06fe5f38bd7166e07b45884005800a088c000818b8caa2b4a085c10b05a1001616488b5000a088c3138683168e2b02002c627000a120c1a6818b04461bdc45a82230c52001432a8a97120223fc1848e7913ea23140df840d17590d360c5847d04450b463b281410d4e0d3410682d104921d1437085eb0a4e1a5223ec65513fa3bbc5378b908317062c45a86010316088c37b82230caa2f545028987022a07947948f22831722d4111847d0d46189c32a8a05130e062c5a38b34916b22d4111c00115aa2d2c5a08b1905922d04002807914b22d2c5eb86a30c4e088c59b81e71d160b9c13c82371485088e1648b41000a01e431382229083210401180ba969f1b5c141422386fe290c332823705fa088a5a5c2c9000a))))) (q (q (q (ReplayFast.packedGroup 6 0x90c27842218442357a0c1d16b03051e9e36b8dab0d032c6c1ea44f18d0213c2353c337024e0872121c243000a1a9c6af445d9ae630bc37d845d23ca35f23afc025002a04da3a8cebd0685080605680bd04011ace58d83d08d4f1a04121468991360c643c446818d5206fc31b463b86fe18ea10fc37f043e0c5c288462385f6096c061843d0c4619a602b85cc8ccf138c257465990de3ab4312463d86fe061c6d183db066e0fd475a92588c77038c26e421d87e2087493d446184ee0b841e944558fc6115222dd2a107a50c46188863b08c2116c609463b983611746a4460d9f0601ec09983428c0b1b744da45ff8b2e0dfc23e876b0a9e102409586010175095612a8d811a6e1a046be45eb8d320fe22ecc6990be217cc2d1c2570679090e12186550b4512ee25d8d468b471f3c4c7891d176e1d7c10f90ff15b9090e2d1837f0cde0ad416b86dd03f636ac1d48b1d1f8e090c79a85b10bb23bc481c45e594122c4c56b8fdd179116b636e86b48b471f3c1bf86d7112e149c6ac85a3169a280447b8b0b17be2dac45189d119b62b8c0c78bc08b472fac27f80f08a4f1b5c582852689f313e45bd4527895e409c1ed40e981d21462288c33b067a01346d442d985b219e2284cd511a3a17fc6b144f1966a3d3c5f444d982f63ee225dcc1908a63532188cd5b182e117c6a242db85b60d0a111c73f1501015603c850b00a9084e50381df831e2f1a0decf6b10f6217a032c2530c6601920ddce75013e143c2f0418d85c61b3202acf2b08f618cc4ac84c88063062c52188c5037600c41c192b0806306ec14c81df0062058c25d84d90446281435180050d5a1f843c387d50eca1f5c3d0876f09e22e24584831107124b9c6c390f306960f040de818d0426068c3a88e2900a913c600281e724460e2458744d98cca06ee0ef8eef061223143518005166a38c40dd8a05023a2e420ddc6a3000a1ab43ea87650fae1dbc77783091c620424736822b140a13646928741082206ec83d8b0e83771a6c1be8d070375136635180050d5a1f7c3da8bd503ce3a042e5868717cd017e299805e89871a1c2e544bb83be2cd21b1c52b0ed5077e52181df1fd623142ca865506c5077e0ef8feb1486199432a8fe51fbe10a68238b1084ff479c34486cc83bf077c521827f1fd63bbc2c986a3000a1ab43ea87650fae1d741848e6d1c0e10a411581091a4a155432a88c5101218f420881bb04fa2c42103c37d1a0e081c45c427f94863bbc3518feb000a1ab43eb875d1c0e04243ea87650612470414c872f118a46d407886551fbe09fc7f244a587124b9c0d192228853381c4b78c7684ff3c2c13f43fd87221a721a0c95908f50b565938526850f29b411ec9cb23122c92111c1310e45081e192828706ea1dd4691410b8daa102c0858ec083771fac34d8b53050e090482187c4822b10fc7664031831600c400286a303761aac3eb87e10eba1e1c103823d07fa3bbc0df81150f9a2b242d686d509ce248c2ee859516dd04561a080050d461aac3f087870fae1e844c082d50446147c2a1811511b224ec9568998822b263408a8a0c868314ac1a78223800a1a8c35587e10f0e1f7c3da8981208a0f041c3834111b2088c4cc842914790d065ee8341141a10a684e83191cd2166c34e8de70da10ff63d38e0707fa236408489e918fa260211ec207037600c40168429037e08dc11e84a50976248c56444bb8f9a2b242d686d509ce17742ca88c4894b26048228b0f000a1a8c35587e10f0e46941e383c105ce0e1c1628dcf008e26ba11ec031069e06ec1038031005a10a411b823d1302080c0df8aff000a1a8c35587e10f0e1aa41e083871b9e39a46408d85154a08c431b423d93021a8c1a0823d141910a601881bb000a1a8c35587d70eba3bbc703810913d231f45a243fd931a37f45064341931a2c5c4a48bdc85ab25ac5178b9921da2e22111ca2312aa43b4584420783762cd20e4c5a3135225b20ddca43044608dc0df81c90a7e00c400286a9037603c431b8b411d9e1f3436a85ad159202bc05f84e709e239448d286a70d6611520ddc223037e3fac018844d13fa06ec10385088377362c3ef87250fae1cbc351892b251a195450381bb17ad088e0e4853f03bf195449b41c9839222240e481df000a088c11b83830d4625a44f3926503c62bcc11ed1a502122c8a111c1c91649081e05a8ac88393077c52186a30062001435587e10f0e3fac0e4834f037e1aa431b8237070624ac1e382e71d0e0b146c2883a83d32414218882e83bf290c00286a30d561f5c3ae81df14fa3f8470341df8062001435186ab0fc21e1c3eb875d1fd607240ef8eef0a5600b400286a920f2381c115810913a62a8c7f78c7d00f6080c4958cf5078e3b0431b82e7248a2bdc15e860d1f3a216492441df87fa245c83041c9846200c20b7c5bf097504062298c1a806304045d68101130e00c4080816f037e001428086ab17221f5c3d08fc1140905be0808eef006205bc55c9081129d05be00281010d621f5c3ae8eef006227a4703416b9b0a09ba080c16b037e040447d416b806219541114165a0fe1fd20afcad502bb197450c41018202062a0a0c2d504b1040680181010caa2622080cfeb000a25740a0800502ba0404661415da1fe05940af91b7039209b488b410182ba057c7b491b7239203fc01180250202) (q (ReplayFast.packedGroup 6 0x19f448241158a26045422380f1082618dc18844d98c6e09e2223cfc7022a144c02b837f088e0d0c19e823b082603c4417843f1841111e7e3851300ae111c0268337046a21f443a81270a4e1362223c27904de184c128c4130735045602b837f0cfa04541a1823504a2111a26dcdc709b909461bf834304763f1c19e882f087e0c7433e825104be2d9445186c909b615b2128c37f067a19f4451882f063a136c12841158cfa176c18d833704de0454304c2e10402096208ac5db02663f1c417812b00ae14ac33e81148bb704ac0998fc70cfa015c1bf833b117608d4223c637088d17564208cb68b5b1d248b48158873b0e7463845a38bc2176c07591c28a4f36f495244fd8b9a3aa418840039a6e33846968d651946000c63944e38bde12e226cc513099b104c12a44b99a1a26e401444b1987230dc64a445d8bde3f5a227c0bf0fcd0b46012841884a323fc21f86c90ad908865ab8b3d09fa2d3210ec7eb0aa1015e02b867d06fe0874306830301c2137210ec22100ae0dfc12882d1043a210422e91cb1bae36ec13c8fc7063632dc41780f105a60bec1818409089d11767e3825106fe015c10e82350962117413b884105a2088433e847d05be17d4566844714d612e418c86171de912e67c286508963210404683e905bd117644b80570442094410e82fb06063f1c1bf823510820b7c1f38409004a03c47c3844f8b9a4744258443d8b9a03c210ec25105a2088402b837f043a461c6eb834304f209d47e3869b063603c409982fb06060b7c12c843d1b72127424b851708a9111e13b8461132a0b8436e8200887b17bc1fc924d0baa0c648ed865285a308dc16842518442015c1bf825110823d3c27d843d2396375c6dd8fc70d360c6c2ff88330c6e208c17e8ef50c2209ba21ec057044209447a784fb06fe210411b82351f8e0b7c23e83e9087a107440f443d86fe0944420805704423d3c7e3823505be0fa423e8637066e182477a439d88ae31ba128c22100ae1f3c10e8dd71f8e1a6c07886370bfe3d642898c211b72138a10ec05706fe08dc11d82351f8e0b7c23e802504a217fc7ac83370a26087444a439b984203c2100c20107a10b7e41785a284ab0c440784251911615420c1c597099d015e02b837f03060d0c6eb86990442370c31d8fc7063619fc128849d1099094612881831bae1a641108dbb0d36207a128c37f03060d0c02b8dc305fa13720c1c05706fe099c0c1922f09b9060e02b82371cc608840c1811a843f023424b848283070dfc133866f1e9e09ac0c18cf118e6087c28984131afa35cc25c844f1af23e2412a8b70843f09ac7a7818319e20dfc133866f00e608dc11a804303e2087c20c83e9004a17d4266845d0d761d1c16e829109b2107210fcd7d1ae6132c2278db91af107c628d80b509ce3054241418386fe099c337826b00e608dc11a825d00863f1c24181830a26104c0f88db9111107c62f78621087a07c496388b283e30e6c46d41838bde125c60a92f90ca215fc148839d258d015e02b818306fe07c410f91870e2609e42d68636843f060c110823b046a08dc10f82510235087e209841907d2305401285f50ca20b7c10f4251844207c422382511841111e6dc8f89088e192a128c1f123ca12ea0f8c057030608841bf81f11b760d0c13c826f1d7a184c308804720120f820f8c183044208ec11a823704a207c408d42518bde10641f48651004a4be410fc291026e10720f8c1f10476060c11085ef00ae087c6108db909c609dc1288a5b22a9138e3078ef484a3308412f861b04aa26220f8c37f03e21f6430284130a2e138c25d80f083e30dfc2934057830608841bf82fd05f607c48c3871305b6375c6dd83430d320b4c75e801504a2015c12c82751e9e18da1fac90d0ce20ea42d8881c80af3f1c17d830301e21bec610826300ae19643ec91d084a336e4854865283e307c431f826904b647ac11040578e2a015c3ac8ef483e309a435c4183955e060c8c38fc71bae20bc18d822106fe0fd413c826f0b5a1acc0fb81f104a218da2d6c6db214e116a1facaaf0306461c7e38dd7105e0c6c18e86991b76088417e82fb05a611742d6827504b203c458e83f5184236e430d86528b5b088455781831bae1a6418e831b1b760bf4169845d230e3f1c4178f4f01e218dc58e83f5184236e4307865288bb20cc3284183955e08841bf818308ba09dc2d686b31f8e07dc0f88483004a09444ca8d8505c61f8a128c57f04a23bd424e80c28b5b1ae45fa863c88bb060c557822106fe16b43d381fb03e23f1c24183f501e20c0c2e68623220e33c422e463d99e2357a258c51709ce1d6405a84b08b5b08dc08d82210b5a0dfc55781831f8e120c1fa90a70622441c2e643f58a26015c60a4183846e08d4557822106fe09a47a784fb0c6e18f41fa81f703e2060c3538fc7090615fc60a841311290fd61bf83d10d66217c1fa88db9bca194231ec37f04d219bc7a78637046e08d455782210a261c5431e8fc903ee120c2bf8c14912b308408d48899ab235342278d4690f72dac5bd8b9d1d7e2f7a437cd4d174a306242fca290d65216624e864a90770b7c14847a786fe1e9a3f1c64d0c9e02341e647c5809e10622eac61b1f110fb62ea83ec8937126c2c544f19bae0c6c22d41839c4a060a121cb9b07fe2de2110c24309e21ae411044f18776) (ReplayFast.packedGroup 6 0x82620489ad1d810456308864c813f1b5c94e80431f8e027c08a8079108e2c7208ac37f1f8e027c3028a65112e082411d8115101608d4206882f067a228c4268a5b074e0ea42d884db1bd1082608a889706fe3f1c04f860514ca1b5c1a18dd70d320c6c426867f08b60bf416983ca822b0dfc7e3809f0c0a009c0128015081a04dc39184e71485027e08a8897155e0dfc7e3848300861b5c94a867d04ee08dc04f8209080a228c42683a707522a4c24784ca841319f444b86d706fe4a545578483004e082429c837f114621344e8849a84ef1b5c1bf80431bae1a6c34c88a3109a2744217849b04ee082224dc5b909350b7e4fb843c822b045411b8a431f8e1b5c1bf82df155e4a5424184e78bea2134225c67110b1111e250880086d3112c23d42df86fe3f1c08a88971146274411b82351bca0da41bf8fc71146045411b8235112e379411d82df0bea111a26ec6712109136e338881c89b317945ca436986d24a3c15ac2b50cba24e45108a2d146e28ec26a8996856b136415a833689b324f44cd8a25146228fc26a8a38899b1a641fc882e89730b7c0f4878288fb10cc3198c0c888f0fe417d440d8086164c206847d0a9905d60ba83d0887b11e4135847a883318d435c43f9892e19421faceb905f50f565c98cdf178d0da608a823705f721ac32e865b14550a46523865d17d504561bf8fc707aa010c03b811509b6213213bc405091e0fe208acdbb1bae0c6c17d82fd05220dfc1a186991f8e0f5433f804300e201dc34d8ebd137e228c1d4884d06d210bc13b88af07f2441408a43d58086375c8c3831b07aa09e413786330c110f566eb82fb06fe3f1c6dd831b05fa0a44181884d079709dc52143378cba262215ac65d140e2f5c5888b9309aa2f1a13bc6990ce240e42758652822b13ac81c405788da2412021c043022a015c1bf8605048619f433781fb04ce098413682fb0686375c65f8fc7233249b42d788ce84873e0c03d80410685010e021811506fe0bf413b872280870454121825d04ce010c41f8e6300ae0dfc13582b5083a0cf434d8699105e468419b8d990baa3a542658822866f13746d68568856b0454121826706fe09de6e184dc84a30fc42b44243822a0dfc1a18dc309ba20fc6eb811506fe0d0c020805701c601ec0bb893f2331085e72985cc822b090c8c38057062e0454128827706ae085c1bf92550cde39ec12982b514360ade0128a56856b4bcc0958abb07d61ca213bc37f00ae19bc8c3831702aa144429592f3043621c43ec81ee84a3090c08a86dd04a20f2c5b142518486045436e805706fe3d6c8d78317230e0dfc288825b06ad090e12182370486045436e805706fe20fc128866f07b607d42d68277067a1a6c18e831b0ad21b7402b86d906fe202c21f82b484ef0454128883f048601341bf866f0dba0f6c0fa85ad00ae1b6411a887d04ee0ad631b846084a320fc1288057022a0dfc19e860505f6090c18e880b056a0f2c13482b70fb20cda15bc0f118fa0c44209859514a90ad634d86dd06fe0ad41ea81f5018616b421d856884a3090c41f8115056e0f2c12883f50fb2104a1fac11500ae090c1bf82690c0a1f640788311066f145c27387cc856f09a417d837f022a181402686dd00ae0ad41ea874903ea030c2d589a5026e009420c80f10ad61e741884243822a015c15b82fd04850ade7e38dd70d360dfc1a186dd07b610f43a4827784ee15a2121c11504860adc52142518dba17fc12842b786fe36ec17d860507e909462c985a284870bec1bf8343213236ec6eb831b05a604543028fc70d321a6c36e805707aa1d240fa8569018611043ce8e9508761754383865309962dba08acf4f0229046e7e484e2822b2b34121811b022a094415b8e9506fe136411b8235047618dc3e9925908c10ade08a8251066e090c02b837f087e0adc1a1833d063a202a19bc08b010e20fc2158fb4856f015c121825104ef0adc0268337046a12e4305861904ed0ade13c861304dd0946121811b022a0dfc33384cd04a20d0c19e82b7063a175426583ef1015094608a811b0486199c266844704a113360078087011a1f4c26542519d2a0bec17e909904a208ec3e984cb0e2a1e72223c24300ae1104257824300ae110408d837f05f60c0c17e80f101864264223833b24ee09a4188444780ae26cc08a80f104860dfc34d86990baa476c26583110c1e3dc42c885b725b110f61bf84f084873f1c121863e84a3111c26c424380ae0dfc12182350476094419e869b063a1d147664251866e21f443a81272549090e02b837f1bae1a6c18e8ecd127e159208dc1151f8e17fa08acf4f022a046c18b805707e239ec8c3837f11da08d41218729226214dc3ed8566823704541218637022a23b428985cd0235090e1bf9187062e015c12988b5158e0d5c288845d037e244208acf4f0a26045417d8243087a094411d826909fa03c2227c44f0acd10f608a8fc7087a0dfc266823504760b7c1f382690a260952266c243022a111e17d82518c6e094221ec2430a2618dc21e42519bae09d418d825884873f1c08a851300ae0dfc128843f088e13341bf80571f8e10fc22382fb13660bf428982690c1649446eb841301e21a6c8ed864d037e418c43d8d7f1ada34ac6bd86410485111e2ec8fd7063a0c6c37b4251888e144c128444786fe3f1c02b85d91fae))) (q (q (ReplayFast.packedGroup 6 0xc495889d3090e1aa431b826d04e21d4416d8991013a0ad40b7856700ae1f9c3f4837109a10ad610181dfa37249840ef4271826e21fc00b4257826e005c1c1823706761a6c39188ed058a2d1c0a881d5013a11dc3b58ebc83e700a443e80f50acd077e495895304ae256a0eac01711da08dc1388d85246d054600b88ed046e05ac91b4137891e005c1c1823706761a64391809f11da00c4243813703aa04b4241844b128216fc0a8919883ab027c00b88ed046e123c17b813707060cec18d82591b760f2c00b8383046e0cec18d8723013e23b401884870d5204cc25c88e0826f005c04f88ed006208dc1c18723091e0bfc68c82c304f60b9c084833b0d320c1c34d8dbb090e04dc09681310906112c4a081d5056a077a0eac4a103a9077e28086ab0fae1e843b784f107a904de04f81f3002e23b4018823707061c8c24782ff1a320b0c13d833b063a0c6c34c83071b76121c29c8141008219fc09b84470a021abc3eb876f16822964219836509e2077a29cc48f04da027c0f980170e4623b48dc839184060d06930833c83e7005c24782ff070608dc19d831b0d321c8c04f88ed0062121c1a0812d0906112c4a085b303e635a41c8814100f2145c655439184da2c6a1a0c017013e23b41c1915b046e0cec1c88dbb0681123e00b88ed070608dc162848f246d1476338864a89e34c0c32d92ff06c20e245584481a476011c9344473a4123d9a13ac27517ad0f2e02f834086e31aec8fd4341867a29e41e5865b15590ad63548dd1086612043bf865b15e109d60f289ce83ab16242dd86bb0d9e27442c541498292030a0dfc3b5049e0d4a017c357197e09ba00bc02f062e005c0ea8253037e17bc34e921102623f2453741d59486005c35482fb0b2e075413a84f083ab005c17d8597005e0c5c3548133025604c40ea915104eb102c31f41d5879a1a74908824b0fd502de48185e4802f02dc0178317002e094c1ab81bf0cd60d4c0ea85ef0c4a15840064017813e00bc05b837100021aa417d85ad0d621f5c23982b512a221cc2ca834104763ce42db804f008e010431b84d104ea09e4283801688e70bec5218209081b080c4ff437186f640b48528197143502de01789c5016e10740938dbb06f6226c18b895686830bec3d087ad06e219745c98bc704260d021b8ca2d146e265c37c818f07f63c0c242925686833c0c37c848507f6495a0a5cf8d099102de0178317016e094c0df8e3906dd02de01780b7029625440ce85ad19b6084c32e8608829702dc01780010d621f843c3809f0bfe16b40a58c5b070e0f0417681e7048f1d4c503414b8fae1eb4176814b0cba2f1c503918b175d052e51b8997231628ca05bca43005e0004358809f138a0c5c123834105f617fc24c859105da0dc419f8235081a02dc34b8c26816f126411a840d138a0c5c05b85390296450c79791d70a390dc63ef87b50fae1e840848589117e220c28f869f03ce150c74592270b950d064e283170c2a1e0c3e38482848f0c5c4a885a9048e30c4239858d0b0e1e246b88235228100be017837105f50a7e1a084c8805f027c018802f053e19ac2f78f6d0eda275c3e685b30c3e18941dc86331b720b7475d429f813e00bc01882fb041217fc2d68a790d5e1f5c3f0876f0f0e057c13e838925ce0efc14f86099be628da017c609013e00c433585ef005e275c30f86270d621f5c3b7864d04f617fc2d68d8702bd182604f8031005e1822305cad50c522b42304c5ad14f21abc3eb87e10bfe1dbc3c382ed02be0e246c39045077e079c14f89968b5b288432e8b1080bf16d4471805f0d7629fc93a4481966e18a459944339aaa2c421b8c09f00620dec958802e86df19ac77a85ad24660f8212bd045129a26c455b9177158908262d48473090235a20aec5f50cd60fc4312825f0c3900be18c889b06f600bc1c38371083a03dc05d8dbb0476027c18c841d02120dec1c3837103120824701815d0bfe2b545eb8a071b163f3c7f8415d86321e0c21982570fae362c0ae42578e5e1e8432e88831fe228ea104c31906f60e1c1b8841d06de0a3c4d782fb06f6226c099820904ad00be04f8609005e0c6444d83470f06380c6dd823b083a0dec084860b15aa2f5c7fe8a068c170bec10f8e490a021abc3eb87e10f421e1c32e88830782079c51d4433954e2cdc5948b250a421bc431386290c5e2ccc0788433240500be19b892b05da15bc7bd802f0d062b52304c09f0bff289c32e8b368bd7262c56b8b1311ea2ec2113c5db044e0a4e84a82931a4517961e687548bb70dd42d58d228bb3102c8cb4293817a0a4c2d545d5948219745f145b7809e011c93141ed8be607b22d7cbcf067916b62f7864d1b2e187a2d5c36f03a20dd22d1ce951ca6192a152c3830589059e152816717e115ae18c889b0bde08dc0648f1305160bfc3ba857e8a4f032414843ff90f60ffc6b6439d873a2fda278d15109e114463af87c481b31cfc06c44fda24a368a278ca6f0aa50c1682b84ce84ef426418280eb09a1090e0a088dd04ee090a273c69b0bd5136e0728518893748e415e43ff87fe2e52247ccd702d510be11d8f90828309e40a08274881b194441d864a87ff0ffc5b9422196d608821e5cbc71726405c5034337866e24e21bfcbeb0687196c5b9433d92c6196c4c442d391fe09945b24277815a0962071c0e30589) (ReplayFast.packedGroup 6 0x92c95142b59d02079c261411f823e3bbc16182b50e990c6666d8d27072634f2179c52b1e7a066417942f798fa073c29582f398aa453c09a42e1873244da16dd111195e0d62169c5b510310a9634c83a5037e151a05dc2a501750b3600b82818502292c50a42c3823a331c71086aa856b195432d89dc854b197432d8a16852704742a291888503196c32e8a0e84ef1b740fd807904e2368c34086bf12f509c641f884684af09b4039890d07a1090e49a8113141d00de01b8c19045e1c24246423b9d123b2211bc537221d08d691d804b24d1089e1668756843f025469940eb81d6287c32d8a24815702ac86d41ff85120a020f8c3eb026507b640884d083bf1afc35e8704834b007c01085f8817b02f41db854683433a54383864e82bb36340abd02b0acd05462f78662826f1dd40cd41338436393a096c6730ce2030a095c66b00c61b348fc921682371b2c86686cd0c3a076421b40eb8cbe197457640cd8dae0e9c8ba40bb943a197c559409f8dae19ac72480630d9a13ac1d485c080cb01946e5409197b228240f38b3880cb15e481c405788f211fc27084da805f142c7474017802e015c01788ed1dba0a42017c0571dba019402b802f0632033404890f106f616d404f83751ad649046328f930d76467204fc0cd012200bc18c85330d3a16d4401406580ae00bc0668091002e019404f802f06320dec02b90f1019a226c0ef85ef222602ea066c057005e0c641bd889b0cca0d1c2178dbb083a009c2f8815d0d120a4a048c0570122005c017809f8ad63fe2048c0171492005c02b80910bde19ac5da82f28123019402b802f0632005c048875f1b6a1a742f78ff88123005c02b802f11360dec18c8065026604ac3bc823503da176c1478a4880cb1074017c0571dba0334048811b00ca1f1c017406581220c5c02b825306ae068408d80cd02ae2b1c4768017013e00bc045808d014e20c4422889f1156201c4798ebb03fe078c0c78837123500be02b8317013e094c1ab90f102aa2b1c4768017116a02ec35e86bf025a094c017835702ae06fc4838065018614446d080eb04ee2954121412d826622ea08dc09f00ae0334048831704a60d5c0ab8ac711da005c79c8235047622d408d80a71062211444f891b03fe218a048c057019a04dc04885330f8e16d40a8812d024e159453488748123005c0a8809104e23fe409b8f5f00ae0e0c066812d0cd63f247248483043e0fa421f847d05a6144c1cd4091826e054409680cd00ae005c04f87cd1d9e2b6c36a81f10cd6307c7af90f101222e842414151802e1c8c1484137826e033404f805e826f005c04f813702a1033602b8edd00ae033400b81a5070610bc1bf8ff9043e39220d2c01714920dbc02b40cd80ae005c06688ed062e094c0d240cd826e005c04f80cc834b278c2f78a4883271b54335921b00c61db414281a4831b012c14b4137802e04dc36a866d052105062f78063102a392202bc7cf00ad03ce4108db280af015c332827080af089c00b809f04e223b41c187230212121c9588057085e120c24a8b39162628245e48bd903263c54619405784e20e0c11392b104ae03cc7af831b0e4608dc476875105b6027402082c3028218dc02b84cb09a235c40c640f3880603ca12bc09f044e121c1c1823711da005c15282b5085e120c24a8bc91762095c2ce8bd8854b027c47682a485af1654439859884af2ce412b84d883272c4c56b819317910ad609891b50b2e0cfc34d87f91a4a3ed20edc0c302de0edc0ed418da4f2027c35d86bf031a29ec366875107720b5c020826e854b005c0664271802e0a420f8c5950a5107a612e835881e71c8c0848f5f070608dc4768017013e1f3c8d6813301e607a40f8426580ee03b212ccbb11c522e5212bcb1307122b5a121c41301e2144c1ff4091923620c444f88451192024447942278f9e04da0f8c317063618dc12141df844e3f5c93c829283ab14dc6f7418d84b20b840c64151967224ac0a841a58b660ee20bdce9f07d617e20a8cbc914122c4c2448ad6819b033459c4137802e0dfa079c831100e227c44288ab253e23ca066c5eb17b1024e326864f0bea128a02cc19d03a2074c3674017813e005c4768237070600c42438059055e19ac2f7921b1c921cd4142833b0e46024c4e992b1182a2ed42498601018620bc33f809d009e04b41528203019a03cc86681de81e703c428d8310819b392424985ef0cd618cc131851b0cc6134435d8a7a8127005c1c1823706761a6c04f88ed0062016433582af090e03348f584e90c5641a417f8e8d0b76249c36589d10125033600b809f11da00c402c8e490bde19ac1578633019a098c312866300be367a066c017046e027c476803100b2121c31980f107060cec391866b1c9217bc16284bf1a96011c41783ef0c4a099461040938d76161202cc017013e23b40188487070608dc14c86a9026e274c9588dbb06761c8c18d8257025a120c10f84cd096e0f746c281510562205c0ea814100f205ec0bb8cf103e201646898d051a3e33846398cc51afa083401b80cd034a024c0798e5483ab18dc20284e708da132a0a8c2570d52054431881d484af005c1c1823706760c6c34c8723026e027c4768031090e095c1388141008219fc2668ebd092e1024158818284e3005c12b82f7026e0e0c11b833b0d361c8c6dd809f11da)) (q (ReplayFast.packedGroup 6 0x1fcc3fa91ff019630848d584e70e020d5477082450056013c1788167123e3fbc1214167868a2fc462b82a102ce1f447de42438a06090c4c945038cb62912273cdd309ce056c94791c686bf008c008823e85e332346448c7906be0bc2280c5951042026c2ee8db31b4e166c24283fb0df90e3e4fc8bc920e62a220dbc1b7071d084e1098b1089f3086c25c44f7a3e210c445c41078646041a278c591093232b2231c3fb08c504562f78d97022913b66f681b289d73e6c74243e18cd60f82199c38108410c161828512857b13ac199822b058a0af4047827b03663c5475844eb8eb61d8473787331d6206cc13d88ea89d30c8c8a6426581360992273c00d1bd2056a170cc551545086616082c504320b82270c06d0b8220620b9c32102e5127624e840721d10e3605784930a0e0e3226fc6970d36278a26dceaf082e154226cc32301ea364a266c31f1e21130e6dc8c75099d12fe2fa805a844308845ef84f916ad12e67ce849a896f0c7c1d78f1082e708cc0b9414b8b2e052c0c142a58dba23bc1d2806d12a2282c15280c2894f0e94036895110aa26820d1c1a31d09128624988a0893f18dc22a449186ae03d4899448f864249c21b4c0af0a1a0da218dc31f063512262968489091e419484d88b8891f14b42448fef063e06f2083c537020d123629a802880df094c8d088dd103645340d3405380de014a172c1531b2a3dda060c0c105ca110c31244898a5a125484d88b91285014e04e812f0822014a243c0230642092c89940c79c86031c8da44838fd62a1a23fc6d5133d07fe2fb81fe88fb15fc9294473892e00a211dc23b18d5107e60d823b18d9104e2dc849087fb3054326828f00510f162f183b883a30e0417e8c3503a10ee6096922c8763165c1e28a8686d70df41459269013a026c1e58087100a1a942d583b1025a124c327433ba4d211cc04e8804823719ac2f7811a863b0e7c1c943158dba1374379416b80f20bf41c082bd24d605aa13fc49924ba14ec34b836a845b013474b813483bf09fc27e41d18dae13745a74065802e231406e8a7303be00044ec81d116d2019458f81e7045a2d743508d8f1d021f7c3da85cb0d0e2dc2116c0dd14e6077c4ec81d116d2019458f907316b20c745b0852b14e627640f388c305f604dc575916309be04244b18f431e7a47bc8f686bb0af60f9c74183b9018a1114207841e83bf077c06e8065163e27640e88b6915621a8c0f38e8b0d0a2dc20efc0dd00ca2c7c4ec81d116d22ac4351803120e62d640f38e6d24463a041c48aeb026e0a9c51541d1802e037453981d1118a037400086d513b2230c18a822d069e0ff48ad82fb16ba2d841be86a10a4a2bac356818f03be1f5a116c2c316b1074606e806513b229cc5588031045a2d748028b5903a203740328b1f13b229cc0188ab1045a2d748028b590676189c35489670c56374219dd15b0d461b543568c990fae04243b78d251e9a1a5c2be865105f62dc413d837d1b0e4c0a116c6a9045a104c6e88c98845b042408e8c7d16b1037600b822d0cb6019406e8b37118a0c7c00082fb01920cec7884429870e1bb2107d2bd0d950376107865b045a037400083eb140e2ebc35086ad0fae1d743d68937162239f4084922923163d345e340dd845a10a406e88c48853196c1168b11041e231400089370daa456c253890b175e0ff4356831504262f1c3eb852503bf1eb42b9859b03bd08b600b847d00ca00c432f865b0cae083c23f81d1158608b435787d70fc21d743b7878715aa0fac7038b11071240bc973422d9586269c4d889ef137a363c61e827d1cf21f5401d8765044f089c879420f802e231423e83eb090611fc295865b0852281c18e82fb026e48a44858b11178e084c0f3822d09be458c38f86bb131204241c386cd00b247c47a1866b018a083c20783e7083d10a650382fb026e48a42148ad489070d3c23fc65b126d11f603292fc88f31b5418a447784a617e218ac951025a1b2c36685b10ae10546335831504a618cc0a8422d97ae08b45e341d1826e0bea06ec31f05f649a491d8f311e22032406e801103a2066c3c684ed0b4e127c2c144739e2238ac06443fd8a5a13dc1fe445b8c660c520c9c2af03250ffe70a8f7b07f3166c1c3892682832504064406588b60fe436b801705f6231472482fd019219ac0318065233648fc0a043f988b60fe417d838107fd0fe61fc845ba41e0bea1fcc2fb05fa29e400b86af0fae1d741fc83eb118a0cf432d80c913b2457457543ff8dae4a541ff43b98cd6018c77a83b90d99112e04f88c4888f16e424f8472886f000430542a5874a20642178eb70ce6093c1528944885f094c9579111195d10768148a90882719ac3e6427f80f209fa1ffc2fd070240245318cd708b50fe64c48a07153237f456a43eb9532196c539427f81ca145a112c22504fd0f7634b8ad287ab1afc43243cb8bea0fe200cc52f00310ee627586f4820b164c08243b7870229c21cdc0171cb50dae1b5850281bb037443343998cb62db21c9c5810d9d0e0e335876c86f742045ac4235930e42045c84137851648ec11a8481002200540e1837b0d3204dc798437ba4ba13b42514375940e41cc5c94371a47e22021a3c5bd12810cfe1da824f22350cee1c382e70dd90c762c784030b6a293c8498a3520750bde29587b08353164c0d482f68637) (ReplayFast.packedGroup 6 0x8c00e84f304890e2631b807908f50dee05780b50ce20b220b2c92302c9068e0d190e086c3000435640fb81f61552130cf3d03c31aec35a41c784c207820b2c1c702c90d2e3509058863714bc24e43158bde12fa189c59507190bae2fb831a856b164420940a58dba02920ddc0470375041600b810483db45440f642518a6a0942154c34f05ad0a1e08e8523031e425c4438c2a84931aec3f7423583ce3c6a117c6e9160d08561618b8684230eac266420f84a6260a104c3af063e42bc2ef90a483fb48fc3c141f5845601920f0ccff19f6114c6044191855606ca06ec4ab01b903be7db852d038603bc8de415180321a320a2c1fd03ea033426280c2828710e47a88ac0827f46e486e870c8073063c84e81e71e123c0c2cf85a107820f1c1c582a9007104462db91b481df011c824403d875e0c7c38e400b81de00f4005801714a240a4087c11d1361002e005920f028900f60a2800b070203bc46a8421156d002e005801714fa034c0a280ef041e00045be86a10caa2e4425b8af3061638c435689e70fbe1ed459288d5007a0ad45c3403d821212dc4a8820908f2067404d81f9118d002e0778017041e00040c8800b03c229b2005c017243e034c0a280ef002e083c0058eef096e297c42e80010d421ab43ef87b50a42058c35489a7007a4274547847912a21b5410480ad03f214041c7403d934e043c42b885b0caa3bbc00086a10d5a1f5c3d08ddf007a1f543d487ad0a421aa432d859b0222050c09f8a9500c623c436a838f23162a3a09fc65b027e0f7c212878a827f1a8400086ad0fae1f2418387d50f521f743cb855f0c0e180c09f82410cf610a41ad4143807a0f8c37086e70f161bac38c84250285044677783130f9217a40a88a948017034c0a280ef002e083c00086a10d5a1f5c3d08ddf007a1f543d4852102c6195432d9005022228144158829096e08bc374917d04220f8c00586e50f1617b46e084251c4e050e0a1855e841f294455b8abf200a26c20c8d029042903be00b8345032200c435181450d5e1f5c3ae876f0f420a1c07789a714fa2a0c714907b041e0df4145836b079608d47bd838704721a9211ac37d25624b8a077c6a30d5e1f843c38345006205144fa8e7904560dac117838901de0efa107ca5f045e41520c8c14507021a8c06986a90caa005c57382fd186a064411a82490dae3c3494a8f61109e0ea40ee82eb1dde11f433884ed041d0bae83986911c2a2e445c0859b0ce222c2124c0d3028a005c1c082fd186a08d44d389e711a21b5c2908f0d252a31dc42783a9078906465478b87032227d211acb7d150641cc4f7422f95e604744de4215a50a2a0a0a2c65d132e197400b8a1320e628b2069c2150cba005c50983eb1dde29f406984b7055e09fc5298a891fc239fa069c017042a297c1f58a7d1dde251c32e8a13134e034c0a28bfb22ee2a0c9488a8881a7005c4d38fe110ba29f44a386d7070237fc5448e7f01a61a845478315150508561178249046a0bac10a84b706d608ac73c894d21022ada11ac65504690bae1958fe113ea10745ba42498cba0cdc8408a2c845f196c1bd833c842b254c8408af2828b29b4592908112b503be342867b05d6195432d865d068a1a8c1849223192600c4356803b0fae1f743ea87570eba1dbc3cb876506c2430c1a591c1042a03bc117873b0e2e1d0c0a28249084e1b7c460883d06d62242213c4270bce180a257ce3f095d140e0138015047d13b69158a9a8397072c8ff42c9859240e2273cd1b0bfa142220ac3e9082a367a25ac017026912be6cf856488c727b44c540fb827204d407d854c80d71e4437f806a87a713fc231421984320f4a13ac27512bd121e3fd871b0f45117e15581b308b31cc43998deb0f0a0a9c19a4311822637f40f284ec842f085c188445791b2284a228c01323c1112667e8c0708ae34020a4c8550291098e014881b221102c61d280b082b7231c41640b18dba112478688ef0162268425380170112007c045800f010e02343b48651047e302c13191211a2220e2058c0170196022c00e808d0162056c8a1865088930de418f9243084110be2178eae854f0a9c1e34443822607948b1442f8a621a5c3a0841107f90f7626289510f36030a01ac5930daa102c721850b133e042c8da86c124c61a6c2eb873f0b6e3bfc1c280db1d560acc3f583dd053a00d20a1c0ef0285106606d9070881b2cdc50381e717ad0f564cb8a3b03ce289a0c6c05103190986130845108be301218ec6d706390bc6798869924b90b6e46b844285a3142c54642a1805a12bc162426199f21164601424580220b420ebc0ad1d8d05a620680cb83ae04e406581d702d201c4648920f074a206424382db1cc6247c130823f2279075e065816900e210841d284870d7e2a2c0eb832301ea0d520ebc071111a092c26f854e82d3032c210816907aa25e20b4c3a510320b6c21086bf090e01b49078419068a091418184b510aa098c0e981d70e020d541918a8b081e154c3e582a10002330c67a8c1b19ba05a463642a1a41e0a42122c3a510320b6c127920f08421afc03683d1039a1fcc3fa8a8d05f5090e35d8faa82cf01941bf40cb854a3adc1d2881900da03c416d842f0892032c13182610cd1032e44b920f074a206416d8d97049e10bc036844908421afc24380f1054a0eec1e88daf039a)))) (q (q (q (ReplayFast.packedGroup 6 0x80c032892b0a26088468040cf8a56013c2a740158f9e18dc00a852b009e3aba00ac02d016a013c63e806f0a5603dc0e180f11fae244c0a080cf002a0fcc0eb851507da038c24d819b249241dc49581c681ef02d4037817b1fad033e05a806f005a14ac7eb817b019e0fc40a040cf816a3f5c037802d0a56115407180150281013e05a806f005a14ac434804f019e004c00a8047058a0a5c84985f901ee4934220835b05fe0eaa067c0b500de14ac7eb80cf02aa390423b4155819e013c01680e301ce03dc0aa80b51fae01bc2fc852b1b7a4bcc12a866704e5055602780b51fae033c2f9805a81ef013c55d40cf816a013c1284033819e00ca073c02d10d202d429585690ace0f9c898852b01ce06f2027c0f7009e005c0c240f78f9e01bc7a9815501ee165c44e415582aa12d20c2c0e7026905062fc8133002612e207bc06517dd02d60378317063e0c8419180b5118a165c8a880f7138e04d43f640b5828202d41918317030a31f409a8fa705ca06a20c2c321064601bc462852b1d72165c7da815082830c8418f806f005a063205ac06f063e0c8405a80e901ef00b4295809d1fde013414b40e980de231205ac02d01ee3d6c07480b5005a03dc760831f00de080c499820523da4b2c3fe81b681d30ccc05ac02d01ee3b040a080b524e603a4010806f1026061420b808d010e06be256880e830b02d405983171e7a14ac75b86791baa1c3a0a0c02d1eb603de191831701ee31f42e891ed026903de01680f7103630d41e7927281ef1aec6e586bb064200840d7820280df005c03783210646050407b8185011a00a41f791f102690616037869906420c8c0a080f7005a14ac328808b005206142a583e70d82159434c86c30c95061607b806f06420c8c34c8651011600a432580170282073c89f90d9087e10ec0e991ed035e1b240f0815303d2446c0c2825f0ba6085c07841e183a601bc34c8651011603dc19083230052436412486b5028244fc21f92f30c96005c0e780650a26494467882211ab5074e07b806f0646005c09a8140839f073c328808b0052271c62a41cf811a11ca07bc141009e013402381cf01ee3ae42cb818309a2124c15040f78282013c07b8141009a059a0a0c1410472074a0ecc64d1f3e19420e9c1410a563fbc032826106fd038e01f80e300f5059621089e0828301bc19086991e921ee40a08161880e3d0a0a0c06f06420874037832106461a64419864b1e7a1aec35a866b0c7d041e1978a8e80df0504907806f18fa3f5c2fa85f708ba00b42958f431d5e3cf435d816102aa059443480650052103c10185130d6a24ac27d8cf1020d05964388769186a09a46af416180de14ac7578c7d241e05041018f431fae15a418a846b0b5d05060378fd702a641b418a4127826a0134023856304061924267806512560bfc27d8cf1060a041e1108d0280df005c7eb85f70bea01bc083802d024e00a4434825b1c7204d2093c52b009e01343b580f702cd041e016852b186a22e407e406f8a56039c2a686bb241a039c03740fd986a315445e83ad026901be011801d004a0bdc00880fd020e01bc15b4107864614ac3b58f5302aa3d446cf856709de4bcc011801d004a0bdc101870f1226041c327812703b21fec03b8340820f1b241aa40fd864614ac0aa85671ea213bc979876b0046007401282f70f7a11c41c840f783c23b6a064c94b18fd001e0aa85370e1e039c083856703a6244c0648f3d000e1aec35f83af0726082436640c982aa14dc38780e7020e244c0088023003a00943dc8f5108d2119c12180fd01ee159c0e983231d3a03241cd802d20da08ac0c4801706aa25041c38141179e09944a383ab1ce2254a0a0c165040636cc32482c081930044011801d004a1ee40aa85370e1e041c4898243002e41b487280c904062f3c1e3814102c2034c13a41619fc2320a0a0c203129624ac64140c9a1ca41b40e98f4b033a0584000814101922f3c19b40c9833a005c3858165019236cc324829b123e328a0b0c1d31e9606740b0870b0a4d05865e7898a81fb11ac7a840f781ce041c29b81550ace03f4169848a81cf039c19181550a6e03dc00b81390a96008c2b391ab06aa00b439340f781ee039c00b813908160194872837e824f0554191835481ef039c00b81390a96136417940e78046007401288b9048a0c8c71c80e70a6e05548ea801d0646096c07b8f33231a0e844ea40f782aa007401180110ee6039c12d8f5108d21adc235853723aa159c0b080251172049c0b180f702120c8c8d58d75057e3e9c1278299005a12ac1c381d903ba1fd420f800109da282419a875d1ff21e0479882bd07822b920b0c22b01cf0c8c0aa835509d2009400888b7004600747a881f309de0f940b081d9156a030c0738278886b0e9460742c986f6214c164867302dd090e21a8f51091a15a20e5c7470396090a229c555008a2232020c555008203ea227c46d13c910a627f8ad8871f10a41c741998bde1a542958cf708ba165c0cc84512226201419444398cb62b52214cc5502721114898852b089d0e3e1c78138884f03fc686442581ea016c88943c987922c6a1c5c38b238d043e0878a508843259453b8b6725e22bba20ec86f01e1104e0fc850f22f50f8e73e8b0687bf2e4c9108b94878f118c4c243c58c8a19e21c7c52b25490e3673b8b068717) (ReplayFast.packedGroup 6 0x1361d0820080973c2c4064045928e39f44a9403387c62a3a014c057009e11740268033008601bc022802d009630d42f7866b0e6a00a421381032362024c00b8ef501f2016c0cc8d9e81274864142866b1dea00b490188cd0b4a097c8cd89d302dd016e01480ab05ed013e0168057009630d4019806f008a14ac201804f012602d406788b8809f01bc02b804d0066010c071404b806601bc02b80270f9e0d3c00b8043005a14ac02d80970806033c02780e51fae012c19440e589f633c45a0404b803a015c0218fd70b4603fc02585a481c7011400b852b071e136a027c52b005a015c02d806f012e100c067804d0066011402180b5084a013a067c21b03fd013e02280170652013c18a869c816b0134019805700de0114021852b09b5025e02d82e7009a009c019805700de01141a78043005a19ac90c86e308ba3bd42f7873504f60ab41588029084e040c88980970157271c20a8236812f080c0718bcf118e254c492877f1241016e026803300de015c01380450f9e0d3c021802d00b63f5c049866b24321b8c39a82ad056200a417b80e3084e040c8898203179e1fb446380651261024e0198043069e015c3e7806f008a009c02d8fd7009a005c016852b06c63d0c27c84250651016e2f785f709f633c45a082f70ece016a026c02700de1f3c02b834f002e010c019802d0a56004c007801106521a7422e804d0b2e3fbc20889c7024e03f2026c7cf009a0dfa013c057005a372c40982c90602009c04b8fe8804f00cc02b806f008a0dec021802d0dae44e476084a31c92111400b8dcb10260b2418087cf069e009c28982c119ae03c447c849e808b005c0fe40278126015c0168dcb10260b2436b8ec12272009c1bd87cf069e010c01984a3005202d402280aa816b14ac364924b01fe2842055ce490c960c046e581cb0dae13ec2304093805a372c40988a280df015c14582af069e010c019802d0a5601bc2cb8ec125220dac1e5821b21121a940d08fb5138e1b1c2b6828b20563cc41b9832707660562037c52b00ae04dc10d806f0b1e46c42ad8a4e80df015c1458043005a14ac02f86bb0a9e15342ed908d0d320fa492e405f851613741c9809307661b240ae84af05e1015e3e780331ff200c40168b48809b08e4032404b8b7e0d1a022c02507160bda021c0331d72010c022840f00962b040a18023003a03fc27188c48097005c87280431d7200cc1bf806504560fac0258e790871012e6e88ab112c6326408989d8808b005c7a1852b00860114026813501ea3154025803325e6080c1a68eb900ae0d0423792a480af010c0198edb0d760114871834d1ea63ae421e8d9f00ae11c466b84ad1ba2357a02bceb9008a3d0c021804d026a03d402592f30721012e00b8f4300860114026813501ea1f3c2288c55005a3b6c0258c351bb600cc1a692f31ea63ae40ea831d03e60b2403b805700be0f1c1bf8a790866457452c405f8f9e042402f837f193210e202fc7cf02120cf48f1816519322ac202bd0e70d761d1c4fb86c90ee22a62025c2fd1e86010c0228267009a4bcc75c8203002e04d407a8340808b3b6c35d90e31d72059a021c231008a3d4c75c804b004f009c021404b808a3b6c02b881305ee01147a1802d1db6015c4098703063610c435d92f31d720b7c0254057808a4bcc019802d0096015c044808d186a49cc17882672289015e0228f531d7214ac02b80430f61015e03c804525e63ae42188f430e060c6c76d852b233e00cc23d84c71f321cb491f8fd68097011476d86bb0d6a3d0c094852b233e4bcc95c8eb9006600b4240886909361c0c142828905ee0ca4878843121b2361402b838900f209bc17f80ab0eb1011629592b91d7200cc01684070462011402585930b1e152c021804f0e1e28442cd805f1fda077477d820512661ff46e282c10e5a0b1423480171f7e09ec115837f14f248a41f58a750eb61d843b18e6f0f6a1f842e486ad0d0610dc2198d87166d017e025854b0b2601149398f3e809f0534815802910660bc43b340438bee010a025cf3d025200b411886c1008a101c29592b91d7200cc025870313760a2439a81d90d8a214402f404b80660224045808d05e21f8c3b386c3142101166e582310d76204c7b081f70591010e14481d88067013c003c04b002a001c3e780b500de14ac0218fd7043604cc0f883f707e64bcc101801725060b842a981c30066099c7c1803f04d6299c12e80ad015e0394215902b095a0f1446384e713b500ce2ab8637040633c467a8c1b1a9e355c0198d488087012c0218015000e02d4037852b1fae07c4941800700de00b429585530fda1aec022404b800e08e4025825309d1012e0748597016a005445d8fb5096a31f2022cf6105fa106410c4015816a005402291f10a56493471c4045a3da47c427783f1088900568f88153000e02d4037852b0e1e10c40994007816a01bc295801502a6012c022870f000e033c24784f68097039c00a8153016a00b42958f43025e21a424d82511f3a22e2022c0e7002a47b48f884ef02a602d4016852b1d3e471c0f783e7117200a4898924d0096011486282c50fee05fa073c01502a614ac75c83631d5e104407340cf834a1a7200ac015009f01bc11840079d7202d4037802d0a5605847a18fd7081e001c43488bb0281005600a820f009e31f43e780cf0b2e)) (q (ReplayFast.packedGroup 6 0x45bc5c8409f94861b5c04f86cf039a0e04790407f8dae005c03f409f94860e0436b86cd0d9e033444b801f05fa209c1eb867701b61fcc3a580ce811b042c069806880ff0324034ca0715320b0c5c94061a3162a0a024c8fb009219ac0308a428093018402486d70d9a0e7c046406180c2131436b8381235205141ed82f90602048a030c0cd0092007c0308069070e0e7c1d4807f01420e0404f80a70cea46a446280c305f21d3c04d8ff6813f027c7e483b6814f1b5c36580cd002e46a4462818b1dde1a8c18486af0faa1d941a482410c3e0ba4620874f02dd0286034839f0092023203fc069073e012403f808d93be290a03fc0170dae007c034839f00b20184024838100fe3b04022407f81e2005c09c8fe1194631ec317821280d31b5c366866b1e1a290a030c049003e20641d292af072a10d2024c01f0776029c0668049068a0e9475b92010c220d64090920f2056346c14a83188093005c07880610092029c31386b10fbe1ed403f80690fae1dbc3ae80630d52225c68790551fc20cb42cb8dcb148616b433584fb252501fe54c89a7128e10a454740698c4e005c35887df0f6a1f5c3ae822b112e01fc0108a99134e10a44a34063802e0112024c01700c2029c00f806300ca01a4135826900920d7c44b819f107e05141e883a902b208b45e78ace80d30e0426286d704723d84532860501421ddc04681ef035d018e41380a70dae0514093899e80c3041c053862700c246a403480e7112e033436b8a4300c619ac250836f01ee04542df814881cf1b5c1c083b71ec23b0494a8ac303ba2a5c365800b0b36412c5eb406980c2007c05382fb076e112a030c0a7112e041c00f801715ce13140fd8271107e095c53286bf05b60f84030806900ca039c134835f134244a46b3817c80d3049c43684c9002e47140344127898a03342878821024716cc4294107814e189c00f86d701260e9440c8eb724021f743308611112e1bbc1a983a32236483c11284e11342041c1738269010e01946db84f50d16210c69340a78d5218da030c01706e212a2022c065045604da010ce771cf22a8200fc0170042022400f808b001e223c11f8065251e290a010c02100c216e436b8017008a0e0405391391fc1011600b8021021201147a68fe0808b018409182fb027a290a010c0610b72049c010804505f6029e36b83810505008609380610b72293400b800f003a0084043808d014e240c09d8519083612c44614127824e0224045928f101104f62dc85bb10aa1b5c24c813d03ee213c09686cc827b1b5c7b083d1074e1b244504127808a01842dc85bb10aa16d42cd8123149a005c09383a507a207dc061824f02ea3242093cac3024e3a8482a412795862a3c54c8e451dde03c4005840b1231011603085b50b36048c526801701962b0c35787d70fbe1d743da8033008a41543d589a680c31b5c09181270d9e0ea403080650456206400b813787d639e4099c4391561049e52192bf1189048e09183790dae37fc17d4123873e1b5c78640eb81d60a0208dc38d151d00de6878d1b041a00da08bc0390df104360c784ea820f129c15241038cd61b441c1859b1c8a2e1a080ca130cba2a6207fc0ff066a196c4e140ff95d20b0c4db40eb9cee03aa07ac39707b203d207ec153059d03e60368eb7074a054c72383332236450c709883b25660a7432840f7819a19ac7c2921a8097012c3df40f580961c42074cd490202353a073c1fb0f2621b427281de81c704f47748180816b20040e14083978e00d60558083016a025c07880e701d2038c58088e7002e165401a859917022e7c0b889f881d3239c36a837d01c61654760859917022e7c80289f881cf02d404b8b2d01ce2e7c01480e481cf363c3ef87e10f6a1e1c5dc89f903ce4032072cb8120e627e2071c65b16c102d604b80b501c603c4580920f17721b5c072812304562b14804816b011e25dc18889f881cb189c002862902362f0a071c0b5012e26744748b81022e2b9c4bb40b5863a02d2067c7b700c90326760800a816b19545e2408381062f22055c65d146d025e00b8a8881074394078408185ba022c3ff810c80ff2a3c54f810680fb39e405d406f845e2a3a02dca4d17b1015e09c820312560322025c05b00961f5c049804b0fae038c02d404b802e012c115806f0156016c032836b019d012e03e804b0eba016c05a805706c101f6037875d019e12dc05a40578ede1d7404080830d1e0d94197884a8097005c025807d00ad012e072807d00fe1cbc04b80171642012c54740e58ede039203ec07d065602ae3b780aa80fb01f403740b782123aba042c69b060e0cc40848aa31fde201203ec09700fe1f843c3875d019e01f4145808507960cec067837d1d82165c04b828b04560cd41978109060e3cc478885ab070e0efc173872d1132154c260804e810b033c3ae807f00b60214032822b21160cbc1838f31032e02da042c05b03ea1d743d6832f0d260204042857711c9039600b80aa80ff01fc00b885a80ff234c040872f00fe3c5c41540cfa0b6240204bc05b019e025c071cd8b10ed033e02d8093012f025c48440b590ee41e442d40ab9f46216a04bc7d70ede229404b8655002e240442d8f97063a224204bc65d1079024e00086b080df20f432e890880af015c41a405b8f9e243a02bc65d10c1013e14587e50a75) (ReplayFast.packedGroup 6 0x1f5c3d080c300d21134408806d01b6026407183cd237a0314497808280db132c41283fb0df2020a034c00511f5018e0df8a5d0bea1a5c24284930932190c061819d00e6018c0788637088a17346cd80e880c711340418cdf1db204242cd80c50d96100435d900080a3000400b806301261f5c3d0869d0a3e150c08486a9000a005c7f0906d0c7d00ee01d8074807b079c25983f9172d001601e80f100a2018400280930fbe1ed403488d1003e000c00b86a9042a41cc0378b2480d3005c777405180a2024c3ef87b5000600f4078801f0d52005c03f8069151e4b8c036407f803e000c3548017170e2c944f3806f83ce01b62e584ff25a101a602880930fae1eb43b7875d0cd617bc814811d00d2265c25b864d1c9226f413d84851cee3ac4115838700ca249c478859b1db20392034c6a9002e19749684051802e01a40288ab7021e40a2028c06900a2005c00f80030d521a8c35787d70eba08f403692d10cba0f52036c6a900d200f407880170d461abc3f087870fae1d7402883c1070e4b4408188d92312265a034c017003e000c54792e314a229b43518f7b07f2423a028c017003e1aa433585ef007a03c4157864d1c9209ec242807f25a218bc35887d70eba1dbc3d68a7520aa08ac196806511e203940228eb106ca0e1c0c789270b363b644f34045a5be2a7201ec017007a011422d88c5007b00f40308005002e014407e8063801601a201ec017240e00f202fc32511590176948800a80b319c4250405581562f1a028ceef01a627f48408b3a8007000c2ca88730b32000c00b803d8d5201ba001c03d00060b3201ec06500061b54526805100aa25443cf83af0d9a0c7c00b835f0a0600f429e90ac80ab000c036806480a3000c0328051000201b2028c0650456005c02887d70126018a028c06504561d74075400380aa017c00b800101261f5c25b800307d60194115875d1cee03fa001c05510e6017c23c80030a1e11fa001c017149a1b5402f8001003e015425b805d10e611e4287809b01261f5c3d08da712a202b407983e9011a0e1c36686cf0c8e190c05780590ffa07e4067813900a2000c006881b04be0d6a046c3fb013e0774259808c813f143c4cf408d964a0b542a0405d85ae017c02a84b700ca005c04987d70eba0fac11580171cee0cd498189c280ab005c02f800100aa0b5c08f4055918a017c4a886d5003e21cc03e805d011a4bdc04f8559076a0b8c050835300aa101440d40a1803e017c4a8887300fa027c36a80ad0b2a036204fc5950daa027c36985b113d5027e36a8a4d0cf2030c21686ca811b017c439807d11f5017602f887300fa165402e86d5149a01644a8800105321aa428585070a1e208439e86370ab20ed424385cf2242359416c8d05037234dc06a83bd00160bd203ec4c50daa04644a88a4d07ba208404d8ef901e5017602f86d5149a0df41d7831f00ba1b3405190ea80bf293400b801f0d521b54030819300be01f4313876907be33c452c922b210211341e380830a460a1c149843307f602a41c98f2b07661fc203ec017011a2a6432d8a73055201f2046c0170d5239b41158065055201ba02fca4d002e1b540308a51156e2b144d89005050e2afc55082a900bd01fe5368a5104fa297a03ec00b153101d613e80b9044d01be00592d080db08ac03e40639cda02ea02ac59500a9018600f8030809341ec4f34027851a1f8a010c0bf0771007e00f80170092225c0108027012620643eb87df0b361d743da80b1241e018403c81010b5a0bb473e85c702120774836817d029e1382030c027241e012403080930fae1d7444b801700c63ae4205859722a2032a031c1010b5a3f8473e4061804e024c3eb8897009b005c021c06504561d741f58e770249009e02182fb00c21b5c00f8049009a009c03c80631d820f2447e84fd0d9d018e0308043002e0404005837480c301240108043107e009c00b82c91d7201d40fb850d0606061c55a8ce701d9010e026802100c61b5c1c08ec1003e012402180271e1a074403c82fd074e2654313807e809b009c0248ae704ed009e01080490dae009c02686710ce601b441f82fb0b2a142c030406d8092009c010804d0ce619c436b899d00c61654285887300c31cfc052404d804e01341c092b100c5013617d80270f9a20fc0108049003e1b5c2ca850b06263ec439f8f4110921e8a013c0210092007c36b8027008719ac2f792050255009e00f8017112e012422680830dae29e40218027008a1abc2cb87d51b921ea419b81010b5a0bb48ae89b10aba27ba013c017003e01242268083112e29e402180270099010e53c86a90086034c1ef83c714b210cc26a8bd6809b0bec08085ad1d723f8461e4021912e007c024844d0106005c002809f009a29e4030806d008600841fa406d809a01245218005002e3bbc0c58e6d045605aa030c0050dae231452183811d8201fa026c08d013e225c00f86d7074a02f42a384e1016603e404f806d1d6e0b6436b83a50a8e02340264021813e29e40468897003e012422680830dae005c01040439fc21aac3eb875d0f42415405040218702010c76081f5000a1aac03787d70eba1eb401089a700c2297a050ccdf14f902364628017000a012457c808c813f027c1d28897002e001436b8a4307022d0c777818b0d46326435580690fae19543ae8af5140a))) (q (q (ReplayFast.packedGroup 6 0xc600d802b0a1613d404987df0f6a165c2059151002e3ae4065892b0b960bb2015c02b0816165c00b803501f500ae75c840b0b2e132424b91510bb200c40158071053d00c634d881b008e1c32015ceb9081618cc79582530bde278a00dc5970816155400b8031006a0b8475c859708164544065853f095611342a680c70082137c01580470b6e094c49582031b7e113c6768cef18a23004035801a806b165c205915100f246d4381812f09e6153400c802f049605cc88c8de30f96052c2ec84931d4a02043264031a1ca3fe2017c40b1d7201dc28692bb06d1008600f8021004f00745544021803e005c00180310042294443c80270b261b541a78abf1b1e1f5c3ae815f1e3e29d482a822b1632004c0324027804203c456589b103ce108c56a4021803e007200ac59512a21b5420984f30e7a0c842d881bf01850026017800300aa0084013897711ce00d401c80930fba1e5c00a8b9f0106004c5e38bc500fa00245e1403996c2196c5e34027805e27e404b8113006a170c5e5802703c636747198e8b0d5e27348ae8ee504560b2c3eb87df061a0c3c06e872f0e4a05b404a81c1035606543bd872a8043008400e8ac4806b2f1c0138bb913f2079c0418423005f1f3c5e44027965a00863e7801f17910076010801d25fd008600b8345003a008459489cb00621a8c5368fff164a009c5978d8f13ea1f5c3ef81090f5a1ed48da81a301e22cb42968f2f0b36391459b4027868a00744e58a6d1ffe2c944538031139a004c4ad40238bee008c147832500be496c82e401389e617dc01180130b2a1b544bd8413077204b401380c2804300744e586a300422c9400b8a6d06123e82010cb370b2e3ae4078862f0076005c536401d8d46007400b8003005e165c01c86ad0fc21e1c01a8029069e008401dd1fd193100d600e802f00721aa400185fb007618dc01a8adf193100d60178003003a17ec354803b0c6e102c22680390b2e005c54c8a83007a3d5403c8035053e13d42858de1151d00f62058345128e04fc87f403b803a00bc6af80398006005c2fd86a90c4e18a431680f108163ae42768a59139a00e44c4402f80ca08ac00b801d005e39b41f5402f845617ec3548e7909d900760178627068a00c401d920323d619ac00185ef0ed24864724824d003a00a47eb852b13be0c9c1b6836723621b346cf86bb02a10076724848523d6093412092030006005c6dc844d003a00f44d389fb13de363c73c87d704561eb40328d830932020a01ecdb907de000c00b86a3007a2a0c5d3830903ce3b942ba8971070e13cc26b919b124d00f60018017007a010a00ec3ef149a00746cf4043951e27344be84d709e6367a01ec1e707fd00ee00b8a950006280c31386a917c633c41cc8eb9081627344c2803980f22af2017c34500621a8c35687d70ede00bc7368c990456019401c8a03094a2c341b585d480730d140188e6d0456019464c81090d461ab43eb87ad0ede000c90c88f11c92165c13d84851b0e00e45808f3d0b5a2bec0c98d83160d00e63358fc9085d00be1a28017134e2a54018802f007a2a3a017c0310326040200ec40b005e0444082400b9d661b2a002c28b1ff1000e0018017058d000e00280930fc21e1c00584b7003e000c00b8021003a091a010c03b153100761769073164a2e4c3c78a2c800b001400180170042007400b801f0006001453c800b0d521abc3eb87e10eba1e1c01c836b04720a2c1be822b07961a941c38043008a13b452892e3244629b2022d0791c162aa2021c9b114b239b44d34039803e000c00b800514f21abc3f087870d524b4401d80390ea500ee971845714d900e601c9073164a23645164039a0e6079c592401d802e00141f5806504561aa401c8e6d0265002e00f80050006005c0058639003900865478b8715962f5c4fd8bd3023a18a464c401d8d52008400e803994b241cc1ef401d804229e435687d70eba415402287e10f0e1f543b2876f003a2c940248ab68043297c52892e3208a29b200ed0732052011453a89b10076272a005c0170016003e04980430fad002e001800f0456007401c802100160224045928e8043000c007822b003a00e433983b5049e302c5da400b8006003c1158039092a002c000801700c60084028403981261f5c3ae8017023600e452f906b137900e600f80930fc21e1c3ef87b50fae1eb43d0875d0e5e005c73b80970df2269c42b803914d9014604987d70eba040473b85ac8043058c25582990472069c40d896114ba097c12e80c30136107a005c0930fae1e8400286a9017e19c424980590a3a111c0ce800b00da01a2005c00b1725003e007801d97260174005c01714fa007c5928003170e024c3ef87b50fae1cbc5c089e700fe2bcc6198fe301e24bb4005400f8d52005c968800f0d360c8c278819f00d21a64001801f01261f843c387df0f6a1f5c3d687a10e5e000400b800b0cba00740ee802105862a3c42b8a6d1512045c52f4021939640344fd401d867e3d2400080050006007c35480171f4e18dc67a92e30586265c530802103b5003e001801f002e01a40288089001e007404392730276056a034c01700c7034c54c81c920510146028869701261f5c3d687a1000200143548a5d037e018c03482b500b20674036c63f0d2e1134408808300da337c04e8109018a0f32034c6970126) (ReplayFast.packedGroup 6 0x2e00185970062491c01d80010022001c255800b011e130c00d801909e6357c687820b04da087a00dc0030022107200cc0030b2e00c4923802f003600ec0088007002e01ec07085e102d1002e00c8c6b0006004401f800a803300ac001803b005e00642cb8031248e206c00d801709e631ac60c824b1d820acc48a82291d5e27248bf402b8006165c0189247003600ec008800700ce3b0401582b900161cdc279402b81e2130c1ce400b8006165c0188019003600ec008800701e2007c015892b04061124854800a8063000c008803b000e010401780191d5a00c423a80df09560a643548c6b006e094c31f4041805e000c00c803b0022001c756803101be0fec27a80930fba1df400080f109560a640b1823b08c900c60018019002203c401d8597002e45443b5855501f614c41318177097500be001803b0022001c0788597002e014c208809d0082130c25d401b800600ec0228253248a011c208840910360044003801b09be1244757401b8036000c01d804504a6491402384110812206c00885970532058c279838b06a20d5c137909b091240ac89d80311345006e001803b008a094c2fd9245008e1044204881b0d7a006c00880070b2e01ec1a9838b06a203041ab8d1b091242ac8158ed102f209b466d84d319e6343c0178d32808f000c01d8011000e165c0238db9099200647564047800600ec02282530ed61a5c34d86250d8a028a022c00300221aa431b8003007600046af4043802e040201ec0650576049201dc011004100ce25b8020805b17fc19b8f270ade431c0f580d705962e5c94681c50b3e03d2011d08705d613ca00dc9d300c9004e0f18113032100160098033075e006c5ec8023176200144c580171536282408980591672078c0248047148e00b47fc40338036001400b804e8047001400b8a9b0036011401180470011008e00d8bd9002600144c580171536282408980591672078c01984eb00920c7c1d781890f32291a00dc005002e00ec54d4013800a262c00b8a9b002600ec00d4013800a01644c58017153628240898b3903c6004c1c38ecf17b2015c0248029148d004e00b8a9b141200144c58ad71bfa1d743c0805922ca2ce2002c37f000a293400486d51412004c02a80231625004e002891100263fe2011d2ab0521001602c8bd9000a0244011801101e2282402c8b3917d613fc19c85cb05de1eec52386550f2a00a45f48bb111e2126413f8be519e20f4c05a40239412005c54d8b95023a2fac148865517d24a4413f8bb111522c4a002c00900b22f6400b8a9b141202440028b95023a008c5d887af04b1008e5f58059007a1eca002c05b001200145d880290521001601180f1141201645ec801715362ce4488859d008642743b087c10522021400283c280b7002402c8bd9002e2a6c5898a09012200cc9708109172a165c79e810d176101661488059063a3fe202ac01700aa2a6a02cc059257e0dfa02cc01715362c4c1c086d7001228241bf8ec100ab0a1c5ca404f808a2a6a025c18f001101261558459203d00ee4c58a09022600ec2c9804900962c4c7ed8b3903c62c5422f8a46809700242c981131cfa063c8b1875b0ec2078c737873316723c3c0d882a31b96291a024c5c300b500ee2e1805b0075011e1488ff904fe0dfa01dc98b0012011c589829100760dfa023cb951412044c4d5404596260c2c4c58bd917d63fe41bf8a090886079408980090662164424c87610e661e943da81ad085206240788fb300220962021c7b517b2171427f8bea807b00f42e1865d148e010c0169291068500b65048017153600a45ca811d005a0024019828b0b023c441b9869b02ad010e504801715362ce401e865d148e00a45ca811d0b8602441c383c106861e04948875d0012381c01983af15ad00f65ec865d148e00b4958834280770df49584035870e2ef2018c5490f8900be0da804a8057088c2f04011a1ca005c008802b006a008c75c801f005e007458c8a508057005c75c8011005600c401ac011006a46d4011813102123ae400f802e806b0a447aa8009004600ac8da81310212165c6e58eb9002200bc019ca0901222a6c8b18b12805f00745618aa1187a2942015c02f08163d6434b802a805f46d42cb82d1008e005c06340239eaa002400885971d7200cc017801f00c2008c78f82af009e007421b848515960d2c55f40238b2e102c0088033005e01848a880350d7a008c1d88011003e005c20585971d7204fc101804124c200e600e894c806b0044019802f00c2102c2cb854d0d3602a401a818303da0ecc36686cf0c8e3eb41bb40358b2e102c2a685310d2e46d48a88eb9008e3e3473183fd0cd60a7a019c40b0b2e46d495886d524c60df40dd402f802e004475c802f0063006c4c5402f9eaa102c2cb91b50a9a006434d8207052100ae0858f490025006e54d8ad717b22ec43908a088023102c2cb8eb922a2006c000802b002201e47a991b50252357c2a68019005e13cc82786330d2e1a6c12587cb053e0d4c0d38505010208a2008c0170816165c018801101f500c600b91b50b2e102c0158135008e176425e84ce8057006c04987df0f6a1f5c3ae80010b2e102c8a880171d7200ac27a850d0a0a142c01a80ef019600c40048173042200e400b840b0b2e00cc08d810904561f0c229809d0e7100e66f089290b95)) (q (ReplayFast.packedGroup 4 0x344cb8023066e044c0f1833523e606cc04a8146801b002c0078001000e290c001803b003e17fc00480930fae1cbc32e8a070026008c19b4009800e010a000c007002e0404001800f007608ac04987e10f0e1f7c3da87250fae1d740008597003e0074005835d000e0cd4084801100120034176802d1e7a0c7c81683af14ba1af446586ce801b08ac001800f0076024c3eb875d066a0424005831f18fa006434b9087075e254400a800d06a90066001822b001e00ec04987d70eba02dc19a40118006005c00380d0801f001c17d400b800e000c005803b05f5002e00f80030016004407880930fc21e1c0038017070a17fc02892b1001e10341538a44801f001c176801f0cba0f54211400b812601343eb4007802e001c005800f003e001c00e81328017007c00e801b0032002a00dcbf310f1006600d801905160df400f80030052007435d90a3055e0e4c0138ac3159626c421b83870469002e00c828b06fa002c00f8003000e019400e82390466005c2418a8b004a428c15786a5004e00e44d884370069006e1be915b0005002e003800b0066231200cc0071189002e01080930fae1d740038017007a0faa003c003002200ec0038001001600646af825f09be3abc6ed84908033000c01d800b046613cc0448903105a2fcc449804b19b5) (ReplayFast.packedGroup 1 0xf9e00140058007003e000c00784ab0076024c3eb872f0eba00040048a430bfe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27809 : (runProg 6 (evenMask 217) (s27809,get4 s27809 0) p27809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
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
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h50 h54 h64 h78 h84 h92 h108 h114 h120 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R (R (R (R Z6554 u28 28) u44 44) u92 92) u108 108)
  have u125 := (R (R (R (R Z6556 u28 28) u44 44) u92 92) u108 108)
  have good : Claims4 f s27809 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4030,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z806 u78 78),(R Z5040 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1734,(R (R Z6783 u28 28) u92 92),Z1734,Z1734⟩,Z2632⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4360 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,Z5380,Z1044,Z1044⟩,⟨(R Z1869 u108 108),(R (R Z7078 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2888⟩,⟨⟨(R u65 Z428 65),(R (R Z4679 u50 50) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1222,(R (R Z5560 u50 50) u114 114),Z1222,Z1222⟩,⟨Z2048,(R (R Z7479 u44 44) u108 108),Z2048,Z2048⟩,Z3372⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R Z4886 u120 120),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R u126 Z1541 126),(R (R Z5762 u50 50) u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2336,(R (R Z7851 u44 44) u108 108),Z2336,Z2336⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4082 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),(R (R Z5229 u50 50) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1767,(R (R Z6859 u44 44) u108 108),Z1767,Z1767⟩,(R Z2663 u123 123)⟩,⟨⟨(R Z295 u78 78),Z4440,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1082,(R (R Z5425 u50 50) u114 114),Z1082,Z1082⟩,⟨Z1914,(R (R Z7167 u44 44) u108 108),Z1914,Z1914⟩,(R u57 Z3021 57)⟩,⟨⟨Z461,(R Z4736 u78 78),Z461,Z461⟩,⟨(R u121 Z1276 121),Z5608,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2086 57),(R (R Z7633 u28 28) u92 92),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3433⟩,⟨⟨Z651,(R Z4940 u78 78),Z651,Z651⟩,⟨Z1584,Z5791,Z1584,Z1584⟩,Z2405,Z3708⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4240,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,(R (R Z5298 u50 50) u114 114),Z917,Z917⟩,⟨Z1808,Z6905,Z1808,Z1808⟩,Z2735⟩,⟨⟨(R u71 Z332 71),(R (R Z4531 u50 50) u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1126 u118 118),Z5476,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1957,(R (R (R (R Z7253 u28 28) u44 44) u92 92) u108 108),Z1957,Z1957⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩,⟨⟨Z503,Z4786,Z503,Z503⟩,⟨(R Z1339 u122 122),Z5665,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z7741 u28 28) u92 92),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3495⟩,⟨⟨(R u7 Z722 7),(R Z4975 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5821,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2449,Z3764⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4303 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1002 84),Z5335,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1837,(R (R Z6992 u28 28) u92 92),Z1837,Z1837⟩,Z2825⟩,⟨⟨(R u71 Z365 71),(R Z4610 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),(R (R Z5515 u50 50) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2007 71),(R (R Z7393 u44 44) u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3319⟩,⟨⟨Z545,(R (R Z4843 u50 50) u114 114),Z545,Z545⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5726 u50 50) u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2230,(R (R (R (R Z7765 u28 28) u44 44) u92 92) u108 108),Z2230,Z2230⟩,Z3569⟩,⟨⟨Z768,(R Z5010 u78 78),Z768,Z768⟩,⟨(R u1 Z1666 1),(R (R Z5853 u50 50) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2506 u108 108),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4056 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z810 u78 78),(R (R (R Z5045 u50 50) u78 78) u114 114),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1743,Z6791,Z1743,Z1743⟩,Z2640⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4372,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1056,(R (R Z5391 u50 50) u114 114),Z1056,Z1056⟩,⟨Z1882,(R (R Z7108 u28 28) u92 92),Z1882,Z1882⟩,Z2897⟩,⟨⟨Z440,(R (R (R Z4683 u50 50) u114 114) u120 120),Z440,Z440⟩,⟨(R u57 Z1239 57),Z5568,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2061,Z7510,Z2061,Z2061⟩,Z3378⟩,⟨⟨Z599,(R (R (R Z4891 u50 50) u114 114) u120 120),Z599,Z599⟩,⟨Z1554,Z5770,Z1554,Z1554⟩,(R Z2346 u125 125),Z3620⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4097 u50 50) u78 78) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z859,(R (R Z5252 u50 50) u114 114),Z859,Z859⟩,⟨Z1782,Z6867,Z1782,Z1782⟩,Z2671⟩,⟨⟨(R u71 Z319 71),Z4462,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u54 Z1092 54),(R (R Z5437 u50 50) u114 114),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1923,(R (R Z7198 u44 44) u108 108),Z1923,Z1923⟩,Z3071⟩,⟨⟨Z470,(R Z4742 u78 78),Z470,Z470⟩,⟨Z1282,(R (R Z5619 u50 50) u114 114),Z1282,Z1282⟩,⟨(R u57 Z2100 57),(R (R Z7650 u28 28) u92 92),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3446⟩,⟨⟨Z663,(R (R Z4949 u78 78) u120 120),Z663,Z663⟩,⟨(R u127 Z1589 127),Z5798,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u127 Z2430 127),Z3716⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4258,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z940 u20 20),Z5308,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1816,(R (R Z6922 u28 28) u92 92),Z1816,Z1816⟩,Z2764⟩,⟨⟨(R u7 Z336 7),Z4548,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),Z5484,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1971 u118 118),(R (R Z7297 u28 28) u92 92),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u127 Z3257 127)⟩,⟨⟨Z518,(R Z4796 u120 120),Z518,Z518⟩,⟨(R Z1363 u28 28),(R (R Z5681 u50 50) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2171,(R (R Z7746 u28 28) u92 92),Z2171,Z2171⟩,Z3503⟩,⟨⟨(R u71 Z736 71),(R Z4982 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1635,(R (R Z5826 u50 50) u114 114),Z1635,Z1635⟩,(R (R Z2478 u46 46) u64 64),Z3823⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4316,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1009 84),Z5344,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1847,(R (R Z6996 u28 28) u92 92),Z1847,Z1847⟩,Z2838⟩,⟨⟨(R u71 Z369 71),Z4630,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1184,Z5532,Z1184,Z1184⟩,⟨(R u71 Z2016 71),(R (R Z7424 u28 28) u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3326⟩,⟨⟨Z551,(R (R Z4862 u50 50) u114 114),Z551,Z551⟩,⟨Z1485,(R (R Z5732 u50 50) u114 114),Z1485,Z1485⟩,⟨(R (R Z2239 u108 108) u123 123),(R (R Z7799 u44 44) u108 108),(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,Z3575⟩,⟨⟨Z775,(R Z5017 u78 78),Z775,Z775⟩,⟨(R u65 Z1692 65),(R (R Z5858 u50 50) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2522 57),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4062 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z821 1),Z5198,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1756,(R (R Z6839 u28 28) u92 92),Z1756,Z1756⟩,Z2646⟩,⟨⟨Z267,(R (R Z4399 u50 50) u114 114),Z267,Z267⟩,⟨Z1070,(R Z5400 u120 120),Z1070,Z1070⟩,⟨Z1899,(R (R (R (R Z7133 u28 28) u44 44) u92 92) u108 108),Z1899,Z1899⟩,(R u57 Z2946 57)⟩,⟨⟨Z450,(R (R Z4688 u50 50) u114 114),Z450,Z450⟩,⟨(R u57 Z1248 57),(R (R (R Z5574 u50 50) u114 114) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2074,(R (R Z7529 u28 28) u92 92),Z2074,Z2074⟩,Z3388⟩,⟨⟨Z620,(R Z4921 u78 78),Z620,Z620⟩,⟨Z1559,(R (R Z5775 u50 50) u114 114),Z1559,Z1559⟩,(R u126 Z2382 126),Z3641⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4116 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z890 u20 20) u50 50),(R Z5274 u120 120),(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨Z1793,Z6889,Z1793,Z1793⟩,(R u84 Z2701 84)⟩,⟨⟨(R u71 Z324 71),Z4475,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1105,(R (R Z5458 u50 50) u114 114),Z1105,Z1105⟩,⟨Z1928,(R (R Z7205 u28 28) u92 92),Z1928,Z1928⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z482,(R Z4749 u78 78),Z482,Z482⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5634,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2119 121),(R (R Z7692 u28 28) u92 92),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3454⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4960 u50 50) u78 78) u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u127 Z1594 127),(R (R Z5805 u50 50) u114 114),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u127 Z2435 127),Z3739⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4274,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z950 84),(R (R Z5321 u50 50) u114 114),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1821,(R (R Z6936 u28 28) u92 92),Z1821,Z1821⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u7 Z340 7),(R (R Z4566 u50 50) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),(R (R Z5494 u50 50) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1976 u118 118),(R (R Z7333 u28 28) u92 92),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨Z526,(R Z4810 u120 120),Z526,Z526⟩,⟨Z1384,(R (R Z5694 u50 50) u114 114),Z1384,Z1384⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z7753 u28 28) u92 92),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3521⟩,⟨⟨(R u71 Z745 71),(R Z4992 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1653 u92 92),(R Z5835 u120 120),(R Z1653 u92 92),(R Z1653 u92 92)⟩,Z2490,Z3835⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4334,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R Z5357 u50 50) u114 114),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1854,(R (R Z7027 u44 44) u108 108),Z1854,Z1854⟩,(R u127 Z2865 127)⟩,⟨⟨(R u1 Z392 1),Z4642,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1203 u20 20),Z5544,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2022 71),(R (R Z7448 u28 28) u92 92),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3337⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4870 u50 50) u114 114),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1496 u125 125),(R (R (R Z5740 u50 50) u114 114) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7812 u44 44) u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3593⟩,⟨⟨Z790,(R Z5024 u78 78),Z790,Z790⟩,⟨(R u65 Z1700 65),Z6717,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2547 121),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4072 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),(R (R Z5216 u50 50) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1762 u114 114),(R (R (R (R Z6844 u28 28) u44 44) u92 92) u108 108),(R Z1762 u114 114),(R Z1762 u114 114)⟩,Z2655⟩,⟨⟨Z286,(R Z4410 u120 120),Z286,Z286⟩,⟨Z1076,(R (R (R Z5405 u50 50) u114 114) u120 120),Z1076,Z1076⟩,⟨Z1905,(R (R Z7148 u44 44) u108 108),Z1905,Z1905⟩,(R u121 Z2962 121)⟩,⟨⟨Z457,(R Z4712 u120 120),Z457,Z457⟩,⟨(R u121 Z1268 121),Z5582,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2080 u120 120),(R (R Z7592 u28 28) u92 92),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3424⟩,⟨⟨(R Z646 u78 78),(R Z4933 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1580,(R Z5783 u120 120),Z1580,Z1580⟩,(R Z2396 u78 78),Z3665⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4200,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z902 84),(R Z5289 u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1799,Z6895,Z1799,Z1799⟩,Z2719⟩,⟨⟨(R u71 Z328 71),(R (R Z4491 u50 50) u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1116,Z5469,Z1116,Z1116⟩,⟨Z1937,(R (R Z7228 u28 28) u92 92),Z1937,Z1937⟩,(R (R (R Z3123 u92 92) u108 108) u122 122)⟩,⟨⟨(R Z489 u78 78),(R (R Z4778 u50 50) u114 114),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1331,(R (R Z5641 u50 50) u114 114),Z1331,Z1331⟩,⟨(R u121 Z2126 121),(R (R Z7729 u44 44) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3475⟩,⟨⟨(R u7 Z713 7),(R Z4969 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1600,(R (R Z5817 u50 50) u114 114),Z1600,Z1600⟩,(R u127 Z2441 127),Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4290 u50 50) u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,Z5330,Z969,Z969⟩,⟨Z1828,Z6976,Z1828,Z1828⟩,(R u62 (R u54 Z2781 54) 62)⟩,⟨⟨(R u71 Z361 71),Z4590,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),(R Z5500 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1990 7),(R (R Z7357 u28 28) u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3302 126)⟩,⟨⟨Z540,Z4829,Z540,Z540⟩,⟨(R (R Z1392 u92 92) u123 123),(R (R Z5711 u50 50) u114 114),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨Z2207,(R (R (R (R Z7759 u28 28) u44 44) u92 92) u108 108),Z2207,Z2207⟩,Z3550⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5006 u50 50) u78 78) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1657 u92 92),(R (R Z5841 u50 50) u114 114),(R Z1657 u92 92),(R Z1657 u92 92)⟩,(R Z2502 u108 108),Z3860⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4348 u50 50) u114 114),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5374,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R Z1865 u108 108),(R (R Z7058 u28 28) u92 92),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R Z2874 u120 120)⟩,⟨⟨(R u65 Z421 65),(R (R Z4674 u50 50) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1210,Z5549,Z1210,Z1210⟩,⟨Z2041,Z7461,Z2041,Z2041⟩,Z3352⟩,⟨⟨Z577,Z4879,Z577,Z577⟩,⟨(R u126 Z1530 126),Z5748,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2323,(R (R Z7828 u44 44) u108 108),Z2323,Z2323⟩,Z3610⟩,⟨⟨Z802,(R (R (R Z5030 u50 50) u78 78) u114 114),Z802,Z802⟩,⟨Z1706,(R (R Z6744 u44 44) u108 108),Z1706,Z1706⟩,(R Z2556 u114 114),Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4038 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z807 u78 78),(R (R (R Z5042 u50 50) u78 78) u114 114),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R Z1735 u50 50),Z6785,(R Z1735 u50 50),(R Z1735 u50 50)⟩,Z2634⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4362,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R (R Z5384 u50 50) u114 114),Z1046,Z1046⟩,⟨(R Z1870 u108 108),Z7080,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u54 Z2890 54)⟩,⟨⟨(R u65 Z430 65),(R (R Z4680 u50 50) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1225 84),Z5562,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2053,Z7481,Z2053,Z2053⟩,Z3373⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4887,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R u126 Z1544 126),(R Z5765 u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R Z2342 u125 125),Z3616⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4083 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),Z5231,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1770,Z6861,Z1770,Z1770⟩,(R Z2664 u123 123)⟩,⟨⟨(R Z298 u78 78),(R (R Z4446 u50 50) u114 114),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u54 Z1086 54),Z5427,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1919,(R (R Z7168 u44 44) u108 108),Z1919,Z1919⟩,(R u57 Z3022 57)⟩,⟨⟨Z462,(R Z4737 u78 78),Z462,Z462⟩,⟨(R u121 Z1277 121),Z5609,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2089 57),Z7641,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3434⟩,⟨⟨Z653,(R Z4944 u78 78),Z653,Z653⟩,⟨Z1585,Z5792,Z1585,Z1585⟩,(R Z2426 u63 63),Z3710⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4244 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z928,(R (R Z5299 u50 50) u114 114),Z928,Z928⟩,⟨Z1813,Z6906,Z1813,Z1813⟩,Z2757⟩,⟨⟨(R u71 Z333 71),(R (R Z4532 u50 50) u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1127 u118 118),(R Z5478 u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1961,(R (R Z7255 u28 28) u92 92),Z1961,Z1961⟩,(R u127 Z3245 127)⟩,⟨⟨Z514,Z4791,Z514,Z514⟩,⟨(R (R Z1340 u92 92) u122 122),(R (R Z5666 u50 50) u114 114),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z7742 u28 28) u92 92),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3498⟩,⟨⟨(R u7 Z723 7),(R (R Z4976 u78 78) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5823 u50 50) u114 114),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2454,Z3773⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4304 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1003 84),(R Z5337 u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1839 u44 44),(R (R Z6993 u28 28) u92 92),(R Z1839 u44 44),(R Z1839 u44 44)⟩,Z2826⟩,⟨⟨(R u71 Z366 71),(R Z4612 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),(R Z5518 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2010 71),(R (R Z7401 u28 28) u92 92),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3321⟩,⟨⟨Z546,(R (R Z4853 u50 50) u114 114),Z546,Z546⟩,⟨(R (R Z1470 u30 30) u61 61),Z5727,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2233,(R (R Z7768 u28 28) u92 92),Z2233,Z2233⟩,Z3570⟩,⟨⟨Z770,(R Z5013 u78 78),Z770,Z770⟩,⟨(R u1 Z1669 1),(R (R (R Z5854 u50 50) u114 114) u120 120),(R u1 Z1669 1),(R u1 Z1669 1)⟩,Z2507,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4058 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R (R Z5048 u78 78) u120 120),Z811,Z811⟩,⟨Z1749,Z6794,Z1749,Z1749⟩,Z2642⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4374,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1058,(R Z5394 u120 120),Z1058,Z1058⟩,⟨Z1885,(R (R Z7118 u28 28) u92 92),Z1885,Z1885⟩,(R Z2903 u64 64)⟩,⟨⟨Z443,(R (R (R Z4684 u50 50) u114 114) u120 120),Z443,Z443⟩,⟨(R u57 Z1242 57),Z5570,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2067,Z7520,Z2067,Z2067⟩,Z3382⟩,⟨⟨Z603,(R (R Z4892 u50 50) u114 114),Z603,Z603⟩,⟨Z1555,(R Z5771 u120 120),Z1555,Z1555⟩,(R Z2347 u125 125),Z3632⟩⟩,⟨⟨⟨Z35,(R (R (R Z4099 u50 50) u78 78) u114 114),Z35,Z35⟩,⟨Z864,(R (R Z5262 u50 50) u114 114),Z864,Z864⟩,⟨Z1787,(R (R Z6874 u44 44) u108 108),Z1787,Z1787⟩,Z2672⟩,⟨⟨(R u71 Z320 71),Z4464,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u54 Z1095 54),Z5439,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1924,Z7200,Z1924,Z1924⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨Z476,(R (R (R Z4745 u50 50) u78 78) u114 114),Z476,Z476⟩,⟨Z1288,Z5621,Z1288,Z1288⟩,⟨(R u121 Z2112 121),(R (R Z7678 u44 44) u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3447⟩,⟨⟨(R Z673 u30 30),(R Z4950 u78 78),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1590,(R (R Z5802 u50 50) u114 114),Z1590,Z1590⟩,Z2432,Z3733⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4259,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z945 84),(R Z5310 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1817,Z6926,Z1817,Z1817⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u7 Z337 7),Z4554,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),(R (R Z5488 u50 50) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1973 u118 118),(R (R Z7303 u44 44) u108 108),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨Z522,Z4797,Z522,Z522⟩,⟨(R Z1364 u28 28),(R (R Z5687 u50 50) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2180,(R (R Z7749 u28 28) u92 92),Z2180,Z2180⟩,Z3505⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4985 u50 50) u78 78) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1640,Z5828,Z1640,Z1640⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3829⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4318,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1012 84),Z5345,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1848,(R (R (R (R Z6997 u28 28) u44 44) u92 92) u108 108),Z1848,Z1848⟩,(R u127 Z2862 127)⟩,⟨⟨(R u71 Z370 71),Z4632,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1191,(R (R Z5536 u50 50) u114 114),Z1191,Z1191⟩,⟨(R u71 Z2018 71),(R (R Z7444 u28 28) u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3327⟩,⟨⟨Z557,Z4864,Z557,Z557⟩,⟨Z1487,Z5736,Z1487,Z1487⟩,⟨(R (R Z2240 u108 108) u123 123),Z7801,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,Z3579⟩,⟨⟨Z777,(R (R Z5018 u78 78) u120 120),Z777,Z777⟩,⟨(R u65 Z1694 65),(R (R (R Z5860 u50 50) u114 114) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2524 57),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4064 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R (R Z5202 u50 50) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1759 u114 114),(R (R Z6840 u28 28) u92 92),(R Z1759 u114 114),(R Z1759 u114 114)⟩,Z2649⟩,⟨⟨Z268,(R (R Z4400 u50 50) u114 114),Z268,Z268⟩,⟨Z1072,Z5401,Z1072,Z1072⟩,⟨Z1900,(R (R Z7141 u44 44) u108 108),Z1900,Z1900⟩,(R u57 Z2947 57)⟩,⟨⟨Z452,(R Z4698 u120 120),Z452,Z452⟩,⟨(R u57 Z1253 57),(R (R Z5575 u50 50) u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2077 u120 120),(R (R Z7562 u44 44) u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3412⟩,⟨⟨Z621,(R Z4926 u78 78),Z621,Z621⟩,⟨Z1574,(R (R (R Z5776 u50 50) u114 114) u120 120),Z1574,Z1574⟩,(R u126 Z2386 126),Z3642⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4190,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z891 84),(R (R Z5279 u50 50) u114 114),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1794,(R (R Z6891 u28 28) u92 92),Z1794,Z1794⟩,(R u84 Z2702 84)⟩,⟨⟨(R u71 Z325 71),Z4478,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1110,(R Z5461 u120 120),Z1110,Z1110⟩,⟨(R u54 Z1930 54),(R (R Z7211 u44 44) u108 108),(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R (R (R Z3118 u108 108) u122 122) u123 123)⟩,⟨⟨Z486,Z4768,Z486,Z486⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5638 u50 50) u114 114),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2121 121),(R (R (R (R Z7693 u28 28) u44 44) u92 92) u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3456⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4963 u78 78) u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u127 Z1595 127),(R Z5808 u120 120),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u127 Z2437 127),Z3752⟩⟩,⟨⟨⟨Z87,Z4278,Z87,Z87⟩,⟨(R u84 Z952 84),Z5322,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1822,(R (R Z6942 u44 44) u108 108),Z1822,Z1822⟩,(R Z2771 u125 125)⟩,⟨⟨(R u7 Z341 7),(R (R Z4567 u50 50) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),(R (R Z5495 u50 50) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1977,(R (R Z7343 u28 28) u92 92),Z1977,Z1977⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z529,(R (R Z4820 u50 50) u114 114),Z529,Z529⟩,⟨(R (R Z1389 u92 92) u123 123),(R (R (R Z5695 u50 50) u114 114) u120 120),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨(R Z2187 u122 122),(R (R Z7754 u28 28) u92 92),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3524⟩,⟨⟨(R u71 Z746 71),(R Z4995 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1654 u92 92),(R (R Z5838 u50 50) u114 114),(R Z1654 u92 92),(R Z1654 u92 92)⟩,Z2495,Z3854⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4340,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1019 84),(R (R Z5367 u50 50) u114 114),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1856,(R (R Z7032 u44 44) u108 108),Z1856,Z1856⟩,(R u127 Z2866 127)⟩,⟨⟨(R u1 Z398 1),Z4644,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1205 u20 20),(R (R Z5545 u50 50) u114 114),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2023 71),(R (R (R (R Z7449 u28 28) u44 44) u92 92) u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3339⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4871,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1497 u125 125),(R (R Z5741 u50 50) u114 114),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7813 u44 44) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3595⟩,⟨⟨Z791,(R Z5025 u78 78),Z791,Z791⟩,⟨(R u65 Z1701 65),Z6719,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2548 121),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4074 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),Z5218,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1763 u114 114),(R (R Z6846 u28 28) u92 92),(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z2658⟩,⟨⟨Z289,(R Z4412 u120 120),Z289,Z289⟩,⟨Z1077,(R (R Z5406 u50 50) u114 114),Z1077,Z1077⟩,⟨Z1908,(R (R Z7154 u44 44) u108 108),Z1908,Z1908⟩,(R u121 Z2963 121)⟩,⟨⟨Z458,Z4716,Z458,Z458⟩,⟨(R u121 Z1270 121),(R Z5584 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2081 u120 120),(R (R (R (R Z7593 u28 28) u44 44) u92 92) u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3425⟩,⟨⟨(R Z647 u78 78),(R (R Z4934 u78 78) u120 120),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1581,Z5784,Z1581,Z1581⟩,Z2401,Z3680⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4218,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z904 84),(R (R Z5292 u50 50) u114 114),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1802,Z6896,Z1802,Z1802⟩,(R u54 Z2723 54)⟩,⟨⟨(R u71 Z329 71),(R (R Z4492 u50 50) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1119,(R Z5470 u120 120),Z1119,Z1119⟩,⟨(R u54 Z1940 54),(R (R Z7248 u28 28) u92 92),(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z491 u78 78),Z4780,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R Z1336 u92 92) u122 122),(R (R Z5657 u50 50) u114 114),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R u121 Z2128 121),(R (R Z7734 u28 28) u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3488⟩,⟨⟨(R u7 Z714 7),(R Z4972 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,Z5818,Z1606,Z1606⟩,(R u127 Z2443 127),Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4291 u50 50) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z997 84),Z5332,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1830,Z6980,Z1830,Z1830⟩,(R u62 (R u54 Z2786 54) 62)⟩,⟨⟨(R u71 Z362 71),(R (R Z4597 u50 50) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R Z5503 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),(R (R (R (R Z7358 u28 28) u44 44) u92 92) u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3303 126)⟩,⟨⟨Z541,(R (R Z4832 u50 50) u114 114),Z541,Z541⟩,⟨(R Z1393 u123 123),(R Z5714 u120 120),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2210 u44 44),(R (R Z7761 u28 28) u92 92),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3563⟩,⟨⟨Z754,(R Z5007 u78 78),Z754,Z754⟩,⟨(R Z1658 u92 92),(R Z5844 u120 120),(R Z1658 u92 92),(R Z1658 u92 92)⟩,(R Z2503 u108 108),Z3861⟩⟩,⟨⟨⟨Z189,Z4350,Z189,Z189⟩,⟨Z1023,Z5375,Z1023,Z1023⟩,⟨(R Z1866 u108 108),(R (R Z7064 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u54 Z2882 54)⟩,⟨⟨(R u65 Z422 65),(R (R Z4675 u50 50) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1213 84),(R (R Z5553 u50 50) u114 114),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2042,Z7466,Z2042,Z2042⟩,Z3353⟩,⟨⟨Z583,Z4881,Z583,Z583⟩,⟨(R u126 Z1533 126),(R Z5750 u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2325,(R (R Z7833 u44 44) u108 108),Z2325,Z2325⟩,Z3611⟩,⟨⟨Z803,(R (R (R Z5036 u50 50) u78 78) u114 114),Z803,Z803⟩,⟨Z1712,(R (R Z6754 u28 28) u92 92),Z1712,Z1712⟩,Z2613,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4042,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z808 u78 78),(R (R (R Z5043 u50 50) u78 78) u114 114),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1739,Z6786,Z1739,Z1739⟩,Z2635⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4364,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1053,Z5385,Z1053,Z1053⟩,⟨Z1871,(R (R Z7085 u28 28) u92 92),Z1871,Z1871⟩,(R u54 Z2891 54)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4681 u50 50) u114 114) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1232 u120 120),Z5564,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2057,(R (R Z7484 u44 44) u108 108),Z2057,Z2057⟩,Z3375⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R (R Z4889 u50 50) u114 114),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R Z1547 u78 78),Z5766,(R Z1547 u78 78),(R Z1547 u78 78)⟩,(R Z2344 u125 125),Z3618⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4086 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R Z5232 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1773,Z6864,Z1773,Z1773⟩,(R Z2665 u123 123)⟩,⟨⟨(R u7 Z317 7),(R (R Z4447 u50 50) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1088,(R Z5428 u120 120),Z1088,Z1088⟩,⟨Z1920,(R (R Z7178 u28 28) u92 92),Z1920,Z1920⟩,(R u57 Z3032 57)⟩,⟨⟨Z463,(R Z4738 u78 78),Z463,Z463⟩,⟨(R u121 Z1279 121),(R (R Z5611 u50 50) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2095 57),(R (R Z7645 u28 28) u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3437⟩,⟨⟨Z654,(R Z4945 u78 78),Z654,Z654⟩,⟨(R u127 Z1586 127),(R Z5793 u120 120),(R u127 Z1586 127),(R u127 Z1586 127)⟩,Z2428,Z3713⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4248,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z935,(R (R (R Z5300 u50 50) u114 114) u120 120),Z935,Z935⟩,⟨Z1814,(R (R Z6907 u28 28) u92 92),Z1814,Z1814⟩,Z2758⟩,⟨⟨Z334,(R Z4542 u120 120),Z334,Z334⟩,⟨(R Z1128 u118 118),(R (R Z5482 u50 50) u114 114),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1963,(R (R Z7288 u44 44) u108 108),Z1963,Z1963⟩,(R u127 Z3246 127)⟩,⟨⟨Z515,Z4792,Z515,Z515⟩,⟨Z1341,(R Z5669 u120 120),Z1341,Z1341⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z7743 u28 28) u92 92),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3500⟩,⟨⟨(R u7 Z725 7),(R Z4977 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5824 u50 50) u114 114),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3774⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4306,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1006 84),Z5338,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1844 u44 44),(R (R Z6994 u28 28) u92 92),(R Z1844 u44 44),(R Z1844 u44 44)⟩,Z2831⟩,⟨⟨(R u71 Z367 71),(R (R Z4627 u50 50) u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),Z5519,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2012 71),(R (R Z7413 u28 28) u92 92),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3323⟩,⟨⟨Z547,Z4857,Z547,Z547⟩,⟨(R (R Z1472 u30 30) u61 61),Z5728,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2236 u108 108) u123 123),(R (R Z7792 u44 44) u108 108),(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,Z3572⟩,⟨⟨Z771,(R Z5014 u78 78),Z771,Z771⟩,⟨(R u1 Z1672 1),(R (R Z5855 u50 50) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2518 57),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4059 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R (R Z5051 u78 78) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1751,Z6795,Z1751,Z1751⟩,Z2643⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4386,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1062,Z5395,Z1062,Z1062⟩,⟨Z1894,(R (R Z7128 u28 28) u92 92),Z1894,Z1894⟩,(R u57 Z2940 57)⟩,⟨⟨Z446,(R (R Z4686 u50 50) u114 114),Z446,Z446⟩,⟨(R u57 Z1244 57),(R (R Z5572 u50 50) u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2069,(R (R Z7524 u28 28) u92 92),Z2069,Z2069⟩,Z3385⟩,⟨⟨Z605,(R Z4898 u120 120),Z605,Z605⟩,⟨Z1556,Z5772,Z1556,Z1556⟩,(R u126 Z2377 126),Z3635⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4100 u50 50) u78 78) u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z885 u20 20),(R (R Z5271 u50 50) u114 114),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1791,Z6876,Z1791,Z1791⟩,Z2674⟩,⟨⟨(R u71 Z321 71),Z4473,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1103,(R Z5440 u120 120),Z1103,Z1103⟩,⟨Z1925,Z7203,Z1925,Z1925⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z480,(R Z4747 u78 78),Z480,Z480⟩,⟨Z1296,(R (R Z5626 u50 50) u114 114),Z1296,Z1296⟩,⟨(R u121 Z2115 121),(R (R Z7683 u44 44) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3451⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4952 u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1591,(R (R Z5803 u50 50) u114 114),Z1591,Z1591⟩,(R u127 Z2433 127),Z3735⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4260,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z947 84),Z5313,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1818,(R (R Z6928 u44 44) u108 108),Z1818,Z1818⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u7 Z338 7),Z4561,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),Z5490,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1974 u118 118),(R (R Z7310 u28 28) u92 92),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨Z523,(R (R Z4807 u50 50) u114 114),Z523,Z523⟩,⟨(R Z1365 u28 28),Z5691,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R (R (R Z7750 u28 28) u44 44) u92 92) u108 108),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3517⟩,⟨⟨(R u71 Z740 71),(R Z4987 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1646,(R Z5829 u120 120),Z1646,Z1646⟩,Z2482,Z3830⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4322,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1015 84),(R (R Z5346 u50 50) u114 114),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1850,(R (R Z6999 u28 28) u92 92),Z1850,Z1850⟩,Z2863⟩,⟨⟨Z386,Z4634,Z386,Z386⟩,⟨Z1196,(R Z5539 u120 120),Z1196,Z1196⟩,⟨(R u71 Z2019 71),(R (R Z7445 u28 28) u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3333⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4865 u120 120),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1490,(R (R Z5738 u50 50) u114 114),Z1490,Z1490⟩,⟨(R Z2241 u123 123),(R (R Z7808 u44 44) u108 108),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3589⟩,⟨⟨Z778,(R Z5019 u78 78),Z778,Z778⟩,⟨(R u65 Z1695 65),(R Z5863 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2530 u50 50),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4066 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z825 1),(R Z5205 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1760,(R (R Z6841 u28 28) u92 92),Z1760,Z1760⟩,Z2651⟩,⟨⟨Z270,Z4408,Z270,Z270⟩,⟨Z1073,(R (R Z5403 u50 50) u114 114),Z1073,Z1073⟩,⟨Z1902,Z7146,Z1902,Z1902⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z453,(R Z4700 u120 120),Z453,Z453⟩,⟨(R u57 Z1254 57),(R Z5578 u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2078,(R (R Z7588 u28 28) u92 92),Z2078,Z2078⟩,Z3413⟩,⟨⟨Z625,(R Z4927 u78 78),Z625,Z625⟩,⟨(R Z1577 u63 63),(R (R Z5777 u50 50) u114 114),(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R u126 Z2388 126),Z3654⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4191,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z892 84),(R Z5282 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1796,Z6892,Z1796,Z1796⟩,(R u84 Z2712 84)⟩,⟨⟨(R u71 Z326 71),(R (R Z4489 u50 50) u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1113,Z5466,Z1113,Z1113⟩,⟨Z1931,Z7225,Z1931,Z1931⟩,(R (R (R (R Z3120 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R Z487 u78 78),Z4773,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5639 u50 50) u114 114),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2123 121),(R (R Z7723 u44 44) u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3458⟩,⟨⟨(R u7 Z707 7),(R Z4966 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1597 127),(R Z5811 u120 120),(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u127 Z2439 127),Z3756⟩⟩,⟨⟨⟨Z88,Z4282,Z88,Z88⟩,⟨Z958,Z5327,Z958,Z958⟩,⟨Z1824,Z6957,Z1824,Z1824⟩,(R u62 (R u54 Z2774 54) 62)⟩,⟨⟨(R u7 Z342 7),(R (R Z4568 u50 50) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5496 u50 50) u114 114) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1981 7),(R (R Z7353 u28 28) u92 92),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z535,Z4822,Z535,Z535⟩,⟨(R (R Z1390 u92 92) u123 123),(R (R Z5696 u50 50) u114 114),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R (R (R Z7755 u28 28) u44 44) u92 92) u108 108),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,Z3545⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4996 u50 50) u78 78) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1655 u92 92),(R (R Z5839 u50 50) u114 114),(R Z1655 u92 92),(R Z1655 u92 92)⟩,Z2500,Z3858⟩⟩,⟨⟨⟨Z185,(R (R Z4346 u50 50) u114 114),Z185,Z185⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5370 u120 120),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1857,(R (R Z7049 u44 44) u108 108),Z1857,Z1857⟩,(R u127 Z2868 127)⟩,⟨⟨(R u65 Z415 65),(R (R Z4650 u50 50) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1206,Z5547,Z1206,Z1206⟩,⟨Z2030,(R (R Z7451 u28 28) u92 92),Z2030,Z2030⟩,Z3341⟩,⟨⟨Z573,Z4872,Z573,Z573⟩,⟨(R Z1498 u125 125),(R Z5744 u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z7823 u44 44) u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3606⟩,⟨⟨Z794,(R (R Z5026 u78 78) u120 120),Z794,Z794⟩,⟨(R u65 Z1703 65),Z6720,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2550 121),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4076 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),(R Z5219 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1764 u114 114),Z6856,(R Z1764 u114 114),(R Z1764 u114 114)⟩,(R Z2660 u123 123)⟩,⟨⟨Z292,Z4414,Z292,Z292⟩,⟨Z1079,Z5421,Z1079,Z1079⟩,⟨Z1909,Z7158,Z1909,Z1909⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z459,(R Z4724 u120 120),Z459,Z459⟩,⟨(R u121 Z1271 121),(R (R Z5592 u50 50) u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2082 u120 120),(R (R Z7596 u28 28) u92 92),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3427⟩,⟨⟨(R Z649 u78 78),(R Z4938 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1582,(R Z5786 u120 120),Z1582,Z1582⟩,Z2402,Z3689⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4231 u50 50) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z907,Z5294,Z907,Z907⟩,⟨Z1803,(R (R Z6897 u44 44) u108 108),Z1803,Z1803⟩,(R u54 Z2726 54)⟩,⟨⟨(R u71 Z330 71),Z4506,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1124 u118 118),Z5471,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1951,(R (R Z7250 u28 28) u92 92),Z1951,Z1951⟩,(R u126 Z3203 126)⟩,⟨⟨(R Z492 u78 78),(R Z4781 u120 120),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R Z1337 u92 92) u122 122),Z5661,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z2131,(R (R (R (R Z7737 u28 28) u44 44) u92 92) u108 108),Z2131,Z2131⟩,Z3489⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4973 u50 50) u78 78) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,Z5819,Z1614,Z1614⟩,(R u127 Z2444 127),Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4292 u50 50) u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z999 84),Z5333,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1831,(R (R Z6982 u28 28) u92 92),Z1831,Z1831⟩,(R u62 (R u54 Z2787 54) 62)⟩,⟨⟨(R u71 Z363 71),(R (R Z4598 u50 50) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),(R Z5506 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1995 7),(R (R Z7360 u28 28) u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3306 126)⟩,⟨⟨Z543,Z4834,Z543,Z543⟩,⟨Z1447,(R (R Z5719 u50 50) u114 114),Z1447,Z1447⟩,⟨(R Z2212 u44 44),(R (R (R (R Z7763 u28 28) u44 44) u92 92) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3564⟩,⟨⟨Z758,(R Z5008 u78 78),Z758,Z758⟩,⟨Z1659,(R Z5847 u120 120),Z1659,Z1659⟩,Z2504,Z3862⟩⟩,⟨⟨⟨Z194,Z4354,Z194,Z194⟩,⟨Z1032,(R (R Z5376 u50 50) u114 114),Z1032,Z1032⟩,⟨Z1867,Z7070,Z1867,Z1867⟩,Z2884⟩,⟨⟨(R u65 Z424 65),(R (R Z4676 u50 50) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1219 84),Z5555,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2044,(R (R Z7470 u44 44) u108 108),Z2044,Z2044⟩,Z3357⟩,⟨⟨(R Z593 u92 92),(R (R Z4883 u50 50) u114 114),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u126 Z1535 126),(R (R Z5755 u50 50) u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2332,(R (R Z7844 u44 44) u108 108),Z2332,Z2332⟩,Z3613⟩,⟨⟨Z804,(R Z5038 u78 78),Z804,Z804⟩,⟨Z1714,(R (R Z6760 u44 44) u108 108),Z1714,Z1714⟩,Z2620,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4044,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z809,(R (R (R (R Z5044 u50 50) u78 78) u114 114) u120 120),Z809,Z809⟩,⟨Z1740,(R (R Z6789 u44 44) u108 108),Z1740,Z1740⟩,Z2637⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4370,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1054,Z5390,Z1054,Z1054⟩,⟨Z1879,(R (R Z7103 u44 44) u108 108),Z1879,Z1879⟩,(R u54 Z2894 54)⟩,⟨⟨Z436,(R (R (R Z4682 u50 50) u114 114) u120 120),Z436,Z436⟩,⟨Z1235,(R (R Z5566 u50 50) u114 114),Z1235,Z1235⟩,⟨Z2058,(R (R Z7502 u28 28) u92 92),Z2058,Z2058⟩,Z3376⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R (R Z4890 u50 50) u114 114),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨Z1553,(R (R Z5768 u50 50) u114 114),Z1553,Z1553⟩,(R Z2345 u125 125),Z3619⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4092 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),(R (R Z5241 u50 50) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1779,(R (R Z6865 u44 44) u108 108),Z1779,Z1779⟩,Z2666⟩,⟨⟨(R u71 Z318 71),(R (R Z4448 u50 50) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u54 Z1089 54),Z5434,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1921,(R (R Z7192 u28 28) u92 92),Z1921,Z1921⟩,(R u57 Z3034 57)⟩,⟨⟨Z469,(R Z4739 u78 78),Z469,Z469⟩,⟨(R u121 Z1280 121),Z5617,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2097 57),(R (R (R (R Z7648 u28 28) u44 44) u92 92) u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3445⟩,⟨⟨Z657,(R (R (R Z4946 u50 50) u78 78) u114 114),Z657,Z657⟩,⟨(R u127 Z1588 127),(R (R Z5796 u50 50) u114 114),(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2429,Z3715⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4254,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z938 u20 20),(R (R Z5301 u50 50) u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1815,Z6920,Z1815,Z1815⟩,Z2761⟩,⟨⟨(R u7 Z335 7),(R Z4544 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),Z5483,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1965,Z7295,Z1965,Z1965⟩,(R u127 Z3247 127)⟩,⟨⟨Z517,(R (R Z4793 u50 50) u114 114),Z517,Z517⟩,⟨Z1358,(R (R Z5674 u50 50) u114 114),Z1358,Z1358⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R (R Z7744 u28 28) u44 44) u92 92) u108 108),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3501⟩,⟨⟨(R u71 Z733 71),(R Z4979 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5825 u50 50) u114 114) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3789⟩⟩,⟨⟨⟨Z141,Z4314,Z141,Z141⟩,⟨(R u84 Z1008 84),Z5342,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1845,(R (R Z6995 u28 28) u92 92),Z1845,Z1845⟩,Z2837⟩,⟨⟨(R u71 Z368 71),(R (R Z4628 u50 50) u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,(R (R Z5526 u50 50) u114 114),Z1182,Z1182⟩,⟨(R u71 Z2013 71),Z7421,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3325⟩,⟨⟨Z548,Z4860,Z548,Z548⟩,⟨Z1484,Z5730,Z1484,Z1484⟩,⟨(R (R Z2238 u108 108) u123 123),Z7798,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,Z3574⟩,⟨⟨Z774,(R (R (R Z5015 u50 50) u78 78) u114 114),Z774,Z774⟩,⟨(R u65 Z1689 65),(R (R (R Z5857 u50 50) u114 114) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2521 57),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4060 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),Z5197,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1753,Z6818,Z1753,Z1753⟩,Z2645⟩,⟨⟨Z247,Z4396,Z247,Z247⟩,⟨Z1067,(R (R Z5397 u50 50) u114 114),Z1067,Z1067⟩,⟨Z1898,(R (R Z7132 u28 28) u92 92),Z1898,Z1898⟩,(R u57 Z2941 57)⟩,⟨⟨Z447,(R (R Z4687 u50 50) u114 114),Z447,Z447⟩,⟨(R u57 Z1245 57),(R (R Z5573 u50 50) u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2071,(R (R (R (R Z7527 u28 28) u44 44) u92 92) u108 108),Z2071,Z2071⟩,Z3386⟩,⟨⟨Z609,(R Z4901 u120 120),Z609,Z609⟩,⟨Z1558,(R (R Z5774 u50 50) u114 114),Z1558,Z1558⟩,(R u126 Z2380 126),Z3639⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4114 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z887 u20 20) u50 50),Z5273,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1792,(R (R Z6879 u44 44) u108 108),Z1792,Z1792⟩,Z2683⟩,⟨⟨(R u71 Z322 71),Z4474,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1104,(R (R Z5448 u50 50) u114 114),Z1104,Z1104⟩,⟨(R u54 Z1927 54),Z7204,(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z481,(R (R Z4748 u78 78) u120 120),Z481,Z481⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5632 u50 50) u114 114),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2117 121),(R (R Z7690 u28 28) u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3452⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4954 u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u127 Z1592 127),(R (R (R Z5804 u50 50) u114 114) u120 120),(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2434,Z3737⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4266,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z948 84),Z5314,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1819,Z6934,Z1819,Z1819⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u7 Z339 7),Z4563,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),Z5492,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1975 u118 118),(R (R Z7322 u28 28) u92 92),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨Z525,Z4809,Z525,Z525⟩,⟨Z1379,(R (R Z5693 u50 50) u114 114),Z1379,Z1379⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R Z7752 u28 28) u92 92),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,Z3519⟩,⟨⟨(R u71 Z742 71),(R (R Z4988 u78 78) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1652,(R Z5832 u120 120),Z1652,Z1652⟩,Z2489,Z3833⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4330,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5350,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1851,(R (R Z7018 u44 44) u108 108),Z1851,Z1851⟩,Z2864⟩,⟨⟨(R u1 Z389 1),Z4636,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1197,Z5540,Z1197,Z1197⟩,⟨(R u71 Z2021 71),(R (R Z7446 u28 28) u92 92),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3335⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4866,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1495 u125 125),(R (R Z5739 u50 50) u114 114),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2295,Z7810,Z2295,Z2295⟩,Z3591⟩,⟨⟨Z780,(R (R (R Z5023 u50 50) u78 78) u114 114),Z780,Z780⟩,⟨(R u65 Z1698 65),(R Z5869 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2544 121),(R Z3974 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4068 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),Z5211,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1761 u114 114),(R (R Z6843 u28 28) u92 92),(R Z1761 u114 114),(R Z1761 u114 114)⟩,Z2652⟩,⟨⟨Z285,(R Z4409 u120 120),Z285,Z285⟩,⟨Z1075,(R (R Z5404 u50 50) u114 114),Z1075,Z1075⟩,⟨Z1903,Z7147,Z1903,Z1903⟩,(R u121 Z2961 121)⟩,⟨⟨Z456,(R Z4710 u120 120),Z456,Z456⟩,⟨(R u121 Z1265 121),(R Z5581 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2079 u120 120),(R (R Z7590 u28 28) u92 92),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3422⟩,⟨⟨Z644,(R (R (R Z4931 u50 50) u78 78) u114 114),Z644,Z644⟩,⟨(R Z1579 u63 63),(R Z5780 u120 120),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u126 Z2391 126),Z3656⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4192,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z901 84),(R (R Z5286 u50 50) u114 114),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1797,Z6893,Z1797,Z1797⟩,(R (R Z2713 u114 114) u120 120)⟩,⟨⟨(R u71 Z327 71),(R (R Z4490 u50 50) u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1114,(R (R Z5467 u50 50) u114 114),Z1114,Z1114⟩,⟨(R u54 Z1934 54),Z7227,(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R (R (R (R Z3121 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R Z488 u78 78),Z4774,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1322,(R (R (R Z5640 u50 50) u114 114) u120 120),Z1322,Z1322⟩,⟨(R u121 Z2125 121),(R (R Z7728 u44 44) u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3471⟩,⟨⟨(R u7 Z710 7),(R Z4968 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1598 127),(R Z5814 u120 120),(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2440,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4289 u50 50) u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z961,Z5328,Z961,Z961⟩,⟨Z1825,(R (R Z6972 u28 28) u92 92),Z1825,Z1825⟩,(R u62 (R u54 Z2780 54) 62)⟩,⟨⟨(R u7 Z344 7),Z4582,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),(R (R Z5497 u50 50) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1986 7),(R (R Z7355 u28 28) u92 92),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z538,(R Z4823 u120 120),Z538,Z538⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z5705 u120 120),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨Z2189,(R (R Z7757 u28 28) u92 92),Z2189,Z2189⟩,Z3546⟩,⟨⟨(R u71 Z749 71),(R Z4997 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1656,(R (R (R Z5840 u50 50) u114 114) u120 120),Z1656,Z1656⟩,(R Z2501 u108 108),Z3859⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4347 u50 50) u114 114),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5371,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1860,Z7056,Z1860,Z1860⟩,(R u127 Z2869 127)⟩,⟨⟨(R u65 Z418 65),Z4668,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1209 84),(R Z5548 u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2035,Z7459,Z2035,Z2035⟩,Z3351⟩,⟨⟨Z574,(R (R Z4877 u50 50) u114 114),Z574,Z574⟩,⟨(R Z1499 u125 125),(R Z5747 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7825,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3609⟩,⟨⟨Z801,(R Z5029 u78 78),Z801,Z801⟩,⟨(R u65 Z1704 65),(R (R Z6727 u44 44) u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2551 121),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4081 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),Z5224,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1766,Z6858,Z1766,Z1766⟩,(R Z2661 u123 123)⟩,⟨⟨(R Z294 u78 78),Z4416,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u54 Z1080 54),Z5424,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1911,(R (R Z7163 u44 44) u108 108),Z1911,Z1911⟩,(R u57 Z3020 57)⟩,⟨⟨Z460,(R Z4734 u78 78),Z460,Z460⟩,⟨(R u121 Z1274 121),(R (R Z5602 u50 50) u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2083,(R (R Z7628 u44 44) u108 108),Z2083,Z2083⟩,Z3428⟩,⟨⟨(R Z650 u78 78),(R Z4939 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u127 Z1583 127),(R (R Z5790 u50 50) u114 114),(R u127 Z1583 127),(R u127 Z1583 127)⟩,Z2403,Z3707⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4232 u50 50) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z915 u114 114),(R Z5295 u120 120),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1805,Z6903,Z1805,Z1805⟩,(R u54 Z2729 54)⟩,⟨⟨(R u71 Z331 71),(R (R Z4530 u50 50) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1125 u118 118),(R (R Z5475 u50 50) u114 114),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1954,(R (R Z7252 u28 28) u92 92),Z1954,Z1954⟩,(R u126 Z3209 126)⟩,⟨⟨Z493,Z4785,Z493,Z493⟩,⟨(R (R Z1338 u92 92) u122 122),Z5664,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2136,(R (R Z7738 u28 28) u92 92),Z2136,Z2136⟩,Z3491⟩,⟨⟨(R u7 Z719 7),(R Z4974 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5820 u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u127 Z2446 127),Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4302 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1000 84),(R (R Z5334 u50 50) u114 114),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1834,Z6990,Z1834,Z1834⟩,(R u62 (R u54 Z2792 54) 62)⟩,⟨⟨(R u71 Z364 71),Z4608,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),Z5511,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1998,(R (R Z7366 u44 44) u108 108),Z1998,Z1998⟩,Z3317⟩,⟨⟨Z544,(R Z4835 u120 120),Z544,Z544⟩,⟨Z1461,(R Z5722 u120 120),Z1461,Z1461⟩,⟨(R Z2213 u44 44),(R (R (R (R Z7764 u28 28) u44 44) u92 92) u108 108),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3566⟩,⟨⟨Z764,(R (R Z5009 u78 78) u120 120),Z764,Z764⟩,⟨(R u1 Z1663 1),(R Z5850 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2505 u108 108),Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4358 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1038,(R Z5379 u120 120),Z1038,Z1038⟩,⟨(R Z1868 u108 108),(R (R Z7072 u28 28) u92 92),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2885⟩,⟨⟨(R u65 Z427 65),(R (R Z4677 u50 50) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1220 84),(R Z5556 u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2047,Z7472,Z2047,Z2047⟩,Z3359⟩,⟨⟨(R Z594 u108 108),Z4885,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u126 Z1539 126),Z5761,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2334,(R (R Z7845 u44 44) u108 108),Z2334,Z2334⟩,Z3614⟩,⟨⟨(R Z805 u78 78),(R (R Z5039 u78 78) u120 120),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1723,(R (R Z6769 u28 28) u92 92),Z1723,Z1723⟩,Z2623,(R (R Z4026 u50 50) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27809 ok27809)
