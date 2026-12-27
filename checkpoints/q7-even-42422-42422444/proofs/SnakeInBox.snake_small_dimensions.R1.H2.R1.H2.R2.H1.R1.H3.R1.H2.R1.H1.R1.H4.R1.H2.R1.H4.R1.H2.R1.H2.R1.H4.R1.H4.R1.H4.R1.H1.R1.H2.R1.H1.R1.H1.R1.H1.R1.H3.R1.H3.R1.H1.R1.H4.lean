import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s39850 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260721) (lf 57349) (lf 57349)) (node (lf 14966841503) (lf 12885426183) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 7896125296833490157620) (lf 1613893) (lf 1613893)) (node (lf 1585320401457250336) (lf 7453178237092054122508) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1187977) (lf 3277145) (lf 1187977) (lf 1187977)) (node (lf 1035927981061849222) (lf 981901276328181844) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724033677) (lf 16107044922) (lf 114912724033677) (lf 114912724033677)) (node (lf 1621357445551800420) (lf 8560289130689348747284) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 14027202705) (lf 3359103) (lf 14027202705) (lf 14027202705)) (node (lf 16174686381) (lf 7896026204447548293148) (lf 16174686381) (lf 16174686381)) (node (lf 14698569923) (lf 126458467762266) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 8781587019075087368230) (lf 974899) (lf 974899))) (node (node (lf 14563942537) (lf 1116987274916986924) (lf 14563942537) (lf 14563942537)) (node (lf 11584834534455804051498) (lf 7896071249239915102252) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 16711950553) (lf 1103463281961631756) (lf 16711950553) (lf 16711950553)) (lf 3260675))) (node (node (node (lf 1335429) (lf 3309881) (lf 1335429) (lf 1335429)) (node (lf 123708011454621) (lf 105559827677191) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630687883331) (lf 9150548929844295155764) (lf 56630687883331) (lf 56630687883331)) (node (lf 6913024035) (lf 7453232280287582666764) (lf 6913024035) (lf 6913024035))) (node (node (lf 112710479093893) (lf 3514795) (lf 112710479093893) (lf 112710479093893)) (node (lf 1400875) (lf 1080981567373705302) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 123158187999296) (lf 7449731147) (lf 7449731147)) (node (lf 15235375275) (lf 6272613645666841002010) (lf 15235375275) (lf 15235375275))) (node (node (lf 14161240211) (lf 85765799510023) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 7822284264148849655836) (lf 12282388643) (lf 12282388643)) (node (lf 9003002017000365523092) (lf 9150621000632472748108) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 991349) (lf 8191291214212866113584) (lf 991349) (lf 991349))) (node (node (lf 711654513434574986) (lf 981883683873701940) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 35738356244535) (lf 8265096202707324796972) (lf 35738356244535) (lf 35738356244535)) (node (lf 999920078253867162) (lf 8191029983444245594120) (lf 999920078253867162) (lf 999920078253867162)) (lf 3211535))) (node (node (node (lf 4630585349) (lf 3227973) (lf 4630585349) (lf 4630585349)) (node (lf 12013838499) (lf 14630838362) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 116560447045686) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61029942616103) (lf 7674701295563557027852) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 385055) (lf 3244399) (lf 385055) (lf 385055)) (node (lf 97318390292645) (lf 131948912345099) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192781) (lf 8855401031261475225664) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584210991) (lf 7231979445490303877146) (lf 7584210991) (lf 7584210991))) (node (node (lf 14295474325) (lf 981870490002604060) (lf 14295474325) (lf 14295474325)) (node (lf 1499191) (lf 954848889621086236) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 9150666041026793046100) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798647) (lf 8560262135479863541828) (lf 7986798647) (lf 7986798647))) (node (node (lf 88521223397517) (lf 918834388870463542) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581121) (lf 8486322028001467220020) (lf 1581121) (lf 1581121)) (node (lf 53332690034775) (lf 8560289124092278980616) (lf 53332690034775) (lf 53332690034775)) (lf 3391773))) (node (node (node (lf 7231862348606289805445) (lf 3440973) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517413499043) (lf 16107266160) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388921925) (lf 12885426234) (lf 44535388921925) (lf 44535388921925)) (node (lf 127008828350631) (lf 8781650055176219508748) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288473613) (lf 3252619) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 9150359765465805717532) (lf 7449468971) (lf 7449468971)) (node (lf 8855446076609906966672) (lf 136353133035596) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192107241) (lf 7674701306558673305632) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282159251) (lf 11543085067) (lf 12282159251) (lf 12282159251)) (node (lf 1107989974220161190) (lf 7822230229749414133804) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332287348821) (lf 8486511200076538052698) (lf 53332287348821) (lf 53332287348821)) (lf 1121531563521933528)) (node (node (lf 2080595991) (lf 1116992772475125814) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 8043645206227906461748) (lf 4765294659) (lf 4765294659)) (node (lf 123710025162911) (lf 8781316788803793485836) (lf 123710025162911) (lf 123710025162911)) (lf 3227943)))) (node (node (node (node (lf 548869) (lf 3391797) (lf 548869) (lf 548869)) (node (lf 53330676293661) (lf 918839882200645639) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042021381) (lf 8855355988668131672116) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025179297) (lf 8559982881516640485388) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 352267) (lf 3440987) (lf 352267) (lf 352267)) (node (lf 11879637129) (lf 116554944118795) (lf 11879637129) (lf 11879637129)) (node (lf 8117504253868195217548) (lf 1008922871206674490) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803303) (lf 7305658333195195957270) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1812111379) (lf 3473791) (lf 1812111379) (lf 1812111379)) (node (lf 16174817457) (lf 864776894657544220) (lf 16174817457) (lf 16174817457)) (node (lf 48933972254741) (lf 126458870415456) (lf 48933972254741) (lf 48933972254741)) (node (lf 13651122103079349665842) (lf 7674701312056231444522) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 118757323341960) (lf 98959939239947) (lf 118757323341960) (lf 118757323341960)) (node (lf 11584834533905444192282) (lf 9150449846254446313516) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1558297154224275530) (lf 855765300913094676) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3514795))) (node (node (node (lf 1597575) (lf 3473723) (lf 1597575) (lf 1597575)) (node (lf 123708011454609) (lf 1116998268757737483) (lf 123708011454609) (lf 123708011454609)) (node (lf 12027736550504854511622) (lf 8855446060660679245876) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1859779) (lf 7305676342096147333132) (lf 1859779) (lf 1859779))) (node (node (lf 7526974222789667537028) (lf 3457381) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11611234467) (lf 1008926169741606923) (lf 11611234467) (lf 11611234467)) (node (lf 14027448523) (lf 136352327729216) (lf 14027448523) (lf 14027448523)) (node (lf 129757540335786) (lf 7674566195271317061658) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 46731190509573) (lf 10470088732) (lf 46731190509573) (lf 46731190509573)) (node (lf 3557187621) (lf 9150449837458353291292) (lf 3557187621) (lf 3557187621)) (node (lf 52232775720983) (lf 8855401042256591503444) (lf 52232775720983) (lf 52232775720983)) (node (lf 2040053) (lf 8781623053369664536624) (lf 2040053) (lf 2040053))) (node (node (lf 981871590588432522) (lf 98965375451188) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4362592311) (lf 8265105209906579554348) (lf 4362592311) (lf 4362592311)) (node (lf 15101305051) (lf 6125039683181291503624) (lf 15101305051) (lf 15101305051)) (lf 3326223))) (node (node (node (lf 2483200005) (lf 3211591) (lf 2483200005) (lf 2483200005)) (node (lf 15235080355) (lf 15033491552) (lf 15235080355) (lf 15235080355)) (node (lf 113813212455107) (lf 12214632502) (lf 113813212455107) (lf 113813212455107)) (node (lf 56631493189671) (lf 8191246158425383026700) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1187979) (lf 3375473) (lf 1187979) (lf 1187979)) (node (lf 130304007577765) (lf 1117019160485757030) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396716465226540220432) (lf 8855446067257749012544) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507192058063) (lf 7674728324857902694426) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 99516339626117) (lf 1035913685531148316) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228309015) (lf 8265105201110486532124) (lf 4228309015) (lf 4228309015)) (node (lf 118211661586583) (lf 9150566962934502342742) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130743) (lf 8560226109981379395658) (lf 16712130743) (lf 16712130743))) (node (node (lf 88521223348365) (lf 981884783385329718) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356162593) (lf 954862082686664756) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510338127) (lf 6051198665889813790732) (lf 6510338127) (lf 6510338127)) (lf 3522845))) (node (node (node (lf 581639) (lf 3211601) (lf 581639) (lf 581639)) (node (lf 810742502000967812) (lf 954875276826345483) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1495239061920104516) (lf 981890277923356730) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 135805189808295) (lf 7010456383720266088468) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288604689) (lf 3449251) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 98966515908636) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 14227898452) (lf 5839167571) (lf 5839167571)) (node (lf 132507191877809) (lf 8560054952304818077732) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 118209782145171) (lf 954857688062918700) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362526773) (lf 8486313016404165951532) (lf 4362526773) (lf 4362526773)) (node (lf 1549291054346977364) (lf 1117012562409193562) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 1941725)) (node (node (lf 6375596055) (lf 1138746) (lf 6375596055) (lf 6375596055)) (node (lf 5570617411) (lf 8855301945472603127860) (lf 5570617411) (lf 5570617411)) (node (lf 8265145767599913156766) (lf 7010438364923710062604) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3162411)))) (node (node (node (node (lf 548875) (lf 3408183) (lf 548875) (lf 548875)) (node (lf 10805829789) (lf 954868683447631936) (lf 10805829789) (lf 10805829789)) (node (lf 117111747289221) (lf 954862083760619572) (lf 117111747289221) (lf 117111747289221)) (node (lf 1013431976714764496) (lf 6493974566855176880140) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1400971) (lf 3162463) (lf 1400971) (lf 1400971)) (node (lf 15637815461) (lf 1117009265149542484) (lf 15637815461) (lf 15637815461)) (node (lf 8707854109071898083468) (lf 1008923970718318650) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136355549880550) (lf 8191147084731138834454) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 82814444134824463330082835) (lf 105562444922887) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1466419) (lf 963856087936090140) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486509076) (lf 16107044964) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2007219) (lf 8560226092389193351210) (lf 2007219) (lf 2007219))) (node (node (lf 32437673631771) (lf 12080021511) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124061) (lf 119858310889516) (lf 4094124061) (lf 4094124061)) (node (lf 12765570287405265141786) (lf 999883787524096026) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3211529))) (node (node (node (lf 1335443) (lf 3244351) (lf 1335443) (lf 1335443)) (node (lf 2885984291) (lf 13690830859) (lf 2885984291) (lf 2885984291)) (node (lf 127008023044291) (lf 9150620987438333214772) (lf 127008023044291) (lf 127008023044291)) (node (lf 13134604255219359170628) (lf 8781415867995595816972) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 139275) (lf 3408231) (lf 139275) (lf 139275)) (node (lf 33538393350187) (lf 1117012562409111563) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893198023) (lf 7896161332227578953792) (lf 13893198023) (lf 13893198023)) (node (lf 1941677) (lf 7010510430214329516058) (lf 1941677) (lf 1941677))) (node (node (lf 10182981059645553156100) (lf 954848888546885639) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 3557072917) (lf 119857237147676) (lf 3557072917) (lf 3557072917)) (node (lf 65427317907527) (lf 8486511196778003169364) (lf 65427317907527) (lf 65427317907527)) (node (lf 991351) (lf 8191246185913173721150) (lf 991351) (lf 991351))) (node (node (lf 15944730714125) (lf 100059450884107) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341815) (lf 8486484153190006341676) (lf 4228341815) (lf 4228341815)) (node (lf 15101305045) (lf 8191102041038283653128) (lf 15101305045) (lf 15101305045)) (lf 3162391))) (node (node (node (lf 11074084997) (lf 3342663) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 1106020) (lf 1351717) (lf 1351717)) (node (lf 13758980291) (lf 8043735279319965663286) (lf 13758980291) (lf 13758980291)) (node (lf 108203214782563847118798886) (lf 8781559983183671934988) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1302667) (lf 3482023) (lf 1302667) (lf 1302667)) (node (lf 1062944631225090188) (lf 7084324429206577840156) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353743) (lf 9150620994035402981440) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913489) (lf 8191327230915257237530) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7822230220957683957892) (lf 810742494416699403) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642841255) (lf 1008892085149630492) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804116066455) (lf 9150593984532266614870) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 8560289163674697580624) (lf 2039929) (lf 2039929))) (node (node (lf 990879889489084556) (lf 1008906381418037302) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11806208975238779502624) (lf 98962757861428) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 6376087583) (lf 7010429357724455305228) (lf 6376087583) (lf 6376087583)) (lf 3277089))) (node (node (node (lf 1630343) (lf 3375445) (lf 1630343) (lf 1630343)) (node (lf 10847144907794593103878) (lf 112156897542151) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082885) (lf 1116998268757737530) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076843046387410583718) (lf 7010483405318030360596) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10805715085) (lf 3219847) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446929) (lf 8043591149838238384156) (lf 62126769446929) (lf 62126769446929)) (node (lf 5839151123) (lf 119861129461846) (lf 5839151123) (lf 5839151123)) (node (lf 1085498367919587536) (lf 8560226089090658467876) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10134659209) (lf 963864884028997643) (lf 10134659209) (lf 10134659209)) (node (lf 171528109342772) (lf 11543199788) (lf 171528109342772) (lf 171528109342772)) (node (lf 136903762043093) (lf 1117015860944076896) (lf 136903762043093) (lf 136903762043093)) (lf 210014640652350)) (node (node (lf 10805829783) (lf 117656804573242) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 117659824472116) (lf 14161584323) (lf 14161584323)) (node (lf 1004422578034032798) (lf 5903651734897633214476) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3375405)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178809) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329821) (lf 981890281211904064) (lf 12953329821) (lf 12953329821)) (node (lf 116561454579844) (lf 8265105214304626065460) (lf 116561454579844) (lf 116561454579844)) (node (lf 1013430876934635680) (lf 8191075021639542636556) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 80999653353768227677749252) (lf 3375457) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 127555161342116) (lf 1008923970718318603) (lf 127555161342116) (lf 127555161342116)) (node (lf 6376005711) (lf 112163071557696) (lf 6376005711) (lf 6376005711)) (node (lf 15906463915) (lf 7674728322658879438870) (lf 15906463915) (lf 15906463915))) (node (node (lf 10403111059) (lf 810733704162213916) (lf 10403111059) (lf 10403111059)) (node (lf 3959840803) (lf 1080949679992553500) (lf 3959840803) (lf 3959840803)) (node (lf 121510330671253) (lf 136355548954736) (lf 121510330671253) (lf 121510330671253)) (node (lf 1859795) (lf 7969849220534656024624) (lf 1859795) (lf 1859795))) (node (node (lf 85232590957989897410068490) (lf 954862086109429812) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4094074925) (lf 131952938975276) (lf 4094074925) (lf 4094074925)) (node (lf 122610245066907) (lf 1103509466550960216) (lf 122610245066907) (lf 122610245066907)) (lf 3326217))) (node (node (node (lf 1089541) (lf 3522881) (lf 1089541) (lf 1089541)) (node (lf 6644097059) (lf 14227767307) (lf 6644097059) (lf 6644097059)) (node (lf 1035945575395639430) (lf 100062269489206) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13134604255219358924836) (lf 8560081960708442816524) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 90119) (lf 3228009) (lf 90119) (lf 90119)) (node (lf 11068316686594672508964) (lf 1080987063388209163) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 16040714439) (lf 8855392024062220468288) (lf 16040714439) (lf 16040714439)) (node (lf 1957999) (lf 7674611231267590848538) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626131) (lf 963856091224653852) (lf 99516339626131) (lf 99516339626131)) (node (lf 134152566751396) (lf 131951865233436) (lf 134152566751396) (lf 134152566751396)) (node (lf 103367511405016791359471638) (lf 1080980466318475348) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974951) (lf 8560262132181328658494) (lf 974951) (lf 974951))) (node (node (lf 10478020867438799962124) (lf 12214255623) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12886466742) (lf 9150666019036560490540) (lf 12886466742) (lf 12886466742)) (node (lf 14832803997) (lf 8191291192222633558024) (lf 14832803997) (lf 14832803997)) (lf 3293463))) (node (node (node (lf 13221601413) (lf 3293515) (lf 13221601413) (lf 13221601413)) (node (lf 10773132750418740527108) (lf 15435874315) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14698537163) (lf 9150548930943806783542) (lf 14698537163) (lf 14698537163)) (node (lf 131407277777063) (lf 8191327223218675843084) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1695903) (lf 3391859) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 8264916049926136627228) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353681) (lf 123158993305676) (lf 132506252353681) (lf 132506252353681)) (node (lf 1657386792662138960) (lf 7010528447911373914144) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10256777031044682629126) (lf 94567328596012) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802505322663) (lf 1116978477548732444) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076770979996205891734) (lf 8855473100950141190230) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 13872496543863466164312)) (node (node (lf 2214846491) (lf 1080963973643681803) (lf 2214846491) (lf 2214846491)) (node (lf 12953567392) (lf 105565196386356) (lf 12953567392) (lf 12953567392)) (node (lf 123710025195735) (lf 7674512144379207122956) (lf 123710025195735) (lf 123710025195735)) (lf 3195173))) (node (node (node (lf 1188959098322862084) (lf 3359063) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12282290339) (lf 963886877550231636) (lf 12282290339) (lf 12282290339)) (node (lf 130305886871749) (lf 14630469690) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129454243941) (lf 8560172037099036901396) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11879456905) (lf 3441021) (lf 11879456905) (lf 11879456905)) (node (lf 11216124835161333678096) (lf 8855247889082935050268) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14295916691) (lf 131955757547606) (lf 14295916691) (lf 14295916691)) (node (lf 1085497268139327664) (lf 8191210143922015158310) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14563860617) (lf 1008900880973791243) (lf 14563860617) (lf 14563860617)) (node (lf 171531867521076) (lf 94564711350316) (lf 171531867521076) (lf 171531867521076)) (node (lf 16711885015) (lf 1117019159478976612) (lf 16711885015) (lf 16711885015)) (lf 3187075)) (node (node (lf 12819095707) (lf 6711361547) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 126455917625396) (lf 15235342531) (lf 15235342531)) (node (lf 53332689952801) (lf 6493947545257412608012) (lf 53332689952801) (lf 53332689952801)) (lf 3522861))))) (node (node (node (node (node (lf 90117) (lf 3309873) (lf 90117) (lf 90117)) (node (lf 8191210140627843104918) (lf 12886007872) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734412128323) (lf 8265060178308352278580) (lf 46734412128323) (lf 46734412128323)) (node (lf 1585320401054597152) (lf 7674539165976971395084) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1138699) (lf 3342681) (lf 1138699) (lf 1138699)) (node (lf 11879637157) (lf 1008922873824018516) (lf 11879637157) (lf 11879637157)) (node (lf 121510062301325) (lf 16643981370) (lf 121510062301325) (lf 121510062301325)) (node (lf 1621361843598311524) (lf 7010456384819777716246) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 7674638256168252833928) (lf 3383707) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106114751766673) (lf 8264961085922410414108) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569875) (lf 131956025983066) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 8191327237512327004198) (lf 811091) (lf 811091))) (node (node (lf 87970997764232) (lf 819754097288069172) (lf 87970997764232) (lf 87970997764232)) (node (lf 11584834534455804051482) (lf 8265006130714777223212) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1117015867454570708) (lf 693631316280950796) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3318163))) (node (node (node (lf 1597573) (lf 3359035) (lf 1597573) (lf 1597573)) (node (lf 12953329809) (lf 105559827677195) (lf 12953329809) (lf 12953329809)) (node (lf 12027664488512300269574) (lf 8265123228703135580212) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892579) (lf 8191102043237306908684) (lf 1892579) (lf 1892579))) (node (node (lf 112711552835717) (lf 3375461) (lf 112711552835717) (lf 112711552835717)) (node (lf 90067113590792198824411146) (lf 1080981565829988363) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 12885721152) (lf 6375989319) (lf 6375989319)) (node (lf 130857723248842) (lf 7010483408616565243930) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 7748434236364146507923) (lf 85765799510027) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 7896071240443822080028) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834291348) (lf 8043744303011894837332) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 958565) (lf 8560226095687728234544) (lf 958565) (lf 958565))) (node (node (lf 8043492070650799079562) (lf 981883680853491723) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356244527) (lf 8486457131592242069548) (lf 35738356244527) (lf 35738356244527)) (node (lf 999920078253801626) (lf 5903651732698609958920) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244303))) (node (node (node (lf 1409392645) (lf 3260741) (lf 1409392645) (lf 1409392645)) (node (lf 15235063971) (lf 14630469643) (lf 15235063971) (lf 15235063971)) (node (lf 12175202411205714526218) (lf 117659958689846) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 65427989127239) (lf 7969849200743446724620) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 647199) (lf 3285391) (lf 647199) (lf 647199)) (node (lf 97318390292621) (lf 131950724382820) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750395921) (lf 9150548936441364922432) (lf 53331750395921) (lf 53331750395921)) (node (lf 13503521126143398363182) (lf 7453340374375221149722) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12147925125) (lf 1008892087766876188) (lf 12147925125) (lf 12147925125)) (node (lf 3691405351) (lf 8486457122796149047324) (lf 3691405351) (lf 3691405351)) (node (lf 119311441649815) (lf 981902373222563926) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 8191327255104513048646) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506840682651) (lf 954863185621057590) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362592317) (lf 864790088797077556) (lf 4362592317) (lf 4362592317)) (node (lf 6510338139) (lf 5534689831825006821388) (lf 6510338139) (lf 6510338139)) (lf 3440925))) (node (node (node (lf 73735) (lf 3457357) (lf 73735) (lf 73735)) (node (lf 12148121765) (lf 16644104312) (lf 12148121765) (lf 12148121765)) (node (lf 44535388921869) (lf 918839882200645690) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805726941383) (lf 8781695091172493295628) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 2214731785) (lf 3375481) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 6715425576528734748700) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069898670224) (lf 117661971955796) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192107185) (lf 7969849211738563002400) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12282224791) (lf 11543863340) (lf 12282224791) (lf 12282224791)) (node (lf 1107989974220161174) (lf 7896017206044386557996) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526426882133) (lf 8855446081551400173658) (lf 66526426882133) (lf 66526426882133)) (lf 136905574121688)) (node (node (lf 4228112411) (lf 105557411708939) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 8265006135112823734324) (lf 5033730115) (lf 5033730115)) (node (lf 122610245099727) (lf 5682272791614206427148) (lf 122610245099727) (lf 122610245099727)) (lf 3260711)))) (node (node (node (node (lf 548871) (lf 3424565) (lf 548871) (lf 548871)) (node (lf 10625612834976808796176) (lf 918839882200645643) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 11953868503918561476612) (lf 9150503893848021368884) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123710025113761) (lf 8781343810401557757964) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 614411) (lf 3473755) (lf 614411) (lf 614411)) (node (lf 15637815463) (lf 116557561495636) (lf 15637815463) (lf 15637815463)) (node (lf 8707800064226900869260) (lf 116554944118842) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175145191) (lf 7969741119849947774998) (lf 16175145191) (lf 16175145191))) (node (node (lf 1812127763) (lf 3506559) (lf 1812127763) (lf 1812127763)) (node (lf 16174686353) (lf 10469457948) (lf 16174686353) (lf 16174686353)) (node (lf 12544308436063486623812) (lf 131956428636256) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023669) (lf 8191210146121038413866) (lf 2023669) (lf 2023669))) (node (node (lf 118757994446984) (lf 98965375107124) (lf 118757994446984) (lf 118757994446984)) (node (lf 4362575931) (lf 112161729380396) (lf 4362575931) (lf 4362575931)) (node (lf 1558297154224275482) (lf 765696606900404250) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3547567))) (node (node (node (lf 1204363) (lf 3506491) (lf 1204363) (lf 1204363)) (node (lf 8265006124671624773776) (lf 1116998270033264704) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217821735768159698950) (lf 9150593965840568942644) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859747) (lf 7453250294686092181516) (lf 1859747) (lf 1859747))) (node (node (lf 7527046280383705464964) (lf 3506533) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 94569476931722) (lf 1008926172627337306) (lf 94569476931722) (lf 94569476931722)) (node (lf 14027448519) (lf 7896125303430559924288) (lf 14027448519) (lf 14027448519)) (node (lf 130857051963562) (lf 7969714100451206758426) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 46732801187861) (lf 10469212171) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187605) (lf 112160655638556) (lf 3557187605) (lf 3557187605)) (node (lf 48934106488855) (lf 8265123246295321624660) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007253) (lf 8560289146082511536176) (lf 2007253) (lf 2007253))) (node (node (lf 1286173) (lf 1080962874132037643) (lf 1286173) (lf 1286173)) (node (lf 4362592287) (lf 8486466138791496826924) (lf 4362592287) (lf 4362592287)) (node (lf 14832853205) (lf 7231862342004387381256) (lf 14832853205) (lf 14832853205)) (lf 3522835))) (node (node (node (lf 4630814725) (lf 3227975) (lf 4630814725) (lf 4630814725)) (node (lf 12013887651) (lf 15033171979) (lf 12013887651) (lf 12013887651)) (node (lf 120410416455883) (lf 126456051843126) (lf 120410416455883) (lf 120410416455883)) (node (lf 61029808136231) (lf 8781541968785162420236) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187975) (lf 3408241) (lf 1187975) (lf 1187975)) (node (lf 792728653582860428) (lf 1117024658312331376) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396716473473078771728) (lf 1035933474257403968) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16040911055) (lf 7969885237237047148570) (lf 16040911055) (lf 16040911055))) (node (node (lf 117108525670533) (lf 1080949681536499740) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691307031) (lf 963856088875843612) (lf 3691307031) (lf 3691307031)) (node (lf 135804653068487) (lf 1008923970986836054) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781975) (lf 8781695125257353756746) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506840682637) (lf 981884780365135883) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362575921) (lf 963869282075623476) (lf 4362575921) (lf 4362575921)) (node (lf 6510338079) (lf 6124985642184786214924) (lf 6510338079) (lf 6510338079)) (lf 3522847))) (node (node (node (lf 1122439) (lf 3244369) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 954875280517398604) (lf 1368103) (lf 1368103)) (node (lf 1495239061920104460) (lf 1008911876090232890) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 9076870068535266394310) (lf 7231817312605183361044) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5436088337) (lf 3473785) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446959) (lf 7527082315773431414812) (lf 62126769446959) (lf 62126769446959)) (node (lf 6107603027) (lf 126458065109076) (lf 6107603027) (lf 6107603027)) (node (lf 132507057856721) (lf 8560081973902582349860) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118209782210711) (lf 954857684640038923) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120623157) (lf 9150395803058917769260) (lf 8120623157) (lf 8120623157)) (node (lf 1549304248486510676) (lf 9150621008329054142554) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 16376496348)) (node (node (lf 6375858207) (lf 112155286781963) (lf 6375858207) (lf 6375858207)) (node (lf 6644359235) (lf 9150449850652492824628) (lf 6644359235) (lf 6644359235)) (node (lf 1008928926708973726) (lf 7453160222693544607756) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3195179)))) (node (node (node (node (lf 286739) (lf 3424567) (lf 286739) (lf 286739)) (node (lf 12953329823) (lf 963875882433953856) (lf 12953329823) (lf 12953329823)) (node (lf 116561924366530) (lf 8486457135990288580660) (lf 116561924366530) (lf 116561924366530)) (node (lf 1013431976714764448) (lf 7010483400919983849484) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1663115) (lf 3244383) (lf 1663115) (lf 1663115)) (node (lf 15637717129) (lf 981902375571374166) (lf 15637717129) (lf 15637717129)) (node (lf 1695823) (lf 123152013983802) (lf 1695823) (lf 1695823)) (node (lf 16040960227) (lf 7305766419586253045782) (lf 16040960227) (lf 16040960227))) (node (node (lf 10134659219) (lf 1105931) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 1008892084880883740) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530437) (lf 16643981412) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023651) (lf 8191327239711350259754) (lf 2023651) (lf 2023651))) (node (node (lf 32437539397651) (lf 12080701492) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362575925) (lf 123156845821996) (lf 4362575925) (lf 4362575925)) (node (lf 122610379350171) (lf 855777395541000234) (lf 122610379350171) (lf 122610379350171)) (lf 3227913))) (node (node (node (lf 1597587) (lf 3277119) (lf 1597587) (lf 1597587)) (node (lf 3422855203) (lf 13691347020) (lf 3422855203) (lf 3422855203)) (node (lf 127008023109831) (lf 9150666023434607001652) (lf 127008023109831) (lf 127008023109831)) (node (lf 13134604255219359170596) (lf 7674638245168773726220) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 253969) (lf 3424615) (lf 253969) (lf 253969)) (node (lf 26941055131661) (lf 1117012563684425818) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 8265096213702441074752) (lf 14966972619) (lf 14966972619)) (node (lf 16175177933) (lf 7969741122048971030554) (lf 16175177933) (lf 16175177933))) (node (node (lf 10537312403) (lf 954848891969896476) (lf 10537312403) (lf 10537312403)) (node (lf 33538661720085) (lf 123155772080156) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232641372183) (lf 8855446078252865290324) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147495) (lf 7969930293024530235454) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888187405) (lf 864791193073483830) (lf 18143888187405) (lf 18143888187405)) (node (lf 96111964126363120197550110) (lf 9150566939844758159404) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305037) (lf 7969849198544423469064) (lf 15101305037) (lf 15101305037)) (lf 3211543))) (node (node (node (lf 13221568645) (lf 3162443) (lf 13221568645) (lf 13221568645)) (node (lf 55528894275619) (lf 819211) (lf 55528894275619) (lf 55528894275619)) (node (lf 14698520779) (lf 8265096208204882935862) (lf 14698520779) (lf 14698520779)) (node (lf 108203214755541699262988326) (lf 8191291194421656813580) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1695883) (lf 3506545) (lf 1695883) (lf 1695883)) (node (lf 1062946280693858444) (lf 94568469331996) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132506252353741) (lf 116561923440716) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913457) (lf 8781623041275036631066) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1237015) (lf 810742500255236140) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 8486511165991677591580) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061571270) (lf 1035945568885309526) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147497) (lf 8781650096957661364312) (lf 8121147497) (lf 8121147497))) (node (node (lf 990878240020267148) (lf 100064618643510) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691323553) (lf 1035926877187293236) (lf 106115691323553) (lf 106115691323553)) (node (lf 6376054863) (lf 7231790286609372577804) (lf 6376054863) (lf 6376054863)) (lf 3293473))) (node (node (node (lf 1122313) (lf 3391829) (lf 1122313) (lf 1122313)) (node (lf 10847144912192639614982) (lf 112156897542155) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121510062301387) (lf 13690830906) (lf 121510062301387) (lf 121510062301387)) (node (lf 9076870068535266164902) (lf 7231844334202947633172) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11879456909) (lf 3375485) (lf 11879456909) (lf 11879456909)) (node (lf 11215908654132681342992) (lf 8264952078723155656732) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430150867) (lf 123159664394326) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367919587504) (lf 8560262117887677497380) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14563860629) (lf 963864887586111532) (lf 14563860629) (lf 14563860629)) (node (lf 1405189058732671028) (lf 954857684640153644) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 14564384981) (lf 8855473106447699329120) (lf 14564384981) (lf 14564384981)) (lf 210014640521278)) (node (node (lf 12819112095) (lf 117653516009483) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 119858847760436) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 6051225687487578062860) (lf 1843297) (lf 1843297)) (lf 3391789)))) (node (node (node (node (lf 1106053) (lf 3211577) (lf 1106053) (lf 1106053)) (node (lf 15100813469) (lf 1008911876090232839) (lf 15100813469) (lf 15100813469)) (node (lf 954875284410613892) (lf 963869283015376948) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1859683) (lf 8781370831999322030092) (lf 1859683) (lf 1859683))) (node (node (lf 81000834017453136398098442) (lf 3408225) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 127554490237064) (lf 1008923973604081750) (lf 127554490237064) (lf 127554490237064)) (node (lf 7449747535) (lf 116561118134336) (lf 7449747535) (lf 7449747535)) (node (lf 16040878283) (lf 8191327228716233981974) (lf 16040878283) (lf 16040878283))) (node (node (lf 12013723795) (lf 819740903148535836) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 1116978477548388380) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406084) (lf 8486466156383682871372) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1859763) (lf 8191210149419573297200) (lf 1859763) (lf 1859763))) (node (node (lf 87421711769747) (lf 954862086377865268) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094074909) (lf 136350985551916) (lf 4094074909) (lf 4094074909)) (node (lf 122610245001371) (lf 5460866824533992112136) (lf 122610245001371) (lf 122610245001371)) (lf 3195149))) (node (node (node (lf 872488965) (lf 3547567) (lf 872488965) (lf 872488965)) (node (lf 3422904355) (lf 14228217940) (lf 3422904355) (lf 3422904355)) (node (lf 1035945575865442438) (lf 105565330604086) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1892455) (lf 7231979437793722482700) (lf 1892455) (lf 1892455))) (node (node (lf 253963) (lf 3309929) (lf 253963) (lf 253963)) (node (lf 11068316686594672508940) (lf 1117015861950873696) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 16040845519) (lf 8265105220901695832128) (lf 16040845519) (lf 16040845519)) (node (lf 7584211047) (lf 8191120065332397817882) (lf 7584211047) (lf 7584211047))) (node (node (lf 117110136283283) (lf 963856087935844363) (lf 117110136283283) (lf 117110136283283)) (node (lf 134152566751380) (lf 136349911810076) (lf 134152566751380) (lf 134152566751380)) (node (lf 119311441748167) (lf 1117009263874310228) (lf 119311441748167) (lf 119311441748167)) (node (lf 974935) (lf 8781650082664010203198) (lf 974935) (lf 974935))) (node (node (lf 10478020865789331144716) (lf 12214919222) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12886466718) (lf 819754092120686644) (lf 12886466718) (lf 12886466718)) (node (lf 14832738461) (lf 8560226073697495678984) (lf 14832738461) (lf 14832738461)) (lf 3326231))) (node (node (node (lf 11074183301) (lf 3342667) (lf 11074183301) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 15436177510) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14698504387) (lf 1035927976699265078) (lf 14698504387) (lf 14698504387)) (node (lf 128108608413863) (lf 8560262104693537964044) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 927828394321723526) (lf 3424627) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 7449485359) (lf 774704904525938716) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069898670284) (lf 13691027532) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1657386792662138928) (lf 7969786161343779700768) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10256777044238822162438) (lf 864785690750451723) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802505322647) (lf 810742494819418156) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061472918) (lf 9150621006130030886998) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 136905775456473)) (node (node (lf 2214846487) (lf 1080963975456096310) (lf 2214846487) (lf 2214846487)) (node (lf 106115624206496) (lf 7527136372163099492404) (lf 106115624206496) (lf 106115624206496)) (node (lf 123710025195727) (lf 7969660049559096819724) (lf 123710025195727) (lf 123710025195727)) (lf 3309861))) (node (node (node (lf 145136138895364) (lf 3408215) (lf 145136138895364) (lf 145136138895364)) (node (lf 15503515811) (lf 963886874261880843) (lf 15503515811) (lf 15503515811)) (node (lf 112713566560397) (lf 15033172026) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500755045) (lf 7674755343157132083220) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14026940553) (lf 3473789) (lf 14026940553) (lf 14026940553)) (node (lf 11216124835161333661712) (lf 9150395794262824747036) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14698602707) (lf 136353804124246) (lf 14698602707) (lf 14698602707)) (node (lf 958547) (lf 7674728331454972461094) (lf 958547) (lf 958547))) (node (node (lf 10805747849) (lf 1008900883859898412) (lf 10805747849) (lf 10805747849)) (node (lf 34638710399027) (lf 1116987273641410604) (lf 34638710399027) (lf 34638710399027)) (node (lf 136904298930389) (lf 1117024657037197412) (lf 136904298930389) (lf 136904298930389)) (lf 3195139)) (node (node (lf 14966579355) (lf 131948912001035) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 131953475846196) (lf 14161633475) (lf 14161633475)) (node (lf 53332287299617) (lf 7010456379322219577356) (lf 53332287299617) (lf 53332287299617)) (lf 3178801))))) (node (node (node (node (node (lf 155653) (lf 3326257) (lf 155653) (lf 155653)) (node (lf 1318945) (lf 12885426187) (lf 1318945) (lf 1318945)) (node (lf 55531042021443) (lf 918833286741590068) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025212113) (lf 7969687071156861091852) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 106507) (lf 3359067) (lf 106507) (lf 106507)) (node (lf 11208532105) (lf 1008922874092453972) (lf 11208532105) (lf 11208532105)) (node (lf 130305886822541) (lf 963882476215304250) (lf 130305886822541) (lf 130305886822541)) (node (lf 1621361844068098150) (lf 8191048005539336503318) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (node (lf 132504104607917) (lf 819740900799725596) (lf 132504104607917) (lf 132504104607917)) (node (lf 1744981) (lf 136354072559706) (lf 1744981) (lf 1744981)) (node (lf 811059) (lf 8560289140584953397286) (lf 811059) (lf 811059))) (node (node (lf 972865490509791368) (lf 819754091852234763) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11584834534455803985946) (lf 8486367059599694495788) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1794139) (lf 855760902866583564) (lf 1794139) (lf 1794139)) (lf 3416479))) (node (node (node (lf 1204359) (lf 3391803) (lf 1204359) (lf 1204359)) (node (lf 15100813457) (lf 1080969471201902599) (lf 15100813457) (lf 15100813457)) (node (lf 12027736546106338197510) (lf 1008905279289163828) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15504007363) (lf 8781397853597086302220) (lf 15504007363) (lf 15504007363))) (node (node (lf 112711552966797) (lf 3391845) (lf 112711552966797) (lf 112711552966797)) (node (lf 10994466657705893576714) (lf 1117010364392734806) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449731143) (lf 126456722931776) (lf 7449731143) (lf 7449731143)) (node (lf 130857723248810) (lf 7231844337501482516506) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1220629) (lf 864776894657298443) (lf 1220629) (lf 1220629)) (node (lf 819754100241744018) (lf 8486367050803601473564) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1761367) (lf 8265105231896812109908) (lf 1761367) (lf 1761367)) (node (lf 958549) (lf 8191327243009885143088) (lf 958549) (lf 958549))) (node (node (lf 981871590655615114) (lf 981883684142137396) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 35738356244511) (lf 8855392013067104190508) (lf 35738356244511) (lf 35738356244511)) (node (lf 990912328639266970) (lf 7010456377123196321800) (lf 990912328639266970) (lf 990912328639266970)) (lf 3260687))) (node (node (node (lf 2483134469) (lf 3293509) (lf 2483134469) (lf 2483134469)) (node (lf 11476983971) (lf 14630871130) (lf 11476983971) (lf 11476983971)) (node (lf 12175256455500821782538) (lf 119858981978166) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 57731273252903) (lf 8191210129628363997196) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 647215) (lf 3309935) (lf 647215) (lf 647215)) (node (lf 95119232770189) (lf 136348770959460) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192721) (lf 8486484164185122619456) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194343) (lf 7674701303260138422298) (lf 16175194343) (lf 16175194343))) (node (node (lf 14295408773) (lf 85771235917852) (lf 14295408773) (lf 14295408773)) (node (lf 3691405335) (lf 8855392004271011168284) (lf 3691405335) (lf 3691405335)) (node (lf 122609976631495) (lf 8486484176279750525014) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130791) (lf 8560289158177139441734) (lf 16712130791) (lf 16712130791))) (node (node (lf 86322065875085) (lf 954863185889493046) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592305) (lf 12080070708) (lf 4362592305) (lf 4362592305)) (node (lf 6510338135) (lf 5682263784414951669772) (lf 6510338135) (lf 6510338135)) (lf 3473693))) (node (node (node (lf 188423) (lf 3490125) (lf 188423) (lf 188423)) (node (lf 11611185285) (lf 16643981323) (lf 11611185285) (lf 11611185285)) (node (lf 42336231399437) (lf 954868679756480570) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805726941351) (lf 5903651739295679725588) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288473609) (lf 3408249) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 810733698726395932) (lf 7449468967) (lf 7449468967)) (node (lf 1080987069898653840) (lf 119860995244116) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507192074449) (lf 8191210140623480274976) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14429708439) (lf 918828887084204043) (lf 14429708439) (lf 14429708439)) (node (lf 1107986125593821334) (lf 8264952087519248678956) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526963769431) (lf 9150593986731289870426) (lf 66526963769431) (lf 66526963769431)) (lf 958525)) (node (node (lf 6375596059) (lf 1105978) (lf 6375596059) (lf 6375596059)) (node (lf 6644342851) (lf 864790091213045812) (lf 6644342851) (lf 6644342851)) (node (lf 122610245099679) (lf 5903633720499123699724) (lf 122610245099679) (lf 122610245099679)) (lf 3309863)))) (node (node (node (node (lf 155659) (lf 3473717) (lf 155659) (lf 155659)) (node (lf 10625756950164884652048) (lf 918839886428602432) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 11953940561512599404548) (lf 7896161325630509187124) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123709890896033) (lf 6051252709085342334988) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1155211) (lf 3490139) (lf 1155211) (lf 1155211)) (node (lf 15637733513) (lf 1117009264881107028) (lf 15637733513) (lf 15637733513)) (node (lf 8707854109071898132620) (lf 1035944469373550650) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16712016103) (lf 8191102048734865047574) (lf 16712016103) (lf 16712016103))) (node (node (lf 5570224147) (lf 3539327) (lf 5570224147) (lf 5570224147)) (node (lf 132504104607889) (lf 918820090991296540) (lf 132504104607889) (lf 132504104607889)) (node (lf 12544308436063486623764) (lf 136354475212896) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007267) (lf 7674728333653995716650) (lf 2007267) (lf 2007267))) (node (node (lf 118757994430600) (lf 864790088797028363) (lf 118757994430600) (lf 118757994430600)) (node (lf 4094124085) (lf 116559775957036) (lf 4094124085) (lf 4094124085)) (node (lf 1558297154224209946) (lf 855768599447978010) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3383707))) (node (node (node (lf 1335435) (lf 3522875) (lf 1335435) (lf 1335435)) (node (lf 1335331) (lf 13690830855) (lf 1335331) (lf 1335331)) (node (lf 118211393151171) (lf 1080962874132430900) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731139264581) (lf 8191120057635816423436) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 7527046286980976582794) (lf 3539301) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1417261) (lf 119853479051275) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 8486421113790339317824) (lf 14966989007) (lf 14966989007)) (node (lf 1974509) (lf 8191075029336124031002) (lf 1974509) (lf 1974509))) (node (node (lf 46732801122309) (lf 10470121500) (lf 46732801122309) (lf 46732801122309)) (node (lf 4094074917) (lf 116558702215196) (lf 4094074917) (lf 4094074917)) (node (lf 52232641470535) (lf 8486484175180238897236) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007221) (lf 7969876249829001691198) (lf 2007221) (lf 2007221))) (node (node (lf 18143888236565) (lf 1116991671687872523) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576148527) (lf 9150548925446248644652) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832853197) (lf 7305658325498614562824) (lf 14832853197) (lf 14832853197)) (lf 3195157))) (node (node (node (lf 9463472261) (lf 3260743) (lf 9463472261) (lf 9463472261)) (node (lf 15235113123) (lf 15033524320) (lf 15235113123) (lf 15235113123)) (node (lf 13893214411) (lf 131953610063926) (lf 13893214411) (lf 13893214411)) (node (lf 65427854647335) (lf 7674755338759085572108) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1302673) (lf 3441009) (lf 1302673) (lf 1302673)) (node (lf 1062946280693907620) (lf 6641602571436743295004) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709085573325) (lf 1080969471202197568) (lf 123709085573325) (lf 123709085573325)) (node (lf 131957436235982) (lf 7969903251635556663322) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 117110136348821) (lf 1080949681804935196) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307581975) (lf 8486466129995403804700) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 8486511197877514797142) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781943) (lf 8560262142076933308496) (lf 16577781943) (lf 16577781943))) (node (node (lf 720662262378037388) (lf 981884783653765174) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362575905) (lf 981883680853540916) (lf 4362575905) (lf 4362575905)) (node (lf 6376087639) (lf 6272559594774731063308) (lf 6376087639) (lf 6376087639)) (lf 3178785))) (node (node (node (lf 1237127) (lf 3293521) (lf 1237127) (lf 1237127)) (node (lf 56628540203047) (lf 981896874993221643) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495237412451287052) (lf 105559827677242) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 9076870068535266394278) (lf 7969687075554907602964) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5436219409) (lf 3506553) (lf 5436219409) (lf 5436219409)) (node (lf 35737416605713) (lf 7822230220953321111580) (lf 35737416605713) (lf 35737416605713)) (node (lf 6107619411) (lf 131955623329876) (lf 6107619411) (lf 6107619411)) (node (lf 132507057660081) (lf 8191210142822503530532) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7896026205551422750854) (lf 954857688331354156) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8120705079) (lf 100067101294636) (lf 8120705079) (lf 8120705079)) (node (lf 1549304248956297302) (lf 1035951066443448416) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 7449862207)) (node (node (lf 86441664369572614550798358) (lf 116557292929082) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 13356277955) (lf 112162266251316) (lf 13356277955) (lf 13356277955)) (node (lf 1008928926708908190) (lf 8191029985643268849676) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244331)))) (node (node (node (node (lf 548883) (lf 3473719) (lf 548883) (lf 548883)) (node (lf 15100813471) (lf 963875879145439243) (lf 15100813471) (lf 15100813471)) (node (lf 954875284410613892) (lf 8855392017465150701620) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1013431976714698912) (lf 7231844329804901122060) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1155085) (lf 3277151) (lf 1155085) (lf 1155085)) (node (lf 15637815433) (lf 981902372551442443) (lf 15637815433) (lf 15637815433)) (node (lf 5436465227) (lf 136347495727162) (lf 5436465227) (lf 5436465227)) (node (lf 16040960203) (lf 7969849206241004863510) (lf 16040960203) (lf 16040960203))) (node (node (lf 10403094675) (lf 774704907143184412) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 85768618328092) (lf 3959857203) (lf 3959857203)) (node (lf 117112149942421) (lf 131956831289446) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023635) (lf 8560262121186212380714) (lf 2023635) (lf 2023635))) (node (node (lf 50031738724379) (lf 12080021515) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362575917) (lf 11543543852) (lf 4362575917) (lf 4362575917)) (node (lf 121510733373595) (lf 909831586185822270) (lf 121510733373595) (lf 121510733373595)) (lf 3260681))) (node (node (node (lf 1597603) (lf 3309887) (lf 1597603) (lf 1597603)) (node (lf 2886000675) (lf 14227767303) (lf 2886000675) (lf 2886000675)) (node (lf 963883583311200390) (lf 864791188308705334) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 107598678058756990325784612) (lf 7969786150348663422988) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 385041) (lf 3457383) (lf 385041) (lf 385041)) (node (lf 24741897609229) (lf 123152013983755) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 954868680830386240) (lf 16040714443) (lf 16040714443)) (node (lf 16175177901) (lf 8560036932408750424090) (lf 16175177901) (lf 16175177901))) (node (node (lf 12147925139) (lf 954848888546885643) (lf 12147925139) (lf 12147925139)) (node (lf 93091568025196665124454420) (lf 10469802012) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215151174) (lf 9150593983432754987092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147479) (lf 8191291221909447508030) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537319477269) (lf 864791188308672523) (lf 33537319477269) (lf 33537319477269)) (node (lf 106115691372703) (lf 9150593961442522431532) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101304989) (lf 8191246156226359771144) (lf 15101304989) (lf 15101304989)) (lf 3227927))) (node (node (node (lf 10000375941) (lf 3195211) (lf 10000375941) (lf 10000375941)) (node (lf 55528894341157) (lf 1138788) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416439491) (lf 8486457137089800208438) (lf 120410416439491) (lf 120410416439491)) (node (lf 135805726957799) (lf 8560226075896518934540) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1302663) (lf 3539313) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 7822194192156302082076) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556881) (lf 117661435084876) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856716849) (lf 8781650062872800903194) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47832447049751) (lf 819749693805658123) (lf 47832447049751) (lf 47832447049751)) (node (lf 100617327796375) (lf 1035913683048103964) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191327264458147414166) (lf 1080981565830103126) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147481) (lf 8781695132953935151192) (lf 8121147481) (lf 8121147481))) (node (node (lf 990879889489035404) (lf 100062269456395) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115624206496) (lf 1080962874132086836) (lf 106115624206496) (lf 106115624206496)) (node (lf 6376054815) (lf 7305577262904345001996) (lf 6376054815) (lf 6376054815)) (lf 3326241))) (node (node (node (lf 1188959098322862084) (lf 3424597) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10847144912193109417990) (lf 112159514984524) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724082829) (lf 14227767354) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870067985174806694) (lf 7453340371076686266388) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14026940557) (lf 3391869) (lf 14026940557) (lf 14026940557)) (node (lf 11216124835161333678124) (lf 810733701544968220) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14698586323) (lf 14362116182) (lf 14698586323) (lf 14698586323)) (node (lf 1085498367919390896) (lf 8560289139485441769508) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10805764233) (lf 981879282806915083) (lf 10805764233) (lf 10805764233)) (node (lf 171531867439156) (lf 963864884029112364) (lf 171531867439156) (lf 171531867439156)) (node (lf 136904298930391) (lf 9150621011627589025888) (lf 136904298930391) (lf 136904298930391)) (lf 210014103650366)) (node (node (lf 14966595743) (lf 119852807700491) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 123157382692916) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018385) (lf 6125012663782550487052) (lf 53332690018385) (lf 53332690018385)) (lf 3457325)))) (node (node (node (node (lf 1138821) (lf 3227961) (lf 1138821) (lf 1138821)) (node (lf 106113677893777) (lf 1008911876090232843) (lf 106113677893777) (lf 106113677893777)) (node (lf 116561924366468) (lf 8486466143189543338036) (lf 116561924366468) (lf 116561924366468)) (node (lf 6913040483) (lf 7674584201973245181964) (lf 6913040483) (lf 6913040483))) (node (node (lf 112711552868493) (lf 3440993) (lf 112711552868493) (lf 112711552868493)) (node (lf 127555161342088) (lf 117656804687958) (lf 127555161342088) (lf 127555161342088)) (node (lf 5302214727) (lf 117660629778496) (lf 5302214727) (lf 5302214727)) (node (lf 16040878251) (lf 8781650060673777647638) (lf 16040878251) (lf 16040878251))) (node (node (lf 14161207443) (lf 819740897712504843) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 105563585773596) (lf 12148170915) (lf 12148170915)) (node (lf 9003002018649834406036) (lf 1080976068271964236) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1728691) (lf 8560199074089963962416) (lf 1728691) (lf 1728691))) (node (node (lf 120407194837147) (lf 963869285364187188) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094009373) (lf 9150503889449974857772) (lf 4094009373) (lf 4094009373)) (node (lf 120410684874907) (lf 5682227753418909384712) (lf 120410684874907) (lf 120410684874907)) (lf 3244301))) (node (node (node (lf 1409359877) (lf 3178821) (lf 1409359877) (lf 1409359877)) (node (lf 11208532131) (lf 14362402902) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 864791190724673590) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273482311) (lf 7305766414088694906892) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 385035) (lf 3342697) (lf 385035) (lf 385035)) (node (lf 11068316684945203691532) (lf 1117015862219309152) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1712209) (lf 963875880085143616) (lf 1712209) (lf 1712209)) (node (lf 62129856897071) (lf 7674638252865355120666) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10537312389) (lf 963856091493089308) (lf 10537312389) (lf 10537312389)) (node (lf 1098977826827436180) (lf 7896161312436369653788) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610110881991) (lf 8855473099850629562452) (lf 122610110881991) (lf 122610110881991)) (node (lf 974903) (lf 7969930296323065118788) (lf 974903) (lf 974903))) (node (node (lf 10478020867438799912972) (lf 12214255627) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 105565935550622) (lf 7084369478396991160372) (lf 105565935550622) (lf 105565935550622)) (node (lf 8265136760400524181660) (lf 8191327221019652587528) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3277083))) (node (node (node (lf 13221666949) (lf 3375437) (lf 13221666949) (lf 13221666949)) (node (lf 11611185315) (lf 16107233392) (lf 11611185315) (lf 11611185315)) (node (lf 8043708269824413548682) (lf 1080963973644058678) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407143526599) (lf 8781623033578455236620) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187857) (lf 3473779) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 8486276978811053899804) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 126457528238156) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1657386792661942320) (lf 8191147090228696973344) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10256777044239291965446) (lf 11543085063) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135801968320663) (lf 7084360466799689891884) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 9150666042126304673878) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905708437736)) (node (node (lf 4228128799) (lf 1116992772206690358) (lf 4228128799) (lf 4228128799)) (node (lf 12953452704) (lf 7822284277342989189172) (lf 12953452704) (lf 12953452704)) (node (lf 123710025195679) (lf 8191020978444014092300) (lf 123710025195679) (lf 123710025195679)) (lf 3162407))) (node (node (node (lf 145136608681990) (lf 3424599) (lf 145136608681990) (lf 145136608681990)) (node (lf 15503646887) (lf 963886877818667092) (lf 15503646887) (lf 15503646887)) (node (lf 121510062301381) (lf 819258) (lf 121510062301381) (lf 121510062301381)) (node (lf 66528037642343) (lf 8191291198819703324692) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11879587985) (lf 3506557) (lf 11879587985) (lf 11879587985)) (node (lf 12953460909) (lf 100066027552796) (lf 12953460909) (lf 12953460909)) (node (lf 14430134467) (lf 123159932829786) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 8191291208715307974694) (lf 974947) (lf 974947))) (node (node (lf 14563942549) (lf 94567060504620) (lf 14563942549) (lf 14563942549)) (node (lf 34638710399019) (lf 105564659515436) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101272277) (lf 1103509461182251016) (lf 15101272277) (lf 15101272277)) (lf 3227907)) (node (node (lf 12819095703) (lf 136347495383051) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 136351522422836) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457315920) (lf 7231817308207136849932) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211569))))) (node (node (node (node (node (lf 286725) (lf 3375413) (lf 286725) (lf 286725)) (node (lf 53330676293663) (lf 12886040640) (lf 53330676293663) (lf 53330676293663)) (node (lf 55531042086981) (lf 8486421107193269551156) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179345) (lf 8191048000041778364428) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 221195) (lf 3391835) (lf 221195) (lf 221195)) (node (lf 15637733541) (lf 116557293060180) (lf 15637733541) (lf 15637733541)) (node (lf 8707854109071898132676) (lf 963886874261880890) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1621361844068098148) (lf 8191093041535610290198) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 1543675923) (lf 3441023) (lf 1543675923) (lf 1543675923)) (node (lf 12953460881) (lf 8486322014807327686684) (lf 12953460881) (lf 12953460881)) (node (lf 46734814781461) (lf 15033204832) (lf 46734814781461) (lf 46734814781461)) (node (lf 679987) (lf 8560081977201117233194) (lf 679987) (lf 679987))) (node (node (lf 118757994446996) (lf 819754097556504628) (lf 118757994446996) (lf 118757994446996)) (node (lf 11584825526706189451290) (lf 8855301941074556616748) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 52232909840411) (lf 1071933684980760588) (lf 52232909840411) (lf 52232909840411)) (lf 3482023))) (node (node (node (lf 1335431) (lf 3440955) (lf 1335431) (lf 1335431)) (node (lf 15101075617) (lf 1080969471201902603) (lf 15101075617) (lf 15101075617)) (node (lf 12027736550504384708614) (lf 8486511179185817124916) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15504007331) (lf 7010528436916257636364) (lf 15504007331) (lf 15504007331))) (node (node (lf 6346382602072256233604) (lf 3424613) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10994520702000933650442) (lf 1117010364661170262) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449862223) (lf 131954281152576) (lf 7449862223) (lf 7449862223)) (node (lf 130857723052202) (lf 7453205266386399789082) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 46731190509587) (lf 864776899690758172) (lf 46731190509587) (lf 46731190509587)) (node (lf 1482805) (lf 8855301932278463594524) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 963886875201421396) (lf 52232775721031) (lf 52232775721031)) (node (lf 958517) (lf 8560262124484747264048) (lf 958517) (lf 958517))) (node (node (lf 981870491076804746) (lf 1008905281906409524) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4362592315) (lf 8043744281021662281772) (lf 4362592315) (lf 4362592315)) (node (lf 999919527894007962) (lf 7969687068957837836296) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293455))) (node (node (node (lf 4630618117) (lf 3162439) (lf 4630618117) (lf 4630618117)) (node (lf 12013854883) (lf 15033171975) (lf 12013854883) (lf 12013854883)) (node (lf 12175256455500754599946) (lf 123157516910646) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 61029808365639) (lf 7453376395475658784780) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 81605370723245044590002182) (lf 3342703) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 1080990363735162982) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632502292496) (lf 1008911876358930496) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16175194319) (lf 7969849208440028119066) (lf 16175194319) (lf 16175194319))) (node (node (lf 14295670933) (lf 1035913685262712860) (lf 14295670933) (lf 14295670933)) (node (lf 4228309031) (lf 8043744272225569259548) (lf 4228309031) (lf 4228309031)) (node (lf 122609976631447) (lf 8855419057754612645974) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130775) (lf 8781650087062056714310) (lf 16712130775) (lf 16712130775))) (node (node (lf 121506572230797) (lf 963870384875814966) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362592289) (lf 918833285130829876) (lf 4362592289) (lf 4362592289)) (node (lf 53332690001951) (lf 5903624713299868942348) (lf 53332690001951) (lf 53332690001951)) (lf 3490077))) (node (node (node (lf 319495) (lf 3178833) (lf 319495) (lf 319495)) (node (lf 12148056197) (lf 16644137080) (lf 12148056197) (lf 12148056197)) (node (lf 44535388872717) (lf 963875879145439290) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407143297191) (lf 6051225691885624573972) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5435957257) (lf 3424633) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 7084360458003596869660) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 123159530176596) (lf 1728595) (lf 1728595)) (node (lf 132507192074417) (lf 8191102056431446442020) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14429905047) (lf 918828891312324652) (lf 14429905047) (lf 14429905047)) (node (lf 1107989974220062870) (lf 810742497637990444) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526963769429) (lf 1080983764853358682) (lf 66526963769429) (lf 66526963769429)) (lf 25502318652)) (node (node (lf 4228112407) (lf 475147) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 8486367063997741006900) (lf 5033746499) (lf 5033746499)) (node (lf 1008928926708973774) (lf 6272568601973985820684) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3326247)))) (node (node (node (node (lf 286731) (lf 3522869) (lf 286731) (lf 286731)) (node (lf 10625756967207516225552) (lf 954868679756480523) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 117111747289283) (lf 8265096207105371308084) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709622460577) (lf 6125039685380314759180) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1269899) (lf 3539291) (lf 1269899) (lf 1269899)) (node (lf 11879620745) (lf 1117009263874179083) (lf 11879620745) (lf 11879620745)) (node (lf 8707854107422429315212) (lf 1117009263874179130) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712081641) (lf 8191120063133374562326) (lf 16712081641) (lf 16712081641))) (node (node (lf 5570256915) (lf 100064886702087) (lf 5570256915) (lf 5570256915)) (node (lf 1080969475564863632) (lf 954848888547131420) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12544308434414017740820) (lf 15435874404) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007251) (lf 8191291210914331230250) (lf 2007251) (lf 2007251))) (node (node (lf 1269787) (lf 864790093830291508) (lf 1269787) (lf 1269787)) (node (lf 4094124077) (lf 117659287601196) (lf 4094124077) (lf 4094124077)) (node (lf 1558295504352788506) (lf 909811794976522266) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3178761))) (node (node (node (lf 1597579) (lf 3162431) (lf 1597579) (lf 1597579)) (node (lf 2617548835) (lf 13691314252) (lf 2617548835) (lf 2617548835)) (node (lf 127007486173379) (lf 1116991671688265780) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731139018789) (lf 8560054939110678544396) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7527046286980775231620) (lf 3359079) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055131685) (lf 1080983764853276683) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 8855355995265201438784) (lf 16040730831) (lf 16040730831)) (node (lf 1941709) (lf 8191093043734633545754) (lf 1941709) (lf 1941709))) (node (node (lf 10182836931262867980292) (lf 918820095219302428) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4094074901) (lf 117658213859356) (lf 4094074901) (lf 4094074901)) (node (lf 47834326425623) (lf 1008922871475208276) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023543) (lf 8191237178713918963774) (lf 2023543) (lf 2023543))) (node (node (lf 18143888236557) (lf 1116991672963498036) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576148511) (lf 8265123224305089069100) (lf 34638576148511) (lf 34638576148511)) (node (lf 14832853149) (lf 7674593206973476683784) (lf 14832853149) (lf 14832853149)) (lf 3277077))) (node (node (node (lf 10000343173) (lf 3293511) (lf 10000343173) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 819207) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410282221763) (lf 136351656640566) (lf 120410282221763) (lf 120410282221763)) (node (lf 108203214782563847118798918) (lf 8191264172823892541452) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1695889) (lf 3457393) (lf 1695889) (lf 1695889)) (node (lf 1062946280693907596) (lf 774704901707366428) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132505178595533) (lf 1116998268758032448) (lf 132505178595533) (lf 132505178595533)) (node (lf 1974385) (lf 8191291202118238208026) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283269) (lf 1116978478823964700) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730988573316399126) (lf 9150548916650155622428) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804653068439) (lf 8855446079352376918102) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577650871) (lf 8781623070961850581072) (lf 16577650871) (lf 16577650871))) (node (node (lf 990879889489084564) (lf 1008906378532012043) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362477601) (lf 1008905279020417076) (lf 4362477601) (lf 4362477601)) (node (lf 6376087631) (lf 6493920523659648335884) (lf 6376087631) (lf 6376087631)) (lf 3244321))) (node (node (node (lf 1368199) (lf 3342673) (lf 1368199) (lf 1368199)) (node (lf 10846928735012479320070) (lf 1008918476045942860) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1495239061920055308) (lf 1080969471201902650) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8781695141208057757862) (lf 6051252713483388846100) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9731940489) (lf 3187075) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446957) (lf 7896017197248293535772) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839151171) (lf 136353669906516) (lf 5839151171) (lf 5839151171)) (node (lf 132506789224625) (lf 8191291207615796346916) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805764245) (lf 963864887317676076) (lf 10805764245) (lf 10805764245)) (node (lf 8120705077) (lf 864785690750566444) (lf 8120705077) (lf 8120705077)) (node (lf 123709622509781) (lf 1080987063388242016) (lf 123709622509781) (lf 123709622509781)) (lf 210014640652382)) (node (node (lf 10805829787) (lf 116553870163979) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 116560312827956) (lf 13624713411) (lf 13624713411)) (node (lf 1008928926440472734) (lf 8781325796003048243212) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3309867)))) (node (node (node (node (lf 548899) (lf 3522871) (lf 548899) (lf 548899)) (node (lf 10805813393) (lf 981890277923356683) (lf 10805813393) (lf 10805813393)) (node (lf 112163408068740) (lf 8043744285419708792884) (lf 112163408068740) (lf 112163408068740)) (node (lf 1013431976446263456) (lf 7453205258689818394636) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 42334217805837) (lf 3318163) (lf 42334217805837) (lf 42334217805837)) (node (lf 96768164659336) (lf 1008923973335646294) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436465223) (lf 1117019159478976570) (lf 5436465223) (lf 5436465223)) (node (lf 15906660555) (lf 8191210135125922136086) (lf 15906660555) (lf 15906660555))) (node (node (lf 14161191059) (lf 810733703893778460) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 1035913683047759900) (lf 3959873587) (lf 3959873587)) (node (lf 119311307415701) (lf 136354877866086) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023603) (lf 7453340386469849055280) (lf 2023603) (lf 2023603))) (node (node (lf 50031738740763) (lf 12080734260) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362575901) (lf 126455380754476) (lf 4362575901) (lf 4362575901)) (node (lf 122610245066955) (lf 999903578733396030) (lf 122610245066955) (lf 122610245066955)) (lf 3293449))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3422871587) (lf 14228185172) (lf 3422871587) (lf 3422871587)) (node (lf 1035941177349128326) (lf 12214288438) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13134604253569890156580) (lf 8191147079233580695564) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 647185) (lf 3178857) (lf 647185) (lf 647185)) (node (lf 26941055082509) (lf 123154631262304) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 8486457142587358347328) (lf 14966972615) (lf 14966972615)) (node (lf 15906480301) (lf 7010528444612839030810) (lf 15906480301) (lf 15906480301))) (node (node (lf 14295408787) (lf 954848892238331932) (lf 14295408787) (lf 14295408787)) (node (lf 99517816152213) (lf 126454307012636) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151126) (lf 1035944469373681748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147447) (lf 8191327250706466537534) (lf 8121147447) (lf 8121147447))) (node (node (lf 10478020867438799962132) (lf 864791193341919286) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 105565935550622) (lf 9150620983040286703660) (lf 105565935550622) (lf 105565935550622)) (node (lf 14832804045) (lf 8191264170624869285896) (lf 14832804045) (lf 14832804045)) (lf 3277079))) (node (node (node (lf 11074117765) (lf 3244363) (lf 11074117765) (lf 11074117765)) (node (lf 55528894275589) (lf 15436144742) (lf 55528894275589) (lf 55528894275589)) (node (lf 13893198019) (lf 8486466144289054965814) (lf 13893198019) (lf 13893198019)) (node (lf 131407277777095) (lf 8781587004781436207116) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695879) (lf 3359091) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 7895981168451274506268) (lf 3288719399) (lf 3288719399)) (node (lf 132505178579089) (lf 119860458373196) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129454063665) (lf 8781397864592202580000) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10256632915856606773254) (lf 94561892663307) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642742935) (lf 1080949679992897564) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571222) (lf 1117010363385938006) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121032793) (lf 8781695136252470034526) (lf 8121032793) (lf 8121032793))) (node (node (lf 1302559) (lf 100064887078966) (lf 1302559) (lf 1302559)) (node (lf 12953567408) (lf 1116991671687921716) (lf 12953567408) (lf 12953567408)) (node (lf 105784551419033653416149022) (lf 7453151215494289850380) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178789))) (node (node (node (lf 1188959098322862084) (lf 3490133) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 88859811120685952352403462) (lf 1117004867103031372) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121509793849541) (lf 14362001466) (lf 121509793849541) (lf 121509793849541)) (node (lf 1908841) (lf 7969849205141493235732) (lf 1908841) (lf 1908841))) (node (node (lf 10805715081) (lf 3416479) (lf 10805715081) (lf 10805715081)) (node (lf 11216124826914795126800) (lf 8486313007608072929308) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916739) (lf 126458199326806) (lf 14295916739) (lf 14295916739)) (node (lf 1085498367650955440) (lf 7969849215037097885734) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14563942551) (lf 981879286095626284) (lf 14563942551) (lf 14563942551)) (node (lf 171531867521078) (lf 1008900880973905964) (lf 171531867521078) (lf 171531867521078)) (node (lf 15101272279) (lf 9150666047623862812768) (lf 15101272279) (lf 15101272279)) (lf 3162371)) (node (node (lf 10671579287) (lf 123154631229498) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 12080414772) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018337) (lf 6272586616372495335436) (lf 53332690018337) (lf 53332690018337)) (lf 3506477)))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 1204357) (lf 1204357)) (node (lf 123705863938193) (lf 1008911878976176192) (lf 123705863938193) (lf 123705863938193)) (node (lf 1630279) (lf 8855401024664405458996) (lf 1630279) (lf 1630279)) (node (lf 6913024067) (lf 8560027917512914272268) (lf 6913024067) (lf 6913024067))) (node (node (lf 95118293049477) (lf 3490145) (lf 95118293049477) (lf 95118293049477)) (node (lf 127555161325704) (lf 1035945571099918422) (lf 127555161325704) (lf 127555161325704)) (node (lf 6375989323) (lf 119859653066816) (lf 6375989323) (lf 6375989323)) (node (lf 16040681643) (lf 6051252716781923729434) (lf 16040681643) (lf 16040681643))) (node (node (lf 12013756563) (lf 819740903416971292) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 7527136358968959959068) (lf 12148170899) (lf 12148170899)) (node (lf 9002984002601856041108) (lf 8855473095452583051340) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1108019663920054450) (lf 7969930285327948841008) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 120407060603027) (lf 963869285632622644) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 7896161321232462676012) (lf 1564735) (lf 1564735)) (node (lf 999920078253867210) (lf 6124994647185017716744) (lf 999920078253867210) (lf 999920078253867210)) (lf 3162383))) (node (node (node (lf 2483101701) (lf 3195205) (lf 2483101701) (lf 2483101701)) (node (lf 11476967587) (lf 14362435670) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 112162400469046) (lf 1663051) (lf 1663051)) (node (lf 61029942616135) (lf 7453340366678639755276) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 647179) (lf 3162479) (lf 647179) (lf 647179)) (node (lf 11068316686594672459788) (lf 126453166162020) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 62128917192783) (lf 8486466149786613104704) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211023) (lf 8191147086930162090010) (lf 7584211023) (lf 7584211023))) (node (node (lf 12147990677) (lf 981870486713761803) (lf 12147990677) (lf 12147990677)) (node (lf 134152566636692) (lf 8265096193911231774748) (lf 134152566636692) (lf 134152566636692)) (node (lf 122610110881943) (lf 9150621005030519259220) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798679) (lf 8560226106682844512324) (lf 7986798679) (lf 7986798679))) (node (node (lf 88521223397525) (lf 12214951990) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819284126) (lf 100067638165556) (lf 12819284126) (lf 12819284126)) (node (lf 1826911) (lf 8560262102494514708488) (lf 1826911) (lf 1826911)) (lf 3375389))) (node (node (node (lf 13221798021) (lf 3391821) (lf 13221798021) (lf 13221798021)) (node (lf 12148056227) (lf 16107044875) (lf 12148056227) (lf 12148056227)) (node (lf 1679437) (lf 9150620988537844842550) (lf 1679437) (lf 1679437)) (node (lf 131407143526567) (lf 8560289126291302236172) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1140957193) (lf 3539315) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 8855211860285916020764) (lf 4228243499) (lf 4228243499)) (node (lf 1080978823360118928) (lf 131955086458956) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1657386792259289136) (lf 7231979448788838760480) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 84023517546408279781031942) (lf 11543830572) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 855784546461073558) (lf 98967589650476) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1777753) (lf 1008926170010091610) (lf 1777753) (lf 1777753)) (lf 136905708437720)) (node (node (lf 6375612447) (lf 1116992771199516683) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 7896071253637961613364) (lf 1597507) (lf 1597507)) (node (lf 123710025162959) (lf 8559955859918876213260) (lf 123710025162959) (lf 123710025162959)) (lf 3211559))) (node (node (node (lf 1122437) (lf 3490135) (lf 1122437) (lf 1122437)) (node (lf 127005875298467) (lf 981901273039798283) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306155323589) (lf 15435874362) (lf 130306155323589) (lf 130306155323589)) (node (lf 66528037642341) (lf 8560226080294565445652) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14027071633) (lf 3539325) (lf 14027071633) (lf 14027071633)) (node (lf 11879686289) (lf 7822239228152575868956) (lf 11879686289) (lf 11879686289)) (node (lf 14430134419) (lf 14630551642) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 8560226090190170095654) (lf 974931) (lf 974931))) (node (node (lf 14563844233) (lf 94567328940076) (lf 14563844233) (lf 14563844233)) (node (lf 34638576050203) (lf 7822284272944942678060) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885013) (lf 666609718516678668) (lf 16711885013) (lf 16711885013)) (lf 3252619)) (node (node (lf 14966579351) (lf 136348770959418) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 7822338320538517733428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457315872) (lf 7305604284502109274124) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3244337))))))
set_option maxRecDepth 524288 in
private def p39850 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41de03e9077041d43460f1808721a143662f984c6a1af17cc26550d5895a17c2869c34d0fc94346085834d20e9433e072849d0efd3ee617c8fb92009414624a806320a143360318424a197010481950c9818e1e7c47788670991431e04980da8f531ea406350c580c60562861c5f91f251dfe031877ea1830abc17950bf8f3e031a85ec06300f942ee1e782f8a013402413848d991ee236438450b981ca1f9285bc063007e01d285ac7930ffd42ce7ff807ca163038c16b87e4a15f018c03b50ad80c6010403b50ab87920be280cc5f909951f96031904b112e1f941378013000e4062825c0630f2e1ee4825503ba07609d2419c8c3106542a61d889e28fdf225c3f7484191c22102428c83710a11e863d080c69f27031c2658f930f3d429e83b820a8f3b1e4c3ce41578216055a852c4ed0b82162a151c0890545428e482882591ee2092850d03f0f9d427e0fc83baa0bb023407982c720b942761138618a13708141ec5099873e0f6284bc16f07b1425635c86748f131e2443b50938b164246482888791ee221a847c6b90cd942360f983ba91cf23a447347a78f4e031a43fc87f1142242a439c8f710e53ede1c6831507051fa63f48fb705e5422e13e8360a1131cec2e28772a10f07e41df50859ffa0f72841c21903a9420618b83b107053ff60788ffc90470e0c3c6c78d1045240648189011fd941fe25780daa0fb12ec2f647dd81de1f72813c2a50fd7031c81387eaa0f723bc3f4507987820be23f0c8e10fc141de3e7879391c21e4a83ac065018e40f40af50738ff60be2838c0ed018d41be4818822a0db03641df50478fd6411c17b506b86ca0efa834d00105ed3dfe38487671efe235a833d0630ee541963908fed20c71d9c7bf8900a0c33db445150138c661c2480988a2a0bf3eac31948f991f21d9a82ec057014d416e47887eaa0a712ac06d503ba0761f8281bc22107b92d5603390528fbb023402680a68f072b7457b825516a91de63ee87e50ef21e0c3c7884f206d41663d180c68eff031c3cf87a30ef21dfc3c7884b206f40dc03c505791c2212a82ac7e5112e213a829c23504e141461f38424a09f0f9c299842aa09b037c819503980ca40e23dac06501ca031c3cf87a30ef21dfc3c787b5209701d40028156a0930264179879b8f36411e47887fca08b024c821c4a901b5410681e80c6a07340e4063503f91c21ed281ec7b5207723843d150398f4a3ec40ab48038f06200a81bc00908493ff604681c91ff91ec647787b0a06b019401f80e3206701d47ffc0c71ffe1e3a3dec8c30f7940c610c83dca02b40543ee502f83c2055a816c3c1077540ae1e782f2a05323bc3ee484791de211a813c8f10f4140960f983d30775408e1a083bea0431de43e6820ca03f03a480ec20b2037031c7ff87cc834b023c0d247b78f6e230c3f1501982ae01d480bc7b1202b23bc3c747ad91e21eb2809c90311ad40460749002a01f01940ab500d8662012412c500b8f061f92804c7e5018e1e0c3d3500783fa0eea0d4c08f0351401611a826e835304640d4500385e6400606387fb1fff23bc3cf4ffd80aa029a467c6db0f0f1e1c4674ffb8e621dc47b7cf6f0eb13fe604781a8902f089c1ee478b8f16205a3afc72b0ae21d7a123c24704921c7a7fbc57f1fa11e263c488ec9feb1cac3b54fe786123f9a7f9c08103153fc60b383649fdf06540db4fed8e621dca7f5c7590e421e14472480991ee20227f4c13f1fc71cb47f14fe7840a0f723c6c78d11e723cc3b34fe591ea17f27f1c31b06753f8610083ba9fbf1d247e84fdd8bfe23d644d87858f0a23d43b34fd79fae17fa7edc241006d3f6639e87729faf21cc47b889a9fab085c0a081ce9f531cac27985730b72050428e480b8ece3ea44054fd38e8e15e47e8c7290ebd236e46d87089f9f1f0c43ac8e910e93f3608f871e8d131ca434487450eb93f2e44688a110553f2643888859206221243cc90310f13f1e474880a861b0c3406d483d8816006441e88ef0eed3f1635785ad08a6121a7e1c76f0db23f06480890311913efe2fe84e591ce23a444e44db89b6033c2724fbd8a9a15140914f9187ea3e4219cc72d06713eee17b8fb98fba3ede47787fa905f23bc4174fb580e210dc3a584349f6721347d8c8c30f6d3ebe06980d7006d3eb639186391f571d9c4538fa991d223e2120c24104861c7a2aac74b0aaa01c425884369f4f01c425884349f4b1d1c2f34fa38de23e8625d80da9f3f1c4c38c85569f3b1d143b0489191de22427cdc5b309213e6635b876a8ec71ca43b14f97895a138a7cac0fd061d3e4e477886684c304d413080369f23024c258845c8ab7156c38a85548c1b18343b546058c0a1daa7c4c09307de3e227c7c4ab0bd701c41f684368bcf17ac06c85e69f1b12ac2714f8b895a17b27c4c471095211727c3c4ab08693e162dd876a9f0716247c0c767110a3dfe48188f29efb09141554f7b91ca229647b88a485730ae47bcc7670fea234447d4f778e1e1adc7bac5b30ed53dce38e871504fa0d927b8c6671ec13dbe4718f6d920624027b5c12103453da67b48d330ac6353a7b4c5650ace34a25c3c397073a2e1a56fcb27072a2b7a7b3c4f709f200da7b2c2ef0dbd3d8e18b83a107160e027b0c24505013d7e2e084ed0b113d7664e856519413d6e6218f598aca311a3acc7210eb1) (ReplayFast.packedGroup 6 0x17642cf518982da14fc0c65187822a07bc0df81a0a30b1d5c342518383420694090859ea08f0abc1189046a3031e3c8575137a26e401281ac2dd046a0dfc1a69034a2ff12e41ff517d8a52057a882c7690c25198e31591048cbb1974331871ea2f716dc7fa51798b721daa8bbc3f907ee1c7a3f5c08905be0dfc3f55175869a055c3db826ea2e71edc80751718f1e01ea8b7c4ab086d45b62dc81d0a06b40d41535015845e42dc80a826ea2d712e421b516986360ce28b3c4b70879202e4058334a2cb01b40fe80daa2c71e6443784ca8397072c3b551618d5e1aa28afc34b201d444e16e82350112019c82c87e1222543ee03690fa8ddb1bb43b5515d8c1608aa8adc5b70ed5456635a82d0a2af0804878515584023e828a9c6cd22a3188c354514f87c2108a8a6c6c701b5452e089816ca29300f4857514783fa01b483f51458c7610da8a1c049066204ba8a0c3f1083144fe1388017084944f625d86cca2770fb421a513985ae190436986c2a26f415421451358c4619c2899c34b205e44c63db8274a25f1ab4354512d896e10d2895c81f0fc544a61a5902ea24f0c541c051258a9a10d2106c5fb0419448e25584dca243037485e511f87da14f421a511d806a105a88dc7290ed53eee16b86410da63eec13851198a66057a88bc6a90c5609a288ac2352052444e1378341076d44461208268a06b40d43f6510f8d620b3241cc8390ecd443625c80daa08f0b5482382a4a2173eac31b51098062046c19d8268a20f0d2c87ad0050f6e40ba879c3c1076d43963c990bca1a30fb420b50cf87da1062866c6b1059d1fa604482af04621fa2862d017215d0fc61f983f10e3d42fe8579017205d42c63c990ae8907120c3b550aba0c61dba83bc89f0bf9413e8058797215d412607f84dca077219446b50358fc240121b3d00b0f2e42f21afc35f0e2e0d9a80cc275201341542124fb98eae0dda5c3c06320ed1fa616a87e895bf02148244903810a43d247fc067201123f6033903a91f7022c86748f785ae3ee23bcc0690ef123c60ed90348aab15542ab426182860982477c499203123a616c90aa91c3022c87248df85c6434246ec49f209d236e03890f291a3076c86248c783b642c2462c497219901ee031807a8c6b1c8c31a46378e4618da137c06704dd0a9604482a48333021c0cc442780d2109a212c0690849026604280988887022c221442380d2108a215c069085510a6034842884e7019c139427780ce09da138c06704e109d6033827482bf01940af415980ca05620adc06502b50576032815c8883022c22044458116111204dc085013511a62608468866b1c9c19a45118e4a1442287c7250a1d1436392850c854f022415344478116111a285c7250a15230e5c38ade8c731c8c31c46318e4618c2319c7230c6522fe47488da916723a4459487d91d221f2409c8e91025229e47488a690bf23dc42f47f391ee1fca3e0c8f70f811df6470877c9173238445c481d91c22072450c8ef217d1dde477877690a723bc45f483b91de214a0f6c83b03d9044641d8110907320ec41c482d907620b2407c83b101d1fe641d87f88f9320ec3e4489f9142227a446c8a1111921de450887690cb228443247c791421f1a45ac8d11169218e468886291532344454478192061e02457c903115d20de41b88c6917b20dc45e4883906e220a437c83710dd225e44b88c49177225c45d4821912e20823edc8970fb5225646188949103230c440481f9186207a3e8c8c30fa11dee478877a907f23c441f47d991e21f623b3c8ff0ecd235e47e87668f9723ec3b3470991be1c223d5c8dd0e111e0646b870883db1f2c0f641118f56044200cc78100311df63be80188ef71dec00c47778eee006203ac0e300c601d2853c37f03c60b7c1d9500580ce4012817c10b00ca40ba7eac5b91fa91d7e3a3875e9f3b1ca47ce4f8780e23e1a7c6c0fb1f191176049845c815f023405740ab811a02aa19ec72d06793dc60378f70850301bc14042ab81220aaa7bec0911ef91476395851c886f01c421b416d80da05b2054c08d0151029e04680a6815b023405645238e56148a28fc72b0a3d146e395851a8a431cac290433b8e5a0cea19fc72d067d1d76394875c8ec31ca43b04f6b811e3daa0d1c08f0345068604781a0834f023c0d3443980e210e221dc071087510d603884349f4f0fd47d34f6180de3d823f4c7e9054901d68538074a0ef17ec83b51058c5200da881c6af0ed51fd646887f4a2030b6407483c905e543fe35b848682af078c033834d02ad10f6038843ca0e317b42f7902189f6169241ac89710691f961a587e4974f17145d3485b906e216a3cfc0e9011641c42fd90210f3d43f6168830ea1f707c406d50f98976437287bc16102451fae3f582a6a1eb0adc0709002a07b17cc10747a580ce40f2063c7a5018d41c624a9070a1e7040482950f1820243be25680da8f5f230c3d750ed80c640ca875c8470f1d3ee60318fb8a1d30fa47bf50e7807e40ca850d0a1041d43961f3844680fb018c3c7807ca07740ec063500585ba4012871c5f9041d438608090de9093212442ac8f110a9437e04880daa07b0d1c13b407980c6031c3cf88ef0f1e01e4003900880ef018c03b484b818e40f40ac47a3818e1e7c3d188ef11c21e3c425807780ee002421150dd80de036a86dc22707b5)) (q (ReplayFast.packedGroup 6 0x319c3a28c7f0e5e1c2c2e286470ede24144858873110e227c56b876b0d6a1adc6378c6318da1d9633c8ae28c8f1d1c63385c50eca1cbc389870b0d721aec63786b50d461dac21f85b90b5e319463484e90ac23d7c444887d0c8e22fa56bc5b90b7616bc6328c6318d2245e27485610a163d7c23085fc85931c5c130833b17860e645b7839b16121d1463f870b0b6a1dac35a8ad684c31d1c39781250592245c7eb826115de0e6c1c98b0918ce31bc0a086bb18ca47048098c6aa3832c042e2887121373db43b750138592245c7eb826115de0e4c56bcc6f0d760e6c584872f0b0216d410d924f0c3216fc25e8ad718d9098613089171fae04943a487470e16404c5e58bbb17860ea41ca839716b62b9435a81410ed62f242da8aff179d404e48b8fd7059204943a487470eca1cbc385839b07320e4c5848b6f186a319c0a086b5062631943b584e90b5e16d46348c6b0b822c042b088711eda21e43c0876f0c8f191c29a4fd7922e04943a487471fae08640a083d9077e08049278c7b18ea2dcc63b4fd7922e2bbc5b1c39b16152d4e2c0876295e30e7c84d4aef84c2245c5e24ae38d76404a48bc26105921d243a387650e5e0e441c6838f16a62d8c0a0857f159a24645778ae3122e0ec418b8e8b15e642244828fd70b562bc427688d90c3a2bd2809c4c11f853f5e38591bc9d17089c2d8922c9783455c30c4b63859209845a9838f071a0e4409287490e8e2d8c5668aef15c62bb41d88aff15e62dd6113924896c70b241308b53071e0e3409287490e8e08641ec83dd073e0efc100924f05fa2d945b18aff16c12d4e1c7838d07220e2c09287490e8e1cbc3858b5d177a2b9c5ef83b102822f7457f8be30b0216d410d876b0c26186435a85bf097a2fa45f28ad98d762b5e33c8fc284c31c5c922833904c22b5c1c58391071e098c5684ad795ae2c241ca8263159d2b5e1cb8c6084c31c5c19c8147024a1d1c130839d07222b5c56c8b5316ea2dce57f85610b8a2c041cf887323812d4e38b8b5184c60ce25a6c213077d2d2e1a48e8a968f18743194b038d761b6a580c4e90ac2143256cc26316e52b5e1308391073a1c5c19c826316ee1604113876305220f72130c7170672051c92281250e921d1c13083d9073e0efc0fe8b0116060e3c56b8b4704c62b625a3c38f073e2bfc1318ad495af098c56b4b058c3a1aec3198651115e228a581cb11161e2bfc5894b018b02491c3b14aff89d24942130c1470e2e491416481250e8e0814113918702fa1d8c33b826116222c3c589893d89d215842e28fd70a19098638b833904a2051c92287490e8e098459e8aff167e0ec48448b41120a18741bdc8a50c6509861c787170672094492287490e8e1cbc38a837b127224f45808ad704c20ec418b8b4b0c3a2d3431984eb11462d1c7b687730b7e116c2d3437b89d209445a88b0324722c141bd8b4c96a313a412883b1062e48e45a88b4d8eca2c1e30e901285931d243a387450e2e49341c58391071e2f04922814706722c1c56e8b25169a2d0c1d882c9040a089c5a992398ac2171484489498bfe251e44f890a8593251c4a483d907ba0c1416483bf01b21b3491c4bc1871a0e441c5812517ce307457b8bc1043205041d883d9182613a41df8201249e309c928c5612112143443a8906a49f16042da8612a49b1d1463f524b8432492617e83dca48f0a4c0c55245827e0cea8eec5b923b9490e0a3833aa4831c5c19d523f8b62146a91ec4fb0b4148ee08a81a0a4730b0413086290d4948de1cf9088a46b13d428d52338af6485a906c38b241948c6356876aa45f0fd421b522d8c32184c1ee915707b148ae3929229a43e144220ec05d082d104e20980230839489e23a84daa44b1f2c911c7870dbd488607a80aaa43f21dc46b521d8e8e3f4290dc86308d948662e185fea42f16ac27a851ca42b094419f521390e6229431887030a154846203846c8b2317342c8520f89ea1482906c3a70709482e0428089057548260b392078e9e1572902c31b23f1480e3a78362a4030c2437951ff89e6147a8fecf79057947ee279851ca3f31d3c0b38362a3ef1cb43b551f584420f628f9c5ad08a6167a8f8c74f02ce15cc2ab458d8b8616328f7c8750a1947b639691bca3d70c241ee51e984c645a28f3c14b0a4147962b3850d0a16049420081d50922081425e8602a3c713d42cf51e18e161daa8efc14d067947760a0851c85770bbc15d51db8fea20a28ecc12b0375475e18283dca3ab0e1c83787bea3a722342c751d191e60c548378386a39f0c1437a51cd862a0e1a8e5c08b010a471a8e4c2fd07ad471e260846aa38b08141ed51c3810e02141cb82090371470644d909b0bfd46fe0a6851ca37b1ac43b551bb862e0ec41c451b989d6163a8dbc067109e415c8059059001e09c28dac08b094222828d9c5ad0b491eae32888b50f5546c602c80a8a2bb03fc8ae4e3381ce037c0728e32a32f0f9c8d2421f896e07bc2a291970b32087c2f451af83ea03fc87751ad80ca14cc46e8fb302bd46ae31186a2a35316d40ea51a78082469621291a3a1d642ba73acec31cea06c471f51a19ca2192c723519f809a02a28cec5e309f6167a8cdc1f7023206828ccc6b7091d465e2cc8f6aa32b1b4431f86c2a3270d248075191861e1b9c14d518f823e06828c6c1e7069a403a8c5c4fb0b52) (q (ReplayFast.packedGroup 6 0x49dc537891f121e27144db819504120e8c1d28e651be23a9c7568da30252127c8264a6f876227a248cc3ad02e6157c56589e914de246448f4a6f93d20eb40b98987102605dc1c8819507b20e7c537498786220c5c18a833b130d29be1c1882d0e421d9a409c02b01a205b49418a44875b0344015816d25062b2c4f4927f075a250450c83bf01a200ac0b69283139a47ec1d8808d102624441138a811cee06c47214911a4d639c40d88e12902702340478ec71cd237ec54081b3044e3a8a1d6c0d1005605b493f91fb159627a41d683b7137e17461d88153124e06541c88737062e024c04680830122023c73a83831cd23adc6fd88271056010c0d98813111a0db4751834f142224440ba82dd09d636942c580df215e127c2e88ffe875b034493f8acb13d20eb411383bf137e29bc94b818c94df023404781950762208e9368ea2875f20b484043ad87820344015816d24fe47ec56589e9011a023c7558175213206541d689c5250239b47028da7025604a406f8371215e20843cb43ad805603440b691fb213206541c88205075a2a1494c833b067e1c6c1d7833f04a21c843ab8ab711ae3eb43e38509036d0ebe049808d0122023c702826312f6025c8b08a6e875b0c5c0ca83910e42208c015817501a205b48fd83ad075e3acc2b3839f011e0dac1a3875713360cfc1eb829105063ad2759c093011a020c016808f1cda3b347028da7068e010c03180df215e3acc3c78281236a2284769849d0cce3b2a84cc91f128624dc2b389198e6e0dac48c872d067e1dac1318945122a0e3c7f5867f0d5a2532755c0d1005605b493f91fb159627a484c891f25020654046808f1d5639b284cd099251d4a661b589a6a51f0634947929786d6246419f9295851e0f72947c317251d4a4e046808f09d6159c2868eab9d5606cc702527f81a20efc93f5291905a0e0a947c72107224a360ca8822a517138c246527f82de0f6493f8147131d49fe068802b02da4a0c50c816f024a1c8456589e924fe247c4e289b70722065427588d70f8e22340db858b041216fc30989d0a4ff249c390839106da2844275928b24fe47ba945c613250b16fc1d89064943327341b68a18924f0db449352838126023c8104acb95964a14941928515961c8401580d102da3ea44f4808d011e0edc10c927d039a0744092813f0b5e4a2c4e2898713a22734275838d0ace47ba945c7210126024418b873706d6266c4d389a509d6159c28688710f024a2630d86a895032a042b38aaaa5074a0c943c21907b14a16046808f0ed207440b781d2a507024c048898f027e49ea940c9c50ace274293fca110ace287a93ec08d011e16d410d81d0931f263c4db836f130d263e1b6836b131d49de50f83a113a12b2e01580d124ee05b44f4808d011e2b2c10c816f03a61da490e89e11456024c0488369135e49ee19d871b0d512b2e01580d124ee05b47d48093011a024404781cd03a204fc3b485bb0b6a487453b8abd13c22a444d78725071a0da451583dd05d20c2456584c10f0a232c36e86b90d4d49e63c4850ca4ef0234047817302ee073293ac8bf120d49ce2b384eb23df47bc47c5271a43e142a937c4011f5949b673481b31bf549ae0d681af1ba149a602c80aaa4cf059c279851b0aae156425b85eaa4cb092c126871ea4c7221c44d85fea4c3022416a87a6a4bf12741f3842b10932124223525d8c1217ba92dc067045e1dda92cc4a107ce192c21552578c9610a292ac10b1095494e045849f1141494617181eb20b1493e1178258a49b050c19f524983f20682923c7390ee148be07e922d83e6036a8e0c0fd237f07d406d51a3897210ea160c2c1208308fc15550138cfe34527ebc67d0cf63442480c90111c52f360368bcc98d316d42b784f3237d318e02f914088c7118c2308dd2986b468c2114bcd80e2156a5e1c0ff01e237625e0c497234610a23cec667050102663ce8098977b041c0858dc49777047c7fc484b80ca212a5b7c05f006d2d6e312874d0e3d0a9616a8231055e0a92584c4a50c7e1092577c6d505f12b8e0fb811902d92b5e29e84b708752b3e258922e922f076c820815c911307e41db476581e602aa164c5bb014a0752130c7170e92098419d82c907220e341c78765122e2224579924b16c9245e1c7838d07220e2c38b833b0e162b9c5ae8be30b6a46f23b2c74904c21c5c19d82c907160e441c6838f0e8e1d14397870b159e2f9c5ef8ae7177a2d742e283b1211224144858873110e227c48b876b0d6a1adc5f48bdb0eca2f9248bc5b90b7616bc5ee8bdb122e2f82567c38f071a0e445678ad715992b3e1c8838d24962ba2444c581044e061c1ec81fd077d191e5e083dc85930b2413087490c8e0e6c1cc8889159e2b5e10c83d9077e03340fc81fd039e07340c185bb009a02aa444c64707360b249258b0a8c8f098438b833b17890b263a2826118fe1c5c19d87490e8e1cbc38582c9072a0e5c1c98b5b15ca2f2c5dd83a90c8e2f3c2e29089120a242c4398887113e222456b876a95b30f3491c4ad78b7216ec2d78bc9178e245c5e648898d6a1adc5ea8bc70eca2f42323c71704c20cec1648393072e2b941ca8b5b0e8a31fc397870b0b0216d410d924f0ed618642df86b5097a2f5456c8bd085931c5c130833b1786191c1648c6a8c8f0e645b7839b16121d2461a83130e8e) (ReplayFast.packedGroup 6 0xefc94349638e8a1d7248ac525137e010c06980d1005a258c2f489150e8a0a041df897b0762259e74b834b1df124567e8857f008626fc4b189150eba259c29280d301a217a44bb897b8b8a1734555497780860344046896d12ee0d2c1a483bf1df125de0488e8f05660ad474882911d0d25b66f6834b1c45259e016868d0501245629280d301a217a418b808f12f624544b689770722065427585c10b163a141a49291111d258e049808f0746259c2d2871d12fe258a4e2c4c11fc925fe51d838f138a29324b3ca4d0b5a149453a8fd10abe0e8c4df89d1122a25b44b383910e4a13a446b887712fe142a4e8c7690a4a29d43a183170126024453589d115031c6435449c58e4a487c4e24a6b8b5a0e3c3b483a301260244535872509d24a247bf49d1871e0e8c51d8fd10abe1ca4015802d0e4a13a47bf88d70c3621dc38f8b010a160c9409289d094eb034c0688093011e1c542f785a693a3235c44f87cb0fea024c047833b067e1c7412885a70b7e3f742fe820508ce0f7417482be938b2c04092833b132e04ac49649a98b023f422bac575243925361848816874b0e9455b8a4c928b089c1ec49419eda1dc249bc093011a00bc00e86af143124be2038630923309447d6482390ee142a1d2c963011a023c4d483a513a226a449643a5874a208c2f98918923f16ec2464823874a24dc2b38acb113e208c48f82050e6e0e3c39083dd128a1e1447287590cfe0c244a6491f8ace024c04785ff0b7e168c2e18940904724dc2b38acb113e21dc39b838f0e421da441185ad125e1e1447287590cee247c1028603097a13044a683090df1247e1ee8309129a19fc4a248238ed224dc2f98093011a25042de84eb0a16100424584bd0c0608141ec839f10452466046808f043207440e685af024a04fc1b58918874b17cc1c78721011a023c48f8a752502271446b8877043207440e685af024a0e9253ac08d011e27462dc821903a126a64df89d10be6258c1c7872113521d9c4798785105a3db44728a8b14ea159453e8abf150206548404abf8126023c27d92850b4d2a2e4b18721071e1d9c416831707460ec41c18195148929d639b8ac693b71aa435586ad0d9926a61b58093005e00740488a8b1352490c0a3871d0e361aa43b486af082e14824ebc6b90ee127464b189d10e6e26fa4e8c567071e1c8406889d113ae1e1447287590cfe36144ed49d18ace17cc1c7872101a603440648093011a02446c68d8915861e1447287590cfa2afc31186a90d5e29d427083bf13a2025c2608e409b1b159c1c7872111e61e147b688e5158f1d6433f867b1b12024c0488ac70c461aac35c83b10ee136260688d8586120efc1eb4acb871e1c8446b497f880e25fa55bc0d114df089c1df83d8943f06541d7c3af0ecd286620c848e901b22a44064a11811a024418289b6934b023404789a4941b16c42b791fa93c339bc0d78dc893a30ec44eb49cd8ece1f240dd49a58b6a08840e84919871e1c844d3899b24e626922e8c4eb0a190e9628684eb13990e8e049808f0b5613d42d24043923203444f48acb07460e941df80428ad700ec8574043805603440b68fd3129e274484b808f078200ac068816d0a4a1744734817702ea3b1c6d2808d011e37ec06f8043215e1e5440f888106f204ac2b549d1805603444e8839113c228340b64919874a0e8c56589e9005603440b683b712323f4c4a789d1129e0e4418b8a11105a0e0c506c1951566418c5064a1187221d9a506c093011e13ec2d385bf1fb12746046808f0e4a1c9c6c28d8d152226bc0d881471b11246601580d102da3f4c4f043a5874627a401580d102da24642bc83a4923327a4068802b02da0e8c48c49c18f961e1c36c49b78d6a0b3a4c7c8cf0f95246690e83a5876227821d1c3a3074a2462493c7cb115218c21d2c3a5073e249c4c3c30907ad249e4f483a507620e9c4db49198ed22462409c49d232d0e961d18acb13d20e94409891f0e6e1da439088239046246606980930122454c35348238ed2024c0488823122a0e3c35389118d72243e831877090471da40468091060a0b3a409c3a5074627a406883bf10251b763e587870db9204e84b876910260e44390802b01a205b4049808f0ba20814113898711ae1e143b3889f120a20b41c1819510460dac4d284fb0b4e16fc7f648238126023c4e889cd09f6169c2d585bf250217fa409c09301220f640b7927a875b098c16843a593d203441db83a51596247c4c783910e4200ac0b680c90126235c3b3882d075a174419d822b0622462c1c1819514310eb6446887713d20e8c06883b7074a2b2c48f89b7131e00ac0b68093011a023c092816f02e6051c4e28813231616cc50c89c1032a13ac8dc83ad1bf5204e94089d104123b8a1d2cacb124e03441db83a3159627a4015816d0126023c1c883a5143213ec2d385bf20c91746046808f1222208a1d2c391062e024c046808f032a37ec7618383104e21d41b6898f074a16c42d985d11422283409284eb075b119428743a5811a023c6fd80d1019208ac50f8ea3036639a40b98147252628421d1cacb13d200ac068816d011a023c1d6857702e605dc4098919076e0e8c1d28927032a208a1d2c08f123e26dc4e8819504123a8a1d1c919102600ac06883ad02ee05e40b9816d0ae615dc29f8acb13d2024c0468083011e)))) (q (q (ReplayFast.packedGroup 6 0x17f20dcc99503721ac498e41b9932a1c9c81d899512c206e4042808b08da4c4c045808512c211ac25e846d0802472c52586b10ed2021c044857d0c32148c91f81f51ffa13d47b58e010d3237da0dcc99503720e1c1c9838d13c50e1e043808912d6278c358831510c2476c1c3496ba6361ac44b08769011602148e5846d08d6292c25e86110afa4c8c4f7896b263e1fd49054861810a02244ad886114454c8e2038a52a64315f430841b9932a25840dc8a4b23964c6e43186b126354c7e393838d0f954c6e98d931d871a0e644ab531b8e4e1f2a0dcc9950ed206e498cc2270c254c5e1cc886184aa0af20dcc57d0372294c2af89610e4e022c042840708da218443188a710ea14442858da706661f2a0dcc9610ed2021c045808501121ac44b58a890732095415e87f70f8e219423584bd0c2a081411081b9126939961108e64a627294c2038a3892c325843578a7292c34c4c4b086b714614c5610282e907b94c4e3938085011209541cc91fca6231a344b147a38f46000c0088c34a61f0d2c95551a5a34a09ca986c71b0ce14c2e0728778a6130f84020834b00f61e3c4239029084a031413a504fa09e09d2983c34b13754c1638e8364a6070f842135301a29606323bcd1a50ef14bfe25d92fd840217b2753c2351d4d4bee02d8150a5f30e2c1c88b228a73158c2748538a5ef0e6c1ce8b6aa5eb16c428e52f3820203f430b52f197ee33a40958b34a5df04ac57f52ed8e9e15341b252eb9a7e101c69052e98cf219fc68b4fd79a263f5c6874099807602622ccc1210b314b9e06280c304de4b963db815ca5c7191413987e30fce3ec4428815d018610a2970c22f05c609ba8cfc0ef233d4b7e27a85a0a5bb07ec91d52db8e3e0fc496cc627006d3dbe3988f6f0edd4b5e1f68f86a5ab159c7f552d387c6118422052d18cae45aa967c2e3068e23f204cc0df013242ba2cec1210b3a3fe27b5c1bf1ed54b3607190aea597012c317840ca59312cc2cd85eca58f1abc31484510d454b162da8238a58700f4960c0e5215d3e4e11e8280952f0b6407686d71f252a0e02c80a694f32a5c541856514f12a5e2b38563152d4136325904ca57f16ec0ea52bd8b6e148295dc22f213111e6014801b08f2105a47ac8f50c054ae62cd81a2a56f01b4038855b01ae035490b85eca56b07a4959c53302b110562388f89242e1052958c7190d494abe038806f0e9619c2956c34d118d4aae117826ea5531aec32752a78d760ea492347898f121d62952c71d0e2e1572951c0e505ae2284425878f000a42ba950c23511fd2d5616e8b54a4cf1d3c933529f802a10aa11cc6b50ed508de11c82370f014a7638c87130ab14a6e3968f848ce70b8c869466f8ce61c4c33752998b6e47ea94bcdc703b6370a949c01108554a46398876ea51f114c3515289869a0b8c48b52818d6e0294248527f874e3fb292ac1e124a93a7612a863891a73a7493f855f149215fc2bc8a37147a4a2445588d30d1a1a3c9408a5ca34b005c00391a4a4ff49fc74e80d701aa01bc036926b077a26ec50183a90af217bc4b3528980da01ac43b9287913e2c042ff8125040a060a93fce9d0afe49fa942c39f15fd4a0e30e8630a4ff3a7493f8a49024a28dc2bc8b7314794a06528867700de01ac52b8b4704a20a5c1748b02a4ff3a742af806d00d6060c1028219149228dc494872513ca0e447ee527b8b5a47da93bc2051fb949ce014801b083148763a3875ca34f13a42854e9da43a3f4403680710ab6035c3a287630d1e1b3451e8e9d14ba1aec52b4f5387c2469a7a3c0d701aa01c403685ef24e617b26dec07100da13cc2ac4db580e201b40358dbd1b4214ac6da4e9d80e201b47a98f470a563a72939c4fb0ab1487606b80d5243a17ba936c2770f6e057a7abc0d70196138c35984dc9e8b3d5c7a286411e8d3d5e322864b1ead226684d8898a0ef1dcc83b890aa4d71d243ae51b58b5e1daa8cbc06f00da0c6c1b240778f2a213403b51518d3e1a84335509985ae23fa3bcc77904e1425e117904d85ca09c280ec4c71fff42c44354fcf9f5e10da769c6230d553b360ee83c7203916662cc8ff89d970f1417c4eb78b0e066275ac1e10216057a759c06503d21e9a756c1e7020e464a1fec3fd0e3d3aae2cd8f909d4f0b7413b4ea3823a15240b64e978b5a112c8ce4e918e5a3e62747c22909aa1852742c1d1235204547fc4e758aee1842738c2a1087e1aaa0c2c06d00d6089c0c24e6d8e661d62734c4f7082d38ee0b3874f1c7539962da86149c7713ec2cf8acf0ab9384e0f990de9bdb1cc43ac4da78e06141c31b4d8d873a36326d2c1d1039e01540554da388a6123a6c6c0971b131f2c431846e9597170c2c44469a07611a2563c6b7014a0b3a561c1bd1f9e143a55fc0930122454255bc3d715170ba436d4a77914e233253acfab168d29ae046809105fa098c16549d1811a023c10c81cc922b05ec1ee4043808627a220dc8790a6d010e48a804313520e96069809301221c4c3a289da808724544d289bf074a26044a780430b661abc7fa89368087010c068808d011e29dc04b841b13a22aca20dcac514ee0344046802f003a0e8c548841b077e101c1d88e3a93a306546f18349077e37ea48ac3a5122a299a4bfc1250a19245648a8fd3147d25ee30e87231efd25de049808f0b5e168a48ac91501a2) (q (ReplayFast.packedGroup 6 0x12dc2f6521ba436222aa2dc0cf0bdd516606c84dc89c3036427046dd85de0e5436e545789fa1c7aa2ac731072a3f74a29c3c720cd5146442858aa89f17149b3544d898233b2a25d43d00b2074aa24c73919ed511e17786daa88b22bc464544389f65092a20c8eb116a1942a1fc21923d550f60e781d301e202aaa02d40517d60e545b5531d97ea4c745f75361896617ba945c08d01260324069928aa65750f4995936119dd50f66738d0d0ac633caa1dc4350cdd50e6036806b031150de035806f053950462dc81410afe504428e543589822fb27eac5b902823f5493481d2a86715945f8543196be0e545ec4f378e6e3faa60bc5c50b86305a79ac1f3039d3b867708f350bf63b92770c5f70bea3b82799cee31e6617e479b542f811e02340e9542d8afe1d8aa07c5b9281d420e0a09082a1171d34845542b8e9215fc3b05429895e138aa13c6bb0cfa1b62a12c6710cda508e25c8434a84317142b28f6ea83f063c2c7540f8afe503aa0ec57928371a347ce541984aa0e647d65417898211ae04b846aa6f7187490588a311523db445788eb26ce4aa4293937aa82b05f41ec541384aa18daa08c7151fed426e47987390d76171484d540f8282148aa06c6b32235502e1cc8b84a7f30e6412a93f89a87170c6a154099f8e501e3828334a80b0e4c1cc8b88a8071d34313871ea80317342e18d5096d32f9c1ca8b6895b70e6c1cc8adaa7ff16e40a085209ef73dec3ac53fd8abe3faa9fdc5cd1a954fe647c8fc7114e0cd49fc8636883b16ac27a841c9d1715f4745441d8a36485c1f7841ca7f310040928520a5b71d3496d53f78b5613d402f805b0a41473e35a91ce9f7f3efc6f653f586020b4a411c82311552d7627584e91a912b365ae8acd072a2b9a9f9c39307360e64568462d8c5a3dfa9f8c40724e14fbe0928334a7db13ac93853eb880e484a195c8f9114e0cac6d38f7ea7d303ac76653e786d62db29f2c7470e3d4f262d993c8a7c714cc6ee53e19176213a9ddd3bb11554f7e2e2876ea7bb0c4c3a08780a7b7159c59953d98e9a0d929ebc7470ec149c63929270a7ab0e7c83353d38e9e059c2ab53d186121bd29e7c30d07b94f363a493c4a7970e745af53c989a618429e3c30b01b502be02b80ae88db1c94203846c87fb0fec1fe53c58d1e1d729e1c5630ace352a9e0c67713ae1bc25aec39d072e2d729dfc5a9223547f604b91fc90cb025c236c8d710ca11b29dec4a90c294eee43b8510a7730a7c8cf82d2a76f063c91e535389524d4a9dac09505a54ece27491eea763101c8d353af8b8a3f729d6c56316914eae2e19066a75337ec705876d1c0d4e9e25484e2a74b1d1433a53a386021bd29d0c39115d14e7e0ca8b34a73b19fc5fd539b8e76173483344e58bfe13943ac4d438b8a350a9cbd397178a0e2c5ec51e78b6e10448f353998afe146a617c7210e4630ba9cbc393071a31829cacca306da3122637c38d18dd3a161108e84a72700c47fc43db84320f6a9c8c2fd05a54e3e27e8036a71b144428583311b4d4e2e39e83a90ee14e2610880daa70f063c0e951e58b7623944768873113e47929c2c5b3223539d62d984d31ce94e0e7e591b8a70321dc455537f8e9a0d829becaf7072e2f9a9bdc67d1cd94de62b38d0aa6ef1aec33e8ffaa6eb07dc08c81a2a6e70dbc65b4fc99ebe3f24580537181fe138a594c39b07262ca29b7c67f0db52bee57d839717d54db62bb8552a6d708240de53698c3a19e4493521fa43e143a9b3c7390d761dba9b2c18107b94d8e3a2866a964f0e6c1c98b269a47170c2e28d22a6c315946714acb89d62b2a9afc4ff0e3d4d761ab8182a6b717346a6535989fe05a4903535786de344a9aac2091fb9432607690c8a6a712d437a51d18e4e47429a8c5670a214c06980818aa39b0e348e6483987260f4641c83d0a69f17142ff534d90ee23b46f6534b886a19d2248c05f09214d26393812b23dd4d1e1b78cbc95f32be41cb8be8a68b1aec9234cc786de331a589c38d07362c4a48bc065122d4d0e3228f6ea683082447a533f95f20e445ea533d96764cee33f8b38a673159c59d53378ace344a99ac8e50eb14cce999839b07262c82999caed072e2f72998c56119394cbe2b08bf0a65b0c141eb532b8ace158467d532982564c9e546836b13854c968518770961f0e341cd8b0ea3a30e348e851d5862a47540dd53238e4a0e6c09589cca63f2f441c88af495cb0e5c1c58ae4a63b159c5fe531b977e0db45fe501d81ce4072742c5b51d0946260ff91888fd7078c3f54b8781ce2e1a884c11322112b7e0708ade960b19e458252a98e724aa203bc0e700ed3b2e16c8eca95df03b4577525180ce49425e0c0e71781499e2b99266a05703a481551ad83d246b28cac4a5232945d61719174a1730b5c85c48f781ca23da29cc7350a713fbe1c88fee9d6f079475b4da38b5a368a8bec1e922f9493e01f924ea4af129492b50138cf6404a92ec1f524b9464e0f391928b2313b42c848ef81d623ba474c0e911d14c4e24e88e091bb01a446e52d3892a4b4a964c1fb25914ae60fd92b8a56f283495b52818b764a0249bc5b3126d482e33c8b46a2bb0ea47ec511f84020ef281dc1f522b925861c689608b3307ec2cc4a5f80be105a0dcc6ad0372297a7b5c05704d125ae325877892c3021c04491cc90c312dc88f43878982) (ReplayFast.packedGroup 6 0x568cad780d701aa17bc5468aa5157601c4037806d2b663c0c74d8f43250e1cbc3b9876f069a192c4ee874d159156ce23c95b12b46160a943c06d00d624144858873250d56c6ad188d327322922ad4ca490b8a170c54953998b8a28f223cd5a30e2a292406b80d50bde56a43b495ad2b5e17142e18a930b3e11e49cc55af8b8a2a92ad6c8d314c556a6ad48a62ab5716ac3b555a99492234c2e285c3152616ac88d55a780de01b4746c349068e3a32ad0d5a11325569610c818aab471d1c53189930e9e56861b589baa32f1d3c8cb559fa41256762df8900ab3701bc03695998e361c4c1b25597862a1e0292dc03f24b64602a9fc29b05fa09a293cd2790eb12ca635a83050de52aee2928a79151a158455d4afb96522bea582c739160901de24b807695df0b6c57750b9869642e2a35c6ad2a7d46660529198a7e716e4a354acda7e62b326d1c6af1b4555062d49540a99f16bca6752358b5648d2617c727185d56563a489a89feb11fc7fa52e38a564b8a944c7231fb94456033928889170b7488a448989161da42445593868e4b82ac8c2d90f4e200c76550098c964024826558f8fc61e54ac6d0af000e09c261ac0771f62234400a80051869495604392549fb701447ed52298e4a0e2c914558b8e461e12ac4c16d063e0ceaac3c0ff20fd56162be92f4ab070e443c255818afa4c62abfc2090bfd24064808decaafb170c7ec557b80b201740e65579811a024c2475577811e024c2d25575a13e0d8aab9c1690ab254742ab5571a54653faab7c16106c955b638a8717024550963a6827d284903be07780aaaad706040ea4edb9db63c641e78ee2aab716bcaad556997b20dac61d55678e361c4c1b1424f84f2093aab2c5772539558e0b183ba9ab71cc46ad55618cca1c7aaafc221235155760bf829caab753542d2919d03f6036aaacc4a909b9555e3a68670aaab08741ee555381020a72aa8c4f509f23fe2aa7c3bb03e607e40e8554d8b720504a17554b83de3fe2a00c3231ff13496a008d251ac9552606580d709b9551e27e83fea8af1d3ca2b4fe58b8a3f92aa2c31b16b5550e64d8563193955062ec923caa7f1b14352535f8e964d7aa63cf7d298d4e4e9c982aaaa67024ca99553d874e0e0aa9dd0210b4654e625685eea8871c54a2154c78cde531c7d354cf833e533aa1dd4c7287541c683885a2a8b30334a2c5537871e3faaa9ac1f91ff154ce1f78036aa6331ec2b38c74aa5f0e641c68b76aa5b056400688a0aa570c141695529885a0ffa893c38d224d549e3988feaaa4b0fec22e55238e3a0cea62fc7731fb2317aa90c1c70ed552a606694a8aa3f0abc5be4d5b8e76356a5e6cf4717994d869b085a4aa3b12dc21b551b8a664952a8cc55f0ab64caaa8bd16f22d61bdaa8ac19d0b41544e6208c470ace313aa79c6f929e61bcaa88c74d25461c7aa87c3a7186d5436a7d9244aa170fb47e7550987da53eaa83d189030554161b29503823a1c7aa80c0cd077553fe3a7935ea9fb0aac3544139827200daa7dc31d063e00da951c321254553e603794d0a9ef07fc0c554f589f65352a79c4af09b94a8e191803699a312b426e4c978ede1dd439c8c97074e33426a4c067254534962e28d489a47348c69254f1874e0e2c3b990a3070953be8448d48a9db067410881cea65f4cbc5f754eba63a0dbc772524783aa074c1088ff89aeb059c9e9855b09fa10da6b5c775248e35ac2e18d74a9d3029448f54e782ce0d7aa72c13f067d538e38e8360a9c348242c15325874e0e2c99283849e370dbc1b48c4e9dcb32a464d85671941317e39c8c5e9db70f141e38eda9a4b34942e68d2a9dbb3b741e283cf1dc93b7678d83c71db91e8e03487a2a9bf1ac48da525f8b0e497aa6ec5af29b706742d254d982d6481aa6bc5b522354e2610b9388a33316ec8cc54d58b5e167a3f5c2350fd5534e1d39344a9a301b406a83bb06bd533e28185a0a99b2df41b78b5ea9970dbc5fd54c999ca158c67854c78e9619b2a61c36f2985531657181cea98719fc65354c18cfe2e62a5fc7150a3552f62da876a9ab71ce46ad54bb819a0ef2a5cc7171fa152de1b78bf2a7831cc4472890527821d62a5ac7351fd552cea458338a963101c67054af8be2134430c54ada8a223caa55c73b292a1dba4bfc87312fd316639d873d18b152a606785f0a0c7418c9a254a7880e335a26ac4d5099a036aa52c5c328a9528e2e29454a9434f0ca4fc5651a4d49de93b83d8a90f521c6f653f98e464fe2a4ec71909ee5092a4dc74b0e3e4b6631292d8a933500c01b5497881e1482a4ac87f0a6d524e2b28b8e8e0f1c1c2c5548d824a52323eac86f0fa952468328fed1216227c1e685fea91f0b640769002973f15942b38b9e8837106c471548d8802148aa45c25f04ce00daa44c74f1fe1331e6638c24a90f4fac472548590f2238aa41c40719bd52062038cd89283250446450938e7613b42e690930ee551fe2e6915ca8fb028495f547b8b7e419a4a4c9490ee551e62b093b0a81b16eca06547787322df2a3ac2870eb951ce37f858aa8e3100431b546f873e1dd244cc8990bfd351e2e185c51a8d2e9e2e18ba6a8db0e54833546b828215fc28e546982ee05cc0e7533187264cc2a33c7f911595196038910ca8c72fc412a8b8ea8c345dc21e4f9f8b7e3e7aa2fc1250abe1432a2ec5570ab2))) (q (ReplayFast.packedGroup 6 0x1d72a38c4e70e0651c4af9564784c65392ae2c0330a0246ccae2859eac8b0b4407980a8ac87098c16656418e4219f44c7563f8c221da4378563d8cea3e9c3514f799ef20afab1dc39f120158e622c859eac6f0d2c85056358bf2077c1075467857e519c31b5633896a1b327d5cfab241558c6128829eac5f482c328825104d60a5ab16c44d0d4558ae1cf959cac5319d43485627844e160ab12c22f04e5588e23a80f50952137a53ac32f066229d2b10c2210c25587e875807a890312048d849278c3a249ab0ec12b1675586e026818ca95f52bc3094aa586de2fc253cca7915494cde683933719d158661cc8b9a8e1f33a433f8cec8e171c2c387806d00e21562b0bd6050de1585607981d4ac27086c309500181da4002b08c73d07620e44487560f8d62188c352560d85fe0b4a8bcc72b22f1582e29e8fa6ac134b742cf5607a4264cd288ec021223955c6ab88036ac0b12ec8e05603897612cc8d552dba5464b6a85ad0b5216d580627995ff8e9e059c2ac55ab8e5656aaa4ac73b292a1dca167c4e90e7642242e28561292903be3b482ce809b013407755fd80ae48828f8c4f323e157ee50685b10ade57e602e851aabef0ec418b8380abeb059c0c4546b8c4651aaaf9c5b90a4157c633c86bb0e723f0aaf7c6c5235557b61a395e8abd70244ac355e985c609d2a71c71529c5579e32295b4a03319141719018abcb12944b555e3895610eaaf0c27d053151ce2e18f6d110a51cc3b755df8d1e1d8a752c61101fe184a70ac7250f0937f66fe81b1035a38526fecdfd03663a9289ad1350d99402614495c29ce703ec7c38e6b805e036a0d7ce6b035e39ca562c4a5045e0f848044981958a260412a89aeabbb142467555db8fa22002ae8c02f082d3fd608581588a2f08147fa85b10a2e186430984ad0e565742aecc2b305aa0bcaaebc3f3082d575693282aaa16b42d417955d187ba1dac23f95d0aba71f4410755d18dda040426f51c5873e47127fac2051fea5732ae7c7370e6a310aae6c57d0319572e35a86b31736025c67055c98342570600f95c0ab8f0c5c1c155c583f60682ae1c35707a937de04480871bed400616d900115dd1fa66e78dc90fd23732ae0c033082d40d66e88dc31b8a372c81a8dcc9feb08147fa80f907b942860ed90a1201d56fe16a82f89feb08142d8857d0c32184c25695bf0b6208142be8ff50c3156fe8f584de9f172ccc2e18b309e6707fc7c5420d81d60832770cee11e6556f66b68d370ace35e2addc4b107ea10f2adcc31b00b60ceaadbc641212e1f9c45e8680ab6b46dc21295b38022005c47f55b1894e126c2fe46538cf6194aad7c6b5059956b622991b2ab531afc2e4876eab4f059c0c5477b89e21deaad2d39925465222ad1c4950991551602f8268a9c31b2433654d1a9f600dc09a833aa73318942188670a69b4d34286537b8cfe4d4e3918feb0dfa417a93ad2750ee54d0e2d7911aa6171c7438b8556a5bf1cb4aa2512b8d5e446a55bc6bb168e3c4c452839f11962ada53bc6d914ee18c21b9c3472b2644ac1b952b9828e0cfa8adc27d06bd44ce311866ca23319f49bd50ef86be05d41ea5061a6a61b1c3514fef84260ed41ea4fc9873e09ac1b04f43916a2422792c45b0b3d3c4e9a2906124153c0e02f95329da3226c48285fd0da21dba74dc2d726150cce45288730f0a18e4199850e9cb331046228c431f92311a6dac65b0bd533461a590049593125c295914e952703ec035820121dd2a3624e83e708450936155824d0d45284e08c92b893e307a488c49dd81f6181c66849b3860209a24cec5ab25bd234e036806b29c11f061c88fea8a5f1acc8ad41bf947a14bc0df8239132601bc1b7836b0f8253444d947c194920dac4dd85c50abe01c4037806d06be566c1cf89010cee19c4ad3452f949214bc552939911a514be9a195ac88f3277452441bf80da01ac0c480d701aa17bc5248025003614bc0a884790b8a36d44698abb00da3a6c0378f0300d6062c1a581bf03923b4472c80df007642fa23cc025003614bc0a88a49047226744f8847900da01ac3e049f180da01ac4698aa50f830dbcad28a128a5f568cad488d30a5e26745528a93024a01bc036806b06d6271c1af814103160e7c4f88939040a3fb47f787c1120914bead195a911a6035c06a85ef14c636d439d8a4901aa01c4037806d004a15947a18f031d362b242978a8d1e2606ac0d18ed1205e1ee4805913304e602d400390be9e271cec524856500de3c0c0368e9b00e23d0c2978a8d159236d406a8025004e050448d81a31da2078481787b920163a9c78990b90556534417e8f24ab47035c06a85ef09ea16ac2d080d5004a47740d044799fa256ba11cc4790472280c1b78992a14b129411790088473568c11c899308f20dac4dd874d214a0e7c48086772b4f01bc0358a5726ee0a741848a5cab47292423c95a30aca28f2a70c2190282060a852c06f00da0d7a086c1952149041e08681070a1908e6ad18239268717145244239ab5216fc4c984790e2a01b4035802500360dac4e382390312062c10c918702a216ac2d0423980de01b41af839f2b461d3454f84790ea21c2c38a807100d6006c013855f26ee2a84184829729c209a42d5823893930dac4e4528789d214d2564c64b26852a36ad38fed069652524eec5c511a511e652484792b62) (q (ReplayFast.packedGroup 6 0x4b9e8aa93e2a273128c89c8ddc922f4b9c6e5966b122e0b5416d8dcd1bc22a34b60c69f1bad59ae42688511f621e6475a967d02b605746e28dc7000a02cc0f381e9011e42bc6e88ddd1b360a345498ddf1f875ac46ec4917a5ce372c48b8d9b01ca42dc3c787b102b6057400a80c30845245e7e1849701da108c00889171b8e0a3454b8dde9f8701bc6ec84150186129424e84a302ba375c6ee87b9012644e44018821235e37446e383c511d20ddc7dc87311f8510562af914f1ba6014c54684231bae0f7c20a52e785ae0d2c11792ab25ce1f8c3f38fb110a259ac0ad56b9802609ba94fd6b902ea370c14a8dcf253e5afe1468dcaa53f0b6c252864b069609d43f187e71f62214494f815aad7b0a946e656bb951a5ae683c852b2d5d5ade07b806b21f6036c6e181f527c55ad607390aead635abc54bc98b01ee01ac24b80692d7200441f38dd72d765ac425a96b50842036c0eb81f503e637746e885f5152e373cb5b87bb0eae220c2b656b5892e5ad2b5dc4971bc218fcb5d96b5ad6a10a2b5dc6d10c7e5aeab5cd6b91bc218fc58486d12d77213c45d9184ad73125cb5884232d6b14ac83c56b1931603dc0358497109a415c7d8886b2d6a5adc6e796b12d655ade07b806b2c0a48bc06d90fb1bba37440f78dc3177a0d244f856b5909a220425d8ddd0a4e17d43ab856cad6703b436b84caad6317d48df8ddcad5f06046ed56ad82f2366ab55d6891ba15aa68178dc4ad4f019c3d488ff10b6005c223569fad3e366c1e083cf1b9e427c6e2808711fe08bcb52c28f1b914a8604492a0ad3f019cb4f96a1226e021c1e0834111123712b51c53f0bdd5a86ac787d10fca082c6e181ab226e0d1c6e8969f010e371408c9248ad3f228447f878f000e4b328c0c089011637346eb84a921bd44de13a88fd2052000c8c048c18526377c36982e5094a192cb4e88c10d850af636a80ed04a20b9432584a51afe56d4b4e87ff10d62bbc17b84cb072a0eac2e5876720ce1fe439d873d226e0af2b4ec64b094a415c3f084252d37005c826569981da0b94af2546d840212b403580fb21be4554049898b1bbe1b948a986af09bd44e624e84971bae37640498a92a17711c46e9507982ea370a7ddc39f0da619044c582d72272129424d84a71baa37646ee807104023eec00391af1526371c6cd90bb215e09d43cb8341100641e41de4fbb8da6190416b8d7f1f7609c43f387e1117a1ffc34282f90e6251b285dc7e10ffe42eab4bc2d700ce23fc834822d046a0ab41558dccad2b172c26551958c7607d425b80710cce195c6e58ddf05ae262c8d780db1bb203dc6cd9693232a375ab49c08b092a01e28cac4b703ea01c432b8ddf1316036c07b8d9b0cce372c7d3854d217342e46e150d3a1a6370a2e3cd810ed5081eb498aef0c7e0b6c24b8207084a213c44b9194840f1b5416d80ed2d260bdc1ca863f092e01a400882070852213c82b88bb10d6416434284cb0756172c832420780221b5416d80ed2d260bdc1ca849700d235fc103886b20b2132c2e3873b0756419a103c0110daa0b6c076969305ee0e5431f849700d235fc45c8685232a20dc42987a910ce132c10385c70aca3f72b49c2db0ff6214c8ca502d9b9e0b6c36a80ed2d26377cb4a880305f23b2c1e78dd11b8e07cc8165695909e1e5c5848009215d5a4e16d80ed2bca372c36a82871b9200fc857879710060bdcb48c2ad055e5a3e7be8dccad1b0be41e78dc6ad171534b44c76d1bb956de6e496512b6d5a1e24d80e70daa458c85e5643828248ea6b5c51d23ba48ea632c393071a3192645c7710e6235aa636c6b50602590a61eccb5074e322a61ccc39187a0ec46364c3987520e9c61c56858a8214ec38f45458a8a152c12346538c3a194ab41c0e304155a067c9829eacff154438f5203a546480aad1c165031105ae0b595158e9e155aa3bc5af2a2939ee1c9947688cb16ec243446188c239ec2328dd888c3119c2308dd69fff039c7ff95a28837106c6f652eba5d635e2b3ec1db0a560572b3dc4970bf6132ab3cc1670b0559de25388a0aceb40a4b39c78f216d59c622f8412ab471184ad1566f8f2a01eab36c3ef08314d061cb9340a2671b14899566b802a108a746ce8d12cd59a610a8616accf0854309566583f6164c0d253a58c464e92b31c5ed20e2036aa87c3a92a1d59261cb838b1615512639d9448a2b30e541cb8ad2936f16042bc85e693175924048946b136d25660a6915892a725644c5838f12a559863ab93ecacbf04ac28751598b7250ba54dc13f285d296e1b78996936f296c52a49b3a2b226cc4db4a85812602448974a7d94fa158c2b38a9a94fb29f42b28a84ac935924530867f14a959762608602acb713a42b1850c875b023404883aca2db0234047916c92b30e341cc8958a2b3023404891589367007401689b287a30e2c1e84a5bac9219ec52d4a818126024404790710b4e1da4540507181a60344049808f20e159663588abe9f0b1adc7c256579f96163a535c3a7121d010e5358042acab1c5c38d866a9d3f09f414e49b7811a02444db4e6f8e7a4eaa733c7490ec127864f08e668363383474f81b11cdd4c3638b930caca71d8c0bf9241a4821d72b28cdc90c5e374ab27c5ef0b5216924edc0d3012602444ed564d84fa19c438d8360ac935924533564b89f6169ab24c677074a) (ReplayFast.packedGroup 6 0x541528dce802b04046ec8015092e126c6ea86671bc1005607e8dc70202376406e80cf019a1ec4423803f0c7602246c086811baa2f0446296b50a4a00543ca87d11176030416f82e11ba2378432f86652186370c299900f1bba0d0488f85ef078240f2861c35702da046ca8148bb80c623c44508dc303b207746e28dd106ae2b8a340c0fd1b8e04046ec80dd019e00fc03180890cce378417088f111425ad46e181df218618ec128878f0f2e40a445d82311b96199c32d8de11bbe1b44340913b2ca108c611882dd04e1435e07c8d9b007e03f46e381011bb203740ed96fb1b96435c24a84972dfa375c6ea82812b760d0429290af202e057286bc0dd01f2366c07e8dc72df6372c0ed803f0112033c6c090d71baa5bfc1408341215e23c43c782df0f6237440ae835106b21494a3050d781fa371c07c8d9b03b6022403181011bb2037406780cd186a14cc85b85251bba1e3c3cc88a110de0b846f0913d0d9e435c2f756ff806a033c21b56fd9b02125424b84991bae37546ee85452b755bee0ed82dd0fc943ce16a82af21e642d29f1c5250a664f8ab7cc1e903be370c6e381752d8e366ab7bcd810062047cb7b871f29fe1d2c14056f7820a00cc01885250cbe0a041a0815b0f7621448b58dd50d362a346eb56f5908e1ec4b79834106ae05746e156f39ee23d846ea96f18c7610a2b75ceb51b85430e2a68ddc9f9b1264861454b80e2080425b90df01ba152c6e780f91b361e7c430c7e51b951e7e17f8f7c8a9716641008d810f3e375c7d3859b0a963fe43508fcc8f3f5bac2cc84b70402437c06e80651b02022c24a87a910b61e7c6ed88612ddf374c23196ed87c6110a3cfc0dd00ca125404580c70fa202442fd879f041e06ac1e092491112007c01986232a215bae0328acf2a3a2b5c6eb80331bb649240d5879eadd33764076952d852a373a5a4c52505ca3e245a486411bbe0a4c9878dc89f131f8c7d8834b02b92d26172834b04e92b0e00a801702b21edc1384a13909a213c7d8900b02b2004c138489190d6219c81f952c910318ec32286cd0dce377a2b4c06b01f2036a298c34106ae40bc6e14237a352284a03bcddd00ee149c6ed81771b8e077c296853120522dbc1a0806301ba15a46e883571b9642f43ca87990fa221bc11b88a1001e09ba11bc1df01ba033c06680cb1afe0b5c87082e51bb217e4477820f079a1e1447988cb046e1b6c32282728ad3077c5b7816100c6037406683c707d25b846e781011bb217e410790e50f9d0fa604380031b8a01d40d581a080ef37745b780771bba224442380cf0be608946e381df0bae16142118a8d07be0f846eb845d1ba63e2423b861480ef059c5b7884700ee371c0ef80dd019e033406587a3042e376408090e11b9e372c1e795c31939085e2fc8cf280ef08145e1821701fa088c11281771b9e376c2fa8527169201dc65d914f084622041e583e9158615a2b73c07301fa060c5b781670202376406e80cf2dca44ec6ea90eb20a15b960808dd901fa371c06e80cf019a374c23190ad0f1e1e6441d886f25a6131c2c285f30bf217a46ee56e183ba0b644505195884a43ae87590bc90670d5c6e8835506ba2dbc0b0816300da0d0404984b501b603748ca8ddb02ee371c41990a78d3e3732419c3c703ba022416f80c71d9a20cc0d590a703423712b6ec08905be41628cac0dd012601cc2af818d01fa373c1e296d70f2a207c7dc8ddf0d3e3a9e14387e896df058c03684932dc25b745b78167092610ec0368167218e5b840c691951bb2366c05b816306823a9c6f084a1094e375c6ee8093235d3a9e31d95eb0cce37346e583671d4d465605b80c3092e125424c849b1baa375c6ee8de1012656ecb0291951b9d5b868638d9b016e0314249816706825b846ec8497092a126c6ea8dd71bc244ecadd8dd30c76199c8568dcb0f1e40a413a56e1a18e366c05b80c50926059c0b1904f1baa128cb708ddca09f0d046c0913b2bc610d46e9863b0e9a45dc0208355209e372a863c179218d438616b82dd1b9e43846e656e3895e5b8630385eea18f05d4b7090c71bb15b860b396e0adbb059cb6e818d01f63764b70c497092a3754b6fcfa71bad5b7605b80c3178603f424b84950932126c6e78dd51bae37746f091952b75431e86396db81f60632863d0c703195b661b3826ea18f059c0b1806d092639cc5b7cdd5093a431c6eb43f187e22dbab6bc06f1b0242dc8578dc9007208f4020803707e2374ab6ac1db2da305e46e1537581d608141f38069092a022c14a8dcf2d9e5b4442b886b20b207740ef81db03b237446ee8dc31b8a4dd4b3d96c8a6eb125436a8de1088e16149ba91a925fd5b4e1ab8dcaada3415c54696d12d975b2c6ee56d1ad9e12541f39057084a18ec54685250fc2081403596d103ba076c0ec8dd11b8637140478ae306820d5c6e5864b04de40146f0822d1b9a44f48aa82ab23ae5402b68d6cf00d2022c24a80eb11421fec1f39057084a18ec1e7900105f23784367913cad9f0b5cb5f56bb85ae125c03480ed097612d46ee8dd701165aec6e381df0bf222843e696cd879e083ab65c5330a4e370cb64c1791bb55aee045849700d25aec82b905903d241e2b63cdcf01da00fc857878f108e40b46f084bb096a37746eb8a8d0a665b162938dc32d8705dc6ed566b807e204a9f1c16d1b85))))) (q (q (q (ReplayFast.packedGroup 6 0x375c7c480f91b9e0b5c1e792ab152e1f8a7c4c4b50126036c0fc8dc521ea429a45ec22f01da371c07581db00d609cc3f18fb1152e0574807969f079e14cc5de82e51b9e37740478de101f245521f5c8b71ba203b46e381db07d6372c7ac87e31f62057480785250a6622f45de4f59845e413495582731bc20b5c25788811b9d0fae0768dc703b635fc144828d1b9e377c1e7898b15263774299815d0f721eec410885106ee0dc43a98329065a0fac31e90e908450fae21583eb21d122de45b8dd9106b01a40768dc703b6125c07589171b960d241e38a971eb21ee481f883510421f3cb6e837706e2083c105832d0bf23e2404380c705b20a246e74fbb87ce10927c4c1bb0f7e3db483791cd07660b9c9484f5981da371c0ed806902ba403c299800d177a3774063808f03f60b641738dcf1bc203e487c4a9781da371c07581db1afe3ec43e8881f205e082c1b8839b1399245e1a4822f05c609bc3f187e11f624164460c00d201d22de1a480ed1b8e076c45b8dcb045e0b8c13791750fc637147d8815d0a4a14cc45ecddd03f6181ca9c48b781da371c1cf82891b9e0f5445b80e905b20d241e3825103b60ab4165910105421ffc3fd8801207e207441787d1205e0dc41d9820b065a475245bc3c72a3e5a3a1bec28907a903de1a48dc281db1a0c1448dcf050a372407b8dd501da37440c08ddb02ea370c1a482a38a56245a07bc17506fa377425b806b01ee07d415188539bbe20c64c580da86fb1a0c0768dd11b860df4342c76d1bc10df61be87b910421a0c0768dd10546377c1448dcf06920f148258fb91bb50df634180ed1ba20a8c6ef898b01ee01ac25c80db03de2ef41a4837c8d075abc3418dcb0546377c4c580f700d61a146e988b71bb212bc4188dd507c2214c6e68e131ba246bc87d8ddd1b86128c1a6901890a70a8c6ef8683116e37644c580f700d60a8425788532b0d22de3418dcb0546377c4c580f700d62a5c6ea84b922fa036c429d0fb03e607bc81a4831a0f2372c341917d1b9a12e41518ddf131620c46e791071b8a07bc2b446858abe1a0c6e582a31bbe05d46e1834b0eae1a146ec8a971baa12e48be83ed1b9a45aca1188312836373c62796eb29cd1a161518ddf0eae372c0ba8dc30696157c3b186851baa19142958d17189e33ec98694888d0b1a0c25781751b86372c1518ddf131645f47c792d71b9a18ec292883116aa3e246e781d711b51a0e1518ddf0d0606046ed87571b9605d46e1834b00a6378432088531b9208bc84b87e7117a4b8c3428dd50d9e1b441f68dd908323e1c5068f8c90a706046ed82a31bbe372c6f08641051e373c36988528d070a8c6ef8dcb1bc2190434181811bb656dc1478dcf10a71d5c34288b72052214caf688c11f763742341c2a31bbe372c32086d31b9e0a3c6e49651212e1f9c45e96af0eae1a0a418c2a31bbe262c07b806b1062036a151cf591baa46141518dd09eb35afc1498dc904d65adc6e882e3052a373c1a39593078a1f8c3f08fb1103e1ffc94f8de122fa3734157818105e605d46ed96e91eb2370a94fc2931b925adc6e895930fc21ffc3f1881f1f620a546e783c5068e09ac5778dd902ea370c8258ddb1eb337440a981e706be0ddc0ae85291eb2182c6ee42a3851a0a8c6e55185a53e37840768dcb052a373cb7d84af2d7637627e1d2ab1b9103b60f980f700d60a241468dcf1bbe262c07680db1baa46142578fc2a30b262c0358de12d6218fc3698dd9235e06042548ddd1bb6375c3ab8527151a4f8434240ed80d603dc0f9898b01b612ac6ec84b91bc21b4425b8ddd092619dc1448dcf0dee03b4b5787570bea132c43588b90d0e461431d82852ca20fb402984190872283468556eb83e603e403581751b865adc6ef898b2dfa48bc25b84b91bba37840f4852905ca44c6898815cad6f5bfcb7d55eb959e375a825c1e705b20f140c08d9b01ca1f946e5904b10060bcc17c82ad0d9e3df46e680890f6a124c35f8de10cce1b32418c2d503ae07d40f981ef03e237746e88dc51b860f141bf8349177a0ecc418903f06f945f625c80f700d602447098dd101b643ec17181f503de370c6ee834d177a0df43dc880320164aac6e4823f051e373c1e282750c761b3415586cf055a0bd21bed17d2d5d0a8e1498dc92b261f843ff87e31f621f7c82d82951b9e0f141a382e3045e4a7c6f082a31b9a02441be80d903de07c4b5b96eb1b890df604880f700d657ac6ec96bb01b50a8e94f82931b9219dc6bf82af05460bd4179837d01da2702b7dc06b01ee384c6e682931b920a546e782dd045e09acb7d826f0fbe416c15256ffad7e12c425584b7092601ac07b81f31cd63784a9682e50526375c0458ddd1bb203b46e4822f04d605d4b7d8dc304de402c7594e6ba5a212e473556fd931619143208dd5221a3782b7dcdcb069641e2460c0e91b8e03b46ec80b501ba01ac5aa827504e2373411780911b920d1c1a58dd11b86384c8a384ab1bc223046ea50bba176137aa81c1e700ca0d34936905920ea1f840098276a4db0034007926ca193022411a9098a0d31b54864503d89c6376245dc1db03ba1a066e183571ba1005604486671baa01a432c8ddf01ba033c06680c9002a366c07d80f70ad237646e38dcf092e1b5c16a82af20d20bdc402886f2daa59ec6ed401581ba00fc857878f20f6) (q (ReplayFast.packedGroup 6 0x36406682e32132370c0fb81ff03e237146ee8dc7010e038c4748dcf0dde0f1c85687cd041e17cc27150ad802a372c03381d724a622846eb84a7094637846ea8e1387ea4b42474d0991b8607c46e380e303ee371404381ff1bba004c6ef81d701b203341e48e13041e17cc27180151b960b8c03381d70d9e1b944748de12cee1fea709d0991b8607c46e380e303ee371404381ff1bba00546e582e300ce075c3e687d11142563c251863b1c26375284cc0151b960d3417181d7213242d46e380e30fc942663dc900b002a372c1a680131bbe075c33992e101ca372480bc2911b9d004e00a8dcb0026038c6e381f103de07cc6e18dc51ba20d3485a91751f62001cb3748ff8dd2138a009c013002a372c0eb88ff1baa1914ada82e31ba2497c7dad017217923fe7da8dd7011600546e592b31bba004c0eb90c1215a42dc8578dd31b92001c7c7863b11fe426416e8dcf05823732860c08b002a372c3c787930f6249446e881fd03f2370c8948dc49f6b0fd400a8dcb0cee03645678fb50c7643046e98041215e1e3c8148b551b9a188c34f866ca1833e9c2389459141a104a009d0c11bc202dc9598ddd09463754009807ca56700546e581d703fe08048e6cdc30ce63742860c0b7018a00546e581d7094e37740ff820121a63742468c34d1ba1004e81487b1018a00546e590c10c762d5413882751b9a004c8e68dc3069a37440f982011b8e3774468849f0a4a5b7a8e6c1ff1bba127cb6050c18f6202dc00a8dcb03ae43046e88e131bba07fc3398dc2a18307cc0fe81f90402371c6e18bbd1bba234424f85252b76375a709c49f2bd519963b486f8802b075c33287b12182373c1448d9b002a56dc03196511ba237743ca87930fa24acc6e380e3078e083c8e6904b0be6370c6ec81f71b8a021cb1a86e91bc2384c2539058ac6b036406684e2a56707c407b90b4a18343048bec0e901ca1fa66e380ed1b35005633287b10fd2075c0fe81f924be370c5de8dd522fa05646f080150f39430686083cf078a371c0f98dd0a18319943d881d721821ffc40087930fa259446cd80ed050a371c6e4820f2c6a4acc6ea5635a4be37448c996351bb9464e0ff81fb1b862ef48c9563581da371c2fb8ddb116e5b42959c7e92566199c6f0917d2c694ace06c8281006a10da860c2e90fd24accb4a8dd52d3e372414f865b1ec2373416a90c0ad3f08f4143879d1bbe47546f05695a566366cb28879300c619943d887e903ae497c6e882d92d2a3e4c31d95b71bba128c82c801123295a566cd902f1b914ace33287b10fd203b414682851b8e377c6e491d51bc240f46e68f711baa01a492f8dd10d3e375c045849d2dc1497e0eb81fd03f208046e18bbd25663772332c7e903ae1e3c3e687fb2ca2366c0768289050a371c6e78dc9079e03a410785f30cca3d846e6903d85aa0abc8154665851a377c1448dcf01da371c1e780e923aa378431d86670cca375481e88e92b7e37446e681fd03f208048a88dc31b8a37746eb853324bd40f606c80cd0d9e1b5c81e51d585b64752b28d6511b9e5a4e1418dc9007e01eab28c0e521791fa63f48d9b2d260a0c6e780e52ca201f2b49c7e91b36372401f807b0f1e59463f483410f6242d46e391cd2ca142d60f881ef21695a460fe81f9216b5aa46e1502f81ca0f1416c969121691fa613e834103ae03b4144828502c6371c6e48dc322fa37840c387e90f7240bc0ae8dc50a4a07e48d18dd1116e37523f4d17d1bc2373c1e780e904fa09e44018dcf01b21b3436782fb0fd20ab4155568f807e3722b28c1631b8558d66e181fd03fe5aaaadbc1ff03ea547e6e192e7a39a371a94fc533085145f694f81f322fa371a94fcdd105ce4b9c076828d0512371c6ef8dcf07921b4c074834905f21ffc81f902f1b8a1db494f53e18f1e1ec48c952e79ba247346e381f52d1145f60fc82011b8a3774043917d1d67129c14682891bbe373c16d86d301d20f3c759880305f145f61008ddd094e07e46e2808703ae03646cd80e31c26546c8be8dd4a5c7021c81c529f83f637728eac6d305f14736102918582a6060a709c0d9019a035417082e71b9a374470981fd030545f6043925521da14940209107a276374a880c071106143ee1728493096e12ac2588ddd1bb2375c07396952d2543e631f961f085100561228dcd047a3724016802721f2199c00a92e71ba943e61228dcd047a37242928035005a009c8748dd50a6614ac6ee8ddb0976455410090d724ba5b8c08150e9897210f2871d1551bb941e60fe816c8c87262c06280b50202437446d84af095237546f08dd70c7e0f9c14491951b350f3607e90fa8467125c01f96b50f3221bc3c7884701ce08cc6f086d10c7e132c5e090511bae12cc2e28ddc846700fcb5a879910de1e3c42384b50976375c6ee9051151a149c299852d0c8618f46ed8dc3046623bc0bb8dc68467033c01f96b50f2a1f443c887d91afe1b3c33c81771b8e412c1e083cd061e3dfc156823304b5412e0739634a06b12f4146828b050e19646cd8dcf1c66372401f90351baa5ad43ca87d10d9a5b1c25d8dc71bba077c1e790e2a06b00fc32c84bd097217ac6e996b50f1e41ec41d82a51b9a1a7c6eb8461092a5bb280cc6d10daa377c7c4c28b1b9d2a5e144828d1b9e081c6ef48bd81da371c03588bd0c9619146f08ddf26ea) (ReplayFast.packedGroup 6 0x37846e586d500ce22841e7907283af00541fa8dd701160fb46e983df005e12dc0768dc70026075c6ec848908c2125410696d50ad228b46ec80e70cee01ac6e786d72b22337c6e886f701024552106cdd901ce19dc0768dc71bb617ec66c84c710d621049658dc9051e373c36b8cdf0cca18620ebc4b700d6004c0eb8dc303e3153473941d7802a0fb400983f50dd2055e25b853d0c0e27742f48f8d0d6616b42474015896e03b46e3951d086a149429e854d1bb6370c00a8dcb0cce196c6f08ddf131607c40ab81d71bb1055e24d815683e3004c16d81f083af377c4c5801301f643720abc1db00ca039c2fd86d11122132a00ad51d01da371c00a8dd903ae08346ef86571bc20b940ab420d83ae00546ec84b701da371c009898b02ae0b5c0f8c5691b9d055ea8e863b096e10d4292854d1b86076c0ab8dd101ce4a8492a8dcd0a9637120ebc0ed1b8e12dc21a854d1b86076c292951d0c7603141a5913082af0d3497295e8802b12dc21a854d00d6004c07d80151bc24b44429401581da371c6e181db1691004e0098dd903ae12546eb84991bba055c6ea80152c16376a00ac0151b96004c6ec81d7093237741008dd103fe370c1a681f51b8e07ec5de80e70bf60f1c85041d780263764073820d03e2371c2b68d9b03ae37440fe8dc3040237742fc81f9177a371400a8dcb069644a485087b9079e402c6e7828f2c4a37220ebc0131bb2039c106868303e2371c00a8dcb00ce075c17180c70fa21edc6e181ff1bba17e41e3820e8f6f00546e580131bb2039c34181d705c60d3447e46838026376407381571baa00546e580d90116021c05e8dd71b8a0fd40fb81f91b863744a818525086915b60098dd901ce00546e5856d010e000c0068dc503ee07e46e18dd1218a46322b6c0131bb2039c10680151b96075c03c82e31ba207f40fc8dc31b8a42f43c787b1225107c60098dd901ce00546e581d70d0607c40f991cd1b35039e07380eb0fd1083631d820d1b3603b46e381571baa004c6ec80151b96036421b843b159e0fb41fb85251bae1224045846302ca370c88a8dd103f208046e285a71bba161c66b420d8c76055c6ea81d701b2083421b8acf07da375c6e9808b008243b2106c0151b960b8c1368dd11f6a5a420abc0151b96055c6e181fd1ba20b8c0098dd903e2371c075820d1b36125c3bc864b1bc2004c6ec81571b8607c46e380eb03ee371404381d7002a372c03381fd1ba20b8c0ff8ddd1f9a1b3c06c83258c761b32106c1571b8605e40098dd902ae370c0f88dc703fe37742fc8ddb0c2e149c0b28cf282af004c6ec8497002a372c0eb820d1b8e03ac0ab85331bba08040fd8dd11b8a2ef4171834d25c5055e0098dd9041a371c075849702ae37440fc8dc524aa00546e582d71b9e055c6e880131bb208346e3849701d630d46cd80151b960a3c6e4834b1179055e0098dd9041a371c24b80eb186a366c0ab8ddb002a372c17195030c8a377c14988b71b9108360098dd9092e00546e5868303de07d40f98d9b1b8a37746e880e70a66237a0abc0131bb2125c00a8dcb0a56055c6e3868303de07cc6cd8dc51ba2039c46f41578a56004c6ec8497002a372c03381d701d617ec0ab87bb207e214443788830f9e108c21492572cf615b4106820f00220e5c82c82d72c81055e00a8dcb2cfa497c468401382ae23a46e780131b3600546e583251b8607f46e895932d490c9619280131b361ba60768153030d0c960ab88e91b9e004c6cd80151b960364066828f1b92564c1178dd103fa370c1a5826f04e63d64172863b1baa378421d86e90aee138a0abc0131b3603b46e380151b96075c06c8d810fc63ec440f81571b861edc894834b1bba3714807815d03f2041429285331ba20d7c6ea83c708763e1c1b8803507ee1db419383250cba37820abc1fd1ba235240ab8dda9a93004cb5641578fc6207c0ab8ddf0026366c0768dc7002a372c1a383c71f7123a60098d9b01da371c07481571bbe00546e581d701b203346a484e30be623a480b90ad1ba20f2410787cf103a0d1caf6867d06ed42b62f980ed1b8e03a400a8dcb03fa07e46e18bbd079e58da80bc0ed1b8e03a40eb87e30fa25b326a4c6cf11d3004c4748d9a922f0ba414c48e981da371c07480151b960b5c0eb83cf05f21ffc400903f0fc21f4410787b71bba17dc6ed81791b860d2cb5c900e8f6f08048c98dd082af004c6cd80ed1b8e00546e582951b9e0b5c07480151b96055c6ee8fc3122e021c0068dc503ee07e46e18dd111d20d343db415782ae07fc6e1415783f637141008dd1002a372c1a681570f6f1edc6a44fc3894642b46ea4d49802a372c0098d9b05263f0a48bc0131b360a4c6e480151b96019c0eb80c70f4e3ec48058d49122e370a6a4c0151b9607f46e883472555245e0098d9b0526372400a8dcb00ce075c4748bbd03f2245c6e848e9802a372c0eb915e802700546e588e91ba207f40fc8dc31b8a004c7d891288027004c6ef88e91ba208046ee81f903e6371c0718d491baa42b46e28087002a372c03381d70f2a42dc6e49017018d42b6253849f1c2737847098dd6a02f00546e582d7202d35264748dd103f2371404381f31b8e038c1008ddd03fa370c5de80131bbe00546e581d7094614cc95a8d491f62373c3ca90b721330a446e448e98026377c00a8dcb03ae))) (q (ReplayFast.packedGroup 6 0x4b3a3d9c11b0232129c25284a11bba37546eb8fbd2b7506666f083eb1b96019c08c80330f661c4c3a58199093612946ec8f871ba906666f08dc503c6021c1de8031018e1ef43e8876d1bba06642598b492c0506660f18105004a00ac00980db0be217bc2c285f3044a06646e383a7041d1ece08e811b1b02188c38f477f8236046401984a7093612946ee8dd91baa3ef47c343eb82c20faa334c4a5152e366c816828b0efe18fc6ef43eb823a046c0188d8105020fac6ea86618cc219a438f43eb9b02047408d80310502197c6f0863b023237141de841f07d61a0c6cd88490f6607946ee84b3095a375c6ec8d492059212625280e71bb212a42568dd71bba0f9c2c3884908491ece6c0865f0d06366c6f084a50c76021c3bf46839bc21294034841f010e03b4341828d1b8e373c6ef81d9079e03a43d3880323a90fae6c0811d023600c4140865f1bc20094015801301b60fac6cd8a9701f637621f5c02b004a004c06d80dd1b02047408d80310502197c6f084a50c7604646e28087077a0fac3bf4597850e37221f5c02b004a004c06d81e503b237746e38bc3238240b21dec0311b0227741de8de107d60a042cb8dc30236047432f45978056009400983bd1bc200c44ee83eb05021b2c06d8b871baa030408285970102182600992b502b23774292852b0bde376c30491848b2f004c1de8de1006227741f582810d9618ec5c38dd5018a00cc00f87bb10a2109494f842907ce0f846ee85251bae374c2f885970b3656b420b46439bb203ec298d0bd1b350fae1918341077a37845c38dd513ba031406080b5020a00cc00f8025005600c46c086431b9e0b5416c8dcd1ba21a7434f835706b21c7c6eb8dc31ece04841f38dc51d46366c1428dc90a620a8c3d98ddb10aa0fac20c844308c63762751cfb5201d190e009828305120a2c6e48d9b1bbe22f43218dd8877b2e1c6ea89dd018a02d416d8dcf077a375c1f382890516366c6ef863f232935266ea8281050618ec3418dc92cd6366a1dec2db1b9e0b846e682e71ba21ae45c38dd513ba00ac01880131a920a041418683051637246cd8ddf22a2190c1de90872ada3764183823322c935261708dcd0d420b6c6e782e71ba2277405a8d8106820c8c1ab83590e3e370c0908dc505060a246e48d9b007e42fa5c3c9dd1b022e1c6eb8cd71a92378266bc03300621e74333869b0646335a6a4c02b004a004c5c38dd70962036c01882e105b637346e782ff05552e1e4ee80c1016a04145c38341064635246e883571b863a8c6f082e105b637346e782c11b920a246cd803f1eb343148074ea39b8600cc33390e909fe5bdc0914d49864627740198d8105ce0b7c6f08dcd0cce1a7466bd4ff21d12ef6012802b01f6414a5c3c43f13ba00c4140879d0c4646ac5a4c6ab145b1ac4155415f82be3ecc546465f8cbe55824eecdcb05ae373c009802b13ba0b8c6e8802501b60b746e6803105560c0c1dd49dd804a372c4748dd905ba373416b8dcf05c637441728de1016a04140098d81097637741df902507760d041918dc707821a742fc950506b642846e148e985ca378400984af21c1237e29285f51bb6150c5468dd4849309241228035086e12c435548978c820b9413887e710de43ea120c6270c761ae401a80310026360407388971b8605b475184330e9649941208247287637346e48dcb052a366cb3a8230912f126c073863b00ca237c4748dcb048a196c6e68ddf01120b8436887a7112e1b0a474c8df01ce08b4016801305ca23a4044808b1b9a375c11f84b11b9215a46cd967504e123a617280650936039c11690590fc20d2c13b48df805a009c0f481db03ce37746e38dd1096e48ba468c06500ce5b4c6e148c1893612942508dd91baa375c04988da917b00fc073807300260a2c6ef898b117a42bc86e879501fa0c1c3e8951f1b8e039c00988c11ba207741e3904b170e083c6ee8ddb0be65a8a460c357297522f625c82331ba9224624d82e720b1220e07384bd1bae118424a84c690cf03b46e38ddb0bf612f43f48dcf0b7e077c30b849901ce219c567863b0cce372c52592ba90cf12f425c8dd710ce372c333843707da12242318cd890cf022c24c80e700ce0b5c95d92530c76219c21b83ed08c6131a3f4c4b9002615a44c587e890d3262c6ef48539b9608bc6ea904d0fce214492b96cb1b963754117904d0fc63ec43f084a505ca019c0768dc703e2376407388411bb605e4b6a8dc320b20d2c460484181ce372c6ea822f209a1f9c43780ed1b8e59ec36a86d11b9e1fa614a8dde8f6f1ae420f866f1b9618ec0768d9b094a1ba484b90988dd31f9c81488510f1e1094004807a8d070a54144866e8ccb377c1198dc88adb0f0407383d31b8e077c80d904a8a97152c1458dca8a9718ec325853da27a3782106c4b30ad107c607d84ad00d6004c429952d0526372407d84ad002a37540768dc701d20a346e583cf03e23784a3686e51ba2138c0ee95930be6574c3f141f181da371c117806b002641343f087ff03af40f40abd0df1b990056076806b002612dc00a83ed07ea075c6ef820d02ae07c40c3420d852a373cb6780ed1b8e03a41fa8dd701160fb46e980331bb212242308495041a376c2fd84c7145a21a4433885511425b8496981d91ba21614a9a8dc4841b5b3c0768dc701d22b5cb6a86570cb6) (q (ReplayFast.packedGroup 6 0x128c6ee828101b60c8c091850309fe52a229ec18f0f6604646e181e1010e056c6ea8065077a18246f0853d0d0612941438d9b114259cc6e446098cba37640c787b30232370c0f0815b1baa0414012802b002612bc06d864301f61e3c3d886088cbb09f43db8dcf031e19743d9863b0232370c0f0808702b6375403283bd092e19a43d387a91bc2200c42886591bbe1b5c94f82f91bba0f0488f47b7831e1ecc08c8dc303c2021c0ad8dd5077a1edc6ec82830cd20a246e48de1117a366a3dcc34120711ede0c7865d0f66021c0ad8dd50232370c1de80250056004c080915701b63774249951a8f67056c08c917d0f4a373c145853c8cbb19746ef87b322fa3e223d9cdd10cba377c32c8de101ee1dfe0ad8dd5094a1a6e08c8dc3010e078408283bd207119766e8815b1baa04646e180250056004c32e8493092e036c6ec8bc301f64b9a32ec11902b6063c33b853d0f4a370c0f0808700ca0ef408280c71f6203dc807453daada595433587190245056e0ad853d01ee374229ec15b0682004c1df43eb895637621e6c1190696370a1bfd0871b890d6e36786d50a79066602080e71ffe13246eb845f1d55056e0ad84b71bba04646e1849303d212ac6ec80e7020a0ef42588dd7011640e20adc01302b637640cc8bbd1b3506660cc837f1b9d06660ad8dd90056004c46d415b806610dc31d8435077a039c1ad8ddd002a366c1bf815b1b9e1ee47d8819920161e546e590af000e09da1bfc033086a056c7d8879503c50d6e0738033086e18ec21a84ff0a4a04646e183bd020a36040f4849920ea021c9368dc51b96047c33041e3a2fa42f20ccc02b002636040f188db118206646ec41e5a15e001c137415b8232370c082852502b5078e08c8dc3077a0414012802b0026036c2b480dd01fa366c6e381db201e40e47d880030f2a42ba0ccc4951bc2335c6eb40f7823203da08ec281087a0d042928eb4823304646e2803303c60d6c6ea811d03ca44946ee411d8056009400981e301b606646e38bc3023a37841e68dcf0daa126c06e83eb1b9604646e2808706fe5a5a0ccc11d1bc21dfc0cc437f86b637540f180332289066608c8dc503b2078c1ad8dd5006645141f58dcb0232371404383bd0056009400981e301b603740cc87b31ba10d6e08e8de10056009400981e301b603741f58dcb023237141de864b094a0d6c6e381d92b690d6e06e816981da57946cd411d8056009400981e301b603740cc8dd107d6372c03381191b8a021c08e811b077a00cc6c0869b1bae19741ad88490e3e1a741df8dcd068205a411a90050fbe1f8482d885520b20a9c0cb837e86b7004c0cc835b1ba119766c08013023604740cc8dd10d36375c31d865d0f6e375234dc69b06b61c7a3dbc02b004a004c0f180db01ba0fac6e581191b8a0ef424e95b503b2371c07687791b351ece81188fc86ff188c22390e907ce37521adc35b077d078e0f183eb1b9604646e2811d01ce1e946ec8de1095612b42548dd51bba169c6eb864b0b0e0dfc6cd80e501c6373c6e387b71a010dfe6f080ed1b8e03a46e780e71bb212ac14788531b91078e24983eb1b9604646e283bd03c607940ec8ddd1b8e12ec25b80ed1bc237544b58d9a83c7124c1f58dcb00ce04646e28087077a1e9c82c87a92016415c42d81e31bc20dfc2588dd50c965a6c249842486ff04646e28087077a124c1f58dcb00ce1ea442d81e31bae37842498087077a019c3d4885b20b2415c1bf85871bba12dc6ea864b1f750dfe2498033003e111c22283e308be105c6e941e3892612e425d84b51baa37743d98dd683330fac6e580670232371404383bd03c606643d2837f092612e425d84b50f5237546ee8dd710b61ece2c388e086ff06643d281191b8a078c1f58dcb010e047408d83bd002636043d9863b0cba37541bf8dcd0f7a1a7c6ee8dd70946161cb53437f877a08d41bf8b550fbe416c15347bd8d3a1a7c38f874b2c9e1ef23d9c02b004a004c06d81990f4a04646e283eb1b96047408d803310921ecc4ee8dd68f6700cc0cc87b3100237543d281191b8a021c1de81e307d6372c033811b023a00ac012801301b621243d4885b07ce019c0098d81088e16143de871f0d3a1faa3dec54f0be11ece0cc87a50232371404383bd03c60fac6e580670066046c08e802b004a004c06d88490f52216c3d987bd020a36046ee8b491bae161c75b837f1b9a1a7438f844707ce37542a890e8969337144eec0670d3e1fae3f58dcc909336044248ddd0946127c6ea8dd721d21a6cb3f4849802636044008dd5092e3764424849d1bad212636684d90d361c7c2a785ee9003153487447b383321e9408c8dc503c60fac6e58067010e047408d83bd0066360406388491bba1ecc24b84951baa375c2a6865d2b751ece019811b023a066408c8dc503c6021c1de83eb1b96019c3d280c700560094009849301b621246ee88010fc637645e190f11b8e373c1e482f90d9e1ecc6ea849d1bae1b3431d8b55214d1ece6c087b2909336042518dd50f6719748b547a5804a00ac00980dd01ce036c2578dd88333009401580131bc2066406e80e701b6376425696888333378408c8dc503c60fac6e58067010e0ef40cc87b30f4e4164805905710921494b458dd50c9610ac00b87a490935a241f58dcb0232371404381e30f6600cc8b38dd50c96) (ReplayFast.packedGroup 6 0x18c1e7917d0012004c15883410c0f46240b68ddd0af23f0c0ef96a10c761a42158c0b71b9e0b5c1e7917d0d7212f46bf900511ee1f843ff82f3056227022e3c34b118d11de1de84bd17865b6a1decdcf0dca12bc00983bd2872036c0488dcd08ee372c29ec6590d9911de8be86e5095e14f481484770f1e0f3c6e380ed0a6114f61928b5488ef0b5c8be87e120521ffc3c782f3055e37241498530877b1b9425784e309be373c00986070c1e37746e38fc303be0f3c29e8dcb08ee18ec2e383bd01b5171e035806d0b2f42e46cd453d9b9e45f4009806f21be3a9a23bc3cf22fa004c03382d721925a846e68d9b012201ac06d40b79bbe1b942578101016e18ec14a86590cae366c6e58dd509be11dc6e984711bae12741f3842510a21e6403d82912d1d11de02083e100264c2403d8dc30f1e01b442380c700221092215c4df0b66138a1dec9370af61a4205bcddf095e1b94366400780da038c6e3917d1b9e039c6ec80b7016a0374009898b20fe236c87883bd1bc237546ee884f0c7e402c1e690f9000e00fc1388dc90506372a1e6c5272d8502ce4c5917d1b9e039c6ec801311b6375405b80b51b8602cc2998ddd21e201bc6e5864506961ba413a40b39b86262c8be8dcf01ce376400988db1baa02dc05980b5079a3774878806f1b9619145618a1308490f366e1898b22fa373c0738dd90026236c6ea80b7079a0ef494f806f0c8a372a1e6c84d10a23ec43cc92b5000a01ea1dec01301ba039c6ec898b22fa373c83f8de111b6036c6ea84a916120f9c6eb42df80c63d847c98dcd1b92022416f90e6823341ec1de81191b990ef67c4824505d20a1c0b4c2ab02b71ac416941199f120a942cb40f79ff23712063c10120fd0046004802d003a00bc049898b1bae377c24e8dd50cae3f3a004c01300560094019815b1baa031c6e280090926128c24e84971bba375c6ec859b08ba13549644009802237740b48de10cba03dc1e681191b860ef408280090856371a004c0111bba03dc0768d9b21d6056c6ea80091b9600ac01281691bc200446ee96051b9e03b46cd8e9b0c8a377c31d83cd227a1b8425d80c71b8a00cc54684231bae0f842cd845d1ba611dc2e3442b83b6212a0b4c0111bba056c6ea80091b96192c07b83cd0232370c1de860903b605a46e343cd8022377407b815b1baa04646e1852b1bb614940048dcb002237741de83cd03b6371c07684411b3657946f043cd8232370c0048dcb0696149408c8dc3077a041481c80111bba031c6e280250056004c0458dd70966166ca5480da801300446ee80c71b8a048408f81191b860ef40828025005600c40098d8101ee00241e68de10cbe197425d828101b60d0483a81db03ce371c6e896f70bde08a41dd43cd80120f340088ddd01ee056c6ea81191b8610ac6cd8c351b8e10ac6cd815b1baa0094015902d05060a2c33291c080130f340088ddd01ee031c6e28121023e04646e183bd020a00c46c080091b3603b46e381db0856378432f865d0f720a02215c15b152e3752004c15b1baa04646e1852b1bb614941e680111bba03dc1de8105006210ac00481db03ce371c6e884411bc24094816444189764972215c0111bba031c6e280330026022c0018dd7215e12cc2cd845d0f3217a422f886f21b1002603290390f5243b41a0885100120a0431d88c4879b00446ee80f7018e37140ad8dd50232370c03283bd0066009401580131bb246bc2568dc701b6076c07d8d9b079a14942958ddb0c0e17a42c2859b1bae022c1f387a121da2154020803f0882374c6e4845f14bd0f360ad8dd5077a1e8a07bc0250056004c06e80e701b612b46ec4011818e371407b80110682421a008c3cd1b9603dc08c8dc303d2056c6ea8533018e3714090811f077a04140188d8113e21eec428853d20ea022404580111b9a375c215863b05021a841ac871e8a7b056c6ea917d0f4a14f46e7869b1bc103de1e68dcb02b63754012802b0026374407b868301ba039c8be8dd91b9e41fc6f0853d0d3718fc342c28b1bbd1a0e6e8815b1baa041408c8dc301ee07a429983bd20ea197434246698c764a4a1e6c3cd02b637543348de10c9604646e181e90a660ef4082853d24da41d2334c1191b8607a40ad8dd50a660ef408287a510961976044808b2d823732321c64b0c1346dcad9842a818f190c6e8802b0c12373c012801322fa197406d80c71b9604640ad8dd51b8619a424b91391786366c6e39023118d19a63218dd10026408c3048dcf22fa1a6a321c6091b9e031c6e581191b860d3432146098c1237840638dcb0232370c0f083bd0056004c3d2865d0ad21f946cd465d8c12378408c8dc303c2021c0ad8dd500ca0ef424984b509761ea46eb8ddd10a20f9c29984228c8745f40638dcb0d36056c6ea81191b86009401580130926125c06d8dd901f62f0c6cd92ad1b8d18260ad8dd5018e372c32581191b8618241a5853c8c1304646e180c71b960d2c3bf453d82b6375408c8dc3020a0094015801301ba039c06d8dd9095a12a46ee91ad1bad031e0ad8dd50232370c0828025005600c4009853d018e0374073917d1bb2373c86e907f21e20a042548de11bba0d041458dd71bbe18fc8d640c7810e04646e181e1077a01940c7853d0c12031c7d8810500620a041a0900e8c13056c6ea8119004a00ac01880130926)))) (q (q (ReplayFast.packedGroup 6 0x475436794291bc1076603480fb22fa01946ef898b01da371c03580132302451c6f086d305b6129421e87fd0ff6215445081df03b237746e28f33259216149898dd683af0ba40768dc7079e075c6e883d5069208341428dc9116e0a8c6ed420d9ba20d240a9835f1875075e0768dc703b600546ec80fb22fa01946ef806b002646040eb8dcb11d219141a5913911f9075e009806b01f646040328ddf131603b46e38a9301b637742578eb31bc100568be80651bbe262c0768dc700d6075c6e582851b920f3c00a8dc303b608346ea8207106a0f346f08dd10bf20204871420d80ca377c36b917d01da371c106820f0fa6200cadf82fb1b9a0ab47be420d81da371c2fc820c879b125c10787d52d6500561e680ed1b8e075c6e583cf050a37240328ddf0dae45f40bc8ddb0eae00546ea967b10d621b440e88b910060de4343825505f5005625e80ed1b8e00546ee86170932077c4338a4b148e40046f041d780ca377c36b80ed1b8e002400982d703ae370c1e684151baa10f4402886f2d6623bc6ee854d218e05b221ed17d01da5a3220ac2d7092e1914b59886b20ae1f8489f41d785ae45f40328ddf01da371c0ed81d71baa125caf341d783ae03b46e381db05ae019c0328ddf0dae45f47e6820d802a37720ebc08b1bae021c6e280bf01da371c0ed82d722fa3e9c56785250c7649b4a818341210e3742032c0ed1b8e075c6e1806503b608346ec80e7052a0a341498dcf1b963724b6783cf06964aac3f187e120163ec43e887ff201e14ec17c800d097e1e9a106d52d0cee02dc6f081d71b8603b46e380fb03e2377425382931b92076c032806b002645f4b67828d1b960d2c95587e1230241620ebd6c9041a376407d81f11bba10541498dc901da371c03580130bee10f425582951b9e14ec3e9880303ad10f6106843d1bb114ee8be96cc887b19dc05b8de1052637241468852882b03b46e381df057b07c46ee420d841a03b46e38009002610f40ef81d91bba37142a68dd526ea375c2cd8ff8846f12d42b4420d81da05e46ed853b082a37546ec83cd041a377430b852719e5083600984151bb203b429d8dd51b8e4dd46eb8237057a373c049820c846f371c00981df03b237746e284b3046e166c2f444158a763754004801302da431c0bc8ddb01da371c0f88ddd03be17dc29382951b9e45f41e7820f0f9e415c20a453b802603b46e3806b002a37740ef843d1bb212ac739443daa5a0af61e696cf05d203b46e380e7097a002400982bd1baa0f3c0bc8015041e377430b87cd093210f47d3816d1bae494c46883d5143510f60768dc7079e083c3e696cf05d2059c21e88a100ce5afa21ec087143a371484383d4879b03b46e385fb2d910af60bc80ed1b8e4dd46eb849700d25b3c0738ddb0bf60f3c146820f1b961f3c3e6969d1142378404490a683cb37546e581e51b9208bc21e8de12d3241346cd87e101da1ffc6e383cf15dd079616b806901ce124c0048013057a378425a84bb1bae377404583e7079a56d43d388a120b21914805878f20ae377c21193e3068207941498d9a879b077c0f48dc71b8603b41e68d9b21d62a3221ec2d705d212d46eb84bb1bba022c07384932d76366c01f96c721da077c6e343bd85d2378425a8dd709763774045806901ce124c11e82451b92373416a96f90f4e1fbc152435b9b9e1b5c25e867722fa12e437b835b047a09146e490471b990d6e2588dd7011612dc6ee84b91bc21b5c249917d00120a040f181991b3603b46e38eb3079e370c80090091449078e0f481eb0d010666031808b05b6124c83490ed08c600e41f68fae82bb04746ee849901ce36041418dc9007e066425c84b11bc2375c1458ddf0da242bc7ff878f0f32374c3d8886f07da132c2fa8ddb087214942a1853b0a82370c12381e905020d040ae411d896e04740ccc69b051621a208ecad71bb612dc03780131b02373c1de843d0a4a15342a28dc303c61e3c3cc87b110de0a0408e83411b8a057404780c301b6183c1ad8ddf033236d46e943bd87da374c02083f51bae12dc07383bd215d1a6e009865f21b901ce6e7827922fa01cc6e882d905560ab481590e50ffd01ce102807326b91a0e1438dde8cbf0a0c6e4803f01fa371c0808dd900e60374004865f1ec222f46e690af1bc2435c3cc90191b8621bc4778665a312377232fc1011bb203f46e388bb0506372403180dd0012004c85e87930cbe370c1ab8dd1078e0fa444888bd1bc1197e1418dc921ae1e7c6e6465da1e63732307cdcf22421e5440f867700e6157cb4083411f720f146e883570311181e6e78dc90d3e5af2295c009002614942958dc306ae05b22e3d17d21c914fe1f6917d2d66132c6ef86d525a2378229ecdd300820d6c7ff95ea88ef370c0f390d2877b1e3c41d84950bd65bba192c6570d210ac69248dc4816f02dc6e78ddf0dca12bc25e8013077a03240658bc301f6371c6cd853d1b9611dc2e38dc305623734303832503be377429f96e2864b0d0416b83cf22fa1ae46bf83251ba6010496680750f2a1e5c40f880306e20be41cd89c0864b0b5c8be8341202a372411f800900be54cc01b8dd707da375424e8325226d181e6e78dc71b36372c2e38dc305ae018c1e7917d0012004c30342b1816e373c25e8ddf077a2f0c6e380fb1b3612bc372853d1b96171c6e1847705ae) (q (ReplayFast.packedGroup 6 0xba41438dc9002a366c01f96b50f2e200c8168de122fa40d436780651b9a01cc7b0406585aa0192039c06f000e0ba400a8d9b0026437c03996c71b8d02ce003917d002a366c031865b050e04746e48ddd007e12640598de104920b6c14081e3159e375c04590328167196c00984b902b901a60f48dc2800f04446ec8dcf016601c403480071bbe004c148828b1b92372c073878f205208c484b8dcd1bc212e486f40e7802a366c07390b68223373c059807100d2001c6ef80151b36004c05b84ab1bc2437c6e682e10516372c11a829104e23724814803f22e102ce0038ddf1baa04440eb80b70dde37840598dcb03b20f9c1f090bb1bad083626f842b1f3107c623884de83b3429484c41d79baa01a46ec81d91bae00540eb8d9a83b337640888013012643746e58dd500d207646f090a7092e00546cd80e705ba1de2088cdd500d2001c08841d985ca00546cd80e72bc9044606b80d31bbe00546cd801305220a2c6e48dcb007e04446f090970fce40a4428878f259a371cb5a8dd921e212a46ee8dd711ba5b1492c4111802a366c01f8009002602dc25d8dd91bba039c5e093e306820762034c0071bbe00540598dcb052204440f88dd50c9601a46f091911b0246f20f8c0071bbe18ec0f88dd90dde12acaf184e30aea1a420f8c111002a366c0038ddf0522372401f80b31b9618ec0f88493096e12c425c8ddd1bae3784172820d1ba60fb421c808b01ce00546cd96b521da1e3c0f488471b86152446f85430a3a59c480e420d897a11841f196b50f1e20ec22141f18c76004c0ae4111800e377c1488dc90166372c31d8013022207c46ec80691baa057407380151b36018c24984b7096212e46ee8dd71bc2022c172856d1ba249443f0959280d3001c0598dcb03e2376418483c1002a366c6ef82911b9200fc2a596b51bba1e3c3ca90290fa2564c82580691ba1044600a8d9b000e377c1488dc9007e02cc6e58d7f04b6124c0f88dd901ce090418782ad041a3754325864d0c92152c6f096b51bba12d43c787911bae211c41d87d901160f9c546924f24b614b429983290e1204442c38446841b37640738493002a366c01f8d7f096e12c425c8ddd1bc20b9410682371bb5083601f85f52d6a083480e879108c2249c3ec832d249d08de2588dd7011612dc6ee8493002a366c03182368483039c24980151b360a446e4803f0c76018c36786e71bc20b943258dd5159e12dc6eb8ddd0116090212dc0b31b9618ec0038ddf0026096c3738de102ba192c6ea425b8ed2001c6ef82910026096c6ea807121be43f212dc25b1bb21da400a8d9b000e377c1488dc9007e02cc6e580130c96152c6f096b51bba46443c782d1108e437c34f806d1bae370c2998a8c84b7001c6ef86ef085509061078ddb046f40cc0ef81e91b8e05dc6e1420f8bea458cb5a420d845e00fcb5a825b0fb61e5a0aec07102ba036a0f8c63b002602dc6f0864b1baa12ac46d815d805e10da059c685000f00546cd80131316001c31d80b31b9601bc34d82831b9205746ea863f1bc2031c106415d802a366c0ae83ea8167001c4c580130c8219146f094651ba9001e0038a57000e01c4037806d0cee4c349ec80b283b359d4b1240b3800e01bc6e5806d260e370a003c1d91bc2262c00980070166372a07cc36716a9001e00381d91bc2262c00a8d9b002643740f88dd501f237642548dd707ce2c2442887992d2503e6073820f01f108ce42887992d6907c6249898b0012004c46d84b7096210bc6ec8ddd1bae07c401c8faf04fe09020f8c08b002a366c4c5801311b6376436880e700c63604b5a8fff0f321e4c6e9886f11de132c2648dc70bea117c2098ddb0a2619840bb8dc303d222446e883d306a20eda003c98b002a366c00981f11b961a6c1418dc9000e083c6ea88db02ba3762107c0151b3600fc4098dd7095208361198dd883e307646f0898b002602ce06d82e5131600546cd80130926001c3bc8dd511b637643688897046a3734160822f1b91001e00a8d9b000e02ca0ecc98b002a366c00980c71bb2076406d40ed9bae4144428879901d9076625a8dd7097237540ebd05110a21e6407380ec81f30a0c6e440ed802a14c2034c3d31b8d019e8618dd080cb0abc17b401580ca377c4c58013002a373c03380e71bb2236c00a8dcf051e3724144801300ca377c4c5806b00ce039c6ec80c710a63782033c0151b9e0a3c6e482891b9608bc07c80651bbe262c0768dc700d6002400985690926019c06088e905ca0b8c6ec8de11ba21fa411b84bb2dfa37546eb8ddd07ce17e4212884d109e2254805827306824f8c2eb858706fd019e0328ddf1316004c00a8dcf0ad2124c1448dcb01da371c0338de10fd212ec6ea8ddd0c8a077cada406780ca377c4c58013002a373c2b484930512372c033828f1b9203b46e38641212e1f84034905903be377425696d5096e37644208dda80d3377c6e586410d72022c52c8dd7096219ba00ac0651bbe262c0358013002a376407d9053002a376407d80651bbe262c035801303ae01a400a8dd900ca377c0768dc70da60b6c0f88ddd03be10f4aed853a80d317cc03441d7a0fe3782034cdd503ae370c00a8dd901f601946ef898b00d6004c0ec80690116410c6eb41d989460af2034c0ed1b8e07646e883c905b201a407d917d00ca377cb7087fb087a) (ReplayFast.packedGroup 6 0x540048d810a8e153c8c4824717860a0424b96f08023001c06e80cb019200546cd8009002636040b6834116de00446ea80671b9e01a46e5835706ba0d546e882d9078a5b5c3ca8797103e200c1bb82f900e6372411e83f11ba63d4c33e868280e700548178d9a80d3019c0088dd50012004c0b6800701ba033c00a8d9b00d204440818225217a1e3c2f7807680d3019c6e782d7002a366c0088dd50012004c0b68b6f000e03743bc406780223754004801302da2dbc1a0800701ba00546cd80671ba20d5c6e590bd0f1e40a48d28007019e192c4408de080cf001c0088dd50012004c0b68b6f0682037400a8d9b00ce372c17190151b9201cc322806880e7001c06e80151b360b8c07e8dc703ba44da034c2911bbd019e00380fd1b8e077400a8d9b02023764004801302da0374031865f0c760f1cb738dd7224220cc3c98de107d22242008c009002605b45b78007019e00546cd801102ee44ec03381032dca5b7a033c009002605b400380dd019e032c00a8d9b1b0204048278dcf1f0e578c87082d90c4a1d340338dca8023001c00a801100cb2f0c0c64011800e005400880691b9d00460328de1002a366c6ed84bd0012004c0b68b6f000e037406782e90206089485e879910de004403940798aca159c6584073ad6614fc6ef8dd30cae56ec44140659bb601cc0328dce80e70054003806981fa0632032c0151b3612f40098007019e0ba408182252d0e00462fa85ef1bb9001e00a8d9b000e01cc6ea80691bb202dc00884b7097237746f081df03d2371c6e181771bb617d4b43401180e637540328dcb0022370c009807121be373403c878f20523342008c01100e6375403880651b960024009816d068201e43c79029200a055a03cc01100d237640398dd5002a366c03c9106802301cc6ea8071002a366c00380651b9645f400990df1b9a004431d80f8802302dc0348dd900e6375400a8d9b000e00446e181e91bba17ac29e401180d2376400880731baa001c8be80151b36150c2a68ddb1bba17d456785c71bae21ac263853f08c502de05b8dcd012201cc6ea80710026036c00a8d9b00c6001c8be80651b960b5c0398dd50962375c25b8ddd24a61fec0348dd90972378436a82f90782004c07383bb1ba1039e00380651b960b5c8be80151b36018c0398dd50962375c25b8ddd24a61fec0348dd90972378436a8eca816f01a46ec801100e6375400380651b960b5c00a8d9b22fa018c0098089046a4a8493090590c761fbc3c980791ba60fb48b58de120020a9c1e083a72226374203cc0412d6901a60398dd500e2004c2558069106202da034c0731baa00546cd800722fa03b431d8f8f1ba6010403490b110ad01a60398dd5095603b431d843707be578c0348dd700f2039c6ef80111b02110c22f84df22461bac08c8ddd03be18346e341198a9a182c94b40f783b6371a076c0691bae37840398dd50956004c038807921be37340328dcb046a004400382d700122d543ef87e720b6215441b82a70d861b3c26f845f088a16140cb80f680f301a46eb808b00f2001c0328dcb05ae45f40348dd7011600546cd8063002201cc6ea863b1f1e432c6e940798022001c0328dcb05ae00546cd917d00f1039e0398dd50956004c880406980e637542558071002a366c00380651b96004c86f8dcd159e18ec0348b551ba640a4020878f2581004607380111bb1039e0768ddd000e01946e582d722fa00546cd811908ee37440398dd500e2126c24a8de11bae024c8aa4011802601cc6ea80710022378425080e6802303b46ee800700ca372c16b917d002a366c08c84771ba201cc6ea807100224552076c0731baa01c400980ec823301cc6ea80710012004c5b7816d0a9a3774076c499093e3764073d0451bad01ce004801300e6030c07380ed0a4a2dbc0b6407380ca372c0398dd90222001c16b80151b3645f43bc41118c960442076c0e700da046424e80ed1bad04660398dd9000e01946e582d722fa182432181118c8a02dc6f040ed80e63764009904481cf001c0328dcb002a165a039c41f000e01946e582d7002a366c8be80132d32079424b8de10ef218ec3228ddf00e6373404880db00da370c0768913016501ce0328dcb002a366c00382d7092e45f43bc86451bbe18ecb4c8de1083e079411a80731ba2039c0768dc322ca023c0498dc51bae0f9c2e387ed10ae0a9c0cb844681db00240098d8103c207a40ed8dc51bba371c89e86e10ed6070c2c981a281cf01946e58089092e00546cd800705ae45f4059c063216501ce0328dcb046a00546cd800700ca372c16b917d2db201941a38dca80d351ac0f8406580de004c0328dd9208a375c03980691ba901ce0328dd900de004c25580db005e262c6ef865b22dd01a60328dd900de001c8be80691bbe00546cd811900f901a61f3800722fa00546cd80131316036c2578de121d62c22032c06f000e45f417480151b36018c00980651bbe262c36b80db092601a41ad8dd5040e37841de84bb096a0a046ee8dd70682078c04580731b860d5cac88dd080e714cc0af8a8d000a08ca034c0151b36377c003917d0012004c0398dd50cce12dc25884331bc237746eb827d04f605b4034819880e718ec00a8d9b000e45f41038de1096a03b2032c00705d200546cd80b31baa019432c902d1bc101960598dd5000e))) (q (ReplayFast.packedGroup 6 0xf74acd9557227a0c1437194fc86fb1b84a5e4367a46244f21b1c5770e150d7624b8c3486b716bc2da92fe85f708048aa808f077607444d285af20f90be6371876a85ef0c0437942e59fda0b864828825110e1c1c1c142df873a0e445bd404780e25422022c1a1034e07ec2cf403b807601140238daa85bb45dc21a42c197ee2fb42038bee857b01748a042b78d1a49aa15ac05b00ae074a158c0c901a208aa157c117271d0a9e1be835e854b088c7f942a38bbe185c255855a84f7059c3a7827d04823dcc1b294e70ab21c4438d83b508625174a88822700fe062a138c22723ad09be2d881470a3a1c7427b84f929160cf212dc31b25be5262124c6b52b55091eb04902080ab03c402a80a884831d2c13e8ff129ce059c38e85570ab2540425b820101b508de33a86710d7219dc7b742358b862262119c5c324c6162a118cca9189e0da45fe421f8d5e4a3a107c0350555081e26086d883d71acc7ba41e78d6a09949fa41e589e613dca1241e38d6a0c1437c41db88224af20ecd5b922d1075e02d80510311068e18d9488833354048b241978e42263a0b4c6b705a5057e2d8861882af12f430b411d97722ed42608b9c8233024c25991be8027004c71c8e1f055e38ba088c1111ea21b4c79041118da21b5479541039a8a17146b040f99a8e358a07bc7150e3a0d8a076c6790c3a29da073c6ad2bae1a8a034c06f00d103162b991fa81870e7443240c1873a47f205bc563276102ce1c78bce80fb53140c14077872a562a039c2010bdd019e229916080cb00dc7b3840f2be5018e07a80a6807f1adca7440399a4a1dba00bc71b0e260d8200ac1bf04722f32009c0131e0e0ad47754013856e0acc77440119fae404c9748d1880131b3425a86a8800f1abc8d540058022370c00a9185000a001c07e8dcf05b2374416a8dcd05b6378416b8dcb018a03040088dc300123754033878f2dea149429585331bb611046ee4009800a0b646e882d51b9a0b6c6f082d71b960314060800701ba033c06480151b3600246c086671ee20d441ac94610a4a5b5cb7a878e800b00446e1800701ba00546cd80050186005c0098bc2802f00446e1801525cd004e43080131baa00546cd8499093637746f086670239004e0088dc3000e005424b8bc325cd00160088dc3000a03dc00280670f1e211c83d80111b8607a46ee801700e6372c00980651b9e00e41a88359007e37540318dc9054a3734122816880c7001c5e180111b86032c06480151b3600246c080691ba60f8456484231bb6149481684411bc100fe0038bc30022370c0f48ddd03c2371400a8d9b1b02047410f86608073001c00280111b8607846e280170012492410e8888800b01cc6e5801300ca373c0088dc3000e037400a8d9b00c640cc01c8005008200fc81c8dd31b920d0403e40138012004c6c080890116021c6e68dd71b8a09141558ff90d6216543b54073802e00446e1800701ba00546cd80631afe01cc6e780770782019c3c787950f2e02cc3e888031b8e0bcc0ed968311420e7404389cc81671ec40088dc3000e002410e9129056101de00b8013077501ce0088dc3000e037400a8d9b01fa371c0ed87e480cb00446e1800701fa371c0ed80dd002a02cc6cd40178022370c00380dd002a366c6e881e700ca00446e180151b36001c00b8dcf01fa371c6e880dd0506372401f88f1215e00349f04017800e037400a8d9b0022370c6e881e7002e01963398dca802f005c0088dc31ba2079c00a8d9b00c6001c06e807311421e3c0328dd300ee00e401f8dc900fb08f400380cb019200546cd8009050218ec01b953307da375c47d8dd480ef00446e18dd103ce00546cd8063000e0374039903280cb00546cd804100c901ce6e880111b86000c00693e100cb001c06e8015215e366a00bcdd1002e372c032800d00060d040088dc303ce001c06e80151eb2366a032c0111b86079c00a8d9b068201943da8dce80d308f41f84065800e00546cd827d0cbd005e008826b06bd00460088167002e01cc6e54017800e005c07e8011002a01a40328847000e005c07e8dc702023764008852501ba00546cd8009092e495c5468de11bae1a7c6e682dd0f46077c3324073802e00546cd82831b9200fc00380151b36005c32f863b0202376407e80110a4a2f04034c18d0a863752032c78f00cd005e00880171baa15346ee85431bb600546cd8dcf000e03742e387cf10d601946ec84990bea131c265853f2d66118c36a8e131bbd019600880171baa15346ee85431bb6373c00380ff1b8e077c2fb853a802f373c0328dcb05ae004429280670f1e211c8148069022209c400b842680d3004429280670f1e211c5468dd71b9e01946e582d7002a366c00380dd2bca3784814907b019600240098dd90206125c8a784231ba6005c13786071e0608fc1118dcd068e122c6e84067802a366c890800680cb373c008800701ba032c06480151b3600246c0816700ce37542a185490aa215346ed82471bba0a043ce84310cb6378401b8ddf094e00e4369820f00c9019e00380dd002a366c03e88470022059c6e7852500ce3774251806905b60b546f096f31b9901a600a8d9b1b9e001c06e801300d23744039863b2d020a1c7b0865d1b9101ce2518847085101a62518847000e037400a8d9b00c607ac450866905bd019e0088525000e) (q (ReplayFast.packedGroup 6 0xe6c58f48db97b60e5c57548d1994e532c68c48cf9ed235dc6ae85611a8123366b785c51aa9231e358862b05521a92462c263067d23062818122917b02447d048bb83f2463a45cc3d707ba088c91648b78b9a306244cc6290c561e9244bc881086e2b3c3538769233922562b38b92912301ac04080da91130d5c140455789f6155a441c7690d492206314845b0d5521be3b486a88d2f1c6434b85a485673c4472a82b31e451b4e7a786d31e3d21b62d485db0b4521ae0e681d50b5e54d216ac08905aa4162434c10109c501068a780412c3d219e04480851c5121962d984d30df21234079885090c31c7427b84f92916477a42dc407277624ba42bc59925ba599428e45298a4e14a474948538e2e1c6c3364851891a2a0c243424f855218ac127400788a6001a427c32321ed1dce39c85c30ee52136391958290973f2c2c6484989821b7a420c4f3018a15cc3ba87a507da146a165c095059520ee2b385d090730e9c17248378dea1a4241ac01d2ba120ce2e182e482d717840b54831811a0b2a40ac2a12c1d204e019802302a10b960ca82e4901b3e44a9285589013097413280368ad7038417940df81be15aa402c4f3247d1c061d388f320ce41bc380867287430e84ae34801a73a2ff23fdc6bb040d1fbe26986f88c0f181c8ae455589f615542cf47eda10216fc9db47eb8d421c7a3f4c2391b79155627d923d233615523f3cca326ae2fda3f2d33b16ad1f6e99f87d5871a0e6c58c47d38cfe1f3e63e839116691f361cd83911795046e08d90788f7b2c4c3de8af2808b01142d247bd96260e445e7411f823e069a3ddc3b121111ee61d88fd88f6f0e343c247b58e6a13b42e08759290a14d23d9c57f1a191ea62b98fa728461c6c38b871d0e561ea2297c72b0a5d1ea635186b12baa1aaa3d2c137028a00da3d1c16125b5150e07f8542891719e424542f78d1e0bda3d0c73b27bd1e7e22795c48f3b0384aec46538e66194a3ccc2272b991e5e2bc95f48f231ab483046858e321a122bdc5b10af5132e08084ca8f1f125c8a7478b8d6e49ea3bfc5b7292d1de61219544860b0c14ad747758ae65802385c74b27311c2635a952a8e0f16cc74741c98b56478a02ac1c900a91bbe35695ee8dd702146fb46e989e657ea0d4c1f70351120607a84808dcf01ac7ed46e5a522325a371c72710711b8627d955a8d873fb462f46bd8646541234dc6ad29f91a1e3a2934a8d0b1404a21468387364762340c01f221119ce1c5953c8cd316bca7646658642500a1fbc3ed07ee148232fccf10b8a33f232ed10d0d4503c607891b083c307847fa46598b66186223dc05907de11ec20b41f1895207c232bc1f921bd195638a93048c9b101c2b396068c93051c06246478bfa162425e843f08c9190e27491e485d70bac35e86da8c7f0ba425e86de8c1f1e1c103460d8c3a51e433c9381125d182e2e290768c131ad48bc4607928e55fa2fdd06f2b8d17ae18395548bd30ec49bb4495965212540f145c78b8a0ec4833459b8cf63faa2cbc6bb08e1165639291ee8af715ec28e45938c3618c22c3c21b039d15c62da864723e915b60a0818c8aa315f48ee454f832a52b22a6c3c5119d152e1e293448a930e9c9cd45478b6a58822a2c1f90349150e257922c8a830c5c946453f873a23e229ec5b12b0114ee3a6964c8a633a9426f86108a5b09545a3452b8c66203423044cb895e23fa264c74b0ab1131e0ec94d083bb077c0ee8900897f556c22c80db09431794a3b449f873a025c7bc449d8e461c946744495895e261c8f580ff2459122e30e93671e864aa223bc6cd0d4511c64a086d881db1aec076443dac2e1be2213c5b70a35105604490268693109c5af843d16da0d2420a446384d6245a20ac12506d22df47e9942d0ec62e3c5c6858102fa2e4c94283d88693109c5af843d16da0c4c20a86770d1e1a345cc8b95172e18743a08349102a1e2c45a890d1fa62e3c35d92a90ede14b43844349887a2db43468b97172a1a3c5cc8677084e2d7c1a4861d062610541b48b7d0d762adc1968463068e418a231c741069e19441cf88b307ae23345454349887a2db43468b970e822e5430e868f173219dc1a4834b08831aec9a28f430ca110f6213843d08822df2230c315071a0cd2220cfdf0abe2d7c22085710af62e4c5b8838d171e171439d841527aa105493b4441824a2e34aca8fd317262dcc5c7443d8e923f44aca8b93024a15fc2bc8b8d171e2bfc1d38b70884f3f4c213442985020a5a213c147171a2e3c2748125082a10942af8b7129ca2b4c1c891ee884b52e419c44158e462e521f5c04d03050fa60da85fe87cf18744828907114a22ccb1743cd84aa229440494070c650f2630d86fd13ae1a921dec0670e3256b21dbc0170cd90e0e1d3908886ff16e40ea437d8cc644ba1add48319d90bee1ad82fb1fc20d9e18383dc86c71b6c4648f6d0ee90d6e100835b03a23f8425d85bf06c60d9c1be85ef077e1d3c7a3855f0cee1ae41bf437d86b607447f0836306fa44f437383dc86fb08041ad81d11fc20d8c037806d0caa0df4388906a86fb3f841ad81d106c60d9c33b80cb09761ae42df876b06fa1abc26f86190abe0dfe7b78a6286cf0d6c394931106cd0d8e100836306fe41f21b1c07100da0d6c10084bb06fe17c41b19565255e0d9a1bfc07100de009c100859b077e) (ReplayFast.packedGroup 6 0x1c84580896f0a7e24e2012c01501960f9c06a8291004a45a45374027ab0627b2012c0150cee298c00d8b090abe37b447280cb07ce0bf45b78125162600944cc896907320f34543402591ca21ccb2d8a3c80372aec3f48a4914c6005433b80cb07ce006c17e829112d200944cc8a0315424c9a012c7e900e201b456b9197067224cc4e1871d0e2e0e7439b93fd0ab1006e53180150cee29242b3801b15ae1cc43ac88e50e4224a4ac189e480371fa45248a63002a19dc06583e700de01b4035802500360fac0a88183040a0f4c1af80d70dfe1cdc013891b1305035e036806f06be08e4524856700e213942df855d09f6170c06b43eb847229245318567002a19dc1f3807100de01b403582190306049401384e70aba16fc480839f06be5682013c0150cee298c2b3934c802b298c013801515ae28945848a4914060faa00ac015004f009c56b855f07d7032c1f3806f00d624a418482fd053629744af8251073a4dec52840d793922682013c0cb07ce01bc035801b004e54fa00acb090029032e1f3881707d6032c7ab917b2a91032e1f58a63286e292433b83e7097a035c06584e323d61a2c1028a031376180a501c567146d26ee44e88e71cda295a4c9c6af0b6647da3c4cf7b0c710fae3c48b1313261e241f583e693271e243f487891077051c0df478994c6264c092883b16ae2924501806f00d628dc51e829d0e6a1e24580483b9576298c4c9812500de01ac5248b49146e0a748cb85670cee49cc52889bb0e6e1d6432688e5145e21cc7e2883b14812d261f38025003640c40a8499394c601bc036806b16de29240c481830abe160c102829d0cee2a844dd873709ca16fc5a4833b06d6264a550c06f00da0d7cb158aa092374ca448d4b6f87ce01b4035822703052d5e40b83e6957715dc58447e98ae61fa495b4a79957629e25a4c07100da4a9258fc3910a9d2b5e1f3806d00d6086456b4b198b022c22589c57d16130f9c036806b044e062a579c8a3168d2b8e2d5920e95b7125c2114169814a05a23f4c1470fd118b6316927095af04fc0c14aa180e201bc0368655240d2a7e0a695232be52a7639293b287cf53e41f34a03947a158c51b43e787ce280c531836d13751e2633b878887cf53e454e868f13762a7433b8a0300d61cf452e8a51153e4e2c48487870db60ba434683e714ad2a7e038806f0d721aec9d28a56953b280c4dd83a90ec61d7438b8747147a0da44c992450afe16044948a3714922a36104923894bf1ad48fb49d38c3a51024e3c5b10c2125f610f871923e5252e30e86790c61234e39193688f832b6c5b3839d15e90fae014806b28721e642b981be80531cac921833f0052289452f8fe3118a1c7438b871b063e09442af857d0afe15cc1f5948b0dce1ea44698a4914c601bc54680d5129636143e0494b938e1d64037897d13a642544a549c78e6a1cdc4e3494b91ca23ac45287870c72081c20092bd145d1f06550894b0e6a1f024e9c97d13a639b43ac8735153d274e47288a5168e295a4bec9d312fa2a743a19536951b19dc14e8671061200421f5ca250ae615f42af8029067e0944921871d118a3f8c133877f07d62a345718ad70e422bcc3e9867f166a336c6838b9511ae130424f889f262a180a579c7e507221c846268d0b19f22b863a185c695af3f8c512857f24861c743bf833f04ce23141f5802915862b843918a250ae615fc6278cfb0e862b5a571cfe3008d2b86512857f1a252a3651285730afe3f8c5468c591a2628942bf85731fc6313c67d872300522314512857f067e099c921871d0efe0fac5618ad7944a15fc2be80291593171c6864ac3871e0e445704a8d944a15cc7f195cf067e099c46292430e3a1dfc1f58a250abe2a340144a97860e29da546c7b51fd52a2e3b486a895073ac41a58e8294ef088c1ee4a5f828e3f8c0214a25828e50e40a3833f24861c7428f851d0ed20c7c512872b1e06231438d87170e3a1aa2523c2872c511ed61c7839115a51aa6aea86a8830b475c5a6932c808f47ac5a689868053051c4f480291d1615f40c24029a4861c5c7fb8c83028e0cfc46292430e3a00a429085ab0a3e15cc2af95f318f627a4512872118f2011c63e8b0b18ee2dc433f85c1073a32047f38fdc808f1c740a385210b5631e4133831f0e3a147c2b9855f18ee011c39a875911ca221c38d871d0f6a3d7c20f843f07fd00a60a388c518fa490c38b8ff71906051c19f805f13d2490c2008251063e1c7451280470efe00a45b883eb16160e743ab8fac808f279401b4029828e0cfc7f192430e3a27a402f804704a200a43bf8c3716e21cdc1f58b0b073a4dec7f58c810cee19ec8f5898718fe088cb2a86c924590fae0a38fe30b723ea4a1e821903aa2b8c1f54a25863a490a50dc5b90a4527865cf8ba90ac62e820d6c1ad13c11b5e36886d71e51284e0d988010cfe27c61b58c4c83672fdc0d8c36b189106b60d881b3035a37ca45bcc17116e308a4eec5791f39225644a8b9a939b35dc9bc8d32931f52a430b496b810a022c7004913903a0dc2085c10b01d2244a48bc0d10775244e1e790a091ff1d3c2ac929d0e3a23c247ec7230e4a34ea47dcf670a4123de2038d8891e3515cab848ef8f4a147a474c71f0a07140c280803691c31da430a40fd81fa0f4c18748df8c3207d430848dd8e923fda46dc8db0726)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31225aec03d1b8e270c0b687af950e37744c1416d893a33bc6898c4f1a0a0c5c39e810989d618b201ec5c1093a00f42af8b5d004e04bca8981091c5104be2da821b039e06a40c341099bc2544a01ec16d0b820ee424e803d1b7a3ce201ec1ab02da17041dc83270d2218ec71780271cee0cfc19d828705260a4477b95a31b663c6416b8bbb007a0394ac78ec70f5e04240974e2f82da170424e8dbd96ba009c46285771b7a313c714cd051cde34326decde11b7a31126f0c36d0e6e326c96a8ca09b7b30ec62394a516d92d76b2388e88bf731046268a3d187d05b62e0849d02da29746de89c316ba35746f0819511e617ec7094de1a99234126decdbd1bc205b452e85c1077238a479c4dbd82da29742e086771b7a38a624e8e131c0234149cd8cfa9c2731149cd8c429abb35745964e0186da550a6deca5d0b8236f26f0c16d0abe29742e08dbd16bb270c543898312de0c5c1b68b5c9b7b12746f088f30f0a3db44728dbd1a0a32a4a3f8cfa9bef104c1ff4df38b663a426f0cc4f188a310c2e689009bbf1b2c06d4dc7938636ac1c5896e8b83543c6e38c3a82db04fc1dc849d2c8e539492288e906220c7c6ed932b0b0605b41498a870b82371c79c8b5d1bbb0db44b745c1989e30ec62385c128aa2db26edd245063e539412f82672c8e04fc2da927d0436491c5e181cf03522eec0c180d9009a4104357845122a64b1a5aec49d19de344c5ae873d0c59371ea8783b118c127b66e389ed178937660a0821903aa073c02681a903052dbe07f8b6e9baf31fc1d08c4a9bab0dac5fd4dd3860e036a324cf5b1fd50b2e17e82630672472446283dd06220e7c0928205070206f415082ca8053051c0144469a96e3412086c72311ae223442688cb028e485c64f810d193a192494c91ff0ed23264200820708d2249c35c843f235632922e0cc430b8231126e8c1471fc5164e2c9871e9b9f076c01b4dcd85fe036a52ed64914ba318255dcb1d2b063182118cabb0461372e2dc92170a3a13e49234dc9879a1aaa6c4c5b9242e147429184f909ee36226e3c38d07322dc231fc63f25012aee55d95689b8b479c0324dc3972e09545fc4dbdab9e1d626dac18f074136ae63e838b1945366ea198bf49b13105c02c92469b0b10740e4416d831a0624108816c9aff35fc5fe4d819a12159467b48e991d231841ca8b7080fb0a4c03e49c39386320a0f2c71903c915a614c8569053535fe12a8b9a9aef07e479a4d638b7215440a0857d0436184c2cc81ce9ac3127467a8bf7166a4bc4274839b23dd357659d8563165d35261cd93ca91f703cc0564015802a23ea45ec015117923fe00a88fe8a07005428148f1802a23c2477c01511dd22e600a88b89133005444c4841802a2102430c01510c1202600a88088f4b00543d247a3802a1e8a32ec0150cb912fe00a84be8a8700542a14657802a195a263c015098d15c600a8570887b005421e4495802a12526a2c015278d0df600a837c84df0054137427b802a09ea08cc01502310abe00a82ae9a77005496c4cd7802a526a120c0150481334600a95a484b7005412d4c97802a453262fc0151cd5316600a904487e300541f84c35802a48b2032c01500c9308e00a9202982f0054a884bcf802a598a5e6c0152b0d2f2e00a950c97870054a684bc1802a4e22370c0150dc12ef600a9532973f0054a7d44d5802a13525c3c01525452dbe00a93ce96af0054a454b49802a437a58cc0151d152c4e00a91ae961300548aa430d802a0c32572c0151f45036e00a80da806f005401b4ad7802a3d9a55dc36f263523de67086630b6a127455d9271024a157c8d48619012a12f447b4abb893a198c90f4ab787262b92550c39317e92a1e9ca8d1294f3456458e839d16f929be654839317f9298ea658ca68b4f10fc2d34a5d87160e4458e440b9fd2102a52bc72d246129468c185a2818f005473280c7206d292639a84e9062e18b4a5a4a4186da329a51ec67f290d24a64948c9890471c0c49746ff879e5972326c4070c9a1bf437f88230c6126664cc8c60946f4fac99a407180e230da517c43f0ddd074e052919903a610fca0f4a258816328a501c5bb225527b61c7838d16bd27961c693a093933f7ca2f8fe2938731f433f8c808a132db45df82551d3a4dec284846093770dbc5f742d18d6e029416849a184fa068a4ccc36d186d260e626867f189d25be653867f195125a61b78bf892bf0944182493986d62fba499d44d19cd24a61b78bec922b098c17e833f122a0a7a48dcc9b06da3102474c38f07162df241dc72b24611fa6079830e8cc733bca588d1288f300542818f25006d102e1b78bf687d70f3438f43e788a610721e6c0150cc508e62d48612842f587467741bf8ae6485a09cc533042d035e00a94b281ab101c64d40cb802a097ca45862911d101c61b58bc480df16b4881406d881e109a035c015029204e2013c027195230ec1b5813f17b1009e013813f2635009e193836f0461009633c8ab6802b00547e98a3d002a2c6423c801480370f842054015804a006c53180150cee032c148806b00de01c4013806c80e3009400d855f14f228940df40279bda2394390883b004e24ca037c025003601ba035c0cb002a0a441f382fd004a006c531867700d601be56b81be80d729242b38ded11ca21cc473806b024a01b619f81be80d7) (q (ReplayFast.packedGroup 6 0x51ec91e41938b0e4caa0c8c3b10e7a4204afb818f0542419c46b85bf10ee48f42d08cfb0e324ec40338ce082db042401e816d032200444e1870f0e62064c33f820d26f2157c2b18cf90e9655042ec919b0aad08360c8870f02da00f408489c30e62064c99e867f1b6612741b68303149233e41d888f30ece419c83787c90b7e42040c7923d2c9616b421f82cb06b6337c0618b98832736cc1d88011093a344459a820d120a1dc435c86d111e61f2c311906f10c6087cafb8cdb05421aacb07843f08d62e520c8c16d021200f424e95270abe1cc41c4819118821e3459695f7054242040c783b119da419cb0887cb0b7e1ae435d886319d6188c35583bd2c1e1164352843f19a62e343b494170a62339a0c8c03d02da0424a9383890abe12742b1853f02b24de41c08cf882b31e341d883170ac6159c3988585210257dc0c785411c2a58440c8819320ce204425386bb0bae224c81f87e102b22d541a745419aba5504599453f8abe544c62183818b520e021c4c55f18ea54c42b185a918ee0e06aa085d9231615548cd83f50ab5083670a8ce882db042401e849d0b5e05b41068db306da0c0c10c813f039e063c1d7430392de2a1a106c16d007a16bc084872d0606157c10685710a82591c1d890712656086409f924509f607540e7833f031a1c5c18f818f0dce0a1402690810526113c416870b0b3e24342df86c2841b246c181855f007a158c1c09379041a33e21c0c03d0606158c1c0810902da170454383890a7e42040c7858f06da3b922c7c5af0b0f04fc2c3453f8e6220b448693450ee20db435c858e8713101c7d68251004e0cfa1c0c55f2a26083462143038212549a0b6c109007a31d44e1853f1e6e30da084c10902da320c1c88b3a82db04241c0810902da297401e830307220e3c5968b350712157c6ae8567166616a42ec931887131cf451b8b2b0b5a17ea181ca5d18fa31d46408b0b060628f41ce8c730f162dc2084c03d02120e2464145418abe151a1c4c38f173616bc8f64109821219dc4e18dc7071e2454a608b94821300f4084838b071e0e242af85410a8e591c44ac895171915062af9543041a3b921c4c38f0b5e37b447288250a8225fc51d8c4119da2e3418b83b10bd23fec480838919d525fe3988a37071e16bc2fdc72d23ee01bc3588b8a8b1f32640038ca48a8337b447288250b5e29546888c49172a0c5c1d885e91ff6240468783898d7216fcb0788c7299e0a8423c8389013e05249c341098e5a31f463a81090a7f157c2b1953118ee083610d813f0bb2462c8d496230c2d042661b8737146e01bc639403d821200f46278c8316760ec41c88b5c807b042401e849d041a14fc4e18db30e1e1cc418b858f0cfe340c27585410c5914fe1068109007a1274a93853f0bf615046728a1f165915061d887310abe159c3d78d0316724de417282270a8225123d7c3b1062e157c47990671eda41bc2df93450ee2571cafb86b905421ebc67e8d01044e188c44186128f5f419c2df88f31eda157c27581951efe3e2c1e482272209163e2c783ae8bf700f4084820d2a4e14fc2af849d1882544c6228afd1bba13ac113854f0a830f742df83bf25e6184c30b80d9085514fe2af849d2a62320461b8785044e251448283dd073e3f6417483bf0b7e489425e9668841b0424106838193861f4c1c88b38841b042401e872d0702157c18187b507222cb46ae9339041a2cca181c55f0e5a31d4a988b0b0ac60e7463b8b71041b089c4a283dd077e0c0c06c85e1041a59a21c0c10902da1cdc1c083b10f6a0e444808b2d166a3e2c51b8df316550e06084816d0e6e1d64472887311ce127463a8b0b18f214fc2e88b71024a23120b6cc3707222bf2084c03d0702270c6d983b10f5e04246778d0502da13ac1c78b9b0a8223144bf890482131cf41d88317093a1c3c2fd89cd0cfe042468149cd99fe419c2e18ddb1a0d17ee1c785fb0cfe591c5cc45fbac8e2e521c0c03d093a17ec4e68cef1a26313c6418d050e7a0c5c1d884eb11e6419c3c08f6d20de170c30d87710702343435c82a104421a9435788f6939b17ec01e87af2a4d17ee01e87af0bf6313c6418d0507620e3c5cd85411bc224123d7c55f043204fca7292950319151e11089a50a8d15c62af9513137e08842a3c5710a8d17ee2fd87370eb223944718f6d0f5e27346eb8dbc8bf731246f685fb11c91506abe85411a19378667784eb1a2621cc44392130ba21004331812503a537764a295129baf17ec1d889cd98ea4fac4e68c7283a716ec0e94dbd871e36f46728b9124260bf41318169294d36f66de8b8d2afa0bf481b8ce69b7b21cc9f585d1024a23145c589cd8d5e4a6a2fdc88710e6310461b8c450bf6484c1c784eb0ba216ec2008b6d024a074a3d7cc7d189233fc1d8838f2afa2e5468385418d6216d48fb403d8b8200f452e8b5d0f5e15023aacddd150d163e9cf8cfe8a8300f42e08a5d16ba12744e68a870eaa163c1b68c61193e150458e458f94ba17046208c4d187630dc6228afd1b7a13ac0ca890511e64d143b8888520de375c35c858f070a188c7384dbd986e213457e49cd8b8200f452e89cd16bb12746278c831a0a150459d49cd94ba549a01ec5c1093a00f46e38b5d0abe36cc39e89cd1a0a419c2e18027025e34324e6c55f0e1e159c09f812f139a19fc6834db39306) (ReplayFast.packedGroup 6 0xd3e390840727e21f2c91588a9024a48546d342e5823e2a1c118824714ba17041dc8721186e2bf461d8c4707ce31141728147118a06fc5b68f5b2946310a172cc4707ce311410487311882544c91c8949188616fc1a78413187e0b942038f2c869f13ec8f942e598821c842098c3f0c9a101c9f886770f960f449148edf11520ba46d381812c61047e5438231048e297408f836d18c2281c58e826f05ca157c70084a70702327a172c721069e0eba08fc231137e047c137c57d04dd047e1238afd186e2a1c1188a5d0b820ee40038c410a12157c3ab85630a7e31140ca82e50b7e4f242098c3f080e3eb47608251034e047c09a833c8a1331043908509188a16a452f8b6d059623e443a8517082630fc20380b71e5a15dc62145178d66134c9e0450989d60b942e693f10b7e310c73a8c3e894f1c8450f446b8d661fba1f8c56f10090f9e1c88832836f145c0db43c98bb2155a1dec5bf24fd0e269ed8b2c869f063c3908b1d1936065464f8a492a823272181c4d30cb1091e003943f048d0b2e1c7958a848f001c2e08231150e009ca72872d248a1c7418f820d048e3ea48ee855f05960db46508c9d0b8a591c4749064859730ec6238c430b8a5242123c027046253943969245063e083438d85c10e420b2c39b836d140e3b94650964716ae23a42cd93ab194a091c64f42cb804e08c4a72872d248a0c7c106871b0b821c844df8c371876544c623873107162d5c2cd93ab18963114123c6ad0d8a116c351420d8b6a086c8d492c503d657f402695070c2901c632f85c30b9a33ca01ec0a50b760742003c007007a344c6278c830e4601c459d8391143e06ce6828193821a23ca038c03d189e320c1d88a67000e16e40388193000e00f464180711a261c8c627873d14ce08c401388611f5256145648cfa832705047d48219163233ec0e78d0d2112063c4828825210104361d88f6d20de3f642df810d2b8d06462008918821b063c4ce407187160e34654802917f900f60868a130326043401e8721000e064403881b30e6e0ec41b58ae9143e2fcc27a85ab037a549c833855f1b3616fc28e9235048e0fbc2aa41bd8b5613d42be853d10ae0f9c2d241b380e206cc3908c4d15fa2efc0de839f041a311ca93884d11e6157c7ad890509e60b2c62285ab242e0f9c12342cb910a06542e1947323a216349b386b9054210fc7698c4a841b31342d882270afa18641ea84bd05d248920decbbf062a31343988afd13720f0439095270abe083409282cb188e21348338767119624142e485cb0bee17d43e4880f0dbe1dc40de833505b6240a165c9bf1631064e0868a13000e043401e819100e20b2c1d8836b132e3ea458c8bf117ea366c0c942cb8e620b2c1cf91f51f521922165c9bf1f522c646218c471eb6064e2e28900832308c4086c00700520b2c3aa800700520b2c0c98191007a001c1818a871482051c2af834f06da2c740868ca0869f1cac2d892f50a461c5438e84f906da0cf4503825f07e10c0e165873703261d64472872106da2aea165c193032200f40038c490052260c2e095270abe051c106cafd0e42485c62282e50b86384c5068c468327001c106819305960db4014896e8597064c003814d0b7200f479b855f143636246e5848523ed064e003803d041a260ca938959029a16e40c9420d80522a1a0c8c0070052266201ec03d032227945b18bc4832300f452e8029000d00f600385b9007a27b40b6c72b237905666c480a51b9500f600385b902b205344ac816d03220e2c1c7803d0327157c0c9403d807a00a4653403d8762053433f8ded1202239447188a51eda083401e88c5172108360a6957d0b9a08344628b92841b16e463491ed171d0646003815902da05344e1820d0abe37b40c888e518f2229401ec4f52be6100401e420d92b205342dc819390c214720c8c191005217020c8cded11c63db4480957d0b9a31ec6348c7682db00a46d54159800e30dc1c5838d187600a45df403da42a18e2003c49d007a001c6898d19189e320c5fe8317071a056459d82170ece5844407882d0d721aec19a95f71a2e20546bf415997fa0e3462783b1093a05642af816d1a0a1d9c4169081031e16bc39e8d1319de127483385bf0b42168c91e84e72656114c10d88f682db0e341d8873d20ce16fc2e18d0d0b6a584a0accd1319de12740848d050b5e1d9c416819082130ec418b873d19de127427593ed1efe1e144798663120a41bcafb86af05420f22003c03d03260424003803d093a06cc10682cb0212127401e8007036608346ea849d007a001c084816d0366083418181592a4d0c0e01e8007021205b40d9849d041a1cc4a9385670f5e08c2106c731189a260c3b387cb25aa203c4548c4704622dd42844193927231020b6c03d041a05b40c982cb86d620020c9c03d000e0834a93836b032608c2106c16d007a001c4c195270ae208c20b6c03d0365001e01e939713da04244f2838d17de2fdc5fd8bbf0e6220041d88193146e17a47fd816d17da2fe435c800717e5064e2af8547263905b62758731146e240493c8bed0b860494052955f17e90426038803d893a00f4084816d19de344c68c8c4f19061d9c41690812bee063c15081931676584435c86bb1a2e188c1de86ab2c1e52c4670843f01862e6a0c9ccef0e7a0ec43b3882d2102063c2d781910326))) (q (ReplayFast.packedGroup 6 0x16c0c142378a2e054c028854f03322fc411b855f0ac609ec5f7423782a601442a781990cee0b74138851717e209f411b846917c10b7613e874d10a619bc16e836509a212dc37887692c7e05dc30a44698cee054c28b805103322fc43a8827d046e153c13884688a2f054c028854f06de145c2af827b2a85145e0a9805106de32742a7827d0cee08dc64f85a90d0a09c433782dd1f4e12dc2cf42718d92145c33b827d131616a434285390bba09c45844539a13e168213dc27d0e9a0edc4c5867704f50b7613e874d10a619b4337870d05b9014633b83091d3e5784028827d0e9a262c1db8fef010214e22b6c66d0cde1894896454f8a9e054c28b8199073e2fc45fa8bd90b8a1594a484555872e4d522a7c32702a6145c1cf836f194232742e2939720c915060a08dc4875f13d41d7453f80fe0a6a29cc0db1a76538228bc27d0e9a262c33b83612c9a0d7c42984b902c6036c138cd4501023a7a0ccc27d0e9a145a0a9c7510022066413881528333054c0cc867f04fa1d440d188d082a71d440a980108a6b086c2b645178636129e1b08381a00e0d920a9c1990cfe054c67c42e1822a069a11bc4ed0e9a129c2e6871b0a69054e0a98237035609f43a681990cfe1d443908677076e270c28b85391a060b3e27685cd163d09ee0f29585247e051469d942507da555a11bc23702a6066433f875119f24cf42a3855f1fd220040a981990e621d443908d6313861c3c1c6831504f508de0cc8751059e3fa411b8800859f4cec0cc4237a98606620a9c2e1033219fc3988d0b0ea209f467c87210cee054c67682370fca3744400839b059e270a11bc6771a1633e413e815319da07943a683b70aca17143a8898b1fd216e40a093ff11a208640ea80591a7650941fb8236859f17143a6958320ce24141cf83810f41054e27485c50aca1d3429a871b002e0d941cf8153059d14d6398874d2aae19b420f86b90a6a21fc948427b89d218b20ccc7510332004212dc2251869066612d81990e9e262c2bb8167079209ea09dc13b006d14e62d486850089145e7d3866f096a44d212dcd1104b60b821d0c30707a9096e67a851707421d443908b3513861f4c12d8cff09da17342a7425b8742066413e898b0cee1a140de825b0e1e158c6b0451799ea0e8459a8ca30a2e33fc2e6850918f9145e13e86770d0a1d444c587e704b71d3413e83b70e5a076412d4509872e20e2253c5cd09da0d841b2839f02a652521dbc3232add0e8617083b7033247d41da903713160c1c06d82fd073e3fa413e87210cee0e844f684a7273633fa253c5b50d0a0f462ed9638876f3fa451241998332341a0f4c19f1181006627487330c7a188430f85390a6a00640f48fb1201d06660cc8d10862f186c847419983323fa418b43818d720eda18bca250cfa06643a883170aca0e041d0c219074233d218bc751002208643a883a10ea6270c67a8bf7071a0c5a1d7c72b27ee444218bc5c50e420c5a1d0c27d0e9a262c33b816719a204f403f8182870356f47d48d5286cf4d1c60d434f872e0e6c5f243178f0a3b42170c751002106663a8898b0cee0044683874d0c4609f433686cb1a22270c59a82e119ea09c40cc87e684e319dc13e86230e9a262c138807f19a10b863a987570e420b82172c5c5129109c64c5867704e10b862e295831da109c63a6827d1d3e19b418386cb04e20ed406d4271931619dc14e835f060e058c06d419986360d940cc836084632adc58e839b17b108a673d9430842f0e5c70a420d86d6544a0dbc5bf02ad06ce27e8cd6832708a41b3412f966e0e745cb410d9266334a084cb3707362fe2003c007023e344c6278c830e46009c0978b3b07220424686810d036606161c883b12afa170c0ca82e0821b047c0978b3b000e313c01381091a1a320c1c883171a261c8c677810d17fa085c0c98007030a009a086c3b1062e043468283910e461cf439681b71736171c479906719f641bc2df806f09f64204a588ce1031e169c06141b787221c8c3c594b12c2223cc35c906f165257dc33b82a112be3eb2084cb3b1906344c08481b7037a34120dbc39107620654840882b0f8e06dc8498cfa836f28342b78805024a06da084cb3b07220c5c3918cef02122ff410b8271032735fc40541098212064c682410987220c5c391873d032a13ac8408827105622fc446861d021246e2097c007287e009a086c7230e7a55f42e184eb120a49d4443861d159604265178d16804f047c6278d13000e32a40138d0d021208c46418b3b04120e2c39183b10e7a4eacb0883d10b8e23cc8338d050d720ba467d906f0b7e043427d83a11ec633bc0c782a10b4231b43b485ad17361bd4a588ce1097a3632084c11f004e34346548d130e46320c627838b07621cf49d585c711e6419c6828cfb20de16fc2d78db52479009e1188007023e32a4641838b1a261c8c6278a6704de08346828109143e157c59d8027025d08366278ca907160ec439e85a9041a2cec479961120ce41bc35c85bf07423d8c356818f05424ac42d0420d8e5a009ca729245063e083208fc007008e047a123c6c5240108ce275819507ce2bc411941938b52295a08fc2470e42170452e8231150e047c172836d18c22c7465083e7193e064c58e8c6119420f9c64f8a5d0e42326c7728a49193a0d3c64c85ad0e4223cc832906f0fd9) (q (ReplayFast.packedGroup 6 0x14d62be85348c9b159c326435d81c60d7234bc7690d2d0bde35a82f68f3f16b43cf47ef810e25aa3f6c72111f9046e1a9811a8eff13dc3bf43338e4e0cca3f2c72714e91f4e39188f889f71d3c66844bf89f612fa171c2e32a051ebeaa88d6a8f431c9c9ee41e383c6159c2b28b3c8b1f4be42c792f918cd1e2e35b809d2c191b5e050806083b7051ca91958482770c7409d81db173d035e5cf80d68da71b5c36945e98bd2502c5b447818f0231bc5f4478187160e4c5ea4765883e4a1a06bcbc30062035a163c2c70ec91df611389450eab4c040fe818a8ea7099c926474b8ace158c60c4737844e0632387cd390ac63552386d37d07360e4c5924113831a044c0c546f79a8618b20fbc1f7038a060a2a7d3c30a9d040e08185c326b51ba63748add072a2c92374c397073a2e12373c3090d930a7c7c9829c8d87286c9348dca82930e3c635406b8292099c12f806a82930ce419f8149173d17ee2fd8bd1071e2d9a035cb9f00d60cea342cb99073a2ce233fc115242d19f635b917a8cdf15cc27985b700da1e94062465f8aee151a32ccd4915a60e6457446498b52011231ec39d275d17ee1c6839916f1167e69d866c8a87006408fc751023d135e02681d4899f0bfc040829e88172f040ea440389fe054a1aac2a703050cf6281859e86332b5c13742ed8c2a05f430842d586aa0622137c7a52b0908de2d884bb264108ae1da8516842f321c2b28c8880f301e465d85631965078e9d68b3e82a71d3cab94129a3ae262c33b81279652078c2a1932c81ff135c26780da80a3033c06c822a8033014400c840b01fe262c1378a2480a3014407f840b003219ec4c5826f018725a46524019818618f4061823719d2192467a856309d2293c529873101fe328c205815306821d443908677166a0e5c3f3831b23d207645ca85fb19b6085c2ca927111e621ec48281250252049c201833d003231f4128878124fe0c64060849f0baa174c3be82ed05a9192606186490c7b3fa431e464981fe030c651840b131618f459a831b0e5a0e5c0b381d9240a068c2bb839f04f241947cf88f08c7b03fc512423780a2343c061c153081603fc02886770cf632940618cf70c7a0dbc11b463d99d6158c2748b37072e0dbc9f88bf919ba47a40ec85fb88d61acc26988650616114405384191f35030e028867b018617ec11bcfe917f1030e028867b19d603fc652815308161c8459b83970bf62fe48f48b970aee08dc66e8407018610fc8c596611a0117ee02880ff0cf60dbc65245e987262da2284c39b2691102e2f48d070cb217a420587570cb2142431e87330bd233d42e28c7d0cde2cd2284c5fb0bd201447d491f118fa499c59a85bf0b56142467f45fb8bd2341c2f48649294203fc2f4863d0c9219641b787330cbe30f46088d271fd217142fd8b408cbf17a432f8fe917ed19be1d385fa8cbf17a432f83a7166a2a3467a465f8bd231f232cc5e90cb119262f486491a0d196607f8ca28c9317a407f805118fa328c1d3836f17ee3fa49028b3507ce427c1dd8fe119fe592c56785c68c7b17a40288d0e8c430dbc60e461f878e17fa2fdc209129117a6028867b1a1231fc33d805101fe32941c583a702a61c843ab836f17f23fa459b820926820f9cac193af1fba12f468093c119ee16fc3b48e3a892b16a43b540ff82a6253407f43578e62243a186c01f015508ce6a98d6d160234da07fc0ff02a6262c33b8233005217ec1cf83b5092a0d5c18684bb096a07244f6862486af059c8f88573054a2c22119c75102a6014407f85e90c423f8c09f898b0cee160c9958987061247ac54b83570df2461c61a8b090ed212d42d1861f166a31f46838ce9046633fa310cfe3026a0c6c8b481d90e5a262c3a781a3240a09e454b8b57055e2c248bb92088bd303fc0a98751131619dc24a8309287e3fbc4f685e90b06261c1cf8357061a1be425d84b50ed2460c2d1862486af3fbc4c58677095e036c15280fb06ae0a722f4c98b0cee054c028849513da0c247f780ff0d721d4439083d7073e17a418686f909761da471d8785120a322a2f4c30913162f341ee40ff8bf619dc0a9830924020f744c586f70c7a3f8c0bd829d06ae1da41da80ff18b2461ca9d85e9162601445948751027e00a431095190f6a187c63e463d8bf60ed40a9867706121bdc90083dd01fe31644c58b130ed20e7c5948051043227b48c1953b0c42499c312462da7f6357a312c7310e4201c4833462182a619dc18486f724021da42fd83b507ba03fc62c898b162608648c1953b0bd212f410280510ea2188499581672a311886390861f11ea341a30fc67b166e31fc6848ceb04663402250c4fb094117ee4c38152849b093435345e9931612ac5b780da82bf15f4113815e861b262c1868a7701b5175e57195c91339045627a85ab008a04542d245c789f61794a6c45a7819a516a2cdc05903a9163e1cb8b108b0f1cac27a871e8ae305dc1b2454fa93e34ba29cc38b1791145e0b1835e829f0e545bb413b829e04ea234c5b708d2147428d840f0f4911a62db84f715ae1e942088522887b189c38c86250f4a147216eccf50ac633a210ac215031509c6374827084f757e428e4237931619dc13d405182a6014411b427b8d66134c9e4843d060509c620b880480a309f43a6898b0cee059c66894e700a201fc14d805ba11a) (ReplayFast.packedGroup 6 0x154c15981b287cf299c4f4892d149a0f9c52242b3863600ec3a7872d22ee07648b491e904be185c7e7951d005613fc340847d2a2906ce2a98fe3024a00ec0ec91690886136c39691e904be02bc30b8691002200a490281a302ce0e7c15582830366157c44a88ff0566298451984c1149906ce008887f03661ccc7f593770d09185e4d0803a8aa7001c7e9803a88fb1cb4b4283f9178511562ae81730aa5110e01d8fd3061200ec39683dd0446001c8b481a3050e53cc3b49230885f1d3c1b2823d11fe0abc14391770cc2545a214c4ad09bd06ce097952682374d7c0d98036807710a408d803b067e0a3c8184429827e00ea0a6d169077d04ee4ac814d02750f7e68c8ce10982343208dc03b043204fc08d403b805200ea140c6950ce9049e09391d68273115406d40e3a0ba421205ac5b7091d00ee01d80b5122a45a400340b5936e00ea053c09308a2035a039c4e301a612bc96380d6808f1ac49c8404399ee1734680403b81c645a402380e322d2010c19c831d007601cc3c982230426036c83683d680e74c44214403b81c645a44ce80e322d2001c071842501c60cfc0b9817d05160bf43a98307014e0ce418e82ab22d2010c5cf831f0e361c74193847d26221df41ec8983007601cc1ff84570d9901ce2098bbd22c100ee3a8812507824b1c3558881082610fc22b80731cb201c44b6803b016a04e41a58da081c7038c35691eb130e253454b8213073e0a044cc9201024a24cc64b4281a3d6084c54b894d06121ab43a9868f050e160c4b58135066e05bc140804301ae325c1e693d1258e1e44824428186ca1c4c54287911171038e12f87530c7a038c40b829d07be160c99584430f26010c111821301ae18a414080db1bbe10bc22b866b258e1c546fb444384be0f7c74f861687bf49ac98888d081c718f414180e307be110c113821307a64cac4b5833702de1d544bf811f189d1d569bf86178022257a221c3df0226062c183826304be1d4c1ec81fd0556110c4c98755213a185c3b485a9137e270c36585f08eab137c2578c5901a63722221c3df031a0f643aa812501c618f4995895f003224e21efc0e30fda0ba413182510b06589c4c9811b08260cdc0b989cd05060c1c131825f0ea608ac1b2865527b20aac38989db01ae036c22b83ff23461aaa071d05d060e18f4131825f0ea60f04193875124d64c443be875d0ec6010c38a87170e26035c19d83df02fa505424e87b51042104c22f86af258e49ec23b8b0900e2124c48d8443217a037c0718e18904328bc1ff47b5873e1cbc4a4463d84c60a1c14888170f6a1fb4348858326560f74102821312d60cdc0b793d9023e18f23dac291102e0a1c131825f0ea60f04193875108fa4c441ee8903152e0f5c02180a701ae0f7c31487b51fa2284c209966d08be1abc93d84771f4a124c038891b143e110e6db844306f2208442c4a138c52284c51fcfa7145f468c15586aa943f38cc85e4a138e5e1c54314839f07fe12744a4c45b00e2098483347b58ea60a441ee82871206010c06b862904c60f5c988881704be157c0be833b0e3a260c15587b5082659b48b047b587ae098c314839f040a0ffc22d8071093a51244a490670f6a31ea506c45b0b79273608f8b3b19c2127c5cd400980121a924e1c9bf0d9a00243148fae937f1a943538093079926de147889307ba0f5c7f18b4c933b0ce438b875d000d266619d87170eba046c10982270b0625aa08dc11b07b1049e5088126827336a46d68d9f1b5e04e46d8447388e655624b5cfe312d5260e836843a92ff25fc1a583471d2925fe5a58ef692d326dc4b4496fa3460ffa48ac9152ca5257e131875307820c9c1a08fe306e2207c3ca895f014e3ff482e82a52b860a724b5d589031125a60388e8c8fc345a408f4793902e0f542c1875481cb039416b82f30ffe1e4c3f0958c8f3b396c78a879d1e4d257e6df80df1cb521fe68c8cef1a2e344c43f8ce08c7b33ec59d8b9b0c7a343249cccfb19de2dcc68648c19a16230459c49339476293457f8a3e82370cec08d818292073f7c18d87490ae12346140829c88fb4c44af1877d0ea6240c26d88d11fa2034c25487150e26035c23e83fe816b0de440c881f20521e5496690af01be02d47068de5261e383a48dc795103e0de202fc05d00be0cfa48ac293084a05fc19f4903ac6a240c1489169067e0efca0a4903ac6a0f741eb817d1fc60efa09dc40f02751b4e3698f551e4e1b547a640f99a8e03e247ec71b07fd23de625867918911df640b95950b021094147877c88fb11fc23e911a91a321a49b883dc81f3353c2e680f89183320462681851a05224e0bd929490ff19e430e885a90f74de467643c98e9e15dc0b383c890cb32d42b18cbc8aa305042a8486196b634ec60b48578e661cd465f484d8e6a2132429c7d30eb121362b28fea90730f1436d483389823d923e9c8e70fa5208e31887030a1d0cce411833283bf1304103965d070e1b7cad882db03be407a405c563146d109e200880a829f15cc2798426829305241c5814e904f2fc42b18bee8e971d2c6068565181d20966a286f4902b06d4b2e4551843616d40ea809f059215442be88119cd2286a405c2510c7d05260a48b82900b32ac9f58cb0827704ec19d403fa5022ef401f463f8c7e05a23b9cc5318aa1dcc628413b8e3a04ea400c7272b2d)))) (q (q (ReplayFast.packedGroup 6 0x3fe21f9c38f072a31c203ec5b5027e539410d807c87a716d4abb918b0bb201ac1fa936c827713f49f2405f804e04ec0358091003a00ac02f8a9b0ed226fa1d2cb7b07162e2209dc3a507f2009c09d803500be0f4a1f7c71d11f90e9601a805f0c520e941e9c6a3145a15ba1d2c0272c8e0fbc003805f0c520e940138a9f08b600ec7e985c1093a23a4038944920cd0e96346936280bf017c3da84b926223f4c21d413b81260fd4035410b8f9648ac93888a91b4d017e1d2810b004e0f4c02f813b083200d401983f31126098c01f84cb02d10f4e35785bb2af2466403583ad8c52083e10785d0874b042c013809308a201aa085c7b50216009c3a99245027e1c7438d93f308260ffc5e5809110de50ba19dc0cf0d990ce634e86930c2d0c763c28fad120a181a15ec04d2ad50596314869a8217009c3da813f24821ed401392450e2e4f1425a868d0d9903060408225031501ce66e8b9701822cda028c45b07fd009e3a9802702ca1adc1d680d7118a2d4418e82630f6a0ce415e82e125721e2c01d8717278a1c6c38e83b9014e174403992c726220e9423b8f610802433c06c8051097611548a5833b0ec2062c14a85c11dc2042c68584250e4a0f4c2948967188d0f4e6a683d31a9510962158c8887a7163c9b4433b877229744b488c108fa234c6254165804e098c3da81650673160421241658ea6009c13186b101f223145a8871d0e2e1c6c95c87b5075a035c19c8f61278a00ec1dc84130b820cec3b083a50d46116c1fa845702ca467c14a82d282cb0a5c17f8b4902ca179c0388eed1e623cbc79d8ac51df105960b2880c874b1c6c38e869f22fe1b3219dc6b116a21c6c38e857923ee16f422d896f0d450ce6346941b283a05fc209829b07a63e9c7b886a282173b1c7718e951e3225fc08540f9ac8a0b32013c0f9004e1ed4119c5812bbd009e07c802703b7076c3a980a7126e08cc06b825f0c52224a013c0f903b61d4c01383390b2a15d42c084251fa2097c24e84130076328c01d8a7911e63db43b3882d0e5e00ec61c9067121e12842df86b90e2e0cec09a87130e2a16041d28a3f01ae0ffc22b85310ed226fc1508f6318f9165619c803b004e30e407c81db14f21fb44798f6d0b2a181e64a8d7b199e534c6bc459589420db466693451995128662d934518b90cfe06b850300661922013c339004e1d4c07c803b14f21ed42ba84250ec63f4412886770e2a1c5c39783a50676035c09a86490e46170437790670c3a010a19cc02728361ed2013c03b01f2160401341b3a6221ed207cc7b5104203e4119825f04ce06cc05393c50e261a6a119c33f0672050c38e87170e36216207cc7b5117203e4aef941b1fa61654250825f04ce2f0c04780910056276c11986970c2d16563da80f91fa6506c45c8821082600d43148a3f0c0e1654119c2510f6a577ca0d8821007608cc23ec47d19ea341c2b08ce88c0f1ed407c842489430cfc19c813502861c6c18e89db006d03e645c87b5104200ec2bc80f90c0e097c1338bc301a2034c1d285ef15024c449e284a08c0f15e419f8339024a04d40a1831d126600da07cc7b50af222e4410841300761cb401a8629118603e49888a3f0942165622d850107fd1286128855f046611f60388d071892328c3038b34846729e43ce86fd0dd103e601d83b91172008c3da872d1042230c31480330af2157c53c833f0672049438e871710fe179c07c931104661c946918d96846723e447988751eda08cc9a284a081f3179c01d83b9082629e4988847d01f218bc776447d8b2a1c8c4798f6d11f2229c23e462f8bce18bc07c8f2e88fb18c41ad934508fa216c66e48c38c5200d434d8a0d246122e601d85c0857b19ac3cf802b178506ce133825f0e5a029c35788930e361c4c314833b057a06cc5e148938556458243fc72d10fe024c22d80d690ff2a2c02248598e5a029c35786a89043051c19d87171fee1ed601d80268dd31ba439190670f3a187408145958e461c0c30e87850b2a241423e46e991863c4c374479d8e461bbc3c280f9120a419c7ec873b0e72315a3c9c71913b62b5a3bec41d02291dce30e86ee8d032e7c10786808ddf1c8c82f46c58d1651ac31186ef0d8a531a3aac0330b56116c02246e1819a0c3a342c639168e101c68f46818e3617445cf466b8f3e16b48388036888713ac4bd40f9888603e2330ca7d15222af42b08aa680130aac004464988b6192231ec79d12261ffa2cbc7390b2d18b64ed88f08c2f18a44df8faf0d99174622891608adf18a43554553a6c21682250cd390ba2359a23ec7731a6255f46964139894204e437044438886040c33c8d428887040c33c862c885f11241ff43d3a2a20ffa01dc03b0aa645a44498fe28077154c7f4803a877f1abc00440e3a902339a01dc0e3044e0efc071803b0aee569a1dfc0e3102e10bc1e980e3007615dc0c58165077d09c62b783f107da09c2217c94501c700ec7e980e28857314c6958b3f032a2a0a1f3c02f083206ca071c00723d2038a0d9c08d08564a2a071c03b000e0c6c0ec8fe322d206cc39680e30d6647ac184898724f605f40b7839f07ce10ba071c007036600a401d874f06361cb40ec914122d2097c7f186af0ed6038c215844311e110ae04980c901a610ac24444438c52035a16fc6af25160f32159cac305be2c6a0d9c03b1fa6) (q (ReplayFast.packedGroup 6 0x97e12f8b328c1f2394475860f0d091a4e39088e50d0a19343de87d28cc31984604468595d6560c5e34333914a0cca340c39b071a2c52330cc290c9a305232ecc07080e304a199c407066519263e087848c7b2bc490c4481811e024c2d140f181e246c4240898e8c5f52a4979433d977a0cf2316c01d178255ea2cdc13d0b3518861188fea8c2f3d741b78d9a8c2313cc2b988ee8c0f16c493345bd9a36534c6424595964e2be22c3c7350e66188442b456f8ea253aa2b1c1670aee06222a7c289031511de0a082192c36152210bc4f50b5611da0a5c4f50b56085c2c3401f8b72007c0a592468a9316e484145458b723762186c30d1d09088611085b51b4910a629e815f020210a20c1c18d2cf2060a08dc11b006e1c74218855c89e3499c2d584c689c317bca9c84bb0de9132e2be853d02be19fc86a44c789e615cc3a7816728b90af60bf82bc80a7059c0c495ff00a6542a250c2972b86060a24ec2270aee12560b3818686af1c841ab44778f5e154a22bc55f2656113e10c95a688373054606944f181d0fee16980f107b902ce0598b64873b23b444f88e510e6159c40a9350867f2bb4ac18bc8863b27945e2431b812e387215ac61307aa08042f8426784ce0e6c1cc8ad484cf2d841ce8aec84bf0e741cd8b64842f463c2a9420f88a6087c2d684770976036452841d9aa860dbc413419988a6087c23b833b095e214206bcf910cb9017e06684e080af035c923805700bd051e39a841a828715cc8ff41358c4658f206bc2b5287902666df80991cb5032e278883c814f101c493402795ae5612004c0090076066401340098012009c2a7926b067e0c6c00440738b76140c22791b329aa536c0e29539123d00260a38073004e47a4004854f0b7a097c1338135014e262c10b407380121abc01391e90a9e04d40a181b313b6083c06b400980123fa40134009804e00243a4854f07f616f2004c54f026a002401391e900e6051c0ec803b14f216f4128825f063a410453380ca82cb3f849ac4073804e01cc2a780270b7a05943a483fba8ea0c6e3a4831b06ca05cc7ef41658e5a009c18d803b001247a453c81470b7a094418e825f0fda12542a786ad098e05941fd8267026a0f3438f872f208226fc35c8456892b27fc5158aa70a922aca18ec7ed00221e143e5831d120a22a49758b470c0d11c6391910a828f051c2a744579a2633ec68287230b9a42aa0d7c8d70f9621dc45486370e0618742878d3e800b37f40d7800480871a94353862908b9002600491e9004d002600480430d16009c1bec74d04fa44ca19fc28722d10c9e1b2817105350a0e2a2835e8087009c6e88043004e16f400480190ea2029a091c39f1ff5029e133825f0076048c7f18135014e085c34d81a3922e005a091c0731fd2099c12f834100760c9c14182871efa11ac7f18135014e085c34d808d122e1984158956702e63b6c31e4043804e01cc6e8804280e70c6c01d920502ce068c09a84ff213e048a021c03b001216f403986b9004e3fa453c873104a20064396833f0e621d4439088f30f963fac7b688a905ba1b945a38042867f1ab43a8849526563faa039c0271fd200ec53c854f026a16f4398826704a2002435680190e4226fc1508feb00e60b72028c50300a1096e0bb835e80e71bbc30e8072842f0f3410780368347076418d803b0e5a48140d1891704f20f3447841fda95217c4584851682af427c7f085a0829b127454240cb806e116c1be4009804e37442658027001200ec13e874d0e5a188c35e831b06c20e7c9ec81fd0abe00643a881d92912245c0a68b57019645dc99581530cea1cc435c86cb1bbe52a412d815708e1053618d814d06c1076e7898fc91609054e676856319f1045e08b81528013009c18d803b0e5a07642de825f0a9e04d400492050c5a245c1e640098a9e04d42de825f04a20cfc01381d91fd2132c2af80190076085c0ed80090ed2128425e88df0c22115c7d785f0894329e439088f9114e12844328fad168e32b42038cb688af237c30885f10976115c820856e801306cc004454f9fc6009a250c7210f0a2414465854f0e1e1654250454f8e4223e44538b4709421a1469e44a18e421e1446592251eca0f145d8939b1755085e3988a790e42085c2a780791ed2278416583a7120a4d140819066867f009c0ec84cb0ea212842de825f1fc604d419f808f0122024c06989db0d2e454c4df433f83b23fa419f932a8bb31d4499545c79f2a0a5a2ded169004d132e0138fe909951656a6986bb288e2de22c7c6fd0ddd14a630e86508a3b12ec23b44cb807629e401384878032549a031c063090d128601d920503463df41dd80d90b8e1b3444b449d8e3255da10bc2170ac6159c648447d8d724b1a22ac6af22f5107620e867e887716c491f827b21a110ae74b845308ed10960cf83cc87e716fc35c897c87a714748fd871529390e961f983a4844b08942ef8c9710490ce601a8164866f15fcaef41b38c5606ca18fd4f726010b1e3c9852084c74e9c24741b3879a0ce404889be827f01fc14b407da2ee3ebca30406b92ee140c2d0405f884a491a013c027248a06cc02f80270e36276c035802304c6591c09f94e5043601f40ed91a9058e01343644263804e06cc38d89db00d6008c38b871d00be16d41e994e5066e098c18f92470d0250f4212c0ab019a) (ReplayFast.packedGroup 6 0x538c91f40d78fc2035a08bc0192a4e157c0ec8167022e030438e930b02d657fc2ef815c81af1c843c28905023e0064a93855f048a0dbc06b82670e9a188c13e8247178a0e9c93f83570b7e1ae433a843b09ee3e1c4e3426781ae047c122836f0b620064a93855f0e4210749338bc517e62ba41678bf0848b1c8408f80192a4e157c06b8047048a091e1388774848b107458e8c61193a0b3c64f41b1994a2f6429694cc81af06c408f8019008e549c2af80d72cb209040ec40d78d620064a93855f04ce0f240b3811701821c7438d816b2bfe276c06b41b183620dbc39080470f0a241408f80192a4e157c122871d104e2f141de93d2848b0064a93855f048e099c08bc167291247e412282791026045c7f0908d0ab6062c03f8fce84cf0764a93424582ce47e484681868363011c08f801903620914a93855f04fa091c38e954302d609261dd94e6848b1c841228b7f014e2e12123c27d29120762122c72111f23f1c1238255048a501c377424797ba029c5f34245825619ec65b41b18e4223e4453801903620dbc57441b196422b9c56884071d3904363118c16809f1c642d040478a86013c02387ce809f011c66d81b10e623fac2af804f008e0434122884d19ea047c8f8877504fa12dc115841d0bd9091602780471a0d06c63a881b1049206c4027804700121c8432488cb1a0e344468784c1284d06c6184804f008e043400495271a0e15945fb8cf506d60c6c624404783621d5c12382fd048a047c13e8297233e011a122c2470ea20914124c69104bd091e0048659048e013c0d8855f021a09242b2826717160b0412a877319b9099e0d882490aca091c2af810d009e099c160c721023e09f411582c1171e107426342c191f2229c12a8e9d0dde10043819235098e2cbc6788071163e31da133c2450e4223e445387851196092412387510d221a9c056826717321fec5cb426784aa1af45a38b368493013c66c872111f2229c0278247166606c42af810d17261c8412a8e9d093e10041749235023e3fbc67e84c718f60b3c6794247848a06c408680090cb200245f68247009e1c843c288cb0abe00245fd94351b36265c08f8849284e1dd40b382e917f210cc1528fef01b509160d8855f04920156384919f060a0c248eb932d024e0a5c02a868b048a22240c442498012196412481b1058215941338309021a013c9f38b8f0dd20c6e7f784f08583013c5c982678e42013c3e588a90ece203c0d8855f021a092418482551d3a1bbc2008705246a0cd409291ff07ae0e7c3124249848e0434356873100121c844c395ab073e4eac5f94247809e00245fa41b18a861a4c0278267071a0e6c59981b1161a0e6c1cc838d1bda23b444f88e31eda23ac3c388e510be1cc41e084df239656a4b2e8849040e24840ee82db202106c6027869304ce0e6c5998ded11da227c0868247036209245984247848e1a4a133cded11ca0024390868504ce37b4476889f11c63db4475878711ca217c39886930012013c1e08721048e0ab426f80470f7a183c04a965d070e212426095a90d82471c23780e90b860bcc1f1844710aa1ff2133c3090d260434004804f23d6261c1cf8901048e1ad4384824907f601540a188b6848f002432c41df8d5a077a106c25526a5077e345824683633f9c90c410d821a077c0d8820c84bf0bf435893b8836300640d8420d80122fda0efc10d009e1d4499b810d03be1a04a9341df821a08340278009184a30b46028af5182237b4a9382c1073904362a1833f009e077c1c4804f03be0cfc39087cb11ae0dac43b83330f0e22a4027820d03be097c17e833f04ce157c3a8887b2656544c0868a3b02ce3fbca1382a519d6036c7b984330991099e2b38407125e2ccc381965e84bf077c004804f0636099c2b3825e8a4f095424f431b867e08341b581df009e0c6c199ccd30ace336218dc721009e1f2c45487510666157c26d932b112a544c0b38255054a02b4596810d06350cce3a884071d3a22520efc33f009e08341e09527071a0e6c5998ded161a23b444f88eb0f0e23941998b45126a24c40ef433f841a00249ce833e841b150c293820d0d02013c3a8820d266e1a4a106c04f0a86149c326820d07130e6c1c4420d809e1d44995855f0a86083437481672a621c3c38491d7233e01540c4470f8ea21c8444a87670f96095440788a91f5a2d1caee8460841b013c3a8820c8c9b013c2a185270d260e341cd8b33161e193458646938a86549a293c00917ee0cfe02780090ea24c7419f8dec836f002400c8731036d0cfe39088e50d260cfa26fc0090fb506de390875911ca0cfc9f5868482a71ae409a404f823e253402784df16ea089c8b4865900321c843988945073e3fac2af8153102e419417481b72449137e113815f0a7a15f425684df03161e640b1877d0be112763e98dec88534d9c29392a88513325c8e7404f844e45a43a78577093a569c40b804f051210a41db81508e03089c2bb849d2b4e100c03f81508dd30c2434595e08d931a0498f46bd84aa025c70f46a781020c1c14f44df81f6137a34dc6592a4d02cea9780b2827300bc09c413b8e5204ea035c5af00d518a627a8754880700cc20145d18c521742036c4f700d91a5e1c587008cf719ec3f2440ba85e102a240c009222107de0e081f6818f26940634479890211e2305c73b0c15))) (q (ReplayFast.packedGroup 6 0x23ac45a873102ce1adc16980a308fa09ac13c86530ca2107c35c92c7006e0594611447d8032539ca44839f170e11f47fd470981de059c004814f0ade062c00c87510d2209f49ec87111f0a190a32dc43301b5053e0c586b701de16dc0a7877523e2499c20784110cb64bb4345928b170d062e004818b0563006449480090ade1cc451b8feb05620cb45f742b180124e5c9a9418b83163ea4077418b81de002400c8751008e094412e8291050e0a4c0c582310ade4d4a0c5c1670ae6539c3ba91f10316062420e92ff20760ac43d2884108621da441b4073aa6a01cc01b40ef81de492c077800900321bfc2a881d90d7b37b435e88e481ab076449493eb01a91af600486bc8dff006400486171bda239435ec723272e1e1206ac9bb01a91a062dc814102c635dc1af44a78e2252f221ac5b50d6a47849188711094d06de35896591bbe04d2077c43505fa1d445ba81b70d6e1af437f80ef0b0609f43a683b71fde002409a86811bbe0a5c1118705a5f6060a37fc435036e1af413e874d076e0e7435b82fd1fde2dd42db928b091f1adc09a8ddf0f16123c40446bd8d6e0bf47f787510d22284454b86a981fe325c9e84353a6563fea0dbc43516ea00643a8804704a20d4c99581b726a50d4e02382870ea2099435386910e9a0edc358872b0e9a011c132825d05fa3fbc00c9659026a202456b86b91bbe2d6c11183a106a60e7c152855f1ff51a9e17e8fef14222a5c06d87910e260edc1e644358012006421a869383b212722cac8e50e4608c43c245678012076400c804704a224a42ca85668d0b058c1af908d03151a0613e874d076e0024040807f1bbe0544338449d846212721f3c01d07cd16569998a3d0b2919c60b1818703e60d7a077c091003a00bc046809301de2862324c9290ace28dc999456783b24d4a21ac0090ace1d34345827d048a1adc324857d00da09bc048809301a2034c8a983bb086a005c33a426f8afa01b413783bb211a058c13e93d90316193603f8b8684df09f484594e3064209ba324c0190c2e190e11895268c4b1cac27a879f0cca1e946e7424584fa002400c86250b6215f432180d1106a0eec1224643808e099412e82510012006456b851b080208c47d646258462183e02382510c2e4d4a2b3c7510d22159c0f5860e8c43028c0a2841100c10fae20792c708a225ba191cad707d60c8c0b081372aea213a1f5cad70e5600dc1f5840f258e11448d183ee8c1f002430b858700321882247c5b70ba2103c22882c5091d159e3a886910012159c2efc5b11075159e00c8617008e09442c3875911ca22940f14429934e159c4cd4427884e0dbc6148c1f0c863052213ccc91972190c660430391d61e1c47288a5196e0c0c65c435791622414214433f8d760cfc1e583c326de3f049a2433f8d760d5a199cc1518260c0e5a38427250502de2c3801900f21d64476889f11c63db4475878711ca21cc33080b7060628dc600944f180d0c0e3308bff17ba1bfc181431b8012161c00c80790eb2238c7b688e510e60dbc4028333067e596c197831a866732dc65c83331965174e19688f88b430cb41bd450d8b8a42248e285fe87d3309c60e8c1315ee17141f48b0089a700643ac88e5114a2d1cac58af707222f4a1bdc873114a2d1c319958b0e060e6c197850d16850d5eb2083c506ad0ccea2784d283c72d1c3869352836f002400c81e3036e2c3c197837a83c71ef40f185650f99065e004804704a200640cb804704a2236c99985950e1a0cfc1998f12832f065c3778fad0c3a1974203937280f301e41b7874a884b0244418433387860cca0a6c72b0d5e16ec0a6845309ea537435484250aa512462dd80a10921156e134823f222d150e11f82688a3b147435145398a722f72296c5af299e11e21bdc7311bda3fac93c88e5065a1c0c1bd44df91f2502437744d39bda23ac3c388b511ca2294398861d168e4a0ca1393770d761944327959320aa1e3a232c6af089a119412644c98b764afc0e881332a691196357844d095e119224fc4a926e1121621a8f87096e3992215c6af085511be00d82f310062112223c5bb028215240e784852aa24af2186c13d28f903a635785ed20fa58b2005c407191900061c3965d1092472c10385c30b9603a416d82f320061ff4000800b10aa2b7c22391c6860719844248bfe816f306460780b718050886110830d1ff10b06160897a844b16cc35784d306064f2446f822483d71cac0f543f39ff60fcc48042b98e46095415c43ff89a64e8a1fdc3fd07fd0f8e8e284e4877b4474aa2439d8d16049a089c5c51f7d035e08992fa808f1f84023836f01ae2fda1c4c2792911011e0238ca301af047c8b480d6867f1cd4405433397be0e6c59140d7808e08c43f080d6832f161c18d836f180e302435d8357078a065a18dc721141628245ed8cab195a32bc35d911906ae42ac4e0819704aa174c2ea948e81af011c06b892885830ca437740d7823e45a406b811f0032011c16086172a4d0b0616080d7023e011c1b7801904e21dd48f8841f0b7e1c848328785073e0e9c45894e704d609f43298bd28583035c08f8019008e549c1608616860b2f8c4268bde8583047c02382c123e216fc832839f29ce1dd420f87210f0a22c4135865304fa3292160c04701ae047c00c82718ade549a133c43d0d1619c40f2843a848b) (q (ReplayFast.packedGroup 6 0x559c3298223083e10bc06d411782ce1d3c040828501b60edc32a9599022e1124a944041873e1ccc2928019053a09ac1a886530a52107c25280411afa23c438c959e8313059c152815d1d2e036a0acc87b0e620d6c3c4400b807e02640b380a300fa0bf40368fef024e002c35b83e702b2133c14f80db00fe3a5c9b2815d8e9e100ca2e84fd006d0566005803f0132028c03e82fd0ea2049c7f7825104ca05740ac821907b616ec05282c9099204cc16f842a82b31cc40ac400b807e0264051807d0016492c12f400b80321cc43a882fd1fde1c8c128815d0eb22394452920b0c72197466e87b7001505760b3855f08060a9409182850312115c97d412382ce522432a930b2bfe5474216815c8133028c01f807d0ea2049c17e83c1055a006439183410e624cac2c187591e4e23ac47188ed11ce22d47b6889f0132048c14c8ef304d6074c29482db05ea1ffc40e85d306e1048e04c80a3007e01f409382fd003209443a8873126561d64476889f11c63db447288a5168e074a04cc0a3007e048c35b807d0ea20064398932b0eb223b444f88eb116a2394473858305fa366404c825105320b4c0b4826b034614a435c84830da5068e439872311f216841f44099814600fc091875100321cc403e932b0eb22394452858305fa3fbc1568639080205640d580a523324a0404c808118b1056600c875911ca0dec269412385fa01f43a8932b0032160c793812709b6104c7a68f4106b6068c36a812307b501f617e81271fde13c40ac86b70b6e4a2c00c873105fa01b4234855f0eb22394452807c83a735cc2868d5880fb0bf403684690b6e1cac03e814f05320a7c56b817902fe060429082a708020d641a8859280fb0bf403684690e56094413286330c722b5c30d8401257a05f4aae81370f4a0f541ac835100fa0fea0acc2fd1fde01b400c81d3043215241ed81410b7245b40e7809f073e00540ac95c1177a157c7fc959d0391074e17e8fef09e21cc40938019008e09440d181d30eb223944528b471a29074e02382511b36360430e87d50ddd068e02382510e620bf400c81a30eb22394452920b008e0944084937a834736045828f1304d60e7c877829c80db09e412e8298807f00fc03680a306f901b601f874d04fa0edc051806d0e16539c48b8117901203ba036c6ff00da1544061c1d900321af2036c6ff007e006434980c304fa028c2be806d04de068ca1240ed8776005a061c2450acd026e6ba8b090c0a1c448fc403f807e026c0b385770182030c10d927d01c30a8c6ba85e101b5030e01f809b0c0e08c408b409b807e026c35a80a300320c0437986b90186358c0ec843504d60382061c03f0146026c180846b0b0e006402382510186076432440c3807e177c04dc03f0136161c05180190aa209c204dc03f01361adc2d981d3011a024cabc848d080212f453180ed0185074e04d8587014600640e9827183b237b447288eb114a22d43c381e304a2087653180c30d7614a4231936e83c7298c90580c283a7074c0edc265029d074e01f81978afa01b418c8b8703070974127409b807e011c128825d04ca065c2be85b1013620d428d87150e3a298c0ed80c28137011c128803f00321c8c2be85b115ae146c2008639114e08c447c403f813600fc0c1816b814a16ecaa7816b23f1060e01f809b1f520ac20b5c7111f0903bea44864d0535026e01f8019013600b400e802b005e08c47e7877504e10386061873113a637b204dc09b0032190a04dc03f0ade026c05bc5b724cd026e023825d108216ac03cd1f10eea12dc2b984c725fa07d4a7382852b4d00fe00c8587013600b4048801d00560234070954d136601e405b87590d6e00fc56388eb084e12f4174922281c303844d9809a81c3161c0c1809b0b0e006430b875911ca229406a86b70b6e4a2a06ac0ef008d026e051801902d6078c0e980d5060202942dd845f035601e415687512a9e160c7938e5b1e7203841e282d905e61e6c04d40d582d601e405180190ea237b44728583082603547a041d383c605ac03c858700321d6447288eb114a221c3c380b70d6e0294213821d24261004940863f097a094436f937b241618cc1e58703233202946d18451101204cc0e98cc4843b23ac3c388e5114a0c0c1b78332816f0c6c05b41e382d601e400c849c830701e400c85950eb105ae0b5816d8b7205b20b5c0190c2e12720a7c07f0c4103be12881e2814703bc051814f06021a2c35a857702ce100c060821d0c0e060c02382cd1eee0ffc9e4816b117908762bb821b094e569c146948883071ad40048265050e0a4ca448563094e05420a7c0a316ea1d4434880a301de046e13e857702ce539c7b9816b0775028e0a780a3265a0ed450886b5152e1aa408cd43f008e0994074c2870d4d028e0a780ef0ea21a4413e82fd0e9e059c7f794e729120edcacc87110642059408c86b707ce02749c88169014619ac074811a813b1a441328809023610c4523907d16121e7c10e809d05f504663a886912cb21d4434882fd1fde0594209903105fa3fbc0b2827d29120c8438881672b321d3c1db80090ea2011c132829310124bec08d81830862088c08c954683170a9432d855882cb059c2b9877523e2131c15284330b562f3a0a7c0ef03161c24345800913660c040a7856f01860594132828708f9059630e80191bda) (ReplayFast.packedGroup 6 0x24a0281410e462b8c2008057924e506404c8c30802750447d480090026179ca028d252b16226c0238c3318560e1c6054047a83209542008ef500fa1a42009c1410e46485c571857f08025014a0c8c3317d60bbc1ef92248017004c0058057003a00b40048269027226940238937003a00b40048269134a011c2d980d50abe427406883f1016e11fc55f40d5803a00b40048269134a011c49b801d005a002413489a5008e006429e85bf01a2059c05b963b22b503464d280d10126132a009c1390016015c00e802d001209a406980d10192024c046802f0056024400c875101aa078c2af8a7d0392054402395f5112a106424484e306121ba4009828d02450726004842912a600643a889d1024a07220f1c0570016078a06ac0570016002409c8953003a00b413480d1011a006439183a30a92011c2db84c703c6157c109899f01aa25ca109c56513ee2aac167894283c700244a984868273015c0048a5b140d035e3918b0681ab0954a0c948d018d02ce13e93d880af015c01d800b00ae02cc09c81e3044e084c06a855f03b216cc1ee8047051e035a0ecc2270c26427425681d902ce569c54982a6842f3dcc0c542138016015c059813903c6089c2d480d50abe184c84e85db0bba374c86d84d51526011c06bc0d70e6d08366e9881683c7057c29e80c30afa16c425681bd03b3089c15a85f10456058c2a741d384aa031a0d8c3e3120104e63a8813901aa4c7402b80d50abe002c0598139036217640c381250cb200643a881c9818e095444a418781c2059c3a795f5030e01fc109815d1ee651720d8c55f0ea24cac0c9c74f02ce155c15285e30bca036a09cc00b0186015c05980d502721c8c32c81b10326366a0d8d49316662ebc5bb82cf1751064e2af801904aa3eb40638401024a19ec28f85230e2a1da454b8d8104fa04d41158dde8273157c90b813709ea16ac13d9235042e19fc11582791779035600580b301a903de9fb854281ab006434d40c78e46137a059c057001600643a880b30a8e47d40c9855f073e0ed4060822109aa567473240c18326036c2a385770b6a08648f583d10bb61c5438c85011cca031c24284cd09520af43558f7d055608fcb14829a816702cc02b82190182157c2ec874f02ce03842278187054a01fc1538133055e0ed401b813928b90306005801913da549a059c00b00ae086458c801901ee157c0a08fa901aa549c060854500ca05841aa80b3073e2e9c48040c18016015c58c80f70abe035400c8ded11da227c4728fa907820d0406082cb06e222dc40c8f6f120220bc17383b303ba17fc5fa40f7828211dc23492170062019206ac219028215247d48ae30cd211ec0e485a70bde49a425d8447049901960a08219061a16e40e7806504f208ac7fc40c18732083202bc00901ee002c02b80190e46030456680d50236075c3e581d3115206c20ebc5770449074e1b78bfb067e2fe207bc00b00ae059c00c80e101822b34023825104d24d4c2af81d68183015c0b380c101ab002c02b80c30ade002c00c80d481c30c841c440c18aee030408d821b01c1030e06180b70cde0c8413f948881873ea46e8874f048e011c1d7807880af002406181d300ae07ac07b41d38016015c3a880f70afa11a413c826f0d22068c02b857d08d208fc12183bf00ad068e14c829b01020c3a07bc617001603dc56680190346074c10680190609074e5c0884d1705068e30b800b159a00647f58735154903de02b80f71ac6002c00c81890346185c2c3875911ca22940d841a39ac6185c2c3875911ca01dca66418982821dfc3a6827d0d160794a1283b70c4e150207bcd630c2e002c00c80f70b0e1d6447288a503124d4c5a385e88313094400c80f70b0e1d644758787116a062207bc00b00ae006407b8174831300643a886910b0e08720bac1410efe1d3403e827d08222e1c1c0908a80af002402b41598d1644ca02bc05701850356114952680af002402b800b01aa011c08bc5b10afa0ef491f852309ee1e9411e80fda9c6558c32a40d58b62086c0a084d70a69015e6e8805701aa161c30b800b003208a442940d58c2e002c00c80d501ef0944114935281ab002c02380998b720504345827d05360af41e9407d84fa1d340a093ff14361c747b9857102f20dfc3f4829680af002c00c807d0132015c051c5b90e9a09f41db868101aa0a5c05180f70a26045c2cd817701fa0d7a08bd11d1faa16e40a0874d0e5634ec20b886107ee2eec33a833d061e12ec079840a81ef05048ee818d01fa538a06ac5b90282013415e81d523ba05d47b940a38b7205049ff8a1b0e3a15c4b0a830e80af006400580990b7205043a683af04fa0edc02b4099959a183a03ec751001600642c386910c2e1d6447288a501aa01f412885b90282026403f82bd1022477204cc29f061e3e54b0a407d8eb2239445281e280170024005403f855214b2005c03f16ea002a034c72b0a460b540344041aaa24ffa005c0a3007e0bf47f7800b0e9a09f4af08e9f04ca02040db965909f5002e051803f05fa01b47f78127003201f404c800b0082109414f807f01ee4d940c440f790f6104c330835b02b23d04198817f1cf1010603e812710f6006412881590d6e0f9c68a826504a2059c17e806d1fde006430e8e6d11ca23ac45288b50c6a100408b829d008209ac61183d501ee))))) (q (q (q (ReplayFast.packedGroup 6 0x31c61840418026002c0048041008a025c07087750f4a0fd419c40ab8156345a022c0410016004c0048045012e014e07084f30ae6050c2018052812f2b3439188f31eda1f2c3fa8d0d195233ec5fe8ce116762e6c844809704aa0f1415f40ab8e461f2c4548d7f168d02863918ae308021f2c4548d170c3a2ff4a098b9a808b1cac3a6827d01461a2c0f280450142120401194252b32558c00b40a19a4a179c0048acd0e4623cc7b6874d04fa0edc1a0829b053201fc04082e91a76167caab84b901b6069c06a807d02c6095415c8e871dce43d475740458e9a09f41db868b0e5600242d583af05360a6403f82f90b3d0106009800b00122b3439580a100820044348804500ae1004055874f01c213cc3ba92670c223e441fc8a8a8157136c04cc5e71a4a0f7c7a84045828a002456685ab24ce01141de82692b1648d413c890502e60d7c67d92371a1901162d592670d22004409b814500122b340d1827900ae100491a817f053e0c3c2d38478808304dc0a28009159a1c8c13e80a31a760114692809904a209a401a8321284a422c33b839f00821bba04cc00904fa0264022c5ab0089028626d8013001600245668723014209441de80af02862b8c2f38d250f9622a405580110d2218e47a88e5f168e119c69040ab80122b3439188f31eda1f2c45480aa808f1c8c29081e50cee163c02340ab84fa1d34571814304a21cac118851f0902008c03f80390c6619dc14e94250dc203b201cc72b0c361bf438f80390f524252050c013001600245668723014200443e588d700ae1e1c44f840102862b8c69281e30155015e3918057124e2eda050c00b0026002405085ab01460262055c1031711028e2b9824081431d3413e83b7001203140228099959a1c8c4798f6d1a4a179c26d80d500fa09541ef8eee80fb30ac5f58c2107062f5a022c74d09ea56ac31180451f4e0a02032c7230f9622a41cf84010c62010637e9066806313d42a9401f8b7220ea009c16d0012004c2a4801f00823dac0188243047e019c03240418282007c3bf80130a9202845c3800b06820f041bb881b0f5a50fca088fa9035601042f38d2500ca04140b080b30d22004477a91431d0101060a085b904321cac33484470ed5007e0098009003e01f42a2401f802616e40a08219039e152402681f709420c1c93480408027004c005801f013203cc33b942b001250140a08fa90156349406880a281e719dca158d0c81a309440a0867728561c8c3e5958b11e622a444d888528e23e0c21f80d127fe286c0f2855f00221acc32340d180121de4aa2823f22c102ae0048ae301ee1de40334099803e004c33b942b00160024a028fa9043604e404c8d25014602ac686821d02823ea48ee92bd0abe100439187cb1fba22a406882550c6e187468b40d197d630841e3939a81573ea40c48174814719dca158d04813305043bf821b170e19dca15872b09ea0724430814d0021007e00986772856002c004940502821c8c04c801f04a21f2c47988a928e2002c00480a30cee50ac7d482311a2e18745fe8c8328922002051c141077a57ca04ccfa901a2048a00fc0130cee50ac005801f0012501404c867701fa2b5c03f829b04fa19dc03f829f05d21c8c3e587f502820024008830b0146018404a819d057d028e0a085130d8502660a08fa90b7200248ee95f327e650146928d0d0abe19dc3918fdd040a0af40ea859b015603cc14f401f828216e40058ae309ea570488e8099003e028a04cc1410f66485a00fc18f0282485c2bf8fa90012002c3918099003e0c5464140a38b4a11643168bbc8133050490b857f1f5213d400485b90e46063c00f93f90c3a345c04c80a2803f2fac6108bd70b8a1a5a009c013003e04e206ac0d5171104e600581e91735007e00580130272084c11284f90e3a1c540048229028216e40c88a1b003e09e4a7185712a6a073a118c71d1ee6558c845401f9ed6007c56b4225801208a4128814124de4af2109c21b0426087607e8ad68437050403f84110dad03f613c80fc84273ea4109818903d20024a028141257a100402b421383d23ea4004817503c507a62bf93f308d209e434083bb29c5078e2f38d250d223bd40cec25517f904e60a080131f520024005921715c615fc20083a50272062402b414d9f5213d42dc814d0e2606720e4c16103d1067610f95ad23e61b1c0ce85a7179d05360a08ae308223ea40a641398282485c2bf800b00260e94571840112320504571841109ea05d409c87130d5e47cc229851c827305043bf8b871f520476395871f0c560c8a081cbb5173a04745dc8601079e212202bc7232832249c618401382823ea42dc800900161c8c02b801301a2048c2bf940f27e6506c20084e72896063c114872311e6249c4428bb10206162a091cb89280a03565d98bad27360e9c5bd40d18282485c2bf8b9a80af3ea4004872304a2015ca02807d1a4a1bbc7d686fd0c3a10049ff80471a2d01f60a083bd15c5015e00483bd281d011e38e93d52115004e0a085b90012002c39180130abe148c2008047279a501402b40478282485c00594111f52179c00494051a4a562c02388cb186630ac5f588331815004e7d4800900161c8c00993cd280a01f4692958b120a03446158beb18423f741e3908881a31c8c00493cd280a1f2c4548255168e026468b407da79a) (q (ReplayFast.packedGroup 6 0x1a4457d8055028a00d456b8039247d00d601a825d223a52fc02040558afa16c439185230073100401c4047ab2a15f42d88009023609f421e855115f6011c20e8231247e10ec20080f12aae19dc7d6825102b5014e2be85b12b0a148c27b8809027e105a023c5b10afa10f413e811b0e9a0bfc118843b2aae0a5434281b68047004c005804704de56542be846904f2008c0928009280a004434881a304a20112023c00b0026011caca80090093501404b40478afa046c13e8023028a04dc69d8d63083a011c3a685b10e560124029808102e23dcc21d86750d962c242984053801209f408b8296809309f43a6835f29c605c42408296808f18bc18740238afa561407995950afa16c429184010012501402b958509ee15f42d8852304fa002420b83bd00fe171c0c640138016004c0118047028a014c02491d7024e05f433e80e900a901660928064809301241848fef247623742788105006316ac0184053808e008c005801300a6016404c82fd1fde04dc3a6827d015e123a02cc2fd1fde23741e0807d0c52131c69285e700b2018e26d83df00221a447a84059855a18ec3a6827d036e136c1ef80811b723bf40728f2080a7011c009800b00a62374092872300b202dc06a80090cb203da02cc6af026e051446e872b015e02cc31282b3075a018c69288f3170e043421f8f6d110a422c2738589073e53bc6b240538026011c01188dd0016014c02c406580120a5c05a829c80b3002400886590155014e057805911ba136c1ef807880930c247f780090e9a09f4374868b02ca0edc14e807f04d234ec01a9424808f008c0058013008e1ab40ef852f06123fbc46e805309c2175c082404780462374005834107820ddc40e87ff10362154009872b0092117c2db877f018a011c17e81db1fde2e1c0c1803715ae213c08681a500221a442c291f308a654e42f78493097611147a58f1d15de3d22023c02311ba002c02485b7018a1abc3bf834107820ddc40f8795103240a40098009008e0044348843900ca179c6928e8101da3bd40508dc100fe0a3c142855b1e563c14b1982d71e8a09d2050d2c301be3cac82e8e5e80cb1abc2db84f523e6114c2d38f9710a1011e2db80c50d5e1dfc46e874d04fa188ca128059045604d415986771a4a1b2c6ef8dd3044602041d084a100ca011a024c0230026012417e82ad11ba002c1a083c106ee207c3ca881d0ffe136c1ef80a100221a4473f825f1e464b0c6dd8285233e3bfc72a82d70ad5028617e8fef11ba0d041e08377103e1e543a6827d0c4605940a58d25036e179c73e80dd010245246dc40498046237400984db00160f7c024807900a600443488d250bce3d4203cc34107820ddc40c90290c7609f411584c71a4a179c77e900504e63c3c11682aa8093002c1ef84db06820f041bb881b0f5a141400481bf15c60ef402c80110d22028473f8ef125ee0cbc024813080b31d3413e86230456052a020c1450f4a2e1c13c832680470104011805900f2026605b889900fa13dc1f5407980b2008c0208013001602649e6830100fa051405187750ae613c41f69235019a01e4054815a814718a408240998016004c020802300b21ac444c807d01321dd48f88acf0a39026631488dd020901f609b81450f4a20245c3824e80b3115413e874d02b2004c005804100461c8c02c80c700122bec05786b104fa040c4798f6d11f23f1c692874d026a1b2c0fe86b9026e0514092872b05c208c403e810d10c20c4419a825101f21a7c1f78325053615a40bd817128de080a02cc72b0a3246f2011c0590efe0104011809900a60c049e68013001604742088b870146179c6928183006e2b5c191884f01fa06941ac81ef1dba32a2051c4f50146019a02cc0410046026402993cd0026002c02c8ae3020b1c8c67d8b3b1a0a0b3c641405980122bec35a95c1223a01641e68037177a1a8c31486b91a4a1c8c4798f6d0dc9016602c81e681330c0435a874d04fa1a2c1db82991d3e2024040877f29e5008e02080230efe026408e8411020a2e1c2bf818308d104763bf85b7257a1c7427c8809029e093c16341058016010401185b70efe031404c86910022004c0048afb080210445c381050bce349474087231f5a249c1988c30820b1adc27a820f01471c4c08e40998e561d3413e83b71012053c118810c8047004c01180530012002c46e84db15f6004434880a308022b8c04c40a38e4600e64938d168047041400580c70026002457d874d04fa028c02087230d6204d435c80230462349428f855f21561cec5a78d510aaa330a011c27d0e9a028c02086b1026a1ae431180130016031c0048afb0e4604144798f6d0f9622a469284010462008c20b83ed2aae19dc31886fd2155008e13e874d0d6204d43658623018e008c132807f284a0a5c33b8dcd0c6200e43384105802609f4051810389ea16ac3a686230296055c28b40b3828a1cac2078515170e1e8c05940b584a219dc02240638b6e018c05a40fd82c20a0c4274067a3e6087c03395ad0b4e07ec45e40f78e46004402288f304a23db40f18bb517722eb4a278bb68083115402040f381fa11a2076c01104a20cc40f18b6a81ab16dc44c86af0331015e008805681a31184641404784a2011a063c57f283502be070877508621e9204bc0110155010646e8040808b1c8c3e588a9168e) (ReplayFast.packedGroup 6 0x24005805502ce539ca448f730e22016435b82411f0a1dac2af85ad19de2ff459d8d0509d6142202ccd19073e1d3420080092baa32a45fe8d0d1736540417786e304122cec35785d108ca0434271807f092204f436b40558026002c391932b195234340348cfa80a701947e98079002601940048053056e015402c861d0cf2252c45588a510ee02a40578357234d02be65d8393183102a64a588ab10ee00240549331265d02a68d38511065e2fc202cc00900b101e60328fd300ca01e415b80a90156234c68440ab8e46234c46b8877015613a467b40ab8a16158467b40a98026019415b804680af171430f90888083002446980a900ae157c6e180408153234c6e18fac814319e46844079802601e40508cec8147228c4528f6d1196012635d80488143234c675407d8cf233aa03cc2b700c901a639d85c528a64eba032c00b00ca002453740658016019403488d31a2d01a6009800b19de004c004800b0e461f2c47c88a910ea01a49c68bfc80d3157c120932a80cb002c68c40518e4648ac198810a802f004c004801700a20d6c15b9397004619e439180e30f9623cc3c38f6d16060194203854b193101963fd8cd280c31c8c6698ce30b8a2712028c0170012014415b80531fa6016433c894b114622947b688cb00c22a84650406196060f2ca278c9c80b332941c98bf880ab319429c405380121e02028c01700260adc7e9804d808e01347d680570abe0102026c0090e461f2c47c88d3115221d402680570abe33ac9c68bf8809b1c8c47c88750f9622a446986310e060144675850f06620132028c6310e06142c675404780121c8c3e588f9115221d468a928300ae157c023404990724d1200bc009272e004c00586630826136c1ef872300a2012400b855f021633ba028c69100223cfa00bc00b0026198c20984db07be1c8c479906f002e0ab41a0863b04fa012477d855f0b0608bc292816729ce09cc74c839f0fbe1f8c3ec8fb1103e40340f0837524563edc64740358e461f2c47c88a910ea01444a5803480a330cc9c68d40806b34fc9c68c30802f002c009801700121c8c024805100aa015c01a866306b6008c733861d051a0a1c11487970f961bbc1a4878700a62c0a01ac057001200d202bc6771cce004202ac04900a203840b394e729121954acc930b2a020aacaff8b09159e1aaa028c0090e4601441ad80230c3a19e411480e30f961bbc3c38b0300a62e3c5c6860d1715014e12a82ef17b10146004822900a2399c02b40519fbe1a42026d32f184d012626d84130482506c01cc66326560f7c79e40178026005c13e800b001200e42bc80488073160c01c926a808f33b49c68bfa807309f42af80090e4619dc01a80230c3a08a437788f911e621d47b6803904aa106c0538bec80732e3c5c693b1171500d61148723124e2e5ca0c8bf8802f002c00980170072160c01a926a80831c8c3e588a9021618dc30e8cea8073136c209834102ce0384a7394890af20aac45d866307be3a6477d8ec921ea3c3201ac6770026005c0048acd08261c8c2c1875b0d1a00e40bf87dd030205e41af8365073e22ec02080348073004c2c1868d0cee005c0048acd00720a5c1288fad0ee6008a01cc0130b061d6c3468677002e00e2020c02306b61c8c83140398dc223ec17483b700120eec0d0835f02e605dc01c835b004601043c38b028073002456684130e4600d60028fad124e1e0a00bc0130012005c03f817f010201340c08179061e00d414c926b04d203842c1403586be07340fc9599082600d43a780e1291215e41db803728021a442188050806b0d7c2c1875b076e21aa00bc013002e0a74370824924d6160a00bc00b0026002433b8017052e094401a868d0072008c5a388a900831c8c11487ca807308a47d640358cc650147d6401780261b8414882490b061d6c34680410dc20eec1b0801706420aac44183b7006a1b841dd8ff928d20d7a01ac0130dc20eec1af836102e60c84155803500722e1a020c33b061d00e6187833b110100d620987e900c1008e66e840719d5004e00985b10afa008c013c547037a0762011c013004607ac00980232b2a00240058d6315f615f42d88247006a1ad4180841d00a6009c13e80392cce01542df828d0de61ae43918d5b2155009e180804100da0a7403f8047004d014e26882370de901061808041008e561427c805280831a2caca8d630602002457d829704ba099402c8026806b004c0118d630afa56542d8800900161c8c01a82790082019438a84f909ee2b5c3d2807f00d20a7c1748bfd19c22cec2938b9a80cb002c0098023008200d413e8279048e15f46b185b12b2a002457d87232b0a48fc13d813708020ef45de806502f6184c2df8d5b21561ae40734065ab2a002402a829f05d20c2c6a284d105da2b945fe8b3b1736345cae582550c3a519a020c03504fa010202ac163042900e62f88ea501b500d6123857d001200d40238055247e00e41de829a80ab15f42d884f50caa058c0b794ae807300e4020cd630081011e1238d630afa16c40bd81710c2618641af820109a210742f84041801219dcaca8afb015500e62be85b10e9a099a01ad5950012358c57d857d0b62561429184f7077a105c03f829b0cee1a2c05540238026008c01a81db032d00d600580130046011caca857d0b62002439185510022))) (q (ReplayFast.packedGroup 6 0x36a02dc27d04561d34113805b00ca1abc03d81350be21c1c6ef4065844e09f4115874d076e01940d0807104190196113903700f6374a02dc74d04fa5654113805b00ca01ee31186cb0cea04d425b84ab11c101c62d485db277a21b2032c22b1ba6224414b405b8cc6246202acb750bd60304110405197fa33ec68b8d5b09d202ca026c04d00ca0c0435a801700b6565400580510cee1be437984d109b21ae402a8577013501563918ca919065124535405180ca005caca8013001601c40eb8663002e002c009805b00a25654004805480e3002c0098017009a016c03280512b2a1ad4004872319522ff46418d1719f651241d383150c3a029c2748ce111b20ffc48289d680cb016c00b95950151018635d890e80ab1c8c49380551861016e3a6827d002e046caca80130012002c391805100b619dc6418ca917fa33ec1d383150e7613a448783171efd016e0058013002e0134028959504fa046c3a680090e4632a45fe8c8319f60e9c39d8055121e198c35c86b7026901563918fad11f20cc445388751045013600b95950012002c5fe800b0026005c02686c500a2565402a83c91906345c68283150e72110a02acc8319f6345ca24831509d225ea028d59519dd013600b95950012002c5fe800b002e565400480970016005caca811b19f6002c00b804d2b2a320c0058013002e565408d873b04fa1d343918ca917360e9c31180510cee2444336405180a21abc331941880a30e9c0a98022809b565468c40239282511a00bc0170046011602293cd009a002402891c924960e7c3ed831d065a0e341cd8f13162d014600489ec808b002c022404d80164c44022c00919060e345fe4035ac322dac1c78bd68047002c00b80130012008c9e6943f06123fbc01a816701c20114062804d152e036c8eb8205152e04a4093932d0d6a1c8c6868d17014e1ce467080ff1d2e4f4497f8d050d72317ca8c8234809b1c8c3b3880f17fa320c5cd8b3b04aa04ac2304045861200241ce86e901ce01fc13440358016004c01193cd002e33bc995834107820ddc40c87b100a9008e0058341002e0f041bb8819108e004c00480230a4a3f4c0b380e100a21a440088cef009a00d42af931d0326061c092804504a2095444a82fd1fde0a7c03f815c806b1c8c47988af002200d42028d1700ca187456d92a8809b002c0264051802e008c0058fd302ce1d3c292834107820ddc40f8795103240a43d8884700260024391863b04fa456c9ec8f7304560e7c0c5855f19de23cc8378bfd190601447db91272606102475a900500f63a246cf84310c99016610c830c809b3f4c68c404785fa09f40b393d90e2256643a783b70456456c0708fd304320c340b4809d09f5008e0058341002e0f041bb88190f62004c004804705fa3fbc03080591fbe492c54b83dd0abe036c102804d00b6008c5998cf317ea13a428440238e4602ac2008023251223d403884bd0b5a112c87f405b9a16013400b8047249647241cf800919f22fec9778b38809b004c00b804700160d041e0837710321ec4030805905fa0f7410291c9073e3f7c2af926b0cee0024026845f00b61c8c67580af124d016e69e8d291a661cfc172404d8026005c005834107820ddc40c87b100c201647ef855f00b6013202cd32b19de01563918054808f002c1a0801707820ddc40c87b100260024030809501a249ac7ef86770abe0394391805911e623e47b68879114e037467b84e9153a1cec2e280472111016668a861d00b22fea068cd0d1a2e346406a8cfa812b0024677926b0cee1c8c04a8c13181e305484d8c0c812b339c675861d012a0354671409580a62e92030c013002e002c1a083c106ee20643d8872326224cac677805591e623e47b6887910ea343467d9089160213a42e2873b008f3ab429b404180aa002c01c93110082008e391835b080e008ca40909b19a90106020804680ab002c01c8fdf0abe002402d805517dd016e1ad806119cd0156005803924d619dc9888723124e50645d1403989b6104c2c18038802f002c0048055002e4f345374055802e015406f93cd00260024005872301d21ad41808ca917fa343402d866302d62cec09587670f92203c9b5809505a60944068405b8016005c9e6805500b6345c39c8d0d00122ff4654801301d20c0435a80df01da05ac59d812b0e461d9c0d787c904a24ed49b540ed8c3a00240058bfd0e46338405387cb0cee22a431b82510652133c9dc897b09d612fc68240e9802e4f3402a805b01be002400587231a2e18745fe8b9b0e7209543b3880f01a21c8c195405b82ce09f434584fb0e16539c03f805b01dd039e3458e9e81bf004c0058017018b4f346774055802e4f3402a4017802e02d60049396802f02d47e9801680b32e64029c2550ddd005e02c8053002e004c00480c501be02dc05080e59a1233cc5fa84e90e7e02ca05bc723016e1f2c479867901aa1e1c7b680491939037e22f8ceb015f338c51c8bef146a02ba062c723018a037a071c89b120a015a06fc01319d9037690580d528c502de65280b719ed0356391909a8197171424540c599f2342c65380b78ac201a205ac059015102ce30e82c0815f19e430e873f0dde012c129832912f613bc06540a980161c8c68c80111952345c03cc7390d761f2c2a6890e80cb1aec4e04059856e09f402980170026) (q (ReplayFast.packedGroup 6 0x1c8c02a8ca700762fec3db8c8080c734440318b3900aa329c01d800117f63134189839b0e7a16047e989a928361d8c01787151a2a19dc5ba8b9904aa035c5a384e9115a33b440793ef0af5018e0008c4d00c6012465340638b02151a030c001189a0ec464040598af2125202ac001189a0126004836917f5011e00083b8805f00bc0048bf0805f00040038c4306d2327463b83b1071a00bca248cf70e4e00e40308cf88073577c34791eb03021b9a018c68f024d00be0048bf10002310c1b5931119f5009e391872717ed006616b92aa802f0e6415c401585a61bb4434401187fa1172002c4af0d990006000800514a900060048011000a00049e687e6802300e4013800123ae4cb40f98055044603fc1444001802e004400085750029005e0008b75004d000601c8005144a00e40028011005e3ea400b81ab0032009c17e83db073e34443a893370e4237b44728001184a1edc649400180620f041568ded1f7e3fec47685c90b961b0444f86031bda23ac3c380010dbe29c45399010805f00e40028a250072001400c87510022009c17e802f0091005e0088039004e00140318a25014a038417e821907b6016402382c909920abc00b4063800a00e400c801101c219bc3a88049a66e1b24a93400189821cc43ac8fbf11ca23ac47685c910be1e1c44f80008073001401c8d12805f3fbc01740399fa600460028011279a1f9c0138b750072001400893cd0092023400c80810e6a15943ac88ed113e238c7b69421269e171484480572b620b9c7df8a23144203ac766834f1099012601c8011004e012402ac119024d01260088027265a0e7c8eb81f300724f3400c80ff239e1ae422a8352807300449e6808e803b1ce42204015800a1f9a008c01100ce009a008c01d000a0d040088015007235bc6aa8ac11a3a35ec4678d3900321cc43ac84e9119a508448088e51f7e13940a382e7093621cc26181dd020e40e201cc01500220074002932b0072006467a8d070062044a00ac0051a22001467a80051a0e009c00a924b00220074024868d2836157c02a40498b8a001400e80310022343c674856100f5005600880150091015639d80050b8a00c430585fd073e227429d887d0eca30f2018c4c119b50056002801100ca009c17e8fdf262201548e44011804e004446e800524961f9a008c00511ba1f9c0028d11004e0bf47f7801d11ba30bc008874d04fa0edc0d0803100e1004617e80050d22004412f806d04ca00542af8d0f012236142df8072802b001400a85e70d22136c37b811100c500567f780310b56590c31484170029018e00885e70dee3dbc03140918dee01ce35d936712121e1c683820719b5019e0028066803b0014013801d00cf2dd4aca87e6803b0014013801d00e6019c3f340738b76029435b82fd04320f6c02c93910592074412e813300e5019e501801d800a007403387e6811b0d9c6ab4081998e35c2033c01d11ba01260028d0719ea328c67492f100910076013801d00ce0bf47f780050d9202343a6827d076e06dc3c5822301021c12046c0112656549c689401d804e019c00e4071800a01c400c8cf50e62341c2b2808c80e3355c5ac8c95059e35a200ec2fd1fde00743a6827d076e123a00ec01d08d2157c0ed8ad70d6e001400880990efe00dc0b0884f034a083cab3839f07e6344a033c2fd000a1d247fb8fdf2622472403280558abe0e7c1ee86c900e1009e0028091144a019c013865f01c201540498700804f00140488067004e0b742fd8486812716c4420409180ce565404740278b6215f4013406780ce00146834067800a019c5fb8731172a0e6400c92d519d2030c4268cf480cf019c047c0051a2500be01784c6811b1bdc0d8402f8e5616ac017926680ff1c943938bee80f717f44a3936680cf3f4c002806711ba341c002806519d233d40208ca280cf4c449e6800524d601ec145807f073e3f7c3a48ff700ca17ec4798f6d00ce3f4c2af803519e901fe7ef825b07b101ee0028fdf0e9217ec7fb80651fa6157c1eb83dd073e01c610288f31eda019c9d78cf480cf35bc9a28d6c80cb1c943938c1080b71c8c4794051865a23ca026c12b03a5012657f83c7127901062b08040808b00d41978b72808301a41e18ad8806b171439d93af15e2419a017c4f30cca2102016c26309b500ae5a3852906620dca00ec3210305004e35780170026019a00bc6af0856004ead6819f0365002e4658905009100160028045016a0016002898b01260234015801d005a023c004800b0026005caca89a516ea089c4d789ff129e260413481ad062a04940a881150a560cd429e8ab30e06201c2df819528a1005e002801301a60324049808d005e00740488017279a3f4c3a48ff709c61064244804105fa4332009c0132b2a005a009c0171fa6001400b93cd0016004c5308035149a02dc51d403591ba005e002800b14cd004e15b8a66800b002400580172b2a00140098b750069004e0058009002e56545378005802e004c005804d000a016c4a6805080b700242bb85470e0101460058013002e0134002959500160024008805119dd0016002805584fa08ac3a681670aee085a002c74d04fa0edc11582272b2a016c33b8065019e001426685b30c2a12ec2b640058cee089c5ba80090826198c02a81a1167602b400292fb0a7e0542032cdd32aa6) (ReplayFast.packedGroup 6 0x22475c82c3078a3af202fd22700be54ea03cc0870112282c4f191cb23a221744c6906f1fd246ec4da406b80c6027c3948ab90b5e01e450e8083010e022463d838b241a20b448694d314b2116c311807b00d6140c2df8c170f72273a03dc08701120aa46c5876680f32874043808b1b1e168c2df869718f501c64f5807114d901ce043808b0112289c4fd8aaf00e3212c906406d810e0224837806d142e48344fa406d910a021c045858c802306a47c887290e8e4a942ae801101b21672033c0011ec1018e0e38729237901867118e610c96392201ac0090069014e4aa80418e7a53c2014c02914ca00ee2c08052806b06e4a6b4029806a292c01d89fd0116021c01a8a4b00762ac40148a8f2372223c416896100c500a601a8a4b007600a44d68ab1010e022c2c6888f105a25844fe403b948601047e980530afe00ec443889b0abe021c31e90928077021c04591b91ebe29ea01ac061149600ec394803500ce46d4495403580a6157c0dc95ab132a1c9c1cd806d1fa600d453d406d810e021409586830f8621d4580804080d3021432086451c961a7c4334067807606e2032c00113bd01860308063807626b2030c087011247444fe405580022472016c0a5005a4a02026c3990099014e3b1868f0015014633c8048809b1874029404b872a0aea022c6cf001500fe0048bf700023124005836906d6328c0268d1280570654b2b920c80471d0435d83a90045009e1c58767105a1a5c339920d0b9e08ec20a4025a88a1b6200ec02b007e32cc988801d174200c40128d2e803b000400e838f191100766298045181e012c39380511a6600740138d2e805734d40008c5306d600aa028c03f19660024607800118a6012c026d3110071012e1b58d34808b00fc01d8cb2807f000462983690057002460740259a6234cc0158025174100ae3918009181e0e64013c2551f55009669886bb0e461ce400491c9181e0e7c487838d191100769888d3080371ac4169910f013e00fa005c00b000f0004003400ba622002c00e8025009200ec0008bbf17f21d0433b875107822fdc01386bb00c2228c464894b24161b6c02582e91fa640c41bc802f15d2206c41f881717ea081ca2780cb00c6006c4838b73036a22cc0159238803b0074020cfd3005d0076988804900160094393805506260114020804d004a19dc02485810afe339c274801d1a0d01362c08d088083157c02a87270be601342bf8d0f008233aa026c3c10abe19dc028804d0afe33a2026c6bb289e24243c382071216227c483887d120a21cc02885c50e860c4c39384e91602469c03285370bfe01ec096812b07ca0554075840d04161f44421404580920134005802500aa1c9c01d8067008a33aca08810915c231fa022c5f30e4e0112033c025009a17cc005804900aa1c9c33b806700d233a4022c561008901a6024872728222cd41cd909a80cf0f04028c61d0e860c4c39385c5289e1aec03080cb00ca57c448388a3119213a426084c51166252c90586db0a52095412b826d08dd01360058049004a01543a18525009a002c0128677000201240288d090d76019a028d4111fa21c5411385b1247e057c29e84ad063e0a5407d82b503e219fa026c049001601346738b7500a1013600580250cee01a46848b750a8e2e5c0978b37009a343a034c0490016009402a87430d76002c01286770092019e39380690ee20e7c1eb82e90db6232c3c2839b07b2089c03340698e4e241448487850f0e0e6c36d82e9102e0f74033c2191665015633b8001137226f4625806700aa3122033d367289e16fc2e68c47188a089c2c0823880ab1aec30e873f0e4e24144838909114a22cc3c3920b2552194436d832904a6095c210801911b21dec3ef402580161d743a3802f0e5e1d8c2af896300760004024942d16a601fc0128bbf17f22fbc5fa86bb09d21714a2794ab120a0d1446c861d17ed01460008ce919d601f46208b8d00c209545794025801600eca16807f16a61d743a3802f0ec6157c4b1804900a233a46758ce7004a0cb401a4051807650b403f8b530eba1d1c01787630abe258c022c041008a341a020c4e90002011462380a11a120c4c00ec61d00c9002e0248009003a0144020800b19464874017939700a2000461d8b5319421cf45008a050e4e171402a8c9b0ac213a4855906725123f9428486bf0d824fa202acb531942031c06a8ca48017007400083691892000400e836900a201045a98c4707261c9c02a8c4b11ee562c005405180023c6c0008c3b06d632a2020c677003a1c9c000804118761a346518ca500c2228c028920a80c31aec39e8f6d115e01849a240658d761cf445f87ab120e0d1c9a240638e7a23e448788b300c30d1c29440418cee1c9c000839306d21a3403c8c4a803b00045ec8991132a2efc1b68bfd07521cf45fb8027008219dc3468bf90d764a9c30e8f130b2e028c9418023120e2424486801d009622cc3c38343069608bc136825925521b6c45f87d707c2125c1e782f1108e22843bb84230baa043c0f6404180022efc1b68bfd07522d4c5fa80610afe15e40208bee80c33e749eb8bf9005e1aec30e86791e2617141b1801d04a2118a020c041005d01567ce89dd0abe01a40174049800201546268bfb009200ec653405580aa346400089f080ab01840318d0b1fa600bc84489051a22)))) (q (q (ReplayFast.packedGroup 6 0x1a342ce9393002628c200fc0110d42001434f8f7d00060214007801f0d1229645678060803f00140214011800a000c008802d003e00f4b1a87290b3a013c3a295d4809f1674350909f0d3e1ca426d821f03522eec38f87470eda56ec048403d8d32001401e9343272500f6a069458803f1a6434f8033005a00443508699000a000c394801b007a0aac370824b0b3a1c7c3a38745003e1aec52c403d800a006c84f8729010a013c02e85f900be1b5401e8e1080bf006c2bc801e80bb021402785f51c6a390c36a807c809f02143b68e40805b1a64016800280231a6400187292a42000c0088085000a003434c869f00ba013c70d405d8d3e02142fb85791cb9010e26d9635043e4e4a008c085000a003400886990d3e00dc6c38043097a017400f868914b256ec034868f1cc501762e289710dba2852027c1c32235010e34f8729010a395c2fc8e1b007b070c3b540378d3200b63949520803f171455140118d3e3df471281c1001e3b5c2fc8f008007004434f8011000a021c04280890d32000c7038d911daa00540078ecf00661fa475f86d500e6289c4fd85af247a53c439d8aa28007004434c80051efa021c042801f00060aac0808021061e1a243478a59005a37d470586411c1100b623a9220800706ac0438085005a003c6fc8df1039a000c6c18e050bee0052001c0030176021c042817f1b3a0f3c03a400f8952003a016c729010e021424f8689039629645678df51c16192c6ff401f80221a640028729010e021400f8e0300661fa475e802d03963aa2016c08700020f3c1dc89b513c60ec47624015800a005200fc0110d421a640028f7d003e2ad43918014803f007c01680338d1e1bc200fc01f0b5e16ec031402d80e617142d7923d1545007e2fa84c1005a007c50585c3043e285a016c965043e170c4ba401f810a022402587f10fe63db4036897d08b248f422d868701c616f200dc087010a02240164011810e02243758ebb0022007c00d8eb8805b287463d8979157248348ed804a803702240438d8b000a1ca400a80090035007e913847509521ab402186a50b5e013a00dc6eb010e02242fc8ea10372072a00ac087011228740a48c7b0f1a4832008c08701123aec25a86b90dd60014394808701121a540e58ea1001a17e475c800f88ea03d426e400d810e02140448a1d18f625e4992920d0e7220a452c87f50d12012c55c4005803e006c00887ef010a022c0448e2b000a38fca808656800b022c0088085003600140168e50800b001400f8071003600443f781a900ce022c0428e4f213e38fc00687470ebe003c2ae84ff1ff2552ca2c8e171c9a17e4013400f8a4a022c04287ef035237ac0448e2b001e1a7421b813b0af24c2a007c0b1017e022c042863b0cce0b8c710400d8036021404580110fde427c71f8071035237ac0338e4f00f214cc72391a3010a022c007800d017602f431d86671c420d348b98276800b007c0458011010a006c03887ef035237ac0338e4f0b761adca06848d2332553c71f80331ca2001400a807925ae14cc72340158e8a18ec04580851bd61ca405880bf0a4a1d7c1718e210cce4a9463180148067006c0458085002216ecaa78e3f005b019c03f401f80e2006c0088067010a022c0448e2b0fde03647fc8121177606a46f58e4f0e52427c71f801f09721a74723871f0a661d1c03c401f81160214040401180ce01c400d8729010a007c06c84b509620eec019802d03522eec2ce844d0d421c7c00887490e8a024452c8f610126018200fc06700e2006c00f86eb010a0224041909f1c4e00f41688ac71b9a066c01b403d8112021437581a91bce38b47c8801110ce14cc03c403788a22022019c01b0dd6427c00d80670119007e03380710036021434f801f0e8e1d243a283b914b256ec7b0802d00c206a4019401f80e21a7c394801f077600b45dd859d0fd500b6033801b010e02149d4401f8d3e007c0168211007900b62dd940d258e231c35880cd0036020c0f7819b257e00dc02e802c8067024c048401f80ce01c400d8f9108ba00cc04781a92a6a0044048801f00f6287200fc06d10e2018c039801f00be290a049c079010a1db472585331bdd02460428e451c7a37a42998a990b862a52047c0670036021c0428e071c161db40238dfa80cf01c400d8087010a3e9403380cd01b207ec0fa81ff0fde00f40e681d11be2378c7c88dff0bce1494406817f08e636741ae8e0280cf01c400d8067096617b2033cfa50e521fbc5dd85990e3e17b4042808b011238ac25d84b70c46019c52c408d810a02247188e2d0eda389a040ce5100ff1db4727407d944e0e9c4fd407b874e31ea03cca15074e27ca033d1a100ce3882038c72929bd01ae8dc84072435006e00d86b526861824013806d10e2017c50b89f514fe0e2c39288f280bf021c045858d0b86223c446882d1216017c4f18a0f12c21ee4275898d139226d202fc08701161634447882d011248344f34027810e022c0448a1d155231ec00e93832419006e05282ad016202e405d80bd010e022c044801b00be018c50e8aa918f64834013882b0df6474a031c08701160214044806d10ba471c0388a0a80bf01cc55c401b80c602942d7806b00be01240528087011201e403d807d1d723b1416282c31fc2006a03ec4c1146101ee052807b09820e9c4f5407b810e) (q (ReplayFast.packedGroup 5 0x222c43191bd0b62003c5119211141d003e043808b0b22223448585cd09da0224015915d001d007e3588a650052007c9c28a0a803f021c044801f111e20b490686b114ca4e144f5401f810e022c8dc86b114ca1ca48de93850b6229a2008ca650052283c3af8a148007000c4468010800729940098003127e021c04591b90b2224d43af893a802320ac00840058026000c014801f124a24fc0028054803f00a400f8391072e278a00fc013003e021c045802123861efc442858d13460da400089ca8043004c01480870116263450b87271f02163200fc0130052021c0458085003e285c2c6888f0f9206ec0928fe3136a06144f1401f8052004c8e1806d0f7d004e0148003002624943588a650e5256ac0378a0f1416278c1c88a230037022c042846c8027021c0448013002a470c3df906f241a1f241cb89f90e461d9a00ac0031255004e3588a650052004c9df8a1c80271ac453280030026248c63d83970b5247dc4c48727010e021446b93230f8e27bc0dd81252465004e04380890716483483780130e4e23ca009c08701124834837838b0d62004c2d491f71329004e02d8ab48023000c01480870112248c9068924801f56544d8400d80522812001c00300ca000c006800913590036014800306d228a2001c029006a000a002c3a9010e022c2c690912af9000e0008003000a021c045808507720034007895713620ea47618e3f038e00444fd82ef0fd23c5a008c7292461003e0028003001a0ee404583a71b2a021c044920d105a0e2c3b3400d810e022c4ad89e3143a26d41c783b1210220ac416888d121a16347ec87bb142e16fca7a8a148007001404380030b7e0004006895b13c626d41c7908121461ee2006c0090002000c2df8005010e0224114800d131201044c2400d800a000c2df8001001a021c042808906d2003c4d8838529e220a439787f5278a012c4ec400d810e0224029895680070224008800d0006278c00083b913620ea47854003801a0224008808700061ceca78800101120052001c089001a004400180851c5a07140e08013142a016400ac3b9136a0ec47854013801a022400883a7008e3c2a006c00d14b20044002801328d6006a009c011001a29640098003010a022400086890772389c0e092271db217e4784400d9fa60032009c0130002003a009c3a92151003e4da83a713610036002800f001a021c04485c50e7227cc9928a14801f004400180130382011c3b680891db2364c0078f090bf20052009c08501121db484f8e268023000c01b80050d3e1a64008801f0066006c001909f010a39147308e5300fa130436886d51cbe38dc15586e10042) (ReplayFast.packedGroup 4 0x4200cc009000e577c7e985810abe00bc02b8bf4802b005400c800a803701440264019800e18ec9e68038802b001c5be803f0e461874004822917b21d9c479804d04aa203c0288471279a30ec18987a1066a141c19b8c9a8027187435d87390026122c32784990049004e24b84a32be1003e02286ad009100369888006800b1ce435d86790c3a22a445a920b00321942001c7a70002047c00680050006003c0048950801f000c002800106d22552002c01514ca021c042808900120014007804b0fe21fdc3fc8f6d0f8e23548e18bf50d0600740638a590d764a9ca2389cf0cee50aa007c009132a2994002801306d2003a009c001002a470c3e287f50112021498b836913a9003e55c93cd139d00165328005001e0214044804b0ff223542c08b53283619dc52c80118d76511a007c3692b2a08cc4ec400580020024532898500121604a0d87632bbe296433b80231355000e00280030026003c00e8aa900522874532808718f60e9c849875f1531003e0148505004d000e0018013001e2ab40148013142e0e5c3588a650e5246f49c285b114da006c53f400f94ca000c394808b0112007c0078011004246f42d88a8909d600ac4fc4021872e006c8de85b114710046014808701160214511806b0021003e53287290052021c04580850b22))) (q (ReplayFast.packedGroup 2 0x1e143e588cb120a0da45b693cd0092014400986bb0db64d1417582f1000a0eac8058002801f00fc0088015001e001c03b804d0036241433b80190d721bcc174801705421a9438993c48033001c9e683690e721dbc00c8b53188d006600385c5243a00ba008c01500122d7c03b889b1196241400c804900a2) (q (ReplayFast.packedGroup 1 0x4f147e9826118fe2b8401740038016001c01f87230e72000c004803105ee4f3435c85c1272e243a001c03f001e25740088015078200241148723000e) (ReplayFast.packedGroup 0 0x3803b0002003401f87230006342462580070016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39850 : (runProg 6 (evenMask 217) (s39850,get4 s39850 0) p39850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h54 h63 h64 h76 h84 h87 h93 h94 h100 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39850 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3548,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z751 71),(R (R Z4421 u36 36) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,Z5364,Z1712,Z1712⟩,⟨(R (R Z2478 u46 46) u64 64),Z6926,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3729,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R Z969 u87 87),Z4560,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1963,(R (R (R Z5529 u36 36) u93 93) u100 100),Z1963,Z1963⟩,⟨(R (R Z2689 u20 20) u36 36),Z7170,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z370 71),Z3880,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1221 84),Z4957,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2126 121),(R (R Z5682 u36 36) u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2941 57),Z7626,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z590 76),Z4248,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1469 u61 61),Z5238,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u76 Z2287 76),Z6030,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3586,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z800,(R Z4445 u114 114),Z800,Z800⟩,⟨Z1779,Z5388,Z1779,Z1779⟩,⟨(R u57 Z2522 57),Z6965,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z291,Z3763,Z291,Z291⟩,⟨Z1023,Z4610,Z1023,Z1023⟩,⟨(R u7 Z1993 7),(R (R Z5591 u36 36) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2764 117),Z7295,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4065 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),Z4981,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2187,Z5745,Z2187,Z2187⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7724,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z646 u93 93),Z4282,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1554,Z5270,Z1554,Z1554⟩,⟨(R Z2344 u125 125),Z6761,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z845 65),(R (R Z4482 u36 36) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,(R (R Z5444 u36 36) u100 100),Z1893,Z1893⟩,⟨Z2620,Z7004,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z314 7),Z3821,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1103,(R Z4683 u114 114),Z1103,Z1103⟩,⟨Z2044,Z5622,Z2044,Z2044⟩,⟨(R u63 Z2834 63),Z7362,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u76 Z479 76),Z4092,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1341,(R Z5015 u114 114),Z1341,Z1341⟩,⟨Z2223,Z5786,Z2223,Z2223⟩,⟨(R u57 Z3033 57),Z7813,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z680,Z4328,Z680,Z680⟩,⟨Z1606,Z5322,Z1606,Z1606⟩,⟨Z2402,Z6881,Z2402,Z2402⟩,Z3452⟩⟩,⟨⟨⟨Z87,Z3674,Z87,Z87⟩,⟨Z895,(R (R Z4504 u36 36) u100 100),Z895,Z895⟩,⟨Z1925,(R (R (R Z5509 u36 36) u93 93) u100 100),Z1925,Z1925⟩,⟨Z2655,Z7035,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z337 7),Z3854,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),Z4935,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2080,(R (R Z5661 u36 36) u100 100),Z2080,Z2080⟩,⟨Z2905,Z7456,Z2905,Z2905⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4207 u36 36) u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1389 u92 92),Z5198,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2243,Z5818,Z2243,Z2243⟩,(R Z3121 u92 92)⟩,⟨⟨(R u7 Z716 7),Z4364,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),Z5344,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2434,Z6900,Z2434,Z2434⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3564,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z774,Z4425,Z774,Z774⟩,⟨Z1732,Z5370,Z1732,Z1732⟩,⟨Z2487,Z6930,Z2487,Z2487⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3737,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1002 84),(R Z4567 u114 114),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1972,(R Z5544 u93 93),Z1972,Z1972⟩,⟨Z2697,Z7220,Z2697,Z2697⟩⟩,⟨⟨(R u1 Z392 1),Z3884,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1226 84),(R Z4966 u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2151,(R (R Z5688 u36 36) u100 100),Z2151,Z2151⟩,⟨(R (R u57 Z2948 57) u61 61),Z7655,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4259 u93 93),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1473 u61 61),Z5245,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6133,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3594,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z804,Z4463,Z804,Z804⟩,⟨(R Z1790 u36 36),Z5400,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6975,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z295,Z3780,Z295,Z295⟩,⟨(R u117 Z1056 117),Z4623,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2007 71),(R (R Z5596 u36 36) u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7302,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z458,(R (R Z4074 u36 36) u100 100),Z458,Z458⟩,⟨(R u28 Z1290 28),Z4989,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2196,Z5758,Z2196,Z2196⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7729,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4292 u114 114),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u63 Z1560 63),Z5278,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u126 Z2377 126),Z6780,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z853 65),(R (R Z4486 u36 36) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1898,(R (R (R Z5448 u36 36) u100 100) u114 114),Z1898,Z1898⟩,⟨Z2629,Z7019,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z318 71),Z3826,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1115,Z4702,Z1115,Z1115⟩,⟨(R Z2053 u36 36),Z5635,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2857,Z7372,Z2857,Z2857⟩⟩,⟨⟨Z483,Z4104,Z483,Z483⟩,⟨(R u28 Z1347 28),Z5022,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2230,Z5794,Z2230,Z2230⟩,⟨(R u121 Z3048 121),Z7835,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z689,Z4338,Z689,Z689⟩,⟨Z1614,(R Z5330 u93 93),Z1614,Z1614⟩,⟨(R u63 Z2409 63),Z6887,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3690,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z915 u114 114),Z4515,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5513 u93 93),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2659,Z7059,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z342 7),Z3861,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,(R (R Z4940 u36 36) u100 100),Z1182,Z1182⟩,⟨(R u57 Z2086 57),(R (R (R Z5666 u36 36) u100 100) u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2914,Z7510,Z2914,Z2914⟩⟩,⟨⟨Z535,Z4214,Z535,Z535⟩,⟨(R u28 Z1395 28),Z5203,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5826 u114 114),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4376 u36 36) u93 93) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1674 1),Z5349,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2449,Z6908,Z2449,Z2449⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3574,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z785 76),Z4432,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1756,(R Z5376 u114 114),Z1756,Z1756⟩,⟨(R Z2501 u128 128),Z6935,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3750,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1009 84),Z4584,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1976,(R Z5552 u93 93),Z1976,Z1976⟩,⟨(R (R Z2713 u100 100) u114 114),Z7245,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨Z410,Z3922,Z410,Z410⟩,⟨Z1235,(R Z4970 u93 93),Z1235,Z1235⟩,⟨(R Z2162 u46 46),(R (R (R Z5695 u36 36) u100 100) u114 114),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2953 121),Z7680,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z602,(R (R Z4265 u36 36) u100 100),Z602,Z602⟩,⟨(R u62 Z1510 62),(R (R Z5250 u36 36) u100 100),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2321 u61 61),Z6281,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3609,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),(R (R Z4471 u36 36) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1805,Z5410,Z1805,Z1805⟩,⟨(R Z2581 u54 54),Z6981,(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨(R u7 Z302 7),Z3786,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1078,Z4643,Z1078,Z1078⟩,⟨(R u71 Z2016 71),Z5608,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7323,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R Z466 u12 12),Z4081,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u28 Z1302 28),(R (R Z4994 u36 36) u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2206,Z5769,Z2206,Z2206⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7779,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z657,(R Z4315 u93 93),Z657,Z657⟩,⟨(R u63 Z1566 63),Z5287,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2386 126),Z6815,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z864,(R (R (R Z4490 u36 36) u100 100) u114 114),Z864,Z864⟩,⟨(R u117 Z1903 117),Z5465,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2635,Z7026,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z324 71),Z3830,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1127 u94 94),Z4924,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2064,Z5645,Z2064,Z2064⟩,⟨Z2884,Z7392,Z2884,Z2884⟩⟩,⟨⟨Z491,Z4191,Z491,Z491⟩,⟨Z1378,(R Z5036 u114 114),Z1378,Z1378⟩,⟨Z2235,Z5800,Z2235,Z2235⟩,⟨Z3071,Z7846,Z3071,Z3071⟩⟩,⟨⟨(R Z702 u94 94),Z4344,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1630 u64 64),(R (R Z5334 u93 93) u114 114),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u63 Z2417 63),Z6892,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3472⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3707,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z940 u20 20),(R Z4529 u114 114),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1951,(R Z5519 u93 93),Z1951,Z1951⟩,⟨Z2663,Z7073,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z362 71),Z3868,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1202,Z4944,Z1202,Z1202⟩,⟨(R u57 Z2099 57),(R (R Z5672 u36 36) u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2925 u128 128),Z7559,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u76 Z574 76),Z4219,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 (R (R Z1415 u12 12) u20 20) 28),(R (R (R Z5223 u36 36) u93 93) u100 100),(R u28 (R (R Z1415 u12 12) u20 20) 28),(R u28 (R (R Z1415 u12 12) u20 20) 28)⟩,⟨Z2271,(R Z5841 u114 114),Z2271,Z2271⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z736 71),(R Z4386 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),(R (R Z5354 u36 36) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2453 u127 127),Z6917,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3581,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z796 76),Z4440,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5383,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R Z2506 u128 128),Z6943,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z268,Z3758,Z268,Z268⟩,⟨(R (R u84 Z1018 84) u92 92),Z4595,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u7 Z1986 7),(R (R Z5587 u36 36) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2755 117),Z7267,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4060,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1253 57),(R Z4976 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2180,(R (R Z5705 u36 36) u100 100),Z2180,Z2180⟩,⟨(R u121 Z2961 121),Z7701,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z625,Z4274,Z625,Z625⟩,⟨(R u62 Z1518 62),(R (R Z5255 u36 36) u100 100),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2334,Z6694,Z2334,Z2334⟩,Z3359⟩⟩,⟨⟨⟨Z35,Z3619,Z35,Z35⟩,⟨(R u1 Z827 1),(R (R Z4475 u36 36) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1815 u100 100),(R (R Z5425 u93 93) u114 114),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2586 u54 54),Z6990,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨(R u7 Z307 7),Z3795,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R Z1098 u54 54),Z4663,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u71 Z2022 71),Z5614,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2825,Z7338,Z2825,Z2825⟩⟩,⟨⟨Z472,Z4086,Z472,Z472⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z4999 u36 36) u100 100),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2213,(R Z5776 u114 114),Z2213,Z2213⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7792,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4321 u36 36) u100 100),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5310,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u126 Z2393 126),Z6875,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z885 u20 20),(R (R Z4495 u36 36) u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u117 Z1911 117),Z5479,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2646,Z7031,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z331 71),Z3835,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),Z4930,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2076,(R (R Z5656 u36 36) u100 100),Z2076,Z2076⟩,⟨(R (R Z2899 u54 54) u64 64),Z7425,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4200 u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1385,(R Z5045 u114 114),Z1385,Z1385⟩,⟨Z2239,Z5808,Z2239,Z2239⟩,(R Z3092 u64 64)⟩,⟨⟨(R u7 Z707 7),Z4359,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5340 u36 36) u100 100),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2428,Z6896,Z2428,Z2428⟩,Z3489⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3716,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z945 84),Z4554,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1956,(R (R (R Z5524 u36 36) u93 93) u100 100),Z1956,Z1956⟩,⟨Z2667,Z7150,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z366 71),Z3876,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1207 u20 20),Z4949,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2119 121),(R (R Z5677 u36 36) u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2930 u128 128),Z7602,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u76 Z581 76),Z4227,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 (R (R Z1420 u12 12) u20 20) 28),(R (R Z5229 u93 93) u114 114),(R u28 (R (R Z1420 u12 12) u20 20) 28),(R u28 (R (R Z1420 u12 12) u20 20) 28)⟩,⟨(R u76 Z2278 76),(R Z5855 u114 114),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3318⟩,⟨⟨(R u71 Z745 71),(R (R Z4399 u93 93) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),(R (R Z5358 u36 36) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2463,Z6921,Z2463,Z2463⟩,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3550,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z754,(R (R Z4422 u36 36) u100 100),Z754,Z754⟩,⟨Z1717,Z5366,Z1717,Z1717⟩,⟨(R (R Z2480 u46 46) u64 64),Z6927,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z194,Z3732,Z194,Z194⟩,⟨(R u84 Z997 84),Z4562,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1965,(R (R (R Z5530 u36 36) u93 93) u100 100),Z1965,Z1965⟩,⟨(R (R Z2690 u20 20) u36 36),Z7179,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨Z386,Z3881,Z386,Z386⟩,⟨Z1222,Z4959,Z1222,Z1222⟩,⟨(R u121 Z2128 121),(R (R Z5684 u36 36) u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2945 57),Z7627,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4254,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R Z1470 u61 61),Z5240,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2289 u100 100),Z6037,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3589,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z801 76),(R Z4447 u114 114),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1787 u36 36),Z5390,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6968,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z292,Z3775,Z292,Z292⟩,⟨Z1044,Z4611,Z1044,Z1044⟩,⟨(R u7 Z1995 7),(R (R (R Z5592 u36 36) u100 100) u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7298,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z436,(R Z4067 u93 93),Z436,Z436⟩,⟨(R u121 Z1277 121),Z4982,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2188,Z5753,Z2188,Z2188⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7725,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z647,Z4283,Z647,Z647⟩,⟨Z1555,Z5272,Z1555,Z1555⟩,⟨(R Z2345 u125 125),Z6764,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z847 65),(R (R Z4483 u36 36) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1894 u53 53),(R (R Z5445 u36 36) u100 100),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2621,Z7005,Z2621,Z2621⟩⟩,⟨⟨(R u7 Z315 7),Z3823,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1105,(R Z4684 u114 114),Z1105,Z1105⟩,⟨Z2045,Z5623,Z2045,Z2045⟩,⟨(R Z2848 u53 53),Z7364,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u76 Z480 76),Z4096,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1343 28),Z5016,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2224,(R Z5790 u114 114),Z2224,Z2224⟩,⟨(R u57 Z3034 57),Z7827,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z682,Z4330,Z682,Z682⟩,⟨(R u28 Z1607 28),(R Z5327 u93 93),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R u63 Z2404 63),Z6884,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3454⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3675,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z901 84),(R (R Z4506 u36 36) u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1928,(R Z5510 u93 93),Z1928,Z1928⟩,⟨Z2656,Z7036,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z339 7),Z3858,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),Z4937,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2081 u100 100),(R (R Z5663 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2908,Z7457,Z2908,Z2908⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4208 u36 36) u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1390 u92 92),Z5199,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2245,Z5820,Z2245,Z2245⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R u7 Z719 7),(R Z4371 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z5345,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2438,Z6901,Z2438,Z2438⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3566,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z779 u12 12),Z4427,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1734 u36 36),Z5371,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2489,Z6931,Z2489,Z2489⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3738,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1003 84),(R Z4568 u114 114),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1973,(R (R Z5545 u93 93) u114 114),Z1973,Z1973⟩,⟨(R u84 Z2699 84),Z7223,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u1 Z398 1),Z3885,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1227 84),(R (R (R Z4967 u36 36) u93 93) u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2157 u46 46),(R (R Z5690 u36 36) u100 100),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2949 121),Z7657,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z4260 u93 93),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u62 Z1504 62),(R (R Z5247 u36 36) u100 100),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6245,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z808,Z4464,Z808,Z808⟩,⟨Z1791,Z5401,Z1791,Z1791⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6976,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z296,Z3782,Z296,Z296⟩,⟨(R (R Z1070 u87 87) u93 93),Z4624,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u71 Z2010 71),Z5599,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7303,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z459,(R (R Z4075 u36 36) u100 100),Z459,Z459⟩,⟨(R u28 Z1291 28),(R (R Z4991 u36 36) u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2198,Z5761,Z2198,Z2198⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7730,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z652,Z4303,Z652,Z652⟩,⟨(R u63 Z1563 63),Z5280,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u126 Z2380 126),Z6798,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3410⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z854 65),(R (R Z4487 u36 36) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1899,(R (R Z5449 u36 36) u100 100),Z1899,Z1899⟩,⟨Z2632,Z7021,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z319 71),Z3827,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1123 u94 94),Z4724,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2055 u36 36),(R Z5638 u114 114),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u117 Z2863 117),Z7379,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z484,Z4110,Z484,Z484⟩,⟨(R u28 Z1349 28),(R Z5023 u114 114),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2232,(R Z5796 u114 114),Z2232,Z2232⟩,⟨(R u121 Z3058 121),Z7842,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z693,Z4339,Z693,Z693⟩,⟨(R u28 Z1617 28),(R Z5331 u93 93),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R u63 Z2411 63),Z6888,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3467⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3691,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,Z4516,Z917,Z917⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5514 u93 93),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2660,Z7060,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z343 7),Z3862,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1191,Z4941,Z1191,Z1191⟩,⟨(R u57 Z2089 57),(R (R Z5667 u36 36) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2916,Z7520,Z2916,Z2916⟩⟩,⟨⟨Z538,Z4215,Z538,Z538⟩,⟨(R u28 Z1398 28),Z5206,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2266 u12 12) u36 36),Z5830,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z725 7),(R Z4379 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1675 1),Z5350,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2450 u127 127),Z6911,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z790 76),Z4434,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5377,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R Z2503 u128 128),Z6937,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3753,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1012 84),Z4590,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1977,(R (R Z5566 u93 93) u114 114),Z1977,Z1977⟩,⟨(R u117 Z2746 117),Z7258,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z3927 u36 36) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),(R Z4972 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2164,(R (R (R Z5696 u36 36) u100 100) u114 114),Z2164,Z2164⟩,⟨(R u121 Z2955 121),Z7682,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z605,(R (R Z4266 u36 36) u100 100),Z605,Z605⟩,⟨(R u62 Z1513 62),(R (R Z5251 u36 36) u100 100),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2325,Z6457,Z2325,Z2325⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3610,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z819 1),(R (R Z4472 u36 36) u100 100),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1808,Z5415,Z1808,Z1808⟩,⟨(R Z2582 u54 54),Z6987,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R u7 Z304 7),Z3787,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1079,Z4644,Z1079,Z1079⟩,⟨(R u71 Z2018 71),Z5610,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2812 126),Z7328,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u76 Z467 76),Z4082,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1305,(R (R Z4995 u36 36) u100 100),Z1305,Z1305⟩,⟨Z2207,Z5771,Z2207,Z2207⟩,⟨(R u57 Z3020 57),Z7787,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z663,Z4318,Z663,Z663⟩,⟨Z1574,Z5290,Z1574,Z1574⟩,⟨(R u126 Z2388 126),Z6852,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z873,(R (R (R Z4491 u36 36) u100 100) u114 114),Z873,Z873⟩,⟨(R u117 Z1905 117),Z5466,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2637,Z7028,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z326 71),Z3831,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1128 u94 94),(R (R Z4925 u36 36) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2070,(R (R Z5653 u36 36) u100 100),Z2070,Z2070⟩,⟨Z2885,Z7394,Z2885,Z2885⟩⟩,⟨⟨Z493,Z4192,Z493,Z493⟩,⟨Z1379,Z5037,Z1379,Z1379⟩,⟨Z2236,(R Z5802 u114 114),Z2236,Z2236⟩,⟨(R u28 Z3080 28),Z7850,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4346 u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1640,(R Z5335 u93 93),Z1640,Z1640⟩,⟨(R u63 Z2418 63),Z6893,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3473⟩⟩,⟨⟨⟨Z141,Z3708,Z141,Z141⟩,⟨(R Z941 u20 20),(R Z4531 u114 114),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1952,(R (R (R Z5521 u36 36) u93 93) u100 100),Z1952,Z1952⟩,⟨Z2664,Z7074,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z363 71),Z3873,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1203 u20 20),Z4945,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2112 121),(R (R Z5673 u36 36) u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2926 u128 128),Z7562,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u76 Z576 76),Z4220,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 (R Z1416 u20 20) 28),(R Z5225 u93 93),(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨(R u76 Z2272 76),Z5844,(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z739 71),(R Z4387 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),(R (R Z5355 u36 36) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,Z6918,Z2454,Z2454⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3582,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z797 76),Z4441,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1763 u114 114),(R Z5384 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2507,Z6945,Z2507,Z2507⟩⟩,⟨⟨Z271,Z3759,Z271,Z271⟩,⟨(R (R u84 Z1020 84) u92 92),Z4596,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u7 Z1987 7),(R (R Z5588 u36 36) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2757 117),Z7287,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4062,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),(R Z4977 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2183,Z5720,Z2183,Z2183⟩,⟨(R u121 Z2962 121),Z7702,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z626,Z4276,Z626,Z626⟩,⟨(R u62 Z1519 62),(R (R Z5256 u36 36) u100 100),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2336,Z6713,Z2336,Z2336⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z828 1),(R (R Z4476 u36 36) u100 100),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1816 u100 100),(R (R Z5431 u36 36) u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2613,Z7001,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z308 7),Z3799,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1100 u54 54),Z4666,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u71 Z2023 71),Z5618,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 Z2830 63),Z7340,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z476,Z4087,Z476,Z476⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5000 u36 36) u100 100),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2217,(R Z5777 u114 114),Z2217,Z2217⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7795,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4322 u36 36) u100 100),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5313 u93 93),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u126 Z2394 126),Z6876,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3670,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z887 u20 20),(R (R Z4496 u36 36) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u117 Z1914 117),(R Z5494 u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2649,Z7032,Z2649,Z2649⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z3837,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u7 Z1139 7),(R Z4931 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2077 u100 100),(R (R (R Z5657 u36 36) u100 100) u114 114),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7440,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),Z4203,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1386,(R Z5194 u93 93),Z1386,Z1386⟩,⟨Z2240,Z5809,Z2240,Z2240⟩,Z3105⟩,⟨⟨(R u7 Z710 7),Z4360,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5341,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2429,Z6897,Z2429,Z2429⟩,Z3495⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3718,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z947 84),Z4555,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1957,(R (R (R Z5525 u36 36) u93 93) u100 100),Z1957,Z1957⟩,⟨Z2668,Z7158,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z367 71),Z3877,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1208 u20 20),Z4950,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u121 Z2121 121),(R (R Z5678 u36 36) u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2936 57),Z7607,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u76 Z583 76),Z4228,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1448,(R Z5233 u93 93),Z1448,Z1448⟩,⟨Z2280,(R Z5860 u114 114),Z2280,Z2280⟩,Z3319⟩,⟨⟨(R u71 Z746 71),(R Z4411 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),(R (R Z5360 u36 36) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2472,Z6923,Z2472,Z2472⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3551,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z758,(R (R Z4423 u36 36) u100 100),Z758,Z758⟩,⟨Z1720,(R Z5367 u114 114),Z1720,Z1720⟩,⟨Z2482,Z6928,Z2482,Z2482⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3733,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z999 84),Z4564,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1969,(R Z5533 u93 93),Z1969,Z1969⟩,⟨(R (R Z2691 u20 20) u36 36),Z7185,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨Z387,Z3882,Z387,Z387⟩,⟨Z1223,(R Z4960 u114 114),Z1223,Z1223⟩,⟨Z2136,(R (R Z5685 u36 36) u100 100),Z2136,Z2136⟩,⟨(R u57 Z2946 57),Z7630,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z594 76),Z4255,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1471 u61 61),Z5242,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2295,Z6065,Z2295,Z2295⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3591,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z802 76),Z4457,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1788 u36 36),(R Z5397 u114 114),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2547 121),Z6970,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z293,Z3776,Z293,Z293⟩,⟨(R Z1046 u53 53),Z4614,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1996 7),(R (R Z5593 u36 36) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7299,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z440,Z4071,Z440,Z440⟩,⟨(R Z1282 u93 93),Z4986,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2189,Z5754,Z2189,Z2189⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7727,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z649 u93 93),Z4284,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1556,Z5274,Z1556,Z1556⟩,⟨(R Z2346 u125 125),Z6770,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),(R (R Z4484 u36 36) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1895 u53 53),(R (R Z5446 u36 36) u100 100),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2623,Z7006,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z316 7),Z3824,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1108,(R Z4688 u114 114),Z1108,Z1108⟩,⟨Z2050,Z5627,Z2050,Z2050⟩,⟨(R u117 Z2852 117),Z7365,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4100 u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1344 28),Z5018,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2226,Z5791,Z2226,Z2226⟩,⟨(R u121 Z3046 121),Z7830,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z683,Z4332,Z683,Z683⟩,⟨(R u28 Z1611 28),(R (R (R Z5328 u36 36) u93 93) u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u63 Z2407 63),Z6885,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3455⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3677,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z902 84),(R (R Z4507 u36 36) u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1931,(R Z5511 u93 93),Z1931,Z1931⟩,⟨Z2657,Z7053,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z340 7),Z3859,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R Z4938 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2082 u100 100),(R (R Z5664 u36 36) u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2910,Z7458,Z2910,Z2910⟩⟩,⟨⟨(R u76 Z526 76),Z4211,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1391 u92 92),Z5201,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2248,Z5821,Z2248,Z2248⟩,(R u62 Z3190 62)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4374 u36 36) u93 93) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1669 1),(R Z5346 u114 114),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2440,Z6902,Z2440,Z2440⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3568,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z780 u12 12),Z4428,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1735 u36 36),Z5373,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2495,Z6932,Z2495,Z2495⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3739,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1006 84),Z4582,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1974,(R Z5546 u93 93),Z1974,Z1974⟩,⟨(R u84 Z2701 84),Z7224,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u1 Z402 1),Z3886,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1228,(R Z4968 u93 93),Z1228,Z1228⟩,⟨(R Z2159 u46 46),(R (R Z5691 u36 36) u100 100),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2951 121),Z7662,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4263,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u62 Z1507 62),(R (R Z5248 u36 36) u100 100),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6257,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z811,(R (R Z4469 u36 36) u100 100),Z811,Z811⟩,⟨Z1802,(R Z5405 u114 114),Z1802,Z1802⟩,⟨Z2563,Z6979,Z2563,Z2563⟩⟩,⟨⟨Z297,Z3783,Z297,Z297⟩,⟨Z1076,(R Z4627 u114 114),Z1076,Z1076⟩,⟨(R u71 Z2012 71),Z5603,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7304,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z460,(R (R Z4076 u36 36) u100 100),Z460,Z460⟩,⟨(R u28 Z1299 28),(R (R Z4992 u36 36) u100 100),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2200,Z5763,Z2200,Z2200⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7772,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z653,Z4307,Z653,Z653⟩,⟨Z1564,Z5283,Z1564,Z1564⟩,⟨(R u126 Z2382 126),Z6811,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z856 65),(R (R Z4488 u36 36) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1900 117),(R (R Z5451 u36 36) u100 100),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2633,Z7022,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z320 71),Z3828,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1124 u94 94),Z4921,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2058,(R Z5640 u114 114),Z2058,Z2058⟩,⟨(R (R Z2876 u87 87) u127 127),Z7384,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨Z485,Z4112,Z485,Z485⟩,⟨Z1358,Z5024,Z1358,Z1358⟩,⟨Z2233,Z5797,Z2233,Z2233⟩,⟨(R u121 Z3059 121),Z7844,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z699 u94 94),Z4340,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u28 Z1618 28),(R Z5332 u93 93),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R u63 Z2413 63),Z6889,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3694,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,Z4523,Z935,Z935⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5515 u93 93) u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2661,Z7064,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z344 7),Z3863,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1196,Z4942,Z1196,Z1196⟩,⟨(R u57 Z2095 57),(R (R Z5669 u36 36) u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2920,Z7536,Z2920,Z2920⟩⟩,⟨⟨Z545,Z4216,Z545,Z545⟩,⟨(R u28 Z1401 28),(R (R Z5210 u36 36) u100 100),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z5838 u114 114),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,(R u63 Z3231 63)⟩,⟨⟨Z728,(R Z4382 u93 93),Z728,Z728⟩,⟨(R u65 Z1689 65),(R (R Z5352 u36 36) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2451 u127 127),Z6914,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3577,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z791 76),Z4435,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1760 u100 100),Z5379,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2504 u128 128),Z6938,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z247,Z3754,Z247,Z247⟩,⟨(R u84 Z1015 84),Z4591,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u7 Z1981 7),(R (R Z5575 u93 93) u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2748 117),Z7261,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4056,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),(R (R Z4973 u93 93) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2171,(R (R Z5699 u36 36) u100 100),Z2171,Z2171⟩,⟨(R u121 Z2956 121),Z7683,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z609,(R (R Z4267 u36 36) u100 100),Z609,Z609⟩,⟨(R u62 Z1515 62),(R (R (R Z5252 u36 36) u100 100) u114 114),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2330,Z6577,Z2330,Z2330⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3611,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),(R (R Z4473 u36 36) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1813 u100 100),(R Z5418 u93 93),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2584,Z6988,Z2584,Z2584⟩⟩,⟨⟨(R u7 Z305 7),Z3789,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1082,(R Z4651 u114 114),Z1082,Z1082⟩,⟨(R u71 Z2019 71),(R Z5611 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2813 126),Z7330,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u76 Z469 76),Z4083,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1313,(R (R (R Z4996 u36 36) u100 100) u114 114),Z1313,Z1313⟩,⟨Z2210,Z5772,Z2210,Z2210⟩,⟨(R u57 Z3021 57),Z7788,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z664,Z4319,Z664,Z664⟩,⟨Z1585,Z5296,Z1585,Z1585⟩,⟨(R u126 Z2390 126),Z6866,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3663,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z882,(R (R (R Z4492 u36 36) u100 100) u114 114),Z882,Z882⟩,⟨Z1908,Z5468,Z1908,Z1908⟩,⟨Z2644,Z7029,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z327 71),Z3832,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),Z4927,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2071,(R (R Z5654 u36 36) u100 100),Z2071,Z2071⟩,⟨Z2888,Z7396,Z2888,Z2888⟩⟩,⟨⟨Z512,Z4195,Z512,Z512⟩,⟨Z1381,(R Z5042 u114 114),Z1381,Z1381⟩,⟨Z2237,(R Z5804 u114 114),Z2237,Z2237⟩,⟨(R u28 Z3081 28),Z7851,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4347 u114 114),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5337 u93 93),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u63 Z2420 63),Z6894,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3475⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3710,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z942 u20 20),(R Z4532 u114 114),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1954,(R (R (R Z5522 u36 36) u93 93) u100 100),Z1954,Z1954⟩,⟨Z2665,Z7139,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z364 71),Z3874,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1204 u20 20),(R Z4946 u114 114),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u121 Z2115 121),(R (R (R Z5674 u36 36) u100 100) u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2928 u128 128),Z7564,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u76 Z577 76),Z4223,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u28 (R (R Z1418 u12 12) u20 20) 28),(R Z5226 u93 93),(R u28 (R (R Z1418 u12 12) u20 20) 28),(R u28 (R (R Z1418 u12 12) u20 20) 28)⟩,⟨Z2274,Z5845,Z2274,Z2274⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z740 71),(R Z4391 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),(R (R Z5356 u36 36) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2459,Z6919,Z2459,Z2459⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3583,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z798,Z4443,Z798,Z798⟩,⟨(R (R Z1764 u100 100) u114 114),Z5385,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u57 Z2509 57),Z6954,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z289,Z3760,Z289,Z289⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z4598 u114 114),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u7 Z1990 7),(R (R Z5589 u36 36) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2758 117),Z7291,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4063,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),(R (R Z4979 u36 36) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2185,(R Z5740 u114 114),Z2185,Z2185⟩,⟨(R u121 Z2963 121),Z7721,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z629,Z4278,Z629,Z629⟩,⟨(R u62 Z1520 62),Z5266,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2339,Z6715,Z2339,Z2339⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),(R (R Z4478 u36 36) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1817,(R Z5437 u114 114),Z1817,Z1817⟩,⟨Z2616,Z7002,Z2616,Z2616⟩⟩,⟨⟨(R u7 Z309 7),Z3800,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1101 u54 54),Z4668,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2030,(R Z5619 u114 114),Z2030,Z2030⟩,⟨Z2832,Z7348,Z2832,Z2832⟩⟩,⟨⟨(R u76 Z477 76),Z4088,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1339 u94 94),Z5012,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2220,Z5780,Z2220,Z2220⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7808,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4323 u36 36) u100 100),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5314,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2396,Z6878,Z2396,Z2396⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3671,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z891 84),(R (R Z4502 u36 36) u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1919,(R Z5496 u114 114),Z1919,Z1919⟩,⟨Z2651,Z7033,Z2651,Z2651⟩⟩,⟨⟨Z334,Z3839,Z334,Z334⟩,⟨(R u7 Z1141 7),Z4932,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2078 u100 100),(R (R Z5658 u36 36) u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7441,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4205 u36 36) u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1387,Z5195,Z1387,Z1387⟩,⟨Z2241,Z5814,Z2241,Z2241⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨(R u7 Z713 7),Z4362,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5342,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2431,Z6898,Z2431,Z2431⟩,Z3498⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3719,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z952 84),Z4556,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1961,(R (R (R (R Z5526 u36 36) u93 93) u100 100) u114 114),Z1961,Z1961⟩,⟨Z2671,Z7164,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z368 71),Z3878,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1219 84),(R (R Z4954 u36 36) u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2123 121),(R (R Z5680 u36 36) u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2939 57),Z7624,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4230 u114 114),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1449,(R (R Z5235 u36 36) u100 100),Z1449,Z1449⟩,⟨(R u76 Z2281 76),Z6022,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3321⟩,⟨⟨(R u71 Z748 71),(R Z4415 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),(R (R Z5361 u36 36) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6924,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3563,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z768,(R (R Z4424 u36 36) u100 100),Z768,Z768⟩,⟨Z1729,Z5368,Z1729,Z1729⟩,⟨Z2485,Z6929,Z2485,Z2485⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3735,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1000 84),(R Z4566 u114 114),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1971,(R Z5542 u93 93),Z1971,Z1971⟩,⟨(R (R Z2692 u20 20) u36 36),Z7212,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z389 1),Z3883,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1225 84),Z4961,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2145,(R (R (R Z5687 u36 36) u100 100) u114 114),Z2145,Z2145⟩,⟨(R u57 Z2947 57),Z7641,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4256,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R Z1472 u61 61),Z5244,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2310,Z6097,Z2310,Z2310⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3593,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z803 76),Z4459,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1789 u36 36),Z5398,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2548 121),Z6973,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z294,Z3778,Z294,Z294⟩,⟨(R Z1049 u53 53),Z4616,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1997 7),(R (R Z5595 u36 36) u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7301,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z447,Z4072,Z447,Z447⟩,⟨Z1288,Z4988,Z1288,Z1288⟩,⟨Z2194,(R Z5755 u114 114),Z2194,Z2194⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7728,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z650 u93 93),Z4288,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u63 Z1557 63),Z5277,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2347 u125 125),Z6775,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z851 65),(R (R Z4485 u36 36) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1897 u53 53),(R (R Z5447 u36 36) u100 100),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2625,Z7016,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z317 7),Z3825,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1114,Z4700,Z1114,Z1114⟩,⟨(R Z2052 u36 36),(R Z5632 u114 114),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u117 Z2854 117),Z7366,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u76 Z482 76),Z4102,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1346 28),Z5021,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2228,Z5793,Z2228,Z2228⟩,⟨(R u121 Z3047 121),Z7831,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z687,Z4334,Z687,Z687⟩,⟨(R u28 Z1612 28),(R Z5329 u93 93),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2408,Z6886,Z2408,Z2408⟩,Z3456⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3689,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z904 84),(R (R Z4508 u36 36) u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1937,(R Z5512 u93 93),Z1937,Z1937⟩,⟨Z2658,Z7054,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z341 7),Z3860,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),Z4939,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,(R (R Z5665 u36 36) u100 100),Z2083,Z2083⟩,⟨Z2911,Z7498,Z2911,Z2911⟩⟩,⟨⟨(R u76 Z529 76),Z4212,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1392 u92 92),(R Z5202 u114 114),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2254,(R Z5825 u114 114),Z2254,Z2254⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4375 u36 36) u93 93) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),Z5347,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2448 u127 127),Z6905,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3570,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z783 u12 12),Z4431,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1743,Z5375,Z1743,Z1743⟩,⟨Z2498,Z6933,Z2498,Z2498⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3741,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1008 84),Z4583,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1975,(R Z5549 u93 93),Z1975,Z1975⟩,⟨(R u84 Z2710 84),Z7235,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u1 Z405 1),Z3914,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1232 u87 87),(R Z4969 u93 93),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R Z2161 u46 46),(R (R (R Z5693 u36 36) u100 100) u114 114),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2952 121),Z7679,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z599,Z4264,Z599,Z599⟩,⟨(R u62 Z1509 62),(R (R Z5249 u36 36) u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6269,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3606,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z814 1),(R (R Z4470 u36 36) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1803,(R Z5406 u114 114),Z1803,Z1803⟩,⟨Z2576,Z6980,Z2576,Z2576⟩⟩,⟨⟨Z298,Z3784,Z298,Z298⟩,⟨Z1077,Z4639,Z1077,Z1077⟩,⟨(R u71 Z2013 71),Z5605,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7317,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R Z461 u12 12),Z4080,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1300 28),(R (R Z4993 u36 36) u100 100),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2204,(R Z5768 u114 114),Z2204,Z2204⟩,⟨Z3018,Z7773,Z3018,Z3018⟩⟩,⟨⟨Z654,Z4308,Z654,Z654⟩,⟨Z1565,Z5285,Z1565,Z1565⟩,⟨(R u126 Z2384 126),Z6813,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z859,(R (R (R Z4489 u36 36) u100 100) u114 114),Z859,Z859⟩,⟨Z1902,(R (R Z5452 u36 36) u100 100),Z1902,Z1902⟩,⟨Z2634,Z7024,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z322 71),Z3829,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1126 u94 94),(R Z4923 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2059,(R Z5641 u114 114),Z2059,Z2059⟩,⟨Z2878,Z7389,Z2878,Z2878⟩⟩,⟨⟨Z486,Z4116,Z486,Z486⟩,⟨Z1367,Z5027,Z1367,Z1367⟩,⟨Z2234,Z5799,Z2234,Z2234⟩,⟨(R u121 Z3060 121),Z7845,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z701 u94 94),Z4343,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u28 Z1623 28),(R Z5333 u93 93),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u63 Z2415 63),Z6890,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3471⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3696,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z938 u20 20),Z4528,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5518 u93 93),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2662,Z7068,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z361 71),Z3866,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1197,Z4943,Z1197,Z1197⟩,⟨(R u57 Z2097 57),(R (R Z5670 u36 36) u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2923,Z7558,Z2923,Z2923⟩⟩,⟨⟨(R u76 Z573 76),Z4218,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u28 Z1407 28),(R Z5222 u93 93),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2269,(R Z5840 u114 114),Z2269,Z2269⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z733 71),(R Z4383 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),(R (R Z5353 u36 36) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2452 u127 127),Z6916,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3579,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z795 76),Z4439,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5382,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R Z2505 u128 128),Z6940,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z267,Z3756,Z267,Z267⟩,⟨(R (R u84 Z1017 84) u92 92),Z4594,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u7 Z1984 7),(R Z5579 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2751 117),Z7262,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4058,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),(R Z4974 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2177,(R (R Z5700 u36 36) u100 100),Z2177,Z2177⟩,⟨(R u121 Z2957 121),Z7699,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z615,(R (R Z4268 u36 36) u100 100),Z615,Z615⟩,⟨(R u62 Z1516 62),(R (R Z5253 u36 36) u100 100),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2332,Z6589,Z2332,Z2332⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z825 1),(R (R Z4474 u36 36) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1814 u100 100),(R (R (R Z5419 u36 36) u93 93) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2585 u54 54),Z6989,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u7 Z306 7),Z3793,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1088,(R Z4652 u114 114),Z1088,Z1088⟩,⟨(R u71 Z2021 71),Z5612,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2818 126),Z7334,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4084,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1322,(R (R Z4997 u36 36) u100 100),Z1322,Z1322⟩,⟨Z2212,(R Z5774 u114 114),Z2212,Z2212⟩,⟨(R u57 Z3022 57),Z7791,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z675 u46 46),Z4320,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1600 u87 87) u93 93),Z5305,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u126 Z2391 126),Z6871,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3665,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z884,(R (R Z4494 u36 36) u100 100),Z884,Z884⟩,⟨(R u117 Z1909 117),Z5476,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2645,Z7030,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z329 71),Z3833,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),Z4928,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2072,(R (R Z5655 u36 36) u100 100),Z2072,Z2072⟩,⟨Z2897,Z7422,Z2897,Z2897⟩⟩,⟨⟨(R Z514 u12 12),(R Z4199 u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1384,(R Z5044 u114 114),Z1384,Z1384⟩,⟨Z2238,(R Z5805 u114 114),Z2238,Z2238⟩,⟨(R u28 Z3091 28),Z7852,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z705,(R Z4348 u114 114),Z705,Z705⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5338 u93 93),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2423,Z6895,Z2423,Z2423⟩,Z3488⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3713,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z943,Z4548,Z943,Z943⟩,⟨Z1955,(R (R (R Z5523 u36 36) u93 93) u100 100),Z1955,Z1955⟩,⟨Z2666,Z7141,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z365 71),Z3875,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1205 u20 20),Z4947,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2117 121),(R (R Z5675 u36 36) u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2929 u128 128),Z7601,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u76 Z579 76),Z4224,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 (R (R Z1419 u12 12) u20 20) 28),(R Z5228 u93 93),(R u28 (R (R Z1419 u12 12) u20 20) 28),(R u28 (R (R Z1419 u12 12) u20 20) 28)⟩,⟨(R u76 Z2275 76),Z5850,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3317⟩,⟨⟨(R u71 Z742 71),(R Z4396 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),(R (R (R Z5357 u36 36) u100 100) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2461,Z6920,Z2461,Z2461⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z799,Z4444,Z799,Z799⟩,⟨Z1765,Z5387,Z1765,Z1765⟩,⟨(R u57 Z2521 57),Z6957,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z290,Z3762,Z290,Z290⟩,⟨(R (R u84 Z1022 84) u92 92),Z4602,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u7 Z1992 7),(R (R Z5590 u36 36) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2761 117),Z7293,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4064,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),Z4980,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2186,Z5744,Z2186,Z2186⟩,⟨(R (R u121 Z2964 121) u125 125),Z7723,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z632,Z4280,Z632,Z632⟩,⟨Z1553,Z5268,Z1553,Z1553⟩,⟨(R Z2342 u125 125),Z6751,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),(R (R Z4480 u36 36) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R (R Z5443 u36 36) u100 100),Z1871,Z1871⟩,⟨Z2619,Z7003,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z310 7),Z3818,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1102 u54 54),(R Z4676 u114 114),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2038,Z5620,Z2038,Z2038⟩,⟨(R u63 Z2833 63),Z7350,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u76 Z478 76),Z4091,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5014,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2222,Z5781,Z2222,Z2222⟩,⟨(R u57 Z3032 57),Z7810,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z679,(R (R Z4324 u36 36) u100 100),Z679,Z679⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5315 u36 36) u100 100),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2401,Z6879,Z2401,Z2401⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z892 84),(R (R Z4503 u36 36) u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1924,Z5501,Z1924,Z1924⟩,⟨Z2652,Z7034,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z335 7),Z3841,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),Z4934,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2079 u100 100),(R (R Z5660 u36 36) u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7453,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z519,(R (R Z4206 u36 36) u100 100),Z519,Z519⟩,⟨(R Z1388 u92 92),(R (R Z5196 u36 36) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2242,(R Z5817 u114 114),Z2242,Z2242⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨(R u7 Z714 7),Z4363,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z5343,Z1659,Z1659⟩,⟨Z2432,Z6899,Z2432,Z2432⟩,Z3500⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3722,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z958,Z4559,Z958,Z958⟩,⟨Z1962,(R (R (R Z5527 u36 36) u93 93) u100 100),Z1962,Z1962⟩,⟨Z2677,Z7165,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z369 71),Z3879,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1220 84),Z4956,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2125 121),(R (R (R Z5681 u36 36) u100 100) u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2940 57),Z7625,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4232 u114 114),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1461,Z5237,Z1461,Z1461⟩,⟨(R u76 Z2284 76),Z6029,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3322⟩,⟨⟨(R u71 Z749 71),(R Z4416 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,Z5363,Z1706,Z1706⟩,⟨(R (R Z2477 u46 46) u64 64),Z6925,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3547⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39850 ok39850)
