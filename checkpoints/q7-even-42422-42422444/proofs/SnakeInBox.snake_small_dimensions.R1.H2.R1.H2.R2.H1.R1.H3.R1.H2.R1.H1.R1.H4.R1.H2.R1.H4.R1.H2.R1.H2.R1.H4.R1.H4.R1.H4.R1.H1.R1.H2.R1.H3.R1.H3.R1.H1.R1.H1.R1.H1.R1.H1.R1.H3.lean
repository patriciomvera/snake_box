import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s25537 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408241) (lf 90117) (lf 90117)) (node (lf 123705863954585) (lf 116559775957036) (lf 123705863954585) (lf 123705863954585)) (node (lf 12027736546106338197510) (lf 7453277330577507614758) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 13282160193960349040680)) (node (node (lf 81000834017446539126980612) (lf 1116987273641295883) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 57727112224777) (lf 123157785346106) (lf 57727112224777) (lf 57727112224777)) (lf 12396644407632502292496) (lf 974965)) (node (node (lf 46732801122323) (lf 6641584554839210524696) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452267) (lf 136354743648356) (lf 16040452267) (lf 16040452267)) (lf 66526963769429) (lf 3178761)) (node (node (lf 88520954912905) (lf 9150404801462079504412) (lf 88520954912905) (lf 88520954912905)) (node (lf 94905178115550791936065562) (lf 5682263784414951669772) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1585320401457315872) (lf 3309887))) (node (node (node (lf 1335431) (lf 3441021) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 8633913994989921583156) (lf 11476983971) (lf 11476983971)) (lf 118760544960648) (lf 129207851638955)) (node (node (lf 139275) (lf 1080963973643681803) (lf 139275) (lf 139275)) (node (lf 90068884532267569981440010) (lf 128656551526476) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1728659) (lf 135256306630866)) (node (node (lf 117108525670533) (lf 100065759117336) (lf 117108525670533) (lf 117108525670533)) (node (lf 8855234388183685070992) (lf 1103464381473275916) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 16711885013) (lf 3211543)) (node (node (lf 10671579283) (lf 9150611967044938924060) (lf 10671579283) (lf 10671579283)) (node (lf 11732412989545260630046) (lf 6125012663782550487052) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15369789635) (lf 3440973))) (node (node (node (lf 13221601413) (lf 819738704125280280) (lf 13221601413) (lf 13221601413)) (node (lf 88858040197222780681601030) (lf 8412679166894570913844) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 44535388921869) (lf 1957999)) (node (node (lf 1695879) (lf 1053958868151468043) (lf 1695879) (lf 1695879)) (node (lf 24741897609229) (lf 9150639019429028773972) (lf 24741897609229) (lf 24741897609229)) (lf 52232775720983) (lf 16577781975)) (node (node (lf 84023517546408279781031942) (lf 123155503644696) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691307031) (lf 999880489391865876) (lf 3691307031) (lf 3691307031)) (lf 122060556353690) (lf 3277089)) (node (node (lf 990879889489084556) (lf 98967321215016) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5033730115) (lf 8191120057635816423436) (lf 5033730115) (lf 5033730115)) (lf 134156258156740) (lf 3277145))) (node (node (node (lf 9740061028098951421958) (lf 1080949679992307723) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1384489) (lf 9150639001836842729524) (lf 1384489) (lf 1384489)) (lf 7449747535) (lf 1076488969238724782)) (node (node (lf 11879456909) (lf 15301927012) (lf 11879456909) (lf 11879456909)) (node (lf 3288719403) (lf 9150639020528540401750) (lf 3288719403) (lf 3288719403)) (lf 122609976533143) (lf 2105565)) (node (node (lf 1677910025) (lf 8412490002516081475612) (lf 1677910025) (lf 1677910025)) (node (lf 8120623145) (lf 1103503968992739416) (lf 8120623145) (lf 8120623145)) (lf 12913153249393488019486) (lf 3457325)) (node (node (lf 12819112095) (lf 136350717116456) (lf 12819112095) (lf 12819112095)) (node (lf 15369543875) (lf 765696601867190298) (lf 15369543875) (lf 15369543875)) (lf 131407143297191) (lf 3457383)))) (node (node (node (node (lf 155659) (lf 3473779) (lf 155659) (lf 155659)) (node (lf 123705863905425) (lf 8486529189186280128556) (lf 123705863905425) (lf 123705863905425)) (node (lf 14430036163) (lf 909820590197129258) (lf 14430036163) (lf 14430036163)) (lf 1925227)) (node (node (lf 95118293082253) (lf 954862082686615563) (lf 95118293082253) (lf 95118293082253)) (node (lf 7046766601) (lf 9150639005135377612858) (lf 7046766601) (lf 7046766601)) (lf 1728595) (lf 1007715)) (node (node (lf 46732801187861) (lf 8855193843688383250456) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 136355548954736) (lf 1450033) (lf 1450033)) (lf 12691900407449987498008) (lf 3293449)) (node (node (lf 7969714099905612644488) (lf 8633913981795782049820) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 104466155389082) (lf 6272559594774731063308) (lf 104466155389082) (lf 104466155389082)) (lf 1153045214564942040) (lf 3195205))) (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 8633995059783214399540) (lf 55528894275619) (lf 55528894275619)) (lf 1663051) (lf 1062978719843958954)) (node (node (lf 253963) (lf 1053944574500093963) (lf 253963) (lf 253963)) (node (lf 102816082649251) (lf 9150548947436481200212) (lf 102816082649251) (lf 102816082649251)) (lf 12544308436063486623764) (lf 958517)) (node (node (lf 7822230220957885309074) (lf 7896161310237346398232) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3691421747) (lf 1103486371706159116) (lf 3691421747) (lf 3691421747)) (lf 15101272217) (lf 3326231)) (node (node (lf 1286173) (lf 9150666010240467468316) (lf 1286173) (lf 1286173)) (node (lf 105015844126878) (lf 8781343810401557757964) (lf 105015844126878) (lf 105015844126878)) (lf 15504007331) (lf 3178833))) (node (node (node (lf 188423) (lf 1035911486239457304) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 8412724202890844700724) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1495237412451287052) (lf 110620845065368920025317422)) (node (node (lf 927837191354318982) (lf 14228185172) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11068316684945203691532) (lf 8412724221582542372950) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 52232641372183) (lf 8121032793)) (node (node (lf 118209782161559) (lf 126454038577176) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802505322647) (lf 909811795379175450) (lf 135802505322647) (lf 135802505322647)) (lf 1843421) (lf 3211559)) (node (node (lf 2214846491) (lf 8412679160297501147176) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 909804097522712588) (lf 14161584323) (lf 14161584323)) (lf 61029942616103) (lf 3318163))) (node (node (node (lf 11342585993) (lf 810740300963545128) (lf 11342585993) (lf 11342585993)) (node (lf 57727112241189) (lf 136351522422836) (lf 57727112241189) (lf 57727112241189)) (lf 6375989319) (lf 62129856716849)) (node (node (lf 792721505079361672) (lf 15435874315) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3154468903) (lf 8634103170363527299168) (lf 3154468903) (lf 3154468903)) (lf 8191327264458147414166) (lf 17249018097)) (node (node (lf 2214797333) (lf 6862999529118679597084) (lf 2214797333) (lf 2214797333)) (node (lf 8120606745) (lf 6272523563778688778248) (lf 8120606745) (lf 8120606745)) (lf 15101321423) (lf 3211569)) (node (node (lf 14966579355) (lf 7822230229749414133804) (lf 14966579355) (lf 14966579355)) (node (lf 13758931077) (lf 7305676349792728727578) (lf 13758931077) (lf 13758931077)) (lf 1071983720075411622) (lf 3359083)))) (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (node (lf 1008894837821505680) (lf 128654404042796) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 15503909063) (lf 13355992209000575549482)) (node (node (lf 112710479093893) (lf 1053941277911760948) (lf 112710479093893) (lf 112710479093893)) (node (lf 96768366002312) (lf 9150539935839179931724) (lf 96768366002312) (lf 96768366002312)) (lf 14430150867) (lf 811059)) (node (node (lf 117108525670547) (lf 7822230218754297856024) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318524526761) (lf 1103473177297993736) (lf 97318524526761) (lf 97318524526761)) (lf 119311441764505) (lf 3326221)) (node (node (lf 972865490711117960) (lf 8412670146501176623132) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4094124061) (lf 7305577262904345001996) (lf 4094124061) (lf 4094124061)) (lf 1153045214564909216) (lf 3227975))) (node (node (node (lf 2483101701) (lf 117656804573195) (lf 2483101701) (lf 2483101701)) (node (lf 55528894341157) (lf 8265096207105371308084) (lf 55528894341157) (lf 55528894341157)) (lf 12175328513094792527882) (lf 15906726061)) (node (node (lf 647215) (lf 1053954470104891403) (lf 647215) (lf 647215)) (node (lf 1053944579064430763) (lf 9150593983432754987092) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 117112149942421) (lf 2007221)) (node (node (lf 1237015) (lf 9150539907251877609496) (lf 1237015) (lf 1237015)) (node (lf 4094074917) (lf 76974069186572) (lf 4094074917) (lf 4094074917)) (lf 14967087307) (lf 3277083)) (node (node (lf 10478020865789331144716) (lf 6862999535715749363752) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516129) (lf 765688905285795852) (lf 516129) (lf 516129)) (lf 57731139018789) (lf 3342673))) (node (node (node (lf 1237127) (lf 810733703893778460) (lf 1237127) (lf 1237127)) (node (lf 127005875314855) (lf 8486529193584326639668) (lf 127005875314855) (lf 127005875314855)) (lf 990904631520952460) (lf 132507192058063)) (node (node (lf 2214731785) (lf 1026943867054456843) (lf 2214731785) (lf 2214731785)) (node (lf 130303739125901) (lf 9150593984532266614870) (lf 130303739125901) (lf 130303739125901)) (lf 122610110881991) (lf 140754200477940)) (node (node (lf 7896026205551489900678) (lf 131951596797976) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135252682399894) (lf 1103500666699710496) (lf 135252682399894) (lf 135252682399894)) (lf 15101305045) (lf 3326247)) (node (node (lf 2080595991) (lf 8486529186987256873000) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 7969714097152671875092) (lf 15235342531) (lf 15235342531)) (lf 61029808136231) (lf 3490145))) (node (node (node (lf 221195) (lf 837764092583575563) (lf 221195) (lf 221195)) (node (lf 2751782921) (lf 125356540198966) (lf 2751782921) (lf 2751782921)) (lf 14966972619) (lf 1657386792259289136)) (node (node (lf 10134659219) (lf 15704342539) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 8855473106447699329120) (lf 7449468967) (lf 7449468967)) (lf 9076798001593970114710) (lf 3187075)) (node (node (lf 5972959257) (lf 8486313007608072929308) (lf 5972959257) (lf 5972959257)) (node (lf 11511308763640348606488) (lf 6272586614173472079880) (lf 11511308763640348606488) (lf 11511308763640348606488)) (lf 14967038111) (lf 3506485)) (node (node (lf 1318945) (lf 9150395803058917769260) (lf 1318945) (lf 1318945)) (node (lf 125908377247941) (lf 7453232291282698944544) (lf 125908377247941) (lf 125908377247941)) (lf 62129454243941) (lf 3506539)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 100067638165556) (lf 2617548835) (lf 2617548835)) (lf 13356277897) (lf 130307900137643)) (node (node (lf 918820095555379332) (lf 12080701492) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1400875) (lf 8486511192379956658252) (lf 1400875) (lf 1400875)) (lf 1761491) (lf 2007251)) (node (node (lf 117108525703317) (lf 9150395792063801491480) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030833297) (lf 74775045931016) (lf 132503030833297) (lf 132503030833297)) (lf 16711885015) (lf 3260687)) (node (node (lf 10671595675) (lf 8412724189696705167388) (lf 10671595675) (lf 10671595675)) (node (lf 4094074925) (lf 8191020978444014092300) (lf 4094074925) (lf 4094074925)) (lf 7181475939) (lf 3162443))) (node (node (node (lf 9463472261) (lf 702645113813434392) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 8855392017465150701620) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 13893198019) (lf 15906676941)) (node (node (lf 1433745) (lf 1008922873824018516) (lf 1433745) (lf 1433745)) (node (lf 26941055131685) (lf 9150611997831264501844) (lf 26941055131685) (lf 26941055131685)) (lf 9003002017000365523092) (lf 7986798679)) (node (node (lf 84022336846697872777953286) (lf 9150548914451132366872) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16376045716) (lf 1103486372243030036) (lf 16376045716) (lf 16376045716)) (lf 14967005339) (lf 3473693)) (node (node (lf 86322065875085) (lf 8412526037910170271784) (lf 86322065875085) (lf 86322065875085)) (node (lf 401441) (lf 7305676342096147333132) (lf 401441) (lf 401441)) (lf 13134604255219358924836) (lf 3473749))) (node (node (node (lf 79790579942186610048679940) (lf 1008892087498440732) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486285992611741450374) (lf 125356405981236) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1695823) (lf 1080995317913796782)) (node (node (lf 5436088337) (lf 15033491552) (lf 5436088337) (lf 5436088337)) (node (lf 1062946280693907596) (lf 9150611998930776129622) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 122609976631495) (lf 1007675)) (node (node (lf 1677910037) (lf 8264898035527627112476) (lf 1677910037) (lf 1677910037)) (node (lf 8120623157) (lf 134701315129382) (lf 8120623157) (lf 8120623157)) (lf 14832803997) (lf 3309867)) (node (node (lf 6375596055) (lf 9150638995239772962856) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 7453250299084138692628) (lf 55531042086981) (lf 55531042086981)) (lf 131407143526567) (lf 3424613))) (node (node (node (lf 42333143932933) (lf 1008900880973791243) (lf 42333143932933) (lf 42333143932933)) (node (lf 26940786647049) (lf 8412670162993851039802) (lf 26940786647049) (lf 26940786647049)) (lf 16040845519) (lf 132507124990128)) (node (node (lf 14161207443) (lf 8412417942723020161048) (lf 14161207443) (lf 14161207443)) (node (lf 12819243183) (lf 9150621013826612281444) (lf 12819243183) (lf 12819243183)) (lf 48934106603545) (lf 3318163)) (node (node (lf 119307280507029) (lf 98966515908636) (lf 119307280507029) (lf 119307280507029)) (node (lf 34638576115755) (lf 909801896485879816) (lf 34638576115755) (lf 34638576115755)) (lf 53332690018337) (lf 3473723)) (node (node (lf 6509830169) (lf 8265060173910305767468) (lf 6509830169) (lf 6509830169)) (node (lf 8412670172895966150788) (lf 909820588183601188) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 66528037642341) (lf 3260783))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 155653) (lf 155653)) (node (lf 88521223381137) (lf 117659287601196) (lf 88521223381137) (lf 88521223381137)) (node (lf 12027736550504384708614) (lf 7453340380972290916390) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 13282196222757368004648)) (node (node (lf 81000834017453136196747268) (lf 11543085063) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3288670217) (lf 9150611983537613340730) (lf 3288670217) (lf 3288670217)) (lf 12396716465226540220432) (lf 1007735)) (node (node (lf 29139004497941) (lf 6862945483724127797272) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226791) (lf 131956831289446) (lf 12819226791) (lf 12819226791)) (lf 53332287332377) (lf 3211529)) (node (node (lf 119307817394325) (lf 7822257242551085383708) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015911211163) (lf 5903624713299868942348) (lf 105015911211163) (lf 105015911211163)) (lf 1585320401457250336) (lf 3350935))) (node (node (node (lf 1597575) (lf 3473789) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 102266661453876) (lf 15235080355) (lf 15235080355)) (lf 13289160840) (lf 1071986469458690250)) (node (node (lf 253969) (lf 12214919222) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 136353133035596) (lf 102816082665643) (lf 102816082665643)) (lf 1744981) (lf 991349)) (node (node (lf 117110136348821) (lf 102264782405656) (lf 117110136348821) (lf 117110136348821)) (node (lf 1080961229026328720) (lf 693631316683603980) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14564368537) (lf 3227927)) (node (node (lf 12550660251) (lf 125354795368476) (lf 12550660251) (lf 12550660251)) (node (lf 105015911309487) (lf 6272586616372495335436) (lf 105015911309487) (lf 105015911309487)) (lf 15369789603) (lf 3457357))) (node (node (node (lf 13221666949) (lf 954846692946640920) (lf 13221666949) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 8486466143189543338036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 42336231399437) (lf 62129856929895)) (node (node (lf 1433759) (lf 1080980466318344203) (lf 1433759) (lf 1433759)) (node (lf 33538393350181) (lf 128657088397396) (lf 33538393350181) (lf 33538393350181)) (lf 48934106488855) (lf 16577781943)) (node (node (lf 100615582834835) (lf 9150611964845915668504) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638307581975) (lf 1103469879702585366) (lf 34638307581975) (lf 34638307581975)) (lf 122060556288154) (lf 3195173)) (node (node (lf 990878240020267148) (lf 100066832859176) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5033746499) (lf 765688909446594572) (lf 5033746499) (lf 5033746499)) (lf 1892455) (lf 3342681))) (node (node (node (lf 10268778629) (lf 1116978478555529244) (lf 10268778629) (lf 10268778629)) (node (lf 26940786663461) (lf 128654940913716) (lf 26940786663461) (lf 26940786663461)) (lf 5302214727) (lf 1974385)) (node (node (lf 10805715081) (lf 15301640203) (lf 10805715081) (lf 10805715081)) (node (lf 3288719399) (lf 128657222615126) (lf 3288719399) (lf 3288719399)) (lf 135804653068439) (lf 2007261)) (node (node (lf 48929945346057) (lf 9150359765465805717532) (lf 48929945346057) (lf 48929945346057)) (node (lf 434217) (lf 118755511042136) (lf 434217) (lf 434217)) (lf 12913153249393488019486) (lf 3506477)) (node (node (lf 14966595743) (lf 6715425585324827770924) (lf 14966595743) (lf 14966595743)) (node (lf 117111747289283) (lf 909811792090529818) (lf 117111747289283) (lf 117111747289283)) (lf 135805189808295) (lf 3228009)))) (node (node (node (node (lf 286731) (lf 3252619) (lf 286731) (lf 286731)) (node (lf 725166411895472272) (lf 9150611975841031946284) (lf 725166411895472272) (lf 725166411895472272)) (lf 15503777987) (lf 61030076604459)) (node (node (lf 112710479126669) (lf 963869285364187188) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318121824393) (lf 128655343566906) (lf 97318121824393) (lf 97318121824393)) (lf 5839167571) (lf 1007699)) (node (node (lf 86321931657363) (lf 9150341748868272947224) (lf 86321931657363) (lf 86321931657363)) (node (lf 7583703087) (lf 1103458883646619656) (lf 7583703087) (lf 7583703087)) (lf 123709622509781) (lf 3326217)) (node (node (lf 972865490711134356) (lf 9150422815860589019164) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12550750362) (lf 6493920523659648335884) (lf 12550750362) (lf 12550750362)) (lf 1013431976714764448) (lf 3227973))) (node (node (node (lf 873787397950718084) (lf 85770966892555) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078370853) (lf 9150503893848021368884) (lf 29140078370853) (lf 29140078370853)) (lf 12175202411205714526218) (lf 16175177963)) (node (node (lf 647179) (lf 1080966172666970123) (lf 647179) (lf 647179)) (node (lf 129205167022243) (lf 117661971955796) (lf 129205167022243) (lf 129205167022243)) (lf 102762974708232082422267924) (lf 2040053)) (node (node (lf 7822230218758660702340) (lf 8265096191712208519192) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3959857203) (lf 1103490769752735756) (lf 3959857203) (lf 3959857203)) (lf 136904298930329) (lf 3162395)) (node (node (lf 18143888187405) (lf 136349911810076) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015575691422) (lf 720652908609404940) (lf 105015575691422) (lf 105015575691422)) (lf 15772442819) (lf 3211601))) (node (node (node (lf 319495) (lf 1053925882802143243) (lf 319495) (lf 319495)) (node (lf 100616656707747) (lf 8634085131775761973300) (lf 100616656707747) (lf 100616656707747)) (lf 112713566560397) (lf 13503521126143666798638)) (node (node (lf 1187857) (lf 14227767307) (lf 1187857) (lf 1187857)) (node (lf 11068316686594672459788) (lf 8486511197877514797142) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 103367511405016791359471638) (lf 13872496543863466164312)) (node (node (lf 118209782145171) (lf 9150638986443679940632) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968320663) (lf 1103473178908606496) (lf 135801968320663) (lf 135801968320663)) (lf 1810645) (lf 3227943)) (node (node (lf 2214846487) (lf 117659019165736) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 8781559983183671934988) (lf 15235326147) (lf 15235326147)) (lf 65427989127239) (lf 3342687))) (node (node (node (lf 11342651529) (lf 1026913080728420363) (lf 11342651529) (lf 11342651529)) (node (lf 3288670247) (lf 7822338321638029361206) (lf 3288670247) (lf 3288670247)) (lf 7449731143) (lf 62129454063665)) (node (node (lf 1204243) (lf 1080992560946429963) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 9150612004428334268512) (lf 4228243499) (lf 4228243499)) (lf 9076798002144061571222) (lf 17249018081)) (node (node (lf 1677893641) (lf 7822230220953321111580) (lf 1677893641) (lf 1677893641)) (node (lf 335897) (lf 5534689829625983565832) (lf 335897) (lf 335897)) (lf 15101321375) (lf 3309873)) (node (node (lf 12819095703) (lf 8264952087519248678956) (lf 12819095703) (lf 12819095703)) (node (lf 15369674949) (lf 7453250302382673575962) (lf 15369674949) (lf 15369674949)) (lf 1108012517094375590) (lf 3391851)))) (node (node (node (node (lf 548899) (lf 3473785) (lf 548899) (lf 548899)) (node (lf 1008894837821472912) (lf 136350985551916) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 127008023044291) (lf 13355992209000575352874)) (node (node (lf 112711552835717) (lf 1053941275965161483) (lf 112711552835717) (lf 112711552835717)) (node (lf 11342758024) (lf 116561923440716) (lf 11342758024) (lf 11342758024)) (lf 1745107) (lf 679987)) (node (node (lf 117110136283283) (lf 8264952076524132401176) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030849709) (lf 1103486371437723656) (lf 132503030849709) (lf 132503030849709)) (lf 15101272279) (lf 3162383)) (node (node (lf 1269787) (lf 8634031075386093895708) (lf 1269787) (lf 1269787)) (node (lf 499765) (lf 7453151215494289850380) (lf 499765) (lf 499765)) (lf 1153045214430691488) (lf 3260743))) (node (node (node (lf 4630585349) (lf 123154362793995) (lf 4630585349) (lf 4630585349)) (node (lf 55528357404677) (lf 8412670159695316156468) (lf 55528357404677) (lf 55528357404677)) (lf 13893214411) (lf 16175177957)) (node (node (lf 81605370723245044590002182) (lf 1080976068271767563) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1053944578930204834) (lf 123159530176596) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 9003002018649834406084) (lf 2023543)) (node (node (lf 47830836387863) (lf 116558433779736) (lf 47830836387863) (lf 47830836387863)) (node (lf 3557072917) (lf 1103469879568367636) (lf 3557072917) (lf 3557072917)) (lf 14832787659) (lf 3326235)) (node (node (lf 10478020867438799912972) (lf 7822230227550390878248) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4228259873) (lf 909804095509135372) (lf 4228259873) (lf 4228259873)) (lf 13134604255219359170628) (lf 3375445))) (node (node (node (lf 1368199) (lf 819740903148535836) (lf 1368199) (lf 1368199)) (node (lf 100617059360931) (lf 8634103146174271488052) (lf 100617059360931) (lf 100617059360931)) (lf 1062962225558880396) (lf 131407411994831)) (node (node (lf 3288473609) (lf 1053965467167572064) (lf 3288473609) (lf 3288473609)) (node (lf 130304007577741) (lf 123159664394326) (lf 130304007577741) (lf 130304007577741)) (lf 122610110881943) (lf 136905708437720)) (node (node (lf 7896026205551422750854) (lf 136349643374616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135252212498582) (lf 1103503965234642976) (lf 135252212498582) (lf 135252212498582)) (lf 15101305037) (lf 3162411)) (node (node (lf 4228112411) (lf 125355600674856) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 8191075026037589147668) (lf 14161633475) (lf 14161633475)) (lf 65427854647335) (lf 3514795))) (node (node (node (lf 352267) (lf 918828887084204043) (lf 352267) (lf 352267)) (node (lf 7046766631) (lf 128655075131446) (lf 7046766631) (lf 7046766631)) (lf 16040714443) (lf 132507192107185)) (node (node (lf 10403094675) (lf 1117024657037197323) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 9150621011627589025888) (lf 7449600047) (lf 7449600047)) (lf 1777753) (lf 3195139)) (node (node (lf 5972893705) (lf 8633886960198017777692) (lf 5972893705) (lf 5972893705)) (node (lf 1531963) (lf 720650709586149384) (lf 1531963) (lf 1531963)) (lf 1008928926440472734) (lf 3522869)) (node (node (lf 6509830175) (lf 98967589650476) (lf 6509830175) (lf 6509830175)) (node (lf 117111747289221) (lf 747685506053357600) (lf 117111747289221) (lf 117111747289221)) (lf 66527500755045) (lf 3539307)))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 7822257255745224917044) (lf 2885984291) (lf 2885984291)) (lf 14564253833) (lf 131407411962059)) (node (node (lf 918828891648401540) (lf 12080021515) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 58827831877675) (lf 9150593979034708475980) (lf 58827831877675) (lf 58827831877675)) (lf 14430134467) (lf 2023651)) (node (node (lf 99516071190661) (lf 98966247473176) (lf 99516071190661) (lf 99516071190661)) (node (lf 132503030800529) (lf 666609718516678668) (lf 132503030800529) (lf 132503030800529)) (lf 14564384921) (lf 3293455)) (node (node (lf 102814874558611) (lf 8486511165991677591580) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094074909) (lf 666609717644263436) (lf 4094074909) (lf 4094074909)) (lf 7181492323) (lf 3195211))) (node (node (node (lf 10000343173) (lf 756688302966505483) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 9150539922645040398388) (lf 1368103) (lf 1368103)) (lf 1053955576194228418) (lf 15906676909)) (node (node (lf 1695889) (lf 1008922871206674443) (lf 1695889) (lf 1695889)) (node (lf 33538393350187) (lf 125358553464916) (lf 33538393350187) (lf 33538393350187)) (lf 9003002018649834291348) (lf 16712130791)) (node (node (lf 84023517438318590189256710) (lf 117657945423896) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 134700107169812) (lf 1499191) (lf 1499191)) (lf 14966939803) (lf 3490077)) (node (node (lf 88521223348365) (lf 8633886966795087544360) (lf 88521223348365) (lf 88521223348365)) (node (lf 1441185969645944864) (lf 7453250294686092181516) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 134156258156770) (lf 3490133))) (node (node (node (lf 9739988966106397196292) (lf 1026906486007955484) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486322021408760414342) (lf 8855473082258443518004) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 5436465227) (lf 8855513644349823500462)) (node (node (lf 5436219409) (lf 1053967664244621323) (lf 5436219409) (lf 5436219409)) (node (lf 129753983303820) (lf 125358687682646) (lf 129753983303820) (lf 129753983303820)) (lf 122609976631447) (lf 208915397509180)) (node (node (lf 18143619768329) (lf 9150341751067296202780) (lf 18143619768329) (lf 18143619768329)) (node (lf 450601) (lf 134702925742142) (lf 450601) (lf 450601)) (lf 14832738461) (lf 3326251)) (node (node (lf 6375858207) (lf 128654135607336) (lf 6375858207) (lf 6375858207)) (node (lf 11953940561512599404548) (lf 909808493958610964) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 127008828350631) (lf 3457381))) (node (node (node (lf 42334217805837) (lf 1026915279751708683) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727649128485) (lf 8634031091878768312378) (lf 57727649128485) (lf 57727649128485)) (lf 62128917192783) (lf 1153054011731837104)) (node (node (lf 14161240211) (lf 8633778871607937433624) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 126459138850916) (lf 16040468655) (lf 16040468655)) (lf 66526963769431) (lf 3350935)) (node (node (lf 88520954929289) (lf 6863008536317934354460) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638576115739) (lf 7453250292487068925960) (lf 34638576115739) (lf 34638576115739)) (lf 53332689952801) (lf 3522875)) (node (node (lf 87046200935750735069642768) (lf 9150503889449974857772) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1630279) (lf 999892582073188388) (lf 1630279) (lf 1630279)) (lf 62129454227497) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 286725) (lf 286725)) (node (lf 123705863938201) (lf 8486511174787770613804) (lf 123705863938201) (lf 123705863938201)) (node (lf 12027736550504854511622) (lf 909820588586516522) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 13282196226605860044840)) (node (node (lf 86321394720901) (lf 11543085067) (lf 86321394720901) (lf 86321394720901)) (node (lf 7046832169) (lf 125356808634426) (lf 7046832169) (lf 7046832169)) (lf 12396716473473078771728) (lf 974947)) (node (node (lf 46731190542357) (lf 8264898033328603856920) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452263) (lf 136354877866086) (lf 16040452263) (lf 16040452263)) (lf 66526426865689) (lf 3227913)) (node (node (lf 119307817394313) (lf 8264979100320919928860) (lf 119307817394313) (lf 119307817394313)) (node (lf 12752216234) (lf 666609713080860684) (lf 12752216234) (lf 12752216234)) (lf 1585320401054597152) (lf 3522881))) (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 8265060178308352278580) (lf 15235113123) (lf 15235113123)) (lf 14497136776) (lf 1071986469458690218)) (node (node (lf 385041) (lf 954865381221548043) (lf 385041) (lf 385041)) (node (lf 102815948431523) (lf 8265105231896812109908) (lf 102815948431523) (lf 102815948431523)) (lf 46734814781461) (lf 958565)) (node (node (lf 117110136283269) (lf 8412634115505134338072) (lf 117110136283269) (lf 117110136283269)) (node (lf 1080961229026295952) (lf 1103469879031496716) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 136903762026649) (lf 3277079)) (node (node (lf 12550627475) (lf 9150620974244193681436) (lf 12550627475) (lf 12550627475)) (node (lf 105015911309471) (lf 7305604284502109274124) (lf 105015911309471) (lf 105015911309471)) (lf 15772475619) (lf 3490125))) (node (node (node (lf 1105927) (lf 1008889885857349643) (lf 1105927) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 9150548929844295155764) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 44535388872717) (lf 62129856897071)) (node (node (lf 1695903) (lf 1117009264881107028) (lf 1695903) (lf 1695903)) (node (lf 11068316686594672508964) (lf 131955623329876) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 52232641470535) (lf 16577650871)) (node (node (lf 118207768879251) (lf 125354526933016) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015642742935) (lf 134700241387542) (lf 105015642742935) (lf 105015642742935)) (lf 120960373571738) (lf 3227941)) (node (node (lf 990879889489035404) (lf 7896044225443127574568) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13356277955) (lf 7453277316283856453644) (lf 13356277955) (lf 13356277955)) (lf 57731273482311) (lf 3277151))) (node (node (node (lf 92919001391241) (lf 10469212171) (lf 92919001391241) (lf 92919001391241)) (node (lf 2751782949) (lf 9150666023434607001652) (lf 2751782949) (lf 2751782949)) (lf 6375989323) (lf 62129856913489)) (node (node (lf 11879456905) (lf 1117019160485757030) (lf 11879456905) (lf 11879456905)) (node (lf 4228259887) (lf 136353804124246) (lf 4228259887) (lf 4228259887)) (lf 135804116066455) (lf 1941725)) (node (node (lf 5972893719) (lf 94568469331996) (lf 5972893719) (lf 5972893719)) (node (lf 434201) (lf 134705073422430) (lf 434201) (lf 434201)) (lf 1576312102153994270) (lf 3522861)) (node (node (lf 10671579287) (lf 6862999537914772619308) (lf 10671579287) (lf 10671579287)) (node (lf 14295867589) (lf 7453232287984164061210) (lf 14295867589) (lf 14295867589)) (lf 1108016365720846534) (lf 3309929)))) (node (node (node (node (lf 548875) (lf 3408249) (lf 548875) (lf 548875)) (node (lf 8264866511433774596240) (lf 125355869110316) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 14430101703) (lf 58830516477995)) (node (node (lf 112711552868493) (lf 1008905281637974068) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768366002312) (lf 136351925076026) (lf 96768366002312) (lf 96768366002312)) (lf 5704933443) (lf 1007667)) (node (node (lf 99516071190675) (lf 92369177608216) (lf 99516071190675) (lf 99516071190675)) (node (lf 7583703085) (lf 1103463281693196296) (lf 7583703085) (lf 7583703085)) (lf 14564384981) (lf 3178765)) (node (node (lf 972861642219094152) (lf 9150503880653881835548) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499771) (lf 7010429357724455305228) (lf 499771) (lf 499771)) (lf 9445746397716005191840) (lf 3162439))) (node (node (node (lf 1089541) (lf 98965106622475) (lf 1089541) (lf 1089541)) (node (lf 55528357437477) (lf 112162266251316) (lf 55528357437477) (lf 55528357437477)) (lf 99740291179273090748661770) (lf 15906726117)) (node (node (lf 385055) (lf 12482723851) (lf 385055) (lf 385055)) (node (lf 837765199746654370) (lf 8412724220483030745172) (lf 837765199746654370) (lf 837765199746654370)) (lf 12544308434414017740820) (lf 2007269)) (node (node (lf 7822230220957683957892) (lf 8412670144302153367576) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187621) (lf 134699570298892) (lf 3557187621) (lf 3557187621)) (lf 16711884953) (lf 3195163)) (node (node (lf 10478020867438799962132) (lf 6641602578033813061672) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 860289795624386718) (lf 6272613637970259607564) (lf 860289795624386718) (lf 860289795624386718)) (lf 15772442787) (lf 3244369))) (node (node (node (lf 581639) (lf 1080947480969019403) (lf 581639) (lf 581639)) (node (lf 127004935774371) (lf 9150593965840568942644) (lf 127004935774371) (lf 127004935774371)) (lf 130305886871693) (lf 13503521126143398363182)) (node (node (lf 1140957193) (lf 1117010364392734806) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292621) (lf 8634085150467459645526) (lf 97318390292621) (lf 97318390292621)) (lf 119311441748167) (lf 141303956299993)) (node (node (lf 6715326495144419672198) (lf 128653061865496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 104465886920854) (lf 1103486373048336416) (lf 104465886920854) (lf 104465886920854)) (lf 1810637) (lf 3260711)) (node (node (lf 4228128799) (lf 8486511172588747358248) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 5903633724897170210836) (lf 13624729795) (lf 13624729795)) (lf 57731273252903) (lf 3408225))) (node (node (node (lf 6198790635083801870468) (lf 1080956277062172683) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663433) (lf 8412634131997808754742) (lf 26940786663433) (lf 26940786663433)) (lf 7449862223) (lf 1657386792662138928)) (node (node (lf 1543675923) (lf 1117021358502264843) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 125359358771296) (lf 7449468971) (lf 7449468971)) (lf 9076770979996205891734) (lf 17248952545)) (node (node (lf 2214797321) (lf 8264952078723155656732) (lf 2214797321) (lf 2214797321)) (node (lf 991273) (lf 5903624711100845686792) (lf 991273) (lf 991273)) (lf 123710025162959) (lf 3326257)) (node (node (lf 14966579351) (lf 8412526040109193527340) (lf 14966579351) (lf 14966579351)) (node (lf 14295801989) (lf 909815090625413152) (lf 14295801989) (lf 14295801989)) (lf 1108016365720617126) (lf 3441003)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008894837687255184) (lf 8412535051706494795828) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 8486466157489704943750) (lf 13355992207350703931434)) (node (node (lf 112711552966797) (lf 1116991671687872519) (lf 112711552966797) (lf 112711552966797)) (node (lf 96768366002312) (lf 8412679180088710447180) (lf 96768366002312) (lf 96768366002312)) (lf 14295916739) (lf 111830139851395718072385586)) (node (node (lf 86321931657349) (lf 8412526029114077249560) (lf 86321931657349) (lf 86321931657349)) (node (lf 97318390276241) (lf 1103490769484300296) (lf 97318390276241) (lf 97318390276241)) (lf 136904298930391) (lf 3211535)) (node (node (lf 10404224882845061103626) (lf 9150539909450900865052) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 499757) (lf 666609716033650700) (lf 499757) (lf 499757)) (lf 1859683) (lf 3293511))) (node (node (node (lf 1409392645) (lf 125353386082315) (lf 1409392645) (lf 1409392645)) (node (lf 88253503491431971867082756) (lf 8486457135990288580660) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 13758980291) (lf 16175177933)) (node (node (lf 1187975) (lf 1117004865827602443) (lf 1187975) (lf 1187975)) (node (lf 1053944579064422562) (lf 8486529211176512684116) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9003002018649834406036) (lf 8121147495)) (node (node (lf 47832447000599) (lf 8265105198911463276568) (lf 47832447000599) (lf 47832447000599)) (node (lf 93091568025196665124454420) (lf 720657312494387220) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 14832722075) (lf 3375389)) (node (node (lf 88521223397525) (lf 7896017203845363302440) (lf 88521223397525) (lf 88521223397525)) (node (lf 499761) (lf 7453232280287582666764) (lf 499761) (lf 499761)) (lf 13134604255219359170596) (lf 3391829))) (node (node (node (lf 1630343) (lf 837755296490422283) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 8855464075059188760628) (lf 127005875298467) (lf 127005875298467)) (lf 1062970472097464460) (lf 131407411994799)) (node (node (lf 5435957257) (lf 1053965465221333003) (lf 5435957257) (lf 5435957257)) (node (lf 96768634470540) (lf 8486529212276024311894) (lf 96768634470540) (lf 96768634470540)) (lf 135804250415303) (lf 140754200461528)) (node (node (lf 1253401) (lf 6641584557038233780252) (lf 1253401) (lf 1253401)) (node (lf 1107989974220062870) (lf 134700912672800) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15101304989) (lf 3195179)) (node (node (lf 6375596059) (lf 8855473075661373751336) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 720657311219318804) (lf 15235375299) (lf 15235375299)) (lf 108203214782563847118798886) (lf 3375461))) (node (node (node (lf 614411) (lf 954857684640038923) (lf 614411) (lf 614411)) (node (lf 57727112241161) (lf 136351656640566) (lf 57727112241161) (lf 57727112241161)) (lf 14966972615) (lf 140753663541484)) (node (node (lf 14161191059) (lf 16644104312) (lf 14161191059) (lf 14161191059)) (node (lf 11879702699) (lf 128657893703776) (lf 11879702699) (lf 11879702699)) (lf 53332287348821) (lf 3252619)) (node (node (lf 88520954929301) (lf 8855247889082935050268) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638710399003) (lf 6125039683181291503624) (lf 34638710399003) (lf 34638710399003)) (lf 1843297) (lf 3227961)) (node (node (lf 2214830105) (lf 8412535047308448284716) (lf 2214830105) (lf 2214830105)) (node (lf 125907840311429) (lf 7453250305681208459296) (lf 125907840311429) (lf 125907840311429)) (lf 66528037642343) (lf 3162479)))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 1597573) (lf 1597573)) (node (lf 3422855203) (lf 8264979113515059462196) (lf 3422855203) (lf 3422855203)) (lf 14564237449) (lf 131407411962027)) (node (node (lf 918828892453732493) (lf 954863185621057590) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 90067113590792198824411146) (lf 9150611993433217990732) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14430134419) (lf 2023635)) (node (node (lf 117108257235077) (lf 7896026202248525037592) (lf 117108257235077) (lf 117108257235077)) (node (lf 797232803100295312) (lf 1103463281961631756) (lf 797232803100295312) (lf 797232803100295312)) (lf 15101272277) (lf 3326223)) (node (node (lf 10537361555) (lf 9150593952646429409308) (lf 10537361555) (lf 10537361555)) (node (lf 4094009373) (lf 8781316788803793485836) (lf 4094009373) (lf 4094009373)) (lf 15504023779) (lf 3342667))) (node (node (node (lf 13221568645) (lf 774702701744422923) (lf 13221568645) (lf 13221568645)) (node (lf 56628003282983) (lf 116560312827956) (lf 56628003282983) (lf 56628003282983)) (lf 1679437) (lf 15906480301)) (node (node (lf 1302663) (lf 1026937272333533268) (lf 1302663) (lf 1302663)) (node (lf 26941055131661) (lf 9150621005030519259220) (lf 26941055131661) (lf 26941055131661)) (lf 1761367) (lf 16712130775)) (node (node (lf 84023517546404981246148614) (lf 8412724187497681911832) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228309031) (lf 81372115501076) (lf 4228309031) (lf 4228309031)) (lf 14161633435) (lf 3522845)) (node (node (lf 720662262378037388) (lf 8855247895680004816936) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1597507) (lf 765688907835981836) (lf 1597507) (lf 1597507)) (lf 134155788370116) (lf 3539285))) (node (node (node (lf 9740061023700435124228) (lf 1053928083772227612) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8486322024707362447494) (lf 9150620987438333214772) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 5436465223) (lf 1080995317913600174)) (node (node (lf 9731940489) (lf 1080989262411497483) (lf 9731940489) (lf 9731940489)) (node (lf 129754184654988) (lf 9150621006130030886998) (lf 129754184654988) (lf 129754184654988)) (lf 118211661586583) (lf 2105589)) (node (node (lf 2214797335) (lf 6641602571436743295004) (lf 2214797335) (lf 2214797335)) (node (lf 450585) (lf 16442523728) (lf 450585) (lf 450585)) (lf 1826911) (lf 3375405)) (node (node (lf 10805829787) (lf 9150666016837537234984) (lf 10805829787) (lf 10805829787)) (node (lf 13758931139) (lf 972858889278717972) (lf 13758931139) (lf 13758931139)) (lf 135805726941383) (lf 3506533))) (node (node (node (lf 80999653353768227677749252) (lf 1053936877918584843) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 2751766537) (lf 9150539925943575281722) (lf 2751766537) (lf 2751766537)) (lf 62128917192781) (lf 140753663541424)) (node (node (lf 945840594210685075) (lf 9150287705672744402968) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 11745452199) (lf 128658162139236) (lf 11745452199) (lf 11745452199)) (lf 53332287348761) (lf 3482023)) (node (node (lf 119307817394327) (lf 7822239228152575868956) (lf 119307817394327) (lf 119307817394327)) (node (lf 34638576050203) (lf 7453277314084833198088) (lf 34638576050203) (lf 34638576050203)) (lf 53332287299617) (lf 3244351)) (node (node (lf 88521357631641) (lf 112161729380396) (lf 88521357631641) (lf 88521357631641)) (node (lf 56630687883331) (lf 909823886718533668) (lf 56630687883331) (lf 56630687883331)) (lf 66527500738601) (lf 3309935))))) (node (node (node (node (node (lf 548869) (lf 3359091) (lf 548869) (lf 548869)) (node (lf 123705863938193) (lf 9150593961442522431532) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217821735768159698950) (lf 8191264189316566958122) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13282196226605860028456)) (node (node (lf 112709673787525) (lf 954862086109429812) (lf 112709673787525) (lf 112709673787525)) (node (lf 57727649128457) (lf 126456320278586) (lf 57727649128457) (lf 57727649128457)) (lf 12396716473473078755344) (lf 974931)) (node (node (lf 46732801155093) (lf 8412471985918548705304) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 136355146301546) (lf 16040583343) (lf 16040583343)) (lf 66526963769369) (lf 3260681)) (node (node (lf 720660063086346376) (lf 8412553052910864777244) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12752216218) (lf 6124985642184786214924) (lf 12752216218) (lf 12752216218)) (lf 123710025179297) (lf 3547567))) (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (node (lf 124256223805603) (lf 8412634130898297126964) (lf 124256223805603) (lf 124256223805603)) (lf 14497120392) (lf 1071986469458493610)) (node (node (lf 647185) (lf 1026922976333217803) (lf 647185) (lf 647185)) (node (lf 129205167038635) (lf 8855401042256591503444) (lf 129205167038635) (lf 129205167038635)) (lf 12544308436063486623812) (lf 958549)) (node (node (lf 6641530511650192507012) (lf 112160387203096) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1080961228892078224) (lf 1103473177566429196) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 16711950553) (lf 3293463)) (node (node (lf 837756402579759250) (lf 128653330300956) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 860289795624386718) (lf 7453178237092054122508) (lf 860289795624386718) (lf 860289795624386718)) (lf 15504007363) (lf 3539277))) (node (node (node (lf 73735) (lf 1026904284635267083) (lf 73735) (lf 73735)) (node (lf 88859811120685952419553286) (lf 117659824472116) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 1495239061920104460) (lf 13503521126143666995278)) (node (node (lf 1695919) (lf 1117009263874179083) (lf 1695919) (lf 1695919)) (node (lf 11068316686594672508940) (lf 136353669906516) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 65427317907527) (lf 2039929)) (node (node (lf 118208171548823) (lf 9150620972045170425880) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802505322663) (lf 765696607303057434) (lf 135802505322663) (lf 135802505322663)) (lf 122059885199514) (lf 3162407)) (node (node (lf 1302559) (lf 116559507521576) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 7453340366678639755276) (lf 13624713411) (lf 13624713411)) (lf 61029942616135) (lf 3293535))) (node (node (node (lf 10268844169) (lf 774711497837576203) (lf 10268844169) (lf 10268844169)) (node (lf 22542605918217) (lf 131953475846196) (lf 22542605918217) (lf 22542605918217)) (lf 7449731147) (lf 62129856913457)) (node (node (lf 11879587985) (lf 15436144742) (lf 11879587985) (lf 11879587985)) (node (lf 7449485359) (lf 8486529217773582450784) (lf 7449485359) (lf 7449485359)) (lf 9076798002144061571270) (lf 140753864851676)) (node (node (lf 18143619751945) (lf 6715425576528734748700) (lf 18143619751945) (lf 18143619751945)) (node (lf 991285) (lf 5460866824533992112136) (lf 991285) (lf 991285)) (lf 15101321431) (lf 3178801)) (node (node (lf 12819095707) (lf 7527082324569524437036) (lf 12819095707) (lf 12819095707)) (node (lf 15369609413) (lf 6494019610548032061466) (lf 15369609413) (lf 15369609413)) (lf 1108016365720846502) (lf 3342697)))) (node (node (node (node (lf 286739) (lf 3424633) (lf 286739) (lf 286739)) (node (lf 1008894837821505688) (lf 126455380754476) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 15503843527) (lf 13355992209000575549514)) (node (node (lf 95118293049477) (lf 1026919680147488820) (lf 95118293049477) (lf 95118293049477)) (node (lf 11812544678) (lf 8412670172889455689804) (lf 11812544678) (lf 11812544678)) (lf 5704933395) (lf 811091)) (node (node (lf 117108257235091) (lf 7527046284777389129752) (lf 117108257235091) (lf 117108257235091)) (node (lf 91882494582086001678942224) (lf 1103464381204840456) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 136903762043093) (lf 3244301)) (node (node (lf 972865490711134344) (lf 112160655638556) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094124085) (lf 7231790286609372577804) (lf 4094124085) (lf 4094124085)) (lf 1153045214564941984) (lf 3211591))) (node (node (node (lf 872488965) (lf 116557292929035) (lf 872488965) (lf 872488965)) (node (lf 55528894308389) (lf 7896161325630509187124) (lf 55528894308389) (lf 55528894308389)) (lf 12175328513094859710474) (lf 15906726093)) (node (node (lf 647199) (lf 1026932871938015243) (lf 647199) (lf 647199)) (node (lf 1053937981860438178) (lf 8855446078252865290324) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12544308436063486509076) (lf 2007253)) (node (node (lf 7822230220957885309060) (lf 8634031073187070640152) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3557187605) (lf 1103503963892465676) (lf 3557187605) (lf 3557187605)) (lf 9150593986187843240088) (lf 3244315)) (node (node (lf 10478020867438799962124) (lf 8412490009113151242280) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 516145) (lf 7453205258689818394636) (lf 516145) (lf 516145)) (lf 1876069) (lf 3293521))) (node (node (node (lf 1122439) (lf 774704900767711243) (lf 1122439) (lf 1122439)) (node (lf 100617059377319) (lf 123157382692916) (lf 100617059377319) (lf 100617059377319)) (lf 1062970472097464516) (lf 13503516619794991923246)) (node (node (lf 5435957261) (lf 14362001419) (lf 5435957261) (lf 5435957261)) (node (lf 130304007577771) (lf 8855446079352376918102) (lf 130304007577771) (lf 130304007577771)) (lf 119311441748119) (lf 1153058410315284696)) (node (node (lf 7895918115861830975622) (lf 9150666008041444212760) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135252682399910) (lf 134700912476192) (lf 135252682399910) (lf 135252682399910)) (lf 1810589) (lf 3309863)) (node (node (lf 6375612447) (lf 9150593959243499175976) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 720657309608706068) (lf 14161600707) (lf 14161600707)) (lf 56631493189671) (lf 3440993))) (node (node (node (lf 106507) (lf 1116985075625295912) (lf 106507) (lf 106507)) (node (lf 57727649128487) (lf 112162400469046) (lf 57727649128487) (lf 57727649128487)) (lf 13893198023) (lf 1657386792661942320)) (node (node (lf 1812127763) (lf 15704580202) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 8634112177562782056544) (lf 4228243495) (lf 4228243495)) (lf 9076798002144061472918) (lf 141303889133792)) (node (node (lf 48930482233353) (lf 8412526031313100505116) (lf 48930482233353) (lf 48930482233353)) (node (lf 991257) (lf 5903633718300100444168) (lf 991257) (lf 991257)) (lf 14967038159) (lf 3424565)) (node (node (lf 14966841503) (lf 8633886968994110799916) (lf 14966841503) (lf 14966841503)) (node (lf 15369543813) (lf 6494001599448057430048) (lf 15369543813) (lf 15369543813)) (lf 9076870067985174806694) (lf 3457387)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 9150404814656219037748) (lf 1335331) (lf 1335331)) (lf 14564253893) (lf 131407546245323)) (node (node (lf 774704907479523460) (lf 1116991671687872523) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11812544648) (lf 9150548943038434689100) (lf 11812544648) (lf 11812544648)) (lf 14295916691) (lf 2023669)) (node (node (lf 99516339658901) (lf 8855247886883911794712) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030833321) (lf 1103503963624030216) (lf 132503030833321) (lf 132503030833321)) (lf 123709622509721) (lf 3244303)) (node (node (lf 102815008792731) (lf 116558702215196) (lf 102815008792731) (lf 102815008792731)) (node (lf 499741) (lf 7969660049559096819724) (lf 499741) (lf 499741)) (lf 6913040483) (lf 3342663))) (node (node (node (lf 4630814725) (lf 128651921014795) (lf 4630814725) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 8634031088580233429044) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 15772262603) (lf 16175177901)) (node (node (lf 1302673) (lf 13690830859) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 8634103163766457532500) (lf 1417261) (lf 1417261)) (lf 9002984002601856041108) (lf 8121147479)) (node (node (lf 47830836371475) (lf 8412679151501408124952) (lf 47830836371475) (lf 47830836371475)) (node (lf 1999029) (lf 1103473178103300116) (lf 1999029) (lf 1999029)) (lf 14967005387) (lf 3440925)) (node (node (lf 88521223397517) (lf 8264952085320225423400) (lf 88521223397517) (lf 88521223397517)) (node (lf 499745) (lf 7231889365801174908940) (lf 499745) (lf 499745)) (lf 13134604253569890156580) (lf 3424597))) (node (node (node (lf 1122313) (lf 954848891969896476) (lf 1122313) (lf 1122313)) (node (lf 6715398561535624495238) (lf 9150611980239078457396) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1062970472097415308) (lf 1080995317913796814)) (node (node (lf 3288604689) (lf 1117015860944044043) (lf 3288604689) (lf 3288604689)) (node (lf 129754184655018) (lf 8634103164865969160278) (lf 129754184655018) (lf 129754184655018)) (lf 119311441649815) (lf 1007723)) (node (node (lf 13745439023113) (lf 6862945485923151052828) (lf 13745439023113) (lf 13745439023113)) (node (lf 450613) (lf 111058929401892) (lf 450613) (lf 450613)) (lf 14832804045) (lf 3244331)) (node (node (lf 4228112407) (lf 126455112319016) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 8781370836397368541204) (lf 1613893) (lf 1613893)) (lf 131407143526599) (lf 3391845))) (node (node (node (lf 1155085) (lf 963864884028997643) (lf 1155085) (lf 1155085)) (node (lf 3288670245) (lf 8265096210403906191418) (lf 3288670245) (lf 3288670245)) (lf 16040714439) (lf 1153054011731837104)) (node (node (lf 10403111059) (lf 6198808653873847435288) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 136354475212896) (lf 11879702695) (lf 11879702695)) (lf 66526426882133) (lf 3293443)) (node (node (lf 84122774184073) (lf 9150395794262824747036) (lf 84122774184073) (lf 84122774184073)) (node (lf 33539064422427) (lf 720650714149552136) (lf 33539064422427) (lf 33539064422427)) (lf 53332690018385) (lf 3359035)) (node (node (lf 6509830173) (lf 100067101294636) (lf 6509830173) (lf 6509830173)) (node (lf 125908377182341) (lf 792721502327144480) (lf 125908377182341) (lf 125908377182341)) (lf 66527500754985) (lf 3244399)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 2886000675) (lf 8412553066105004310580) (lf 2886000675) (lf 2886000675)) (lf 14497136836) (lf 131407411765419)) (node (node (lf 918828892453707908) (lf 1035927978913873974) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 90068884478223274941366282) (lf 125358016593996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1728707) (lf 1859795)) (node (node (lf 117110136316053) (lf 9150404799263056248856) (lf 117110136316053) (lf 117110136316053)) (node (lf 1080961229026328744) (lf 666609718919331852) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 123709622493337) (lf 3162391)) (node (node (lf 12550643867) (lf 123155772080156) (lf 12550643867) (lf 12550643867)) (node (lf 1564735) (lf 6272568601973985820684) (lf 1564735) (lf 1564735)) (lf 15772459235) (lf 3375437))) (node (node (node (lf 10000375941) (lf 810731504870522904) (lf 10000375941) (lf 10000375941)) (node (lf 56628540203047) (lf 8265105214304626065460) (lf 56628540203047) (lf 56628540203047)) (lf 44535388921925) (lf 8855504637150434525356)) (node (node (lf 1433735) (lf 1053958870097805396) (lf 1433735) (lf 1433735)) (node (lf 33538124898341) (lf 126458065109076) (lf 33538124898341) (lf 33538124898341)) (lf 52232775721031) (lf 16712130743)) (node (node (lf 84023517546408279848181766) (lf 9150593950447406153752) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4228309015) (lf 1103503964429336596) (lf 4228309015) (lf 4228309015)) (lf 122060556353738) (lf 3244321)) (node (node (lf 990879889489084564) (lf 9150395800859894513704) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4765294659) (lf 7969759128750899150860) (lf 4765294659) (lf 4765294659)) (lf 1099008066820260036) (lf 3359063))) (node (node (node (lf 9740061028098481635332) (lf 1053928081825431563) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8486322024707295297670) (lf 126455917625396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6376005711) (lf 1080995317645164718)) (node (node (lf 10805715085) (lf 1117018059967332363) (lf 10805715085) (lf 10805715085)) (node (lf 1433647) (lf 126458199326806) (lf 1433647) (lf 1433647)) (lf 135804653068487) (lf 2105581)) (node (node (lf 48930482233367) (lf 7527046286976412385308) (lf 48930482233367) (lf 48930482233367)) (node (lf 991287) (lf 8255242320) (lf 991287) (lf 991287)) (lf 53332690001951) (lf 3440941)) (node (node (lf 10805829783) (lf 131952670539816) (lf 10805829783) (lf 10805829783)) (node (lf 14295802051) (lf 8191327227616722354196) (lf 14295802051) (lf 14295802051)) (lf 135805726941351) (lf 3539301))) (node (node (node (lf 81000833945388945089052676) (lf 1080958476085461003) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7046766629) (lf 116560715481146) (lf 7046766629) (lf 7046766629)) (lf 62128917192721) (lf 140753663525040)) (node (node (lf 1220629) (lf 85772107743256) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 131956697071716) (lf 12819226795) (lf 12819226795)) (lf 66526426882073) (lf 3514795)) (node (node (lf 119307280507017) (lf 8633895967397272535068) (lf 119307280507017) (lf 119307280507017)) (node (lf 32439015923739) (lf 5534689831825006821388) (lf 32439015923739) (lf 32439015923739)) (lf 1585320401457315920) (lf 3277119)) (node (node (lf 123705863954589) (lf 9150539918246993887276) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027664488512300269574) (lf 909831583300042788) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 66528037642281) (lf 3342703))))))
set_option maxRecDepth 524288 in
private def p25537 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f9e3c187e68f971e0c3e547c38f061f0a3d8c7830f611f263e487fc8fcb1f243f247c58ff61f123e0c7fb0f811d063fd8740802b206400a478990321e223a1c8190e851b6e41386da9043209436d481d903a1b6a40dc81b0db5202641186da8de7208436d469590121a5200ac6f30029338e0258ce298ef03bc0248c769943014c650406d809e01b236ac6ab0da930a63558c288b771ab42dd4acf80a62b3a12bc05304ad097e029825e84b7014c12d425980a6096212ec05304b912d635784b4829b01440a6415180a205420a9c05102a5053e028814e8b831ab42e045bd8d5a16f22dfc6ad0b7d12ee35784ba896f1abc25b44b38d5e12ca25cc6af09711b4635586d098a31aec62843378d620cda606c053181916ae2d5802a98c31bbc3734761900a1d82367c05103be05ec0a645198a321af43674bf187662fc220ac05508291e062b984990a891df63e487808e9f0d043a7474b85de074c1be8c6107421d2c405877c8f3b1e0c3ce472b902e1caa67bc02707f133d6079802a99e70b6c18e4cf183be0322677c14301f933ae20884ec99bf0bdc19247158e2a0a8238cc04b19bd02ce38c80b28e1b14a42c940818e1a0202391c47701911c5e07280c88e27011c05980470e261c5c40b880b0e021c8c02c8ceb027133b6334848299d7098419d825699d301cc62f4ce78f1a1c0237cc04700ea1be464a4ce587863302640cc810165338e1748c608f3720643cd4ce185ea032266fc33d0491337602380b30e26205c380805d000a32da66dc319019133660208098990702cc641813a99af0d141d64cd580a60bdc0644ccf83a601c46674cd38aea1212668c3430e9d333e077834318bd333619d83ac992b116c0238c949997011c2004cc981661c4c40b87a90905331e18082b480b7011c003805a8e3b1c740594cc58082025a661c04702b604ea660c60b086132fe2bd84ee8deb011c37a4cbd8e2602ca030c04700c132ee0598713102e1c0402e4cb9898a201a65bcc630485317662e8060996b056c068826d05c61d3a659c5c30cc132c6023805a995f011c019805a995b15ec2424c8b816e030c3268c6f8cc60c923a7c04719161f243a78241001e00146374c8b808e1c243938c8a99033204123477f8ff61dfa3acc7c90eb132ae17d8660995301440f684d3029d1e2e405878a8f2f1e0c3cb470d8e1a02ca277c0b3090a13bc38940cd85f619d203ec047019a01f402d87050e1d0a761be829c994f01cc14e4ca589e61632388c7b10f061c42651c22105fa0ad2497c92f0206041c4c9492f925e042447d46f78eb200543e486f699430bdc12b4c9f8db6203440f881c8dff1bfc3dd4c9d990a1d5a407c811101d1c6e38d80b28f6b207c3da4c9783ce0eb20ddc0df037501b6071817b00d91bee06e86fa8eab19fc32e471581661c543aa4753902e1d4a634c80b0e951c16405870498bf01240598c8302811dde41487768ed31d543b4830e982b317c18748078d2a1b6c60a88068fab1a5463487d4990332043a54c5b8096325a386c713102e1c323a3c04101351bee01c80968df31e5c05986fb0e391bc63a3874f0de21be4380879518b51e4638b80b28deb02cc38987170de21bd4380879118b7316c02e4c9b90161e4264cc74f0f921e5264bc21f048532561e1840099270f0c264840699230bfc15a4c8f82c231ea646c04901a60a0c0b080b30e261c5c37886f50e021c8c645c059000604e23b4c8190ed132260f083a8990f320c0594c7f98fe02ca642c80b0e45320e3918c8190161c5a63fc719186a04e23b5c6f90ed5316e0038400837706ec62d471f902e1c7a63ec049006203440ad8c7b80b231760598c5d0e011cc63fd873098f30bfc1d44c6b98d61d1a63bc1d1027131d640b874698e7013c036472d90321cb262cc0b718b11e3640b878c98e302cc396871590321c52392c7250ff61d32637c13900b231b638f8c6b902e1c02634c829100d319e37c874e98cb0c0c1a947eb903e1faa631c74f01661be438d4c61843e090262fc0b30ece317640b871298b700fc04b48038cda1bf637e880298b302e41d44c578d5e0f942ab84b2902b088c35046ff8dfe2052626c14906a5045e08b83398d620ce2369c6ab0a321b4a2c1c6db0b06313440e4c558d7e1efa629c6bf189d314635586e90d9d313e35586d2989b207c3e64c4b8d5e12442888559023212d208fc6af023e0ce2624c7370f6f20443db4c478d561aec3684c4581ce0c723dfc6ab0d9d1ece3d988290f7d1dbe408876e9887156c0458207038131061128301055d0ab617f82ac987f0bf41574c3d8c5e153421b844e8f9f203c40887ce9877138426c80fc8dab1bac36a4c39861e1d1c40b8766841b02ec062820c986f1e4c61ac7fb0e4930ce060802a8b731a942dc8c318db61f644088820985f11e40644c2d8aa61152615c69b0d3e13aa614c6bb0da50f261e483cb0d41309e2a98456842b02d405e8210841f085405b820e984b149c36a4c238d561b52610c0c30421307e0738322983b1e34277c8170f5113a6277869d09d1306e35885c0983318f434c8c178ab61b9a60ac8291035304e40687d7903e1f5a608c6db0ec220144114acf8bc23032557c0f501f606fa553caa7155e13dc5674aa789f614045534c0f892a125c0154c0d84420bf412f4c0b861a0b12365c6a30d95) (q (ReplayFast.packedGroup 6 0x385e035818e9c2b1b6c39e81b09c2716642da4e11891613e425447b38f6612a2401c8031011383e40487db0b6535162318d449c1b35c4308466f90121bf433746ff8dfe12a2705cd790de538266d584a69c0f1a8c365880d0fae1fd434485b49c0b0bf411082589c0731b409c4e018dba37fe11286a09bfb1a84112838a9bf701cc170871a9bf3161c2b94df78ba210126fac0ef190537ce21d854d025d37c603a84650fa537be17781db0f2137b608d83388ac715dc2b14deb83ce0e0c0d34de981ce07840644de781ce078c0644de180a237826f2c4991af5378e2cc85b68883110421f8b8e9a7734ec1ff4163972e058c5bf4de180aa13a26efc0df1729350622e8d4108091da630587688eb71e0c3ad4ddd8bc2097a3e8c7d11041376e06a845b19053766305864a9baf0bfc0644dd581da03bc5c04c838092320a6e9c21b0582329a6e8c6c30d41373e05d80b90cb9373604682d8853f0b8410d82b9053d372e23585c7080137260f280f702a5321e0e58c87027d371e17f83a6864f0e0c15642d385a6038404d431f864e02e418f49bd8ab602540e245fb937a371c4df85fb14ad371e2ff85f9137126f653289bd0bfa29526e2c3931445370e2cb85b49b83122c27a84a89b7f17f43654dbd8aa212ca6ddc6bf0dd21b42097c4990a8104a60978019025136e61f284ba9b6f0bfc1d54db58ad210ea6d9c493096536c634e87be9b5f1f643f64dad8dd21b9a6d5c7bb104136a635e87be9b4f152c24984b49b4b0f9425c4da38f6a1f5c2d9868f094d368624984b89b3f153404a819f0385367640d87e90c25366e36284f09b331b141a84d978dda1b9a6cac6ed0b25364e3db84a69b2320243f786149b1f124425a4d8d8fd21d726c5c6c502920d426c4c2a70715361e2cf86229b0b153421b853e9b07153c6bd4d8180d6109a6bfc6c50292146c2754d7d8d8a052428884ea9af7067c2a04d798f6e12a26bbc73d0db535d63c487aa9ae7168c2d0802a9ae31fa440d4d6f87ae115a6b6c76119b701bc0398d6a86270c4c66d4ca583e23292103c20703fe03226b5c30d058d35a608481b09acf1d941644d658a3a16226b1c3811ac31ddc39a4d5f8d5a1b9a6aec81b06561ddc1c04c9f993e1b2a6adc2a70709356619583809aab01d40378d549aaf01d40398d4e9aab11f42234d5380e201bc1cb8d5183ee06ba6a7c5990c29325e17f8383192d1ce63d187389a9b012c3ca8c9b18ce1e4400582429a9701d423387d29a9315342a246958baa1f8434a4d4786fa0e826a2c3c31a8710046a0cce700b9204602484c9102230dc0a04d3f8066034c143805c9a7b16943114d3b99ce32c269cc039013134de07b86ce9a6b079407b81a69a6719942e386489a630cfc09c45918a52162e2c886e10b151b5636a82109a5f075c1a181389a5b12642a485670a7d34ae0a6815309a60642694c6c90c09349e0d380fb0a7d1da615c821b0ed10a86174821f06fa0d0c1504d258b622f22691c4c1028116ae2d685aa9a43175c2ee86a087a30be419143cf87a20f3c3504d1f8f2e0ffa38ac07305d60df438a4c6b98d6090a612cc25048534761388ce28eaf00c402f42a18eae0a8264ccc990489346e23a84149a3301440f580c89a2f1c2c3d884849a2b18bc3144d138b3e16fa688c2fb0639343e19e8ce299e301446784d0d87160ea2617c1ef185d342e286849118ad34261df83fe9a0f03c40a94d058486340e009840099cb11e46724d0185c617243338648985f0c1c6174c999932101267fc62b0c5133f61a08c7680ff111403f4cfb8afa07ea61cc2e30b92199c61c824299f313240a04ce5860e197a667c3c50829324e25e85c308291d5e649875699971734661c3bf0801330618387228ed30b843b4829e997b31a43d64cb798da016265ac05918da31da656c30707551d163748c22846b08d43a28756992731a46714c8b82b631da640c24118ce1c2402e4c7d82aa0182612cc990801302e382805c8e27014c389482988da322a040c06f0101209e0258cb6904b012c64046f988c61be2378c04d0de1208e0e58c7c8e97012c3a5429d80e60a7240fc45f1959207603a8cc0903301d4672456588da159240bc2ef199d20462328c9280fb01bc03e480b8396330a402c1cb19691ffe22e8cca8ffb1aac612405d808e017202cc04700b1017e023805e8c271b5c30946158dae1852308c6d70c21183e36b860e8b6f1a942db424180960902041c06f01050a7e039829e832b01c40ca4403809a100a200c04d080110b603a842c87ff01341ff4407809a101a202c04d0809091602582448493012c12442438096090a123c04b048d050602481408277012409d413d809204f209fc049027d04e60248138885701d4215442f80ea10ba03fc06f00fd0cd6354833489571a9c25544af8d4e12ba256c6a7095912a635384a8854301cc150443180ea10c21c0c6d90701129e35384a68ff70e5460545b38d4a16ca2dac6a50b69146635585188fb320443ec47f5903e20723f1c80b0fc51dd640587748e8b202c3a247d3902e32f23ccc8170fe91e1e40b87988f0b1e1c3c2477b8f0e1dea3b9c7870ee51d963c387648e7b1e1c39e47d18fa61f423ddc7d30f751e963e987a48e771f4c39d47ef900a1fba3f0c8050fc11e8e40287a28fb720143ed47e990521fa23c1c7830ffd) (ReplayFast.packedGroup 6 0x1bc39c85391aa611241eb88df0ec61cec43288e303620f6407f84b91195229e43988f0908f21cc1c983310d5201d403788470c6222bc45388090f463554224884507ae0f6445d8e911181229e318807100de01cc36c88a9033e2d1c1688b22908f21cc478887307260cc4354807500de211c66d88b7114e20243d18d55089221141eb83d91d2621d2453c62d0db21ce40cf88a6908f0e4c35487650ec21b6c6b38739033e22b239cc07100ea01cc5a48619168d149e44d83930a4e231c43983310dca1b7c4238d55108a162445d86310c5a1ce2423c7a70f461d94623473990e60cc437286df00ea01bc6aa8449108a162428e8847114a21d46b68d668a4f0cc437286df00ea01bc39c862d1ad6304422485890a3a149a608c7390c5a18c44398c111aa535ae39c862d0c6221cc6088331108a35546a9c7a70eca237a39cc8730662217c6b588451aaa1ce46a94d6b8dca1b7c2c488bb90e622ea463c8730dca067c2a1838b0c3223c2293c527118e211e1ec8846918f0d9c4634c479ace311c31888a89acf1aa436c838f1011311e6238871871e0e644384c478d52202436c88a90c5a229a46fc06f00e6221446f88e2914f01bc03988a711be21c2608c39b0732217c318884e91db0e6c1cc884e91bf08c416448bb8a4e14a442548478a4e14a446f8369108d22de457887b0c5a21f245ac83d0a5a2202425c8ed06d2212a457c63b0c62236a422c3310dca01d4037807311aa18c4316887911a20e6411882c90ec61e9422483d707b222ec24984b3115e148c46b8369108921ce1c988729167067c73d4873866221cc4598d57110a18ec47148b38dae22c63548d70915f149c46883d90a4222ea439c6d70d5201d403983991b3a01d4037807318220b1c334851990121e8c22343318d5201bc03983310c5a18ec3198639116222cc28c887290ef0c3460882c686630cc4354806f00e622bc31e86350c5e21ec46e88db0a330e646b586d718210cc603780730662146443b86350c5e23ac43f87f39aae08c41cc8d670fe521de28c806f00e622cc439862b04620e64458875f859236346ab45198c6e18f445943318a320cc431e88b68a331aa4037807304620e6416487651d2a01cc037823107320b243ae87e91aae1d7c3ec86df0b6a17c42fc88e9188e23b431788b486631aa436f88730c5e21f436b8d570b321fb43f787d90f6e146444085f90661146674b88750a3221dc708883d1d3314b46114e11820e384274bc4931c750cc640483310b693a5634486da9d271474748c4931b7913a628d84e89d1f0bdc12e4b6d96da0912746c59f0c5a16ea44fc341113d3a2e0ad8df49d13034c3784d0798da32c23d9c1511a0e0642378cb6d0de1099610c8265048119f610f867c8997122c26584f70f653a1e1ec8de2899713dc24584ca9d0b0e6c1ce89f08aa3154425a4e838d721adc5824e818afa121273fc0b1015e0904392813e9cfb086417782409a73037469c4e7b892615021e4c6a1079216a4015442b878210fc2154e798c3e37ca61fc221187d39de177833d10490f6e01b85b107b539d618e8637064939ce073820b04260c7419285550dda399a558c5ed0bca0d2c36081528cb307ac1d546578cae031c32c44ef85ca036c33584ee89ff0b3466244fd89f213f427f8ab0981717446054e658ab607126fdc2191cc91f463e88584994f329c3ac8dfa976b01bc03a8bb49ce3147c1054e6f83b239b6264813a9bc3153422a48cd9bc22332402c343100939ae02a80510d3e1a6c2784e69843e209a62dc2e918b5399e31b86e69ccb098c72c4e638f26326c61a8791001204ea730c59d0b75397e34f869b09d939762cb85b29beb0bbc66845ed8bda1a6c2f44d4383962dfa5f9c71f02712fbe21b8622979b18f404a845696df07446fa4b6d802600146a1415980a2013c0ac41698916129a060c0c1017a015402881690ae52dae02a8051092213b20b4c49909d905665e6815902d205745b5415980a22f340278b6f02b22db25e6c16d02d605845e64b7784921c940a04b7580a6014435f835296e7014c0278b7317e62dda5b9c053009e2fbc5ba826916e52fbe13a828717dd20e672288389cb716742f5423984321e3c3ca874318ce1f9411c824506b2180a02dc7070f26016c1ff4e5985c6209a3a7c1610e9d1bc637882429caf0e1c15a4e558432302e178824297ef302c3d64bf397ee09b45f94cd78606335a729c0bb01721982728c81504ad0e860ed82f30741393e0e880ef0281393624d83d50d4105d60ba814e8cfb0ba412446798cf21b7c33e4e4b81f213740a94e4983ae05024dfc36b06ca26fa723c4730c360f5421d492d90121fbc3074843908624b447c8107132124b608181091259210e48a896f020a28ca41cc8391086042441f4e459c8a214408388569c8b041408188869c8701440644e4180a6032271fc80d0fae16ca715c07b073a38aa71ec6b50d9538ee2908c569c7316642d94e378aaa163a71ac1e11bad129634784a50b6d38ce37281c1037e00fc04d4e318b3a16fa717c7a50fb9139e36284e69c5b0f841f7802a9c5706cc62484ac99ef006467b4e29805e0202713c7f50d1612a2635cc6b00b9389603582969c47165c35288069c431f442c04e1f9b5637026d4c5270f7d145628a8da89c3b1eec2534e1b8ab6115270cc5230969))) (q (ReplayFast.packedGroup 6 0x5d22f4c1eb19ad149e2f88dc28a330c146ee451583de32b2198c54f1bc90b4e37587fc85a30e3c42542b38c5a361a115c6eb0a29083630e8c40814318dc3158635010a028405d884d0139028631b862b0c6a021421d884d003a027a042c67304c6026a01cc085007218ac293862d11ba226c037807500e618c443f839904620b243b286a916ae1b6a042c0390c3218ac293862d11ba226c198806f00ea01cc318887f073208c416487630f4a11241ec88c30c1201c4042853b17c1021603a806f066201cc43f839905921d8c3d284470eba1ddc42588ab0e761d7c422884d00e201bc0398861035e15ec5fd40398a4e226c198843d0d5217a436b803901420834042806f00ea0cc431d88dd1766355c3f887a51a4a1122106c03900de01d4050889b0c6e18cc5d988e304622212050c89b0a4e17a436b8331087a1aa439c80a1010906de21d849302cf0f1c25c40a18c66226c29382d30e7200e4198843d0dca1b7c03780730142059c5d8806f00e62ef40388ba317820ccc5c481b5175a163c2bd8879046223420b3c07100de30fc05580c708e611bc15782b1044a067c2a08ba117522e9434e8874815710ec01483d31af60aca050c89b0a4e1ce44768167113600e429382d30e7218cc106806f00e62f04198843d177a02ac00e843b08de2ee40508b6900762ec41998b88815700e40378073177a226c29382d30e7218cc106807117462f04198843d045611bc5dc80a116d22ec40db8333171203cc03581268143028400080ab00b908ae037807300e22e8c319889b0dca10ec29e8027078e0f345db8bb1036e108c0358bc3024e16c45c484b910850836037807304562ec2055c0a1001a02ac03780730e021c2c3c687b107fe121440f84c9097e15d45d68b9f177e05f41064263803600740fdc2af018e10ea0b3c89b0a4e1ce461f85e9066210f40fd80c7060210ec1e6816683f730fc198843d055e00a421d847308de059e36b807500e617b447488b102cd06de11588ac82cf166c30a40dd8ba21bc201cc89b0a4e0b4c2f486d7066210f4354886b05a200e4042c87f0c7e0e64432403980721b9436f80df0b1e037407080b90bd20b44198843d00ea01bc039863302ce02140db8c07180a2fd42bd88790fe623420dbc0b90bd230fc158839304c5059e050800100ea01cc04f801b055e301c5fc8b7b180a2fd41158bf7103d00e62f482d1066210f4372809d007221fc31f8399109e1de44258873115500e6198843d013a1b94319803910e621c201cc43d013600fc01c809d03521b5c35480a1000202a4038807500de01cc4338c0717d62fe45bd8bd9036e08ac5fa816700b21c1c3a081fb0af61462433c43d013600e400d809d187e0abc17f82f510f608ac433487b80e201d45f18bfd17fe06dc1d98bec90e7067c2a142d1866201d403780730c7618dc16888dd17f2355c3f887a5089216c4604486b9136149c198843d10d602ec06e843b078e0f34211486b866210f439c87470136007401c843b08de108a426c19f071508ae117822b10f51ce62f486a9072621322f4c3310dca01d4037807311d61ce431983990bd120f641e88b3013d212e03880731ab120f601f8da08ebf1b9436f8d648ce702e405d82af005210ea169c52711360cc4372807500de01cc41e82d311d61ce431985e991b608c416487630f4a11241eb83d91182124c25985230a42212a169c89b0a4e20f416985e900e601d45fc806f17761aa4198884d087a1d7c04f803f0ce51d7e03a807300e22fac0378bbb037219ce1998bd88bd30b4c44d852710e618cc354883d109a01d40378c3f0bd202e415782b10036098c18d80e117922ed45d982691159098e319807100ea01bc3398bb5174e2ecc5e2838304c6229c45680e3052119ce3198331087a01c403a80dd013e21ac1c1875e8bd3226c3548527107a213461f82d310e62204457807100de01d45d381e9187e2ed433982f517922f2c15785c9004208944748ce108ea17a2457c06f00ea2ecc0388ba703d22ed43198bc504c622b4148804f0cf211e418080c8914f01d40378bc7178a0ecc5d74881987e18cc198843d00e201d404e809b003600e415782ff05ea1d7c435cbe517c6229c433c29111591d7e03a806f00e606dc44088a7052221ac433875f115b21ac1188866914f229c5bc826d17f9229e131826716f922066018bf118010b4e44d85270d520cc441e884d0dae10f4050800d000202ac038807500de01cc238843b005200741e6853b11022e8c5f08be901360b4c06e8be716e209e402e87010f1a10042cd8d9091030acc43ec2af05fe0e1a43ac5d10bde23a2439c6a9066220f442686d7087a18fc432c809109f01d403780730f461fbc224861507ae16542de484d8dae18ec31b88dd1ae2355a41ec39b07321ce441e88610c6e213a41ec3310dca01d4037884d10fe18cc43d8d570fe21e9422483d707b221d424984b9023212cc41e852106d22202426c3310dca01d4037863b0c6e23746ab87f10f4a11241eb83d91186124c25c811909662134290836911e51ce6475863710f9149e44d87390a4d211e36d873d035d1ce643983310d5201c403a806f0726211c45386310e721b6c404873d0eca1e8c66d8449116e213c1ec81af03620d9c43a81f501fe22d46d3473986620e4c42388a70c6218b4372807100ea) (q (ReplayFast.packedGroup 6 0x1b6c462877b0d220e0246cc43511be236415281a50a9a00ac1fa845691bf0a6421488df0d522bd41c988e086330c6416e48e191622bb246fc29908522372466c39311992376524896d14961a942cc83971189236e3548299115a2a02469c3e70b7d2336466836715d5233635488b091970e3c1cd8984918f0124643402f8522011401748c58dae364245fc1f70fa122f61b38ab891770d9c56048b79aee00d2457c38f07362622455c8b114b120fe0c3883e914f22c455d489d9b5e16d2448c3931161214e45888e0810313cc28084f5119901162a6842908ae011404083e703260a6445b86a911a222ec45888ad14f10206022854d08ae0f9c040470f901a1b2a040c1a706b214bc69a853d03260a6421483610e1e227404086ef07261a9c36686bd0d7e062c448892f114e0d5c1b284f5123902061c986a707ae0a6437482dd062e22ac458885310b6020440c88f891570e4c1eb885310b6020440c88fa913b38040d5c1ab056922464588843114e140c27a89368e1f10a40c982990e1d21764568a8890b7062c20e818690a71a9c27985010a06062c4a188b1129501162a68457086a0a640d282a510a6153422b83e700890fa61cb896e808b1a9c15281a50a9a115c1eb8193086a0a6421483e906b200ac05a83610eee011442d8109010207dc5e98577179d216e42d88b110b922361c9839712d5222e5198a3710e71a94458485388520f9c1f4802b110e22fc42b88bd0d520e6c458483980a2013c0c48839114d1ef61cb897281030424040477787260e5c4284045911e22c4448402f808a14bc0d3802e8e6b0d7c4b34677860219da387c6a7110221ca309c7bb1b81069e00d8019056a030c0d3452f817202dc15a8025034d0d66079812c805f10cc148854d08ae011421e802e820313ec4944083830e14ba040c4af0f7a1cf401ac1f7035900be0c982990dce020401788d1119500be4618d35056e0b7417a82b50042009411080c9025a07740ab8359006a041c0848101005e020c3878c850e6a184c20b841d162a2c5c7378b0e8e6b2d645ad8d2f1689020637382b7010206ae17a82dc8103230c69a82b50042009411080c9025a071c0ee835902ae00d404081ab12f102065a78b53169a2d0c5a580cf08be01241778080808b0a4429e854d086a0a6415b81a507060a943738045005618561f4845686b32cfc59d857b1665055e5968b2f0af62c92076cb5516ca15ec5ae40458d2e10a400b805100a60154096835509e201540298051009e0114355843d08ae0f5c30a80ed02ae391439a8109118a0d6444e473580a60144027802f10a62c4c5888343161d055e59f8b3b16722cdc586845f019e076c1778e2881db2ca45858b1d16562cb45978b21164e076c0ab80d508d203b426482ef1905185635686ab110e223c43f88911116166430a848b1b261fb2148c1930a9a10cc21a829900ee112c049808d05220cac42c8a4f0d521ddc1cd873511191dde35488aa8e6b0e6c6b487350eee356454048ab91662612446c8ad14ed216615181a301910cae469888d10b222e436b889a852301dc14888ab0b82064c14c8429116e1aa446888c70dae22bc4688991065629e2468c38f0736260a465c6a9115a29fa309c6130aee15f45a948c7872629ec4c9832b8656358c6a848c385fe37ac0f3801f019122ee35488b314f522de519896b143628dc44086a50b320e446c848ab853210a40d282a5005622fc42b888707361aa445885c111790a462e08290914f2f445ee857b17bd0a46353807703260a642148291114e069407981a1042222aa45ac98b06b225ea459c38f1159229e3538193053210a409688a7034e0774455c393115622b44c4898711631b5c457c5991b2122b636c8d5c9157042444d8b41167a15ec59a48a78d4e064c14c84290546068c0648211114e1b5c44d885b0b320e4c6c848a790ba04240fb8b3511371a9c1cd81091c292216180865c85231a9c03b853d03260a440d288810eaa1b6c39e8d5112f121ce3aa86dd90361ddc3f48a630c2a1a442cc8381143d0a46166807703260a4443986dd0cf222140158dff0dde1af436686bb082a107a442c8750d4e21440fb8397108d220636c86d7144121fe28084f5148921ce37386970d5637ac44c802b04420a9469a83550d6629a23aac397071a25a2359c35f1431184e5a8857b16c10a46166829106c30774108429186021904353829908521d5436e865d0cc221d43748291005637fc15286b30bba1b04361887309e614bc211806b06c229a443486130fda1fbc40788091b7e0e344d8486986da26ea148c04f00a6214414881f716e621a243dc6d71b3921e6510839112e521d636b8a6286c328544dc836114ad21ce36e830110e600ac6ff86610bba107a439c04f00aa1082438c1ed1a551c560e9871489971adc265486b81aa3a02433c4731cf1016e06a805a8e9f09c43a74865809637ba2b1c45f0ac5218606a8d4090230764408484f85d6351a425c46b1a6521161378c388df3035437c481f83aa065240cc36f137d1ff60ec8d228fe711ac6fb407f819e01fa3f8c2f91bd11de60f18df88ec7075c698475f8dda19fa3aec6350cfd0a76175829c8e83036440f456588c6206203ec1db0ac900be017807c8e73153c439463f8a9622ca215c45b085513fe07084fe8c33156c5e6417583be) (ReplayFast.packedGroup 6 0xd6416d807706560e141d58d9b01020854028804f010620e2168c6d70b320a4661885b4808b1bb43738697070a01140288053017e22b2022c313008a0c1c33d4159805e0e2c0d2843502ae008400b8051042a05620abc02f08660e2c0d180ed870a0c4c02283070cf101be36b8599125901161898dcd019100be076802f008a055c0388299085201bc36b807111121d541c7406f8d520a4403788b311490a46354807111662152037c6d700e201bc44d415780e201bc43c889310be23044548d691ac20b42022c04506aa0a42022c2a5005e01c403784350a9a0a440d281570d5a1b9c022844b012616fc0158e6b105a20cc417882b106204241cd81b118923702022c0450521055e14881a50a9a10cc21a82a5005e0a6421487770056216404982dd01ce055c3738045808a23620abc06f0d56055c46a88cd11b91dde41a88370eee21ca50fc1f703ea24f250ec5950b7d059e015812702cd286e1b289428b0316043e7c7cf0d95285625984b5078e33d23dec3930f79278635186a514ad276e2ab89da834f155c249854113c2069c4edc9db01e636924f0c433086a124c0cf81a5011a005c4edc55707ca315c25c8523024d02360d282a50aae2164015808d07e6115a4d9c36d136527661b189e0938738f452f49bf86ca254a4a5c365129526f635586eb0dcd126e24d802a91231aa44488b00936f081c58349b187ae18624c8c1fd0191262e101812a907f1a9c41f48af87261d5243cc8af10f1262625689878f761f724c2c3d5078e16fa33bc2f50ced089611285ba93071b0c1a7497b88e619d24bac393072125c61cb897092d30e4c48e496786ce2b1a49bc6c10bc924be1f38e3092531b5c08486f3118a1edc2ca868f095a0f5c2df491d872e25da47dc8c314c523ce46286f30d1e35e2478c193006923be6bb81b291db1eec25648eb8b2e17c470748e78b36231235dc6bb0bc922ae35383911155238e1b1835713852386177874e91b7276c1178afc91a7042408388fe91a300ac45ac49d0d41229e376867490d30d9c57b485d936e0db45264853893a052c6cd47b38d52230c1c988da8ef707dc71046cd81b633222c8c36306ce276218cc36d13710a8e1b68954840f1aac6d641ab911a222a0ccc6ed0b1d00be01780ed812a0b7407684330a9a025415181ab033214f40ce86cd08ae081c3548193053210a41f388b306ce1aa44488a82840f064c42940ed8866153404a82a3035606740768319012a0b7417a82b5040e006c4de8591025506ae0e181c10a82128416e831905ea039c15a8ce1003607f409540ed83560a8c2a68433033a14f40cc80ec8bf721a453040ed812a0b7418c8ce101ce0c5436686ef0dce1ab42fd80ed149d1b3635586e706320bd467082b501ce039400d8e01137a04ac36686bf0d7a14be3d9818e8633008405f82b4854702542a684330546067c6cf83310382150407a81750d3a0e1c0f0852f0fe20b720d5c433086a06ac3bd80950a9a070c0e0854101ea3064376885d00360c6408a82b50186084a42ec85d025607f445341ab88661dec04a81990356229e010831305b91dee04a854d0546067c6cf83310382150407a81750d3a1dec1c38e3503c214be02988ac805f153401785410d3e0a442978a3d11a22b0c35482990852234c453452f805e0a442a685410d3e1a6409784290a5e238c46982990dce0e4c45a86eb11c1238e353829908521d5446988aa91931b2c35b8a468c27150434c86e68a5f00bc2a6854114c614bc30986eb1185184e2a6802f025e0a4453188af15c61a9c4d38af50212184c464452f8d3214ba464ca8b0db2208242ec2b5017e00aa30acd19031514be2a686e6852315342a084a10d3e1a7434c812f05320a941c386e710ba185437584350852230c297802b05220e4c45ac6a911b5185615282a308660a6445a888507261aa421a84290c2a2b0c4538291119200aa30ac6a90a9a10d4214861511c20a44015805300aa17bc462859b11cd238635488b111c2238c4758109134523ae36b8e1e91c722c456d461591de00ac049861491bf0d5c53948b58dd20e4c21984350ef634643548429116a00ac14888c311b722c436e48c386ce2c1a45ac053017a22b61a983aa90bb15342a082a509421a7c14c885c910f0e5c4ba485d886a10a442e888d1116221c148802a90bb1a9c1c88429113200ac148883f9156298a0acc12d0056013c0ac883e87030d7c50a429187ea16fa017c299032600bc14886eb06aa0e043548393115a0d9c546485386ce0e4c354829910b90e063aa869110ea10a414c838114c50e3e353838086ab0e3c15281a508660a44375854d086a14bc1aa46dd86ce2c02297c36711e90e461cb8978871f0a940d2854d086610d444c835590b200ac046861485230e44148854d08520a640c98d35194610cc29788c30dce1a5c1aa86ab0dba0e3c1cd88b48dbb1ab435486dd11621aa44568a848dbb1aa44568a8a85230e442a68433053210a437386dd0a9a0a4236ec7770db91dee04683188dbb1ab4354885311dd0e460c9854d053210a41c88d5f0db91a4635186a714750e0636d88c50ef61a441c08a228dbb1d54440888b0d4e1b72465c1dd01910e462a6843311320a4642c808d0b1e039c16e402f83260a4401788d90722232c46d439188520a6450e896d110228c452583910d4e)))) (q (q (ReplayFast.packedGroup 6 0xd9c022832a8ce71b44580432b8ce61a9c36b839b10421eec3d286db0e7a042421486770d2601ec2f7889b088e06cc0c981f10a82163c24483d3095210ec2be832b15d51a4e35383298dae1b6c3b98aa3153e0ca433dc6bf0da119de353839b0db61cf408486ed0dd20e2c0c9889b00f600d454d46738d4e1b5c1cd86db0e7a042421c8429141a17be353882e88731bb4374838b11e2281a1f4c6a704620b4419a86930d9212a21c7c1f713f106ae00b81ab0dae1a9c4f9839d046b20843d28429145a01ec22483d70b8107ee1af89e28357005c21481ab0dc21a9c52c882f073a27ca0d5c1ab002e0e3c214823503f50e3e1038e84846b1b5c353882100de1e943208a2d07b2112403d89f1044b1ba433a41fb840e295a0d5c12f008a04bc00b842903561b5c1b981fb145a0e5c1ec85990dae1a9c41086f300de1e943ec82ed08923a1c2d9807b00f2086c6e985fd046907ee0d486a7144e27b41f4807b0db61cf40fd8225032615041e9836192f610ea112cd51035e29240f8819883f71bb41c58a490307064c6a8417583f6021461f80ab033e0cc40e080c7018a15040e183870d3a05d4456412f802e07ec112812f0bde060c1b089930a9e081c45d436186ce1aa461f8299054a10a41b089ff072a0e3a0c1c01703f608941318085054a25ac2a780ab033e070421c81c307f204ac0c08183084117be097801703f608942f78ac30d5230fc14c82a5085219ca2f7c429002e0a640fd8225025e17ba339c6d7073621cc4738d9d156a19042f645ef93d20e7444545338fb23a1a194c9fd14de08c41948334842b27bc1ce8534825f005c0fd8225010a30fc14c82a508520d8409782150d4e14cc1c98b07071f22c4462887b134216542cd86410a9e067c1c78af88a6714cc53045b5840a04aa10ac12f002e07ec1128085187e0a641b386a7054a10a443a853313de25cc1ca854f033e070c4108541042a03fc3dd8489095114ce3538533072a27b44f3895d07b2353c2a7819f03861fb42a080ff0f6e1224256453390f6231445886410b2a25bc2da854f033e0e3e2f7869d0a8104be00b875506c23a140fd8263035204b41128299054a10a43dc812f160d0d86374832b087600a433b82ae86571ba44bd412f872e1a9c14c82a5085222c4097832b0a922334462887b11ce165432086bb15cd0cae0848397053210a410386a711622bac1b086ed194a0caa097c42905320e5c35388b10dae04240fb812f0dc614cc1b0838f11ce0cac36d84f30e7a31440d9807b14110e3e1cb88b106ae29b446286bf0b2a1a821b0c6d714162a7436d807b0e7a06ca097c1f70aea10a414c83970d4e22c408481a9010a19cc61f812f06c2081c5c18a0b00f62a72097c429072e1a9c45882a50a8204bc34e869f07a60e3c33d843b08e617ba3dcc1a90d4e21d40ab8535116221ec46285b50c82165435d4755802e07ec1128754842b13cc3538429025e085437685888eab10a414c81aa8a6b1a9c29a41fb804a009c0fd453593de294c51483d900f620843d28448844b098c4c2843b044a30ca151c9ef145201ec42341ab872e0d9c41f40178356005c10380458a6a0e2a00bc017017d00be2f98e3c802f23ec0228017005e06ac21482a30dae1a9c3dc87710d5a25e41c988210f4a0d9c4d0898d07b21d523dcc83513390a8e0d58397054615241c2839f0dda20c40f8858e854701140d5883901db21741b380ec808b005c0228b0706ce00bc3dc40458356005c017883710720a8c0228976854720e41b382a2906f06ac41b4839862e0b5a41bc3970dae1a9c36d82d98e7a1e140fb839707160e140c9839f1aa20eec03b830905b120d61b3896c90670d9c53148318dae1a9c36d867f0f0a0c241dd482f80de20ae32086748eab112403b82da835706ac00b802f10561d5441788bb146d20be730882b05322234214882f0d520d9c4738abc905f1a444738a3490571ba42dd8e470ce91d563aa8b07002e1d541b3882a905b38b42e0482b805e29843dcc36d13760c5c3d9c2971a720b723aac1ab002e00bc3aa8e6108520a643d986a706ce26941c988e68f671a9c1cd89288eef064c09747558852005c14c81ab0eaa00bc1c847718dda152437347558d4e23142ca85ba8e8b12840d285408d2f1dc43b987bb0db61a2c25645b594a6239c528432b8dae23ca0d5c1ab0532005c152802f08520cac44685b510e62b0a2dac6a9156e239c55a88c510f6165432086bb11790cae0d583930356005c017842906561ba42da84f30e8919ee33d88e715ae13d4574467b95ce13d456a45b5853216d443989a710e61aa40848aa107b212bc3dc87bb0fb6208434485b711b60c5c33f45b595fa0a644d1838f8dae1aa408488f286b336ac257432b835610a414c87b283570a6400b802f08520cac0d5435587b205a2195c8ab14c50a961e6846f0875085628084f7159a22c4564415986da27020abca57123a21cc530402f8a9e067c2a0838b0d3212841e982a50dce10ec37680bb018a30cc04781c3038204541094017805e213400b40ed86c6273a05fc967147902061d28384808b0d8c4ad4017805e15341c581a30326081c219804502b2005c04088b901070c4c16b4081911a1aa445d86d701da215c16d81f700ee211a00bc02f086615341c581a3008a14f40c9820702ae005c0288055017e) (q (ReplayFast.packedGroup 6 0x1be31a83e513b612e401f8456805f08a435181930dae198c21480230de6208440787d90e761e940d88d51006a0b6407f806f10e612d425c81b705da13cc1eb8459005e378c326875b1ba5008e194843b0052008c00e81670a3e2852194c6ed017606647388588836327ac512807b089206c41eb80ff09710b66513807b13d90b2631b80170d5e1dc431f82c906520b62195c6d70d520e4c410873b006a03fc08184b50a46254a16cc6d707261aa436d842911220a6457b82d913550ca61b382c9802e18fc35786370ee2278431b86d708520e444bc8a59149e21cc36d829905b1098e18b82dc846b38743ee4229872e0e544ae42258b2217ea10ac36f123506ce1ec8da2835709444c14183865e201a05fc06b0849011606f80968073041448d401780722b0c00b86370c6a02fc01c8045132d02863b087ef059619dc307407989922e62022c0a1008a0e6c36b86a9002e00e431984291576060c11880790c6a2a4431a86df0cf61a5a0c1c637140102861b3804480f301ec404806f0ec21a4a022ca3d0073005c31a8637085202fc01c89a70c6a18cc31b8afd008a2844550839b021208d2022c875042900e621486d7008a01e41cc81830356005c31986370c6a02fc4d18183008a01e400b86370c6a02fc05080390dca06ca103c7e50f2906ce03d810907321b5c353874508522024410889b0ec21e8c39d8193088e06cc2a0838b039203641e98299187e098c21d88e7058e0b2409684591bf62e1a0c1c0170c6e18d405f81830c6a263a0c1c04500f2005c31a86330c6e1b7c54f810907321b5c353832910421bcc3dd876f07d101e600b86370c6a02fc4b282070852005c372818307b2011419580790736042431b803906e6220c1ec86d70d4e01bc40488b110420bb43ed87bb0451081e0c180170c6e18d405f80450dca1b7c4af839b02121b5c35384291162208414c873b0716064c0d681f1071e0d9c0fa858d13f614ac4874183802e18dc31a80bf008a081c31986df03061b0c1b386d11415081e31b8207044a12bc4b242299d0e12b41148dd3091a123c37b44af8c6a0a9431b8a0f07b218dc37286df0736042436b86a70852239c41082990e761eec1ab838b095e12b44fb81930a7a13cc245803509ce162456942258c6a18dc4fe42078c6618dc5064045808a005c31b89f2817f1b940ba884c808b10a400b86350c660e5436b8a2d0356296200bc207002e01142a68a3d017e1ba430983570da21afc4be40bf802e02fa103c045040e08922f7c365126508962148017147a2b0c55d86a9073601bc3208367044a2b1a00bc045040e005a066c0cd0cfd112e655867e87eb15343a28433033e21342a0869f070e16fc17f844b07ea0abc0e08439004238d21c2c6c306a50e0637d8426857b1264273420787ce17020fdc6a71c11020635385ef1041005e04080450a9a26dc04082bd008a153400b8429070207ec4268207053229a41c9887283f71534214897912ca08c41c2823107261b5c35381fa870b0e4c36b86a70a9a10cc21486e910c622c40378809053219043ed838b06ae378c0d1898107ae1b8c1c24381840e2c020fdc8090fb61d52040c36714c60af40228433002e10a404081fb0701184e0cf861283f716640fd83950d4e231414c884d0e69020633989f3072a02023aac5991bc60f5c22b86750cfe01dc32083090c1e3634165408193e621d42cc86a7118a01bc3aa82990c8208b44268081070a255442883a301921dce18d86788eab16642a68809118a01bc3ed82990c82378c4268081070a0f5c42886e38746115c06480e10cf119ce2a6874512de223c0cf884d070e0bfc1d282af0192006c21cc08b0382262c0e142bd802e0af421c836711be36ec58345ef8f76384221cc017008a0af41cd86a708521b8c21c85ef06ae29c22f7c39b0d4e10a4339843991620a6421c839b0bdd10e636b839b0d4e1b6c39e86f30fb204242a6838b0872064c118889b1bc601dc6b746738a9a0e6c084875516021afc33947558dae1a9c37686e915d61bcc36d87b70e7a370401a877715b11b8e00b8367057b298c15e842914b20e5c2f742bd90ea0e5c353842914b222c436d82990f0a1cf41c5819305320e141cf83970dda27cc52781f71aa20af41dd469786ae29aa1b0c4491c5e16da11ac07b0469060e1ab89f4825f26141b04045825e21340228997008a2b0c022812f002e1a5c4c2843b0dae28f45498a0100f60e6c35486db0e7a25ec376838b03062aca34bc045002e10a435d86e30d521a5a371c9e9146628ec1ce86a500de1ba441546bb86ce28f234bc6d707361b6c3b28a9314022aec03d823100de1a4e16586778c8214d61848678808b04bc4268045134e04bc426804512f214d44c2843b08e608941b389aa8a6b005c097884d008a25e41b389790a6a0e6436b8429131e06ac4d145358d4e10a44b089630dd20e4c41741ab87b21a9c41086f311621e943ec844905823a1a022c017008a06ac29a8985087611cc11288c28a6b005c02281ab02120e6c2148a11154201ec57e82358d4e08c41ec869708920cd43d1868d101106ae353842910ea27bc1ce82350a6901160978017035601144c2843b08e6089436b83671546284c03d889b03260e2a022c1ab025e005c022432b82120e6c22487a10f4e1edc39e84ad1ad212240c98540808b) (ReplayFast.packedGroup 6 0x20ca097c233079e14040cf838b0532153c35186d7066e0fd437988b10f6e10a42a287390912157409743cf866e1aea119c02f010a08cc58042d194d20d5c53a4233810a284c0428233160d0b0e3628c4c8467067c1c581570042006c14c8387072202142bf8233066e00bc2a7819f0d4a29a41c9823111221b6c1e784290eca2a8c39c87fb058a10e46178535161108ce0428ac682ef0d9c52440cf86ce28ca03fc39510e61664352881b0fd2184423387f5100217e418681770da61bbc3388233019e01fc1ec8711090105de2fc81770ff50afe35282bf0fea206c16888010fd219b415c83d2857f0b0c40087d70fd6384c15f83d28eb70b84653475581b619a41738c14879f1a9436b83ce8e8b0d9c4f4473d8a0a13dc49a473b8c6a305a1c8c0250721059e1c9816681230244732473789260e6239ac1f90d4e388237bc39513d90fd61c983f48dc711f43e845ef928a0d9452c42c38b3219b415d82c3113a0f4a2c8c5ef147915be35f84358a5a313a1e9c5990c2105de3738e12818337f40ab40858a9e067c355808501821af419884990ade1514726843a8183153c0cf802f07321a74249849f02ae0e2c060801b187e14b404d83f902ea0a8c349857308ea0d4c0bb842082eb153c0cf81750a850e662a7819f1b06151415184ae8183153c0cf833707a502162a7819f0d56021429686e30b221af419884990182352421a8dfd073116462c880850a5a1a7462746ef8dae30c471c46e78eca1f7a371c1150122070a369c39510ed02162a7819f066e021471d83d2810b124c0424591833e35246c18433054615ca299c54f033e0e1c34982a303c2150c22681c086530f9419443d387a6055a1fbc0550e450f3e29986f28657108c164c3cf082904ae00d8025025500be19b819f07ee00ba095c12b013502160cf854f065500be01782a30d26067c04286bf05921642301c7e50c0504be254812f1c411a4e1c58db7070d160e186866c87a7006c01283d2865712840ab801b07a506c635e86d2810b0fdc195808513e229343488395036102162c183f7033e139c349832b0a9e1ab4017855d0d221bbc373808503e20fd443a8a3d0a023882042c2a3038238cc05c80bb070e343404287808b07293c195c367072621a435481b189ce0fdc349802f0afe1ab42a786ef0dce067c151855d06562c24551847d0b0607c471980b9036115fe36b8b0686570fdc563819f0aba153c0ab801b013603fc5848aa308fa15fc27a8ae509321b14195457f8afe1f343da8e268d27067c349469788e210ea017c19f0a9e00bc2a146778b3a19da349c6330b211a362ce85bc8cef104449b46738c66398204dc1bf0386037c04d460f8d0e07ea2c8c5910b7517ee1c9839513e1139e1f384e68b23168c0ab43d382560f4a28fc6b5157d14361b1890a89cf18e42e044af88e215ca1fbc3eb07ed123e1ca89e6891b166c3218610888f24641ae8a1687ef1564249863f033e12cc2a282a308e214342b9412382460ce21fac39513e50fc61ca89ac87d30dbc48943d3866a0e1c0f081be873300ac1c8c19b02ad0e3e03a8dda86c30d9c1ab8365123d0cd60df81c301be084a195c6ad0b461a82194c5590232148c25d42d98d8609442ce85e685931b7c36842c18d7e148462742a383de0e1a0ddc639125d06b62928c28825f03fc0f881be80df14b461440358d7a313a017c54f109a05d431c83f48047005c2a5802f0dda124c2a081a30e8a18fc0118635035900be00b86af0a9606ec3748e67092601bc2a081930c7e00bc3de812f006a25cc5258a5310ea07dc35282a2806b1ef4374854b092615040c98af5006a0d5c33d897e806b1aa45088afd04620b241608034859303fc0818da70a4a2532160c7370e7a1dbc36d868d066906ee01781bb14c504be319812e837700bc46141b78c661702017c017005e1ba42908c2283630eac1c341af8462284a0d3c36d1369059e1ca89ea82af21f41c5408d80d6108a041c6a3193d00be00b84930a9615040d181930e8a18fc01781670106008c53489ab0d520e6c57b86d71aee055a041c16714d2005c249854b0c7e1504219843502ce00bc319808d0106069c41c836310dd023631f83931356152c31983f1092612e40d786a901fe15040c986d7116e2bda041c63303460234041406f80de005a0b3c01702ce01be249854b0c7e01bc2a041af833206ec6134167835e0d9c0b341af86ce005c249854b0c7e1d142a081a300461a8c01781930dae0e5c410873b149e055e1cb8633006a03fc25c81b707ee0f1c61980a18b4616ea017c0170c7e124c2a5854100de06bc2cc80170c7e0b24249854b0e8a15040d1802f02ae0e4c35486d70852008c0d8898d133a258c11886f310121f640508de307ae111425984f30a461f440fc88fc8363005c249854b0c7e1d142a081a3004606bc2cc82c9005e055c21481b1140e2a6c118807b06c20f5c41e84b30a46083c49f81f5175506c6249854b0a82064c19541af805e2c020abc1930dae10a44f089f104520b640ab86350dda06b60cc81b10b11055e4bb8a5713c21b5c52686f31042055c0fb87d90e7606b40d780ff058212e41eb8de285b325dc0c980231456293403d88210e7635420d8c51f0416039c33f402f86ce00bc0b3c0170c7e25e2017c2c9002e18fc249854b0a82068c3a28373005e))) (q (q (ReplayFast.packedGroup 6 0xa1c03048b1806232c2456c3070cb922ae0f383831a4d22a613c8058914b07b40a842a1971a2dfc5c08b8705422e22451c0d919f50b3616682268d9f1b3c00c806c913b088417e8256866b039466f41bf866a077c0df474581ee1d1244dc46f079a105244cc5c91caa1d443f386008473173411c8400912735342008891801a004c41346978d2e267c0fa89408d2f07e40fb88fe878f0f1c34b488f88da193a446c4371a91222e182825c911305240c7488588b6120a441c6df0b750436015810d067121f63528e070d0a1a0c14843cb8c66028460d85bb06720f2c021810d00550f5634f85410a8a0f5434b487b8aae115a3f7c5290a190f4e3f783d286b70b8c74442bf857e0d8c1ad8a1890f3036c6764877808e32ea1edc43f07b521ce1a08d1c90df0bf4064486988c60f0c1ff486383a204ea42fc1d919f1217630f888490b318c442bc59f0b752156069805c90a31c1c658484f9132213c029805106ae0d4c451484f909e23d435f889906ae228a427c367113110e62ac8438908f1a6c1a946ff8dfe1b2a1e9c3d305320b5a41fc3011bfe395a41ec5e10aa120de0e9884e8373153c0dc4229872608a241ac63b0b8105d62a78174906318ec050454b8a9636ca295c6bf0a5520a61798828847309fc11c482f809231fa229c0491cc5114622986e508a120ae19e8e7c80b7056c02d8c35101600440018d3a903701c45b745338a66005a40cc317052d1fee17d8de68897112c33a47ed80d6052428d818c89531bcc3db84a903f60cbc1eb8a1d100d1f560a58e5e8f7f16ec3dcc69b06a11e9e12783a88f4b177c35047a383de0ea22f5c6c30bd51e862d1876e8793042c67740ab9d0602aa1c8c3c906ce0e423bbc38d13c91dc636c86d715151dbe31985ba8ec3394c33c4175833a05d239bc0c70e6d1d160f2814e8e77394c688473781760c7238ac13b00121f4a388c353069e07ac0a746918d521a42375c14905863664369c30304b112be25785448d670c1c33046138c26284a163c54f0942067416386970a890b1e2a782c70a8210ec0ce8c328d330d9c4d9469386a618fe07c86a08c272c1c14d8a8c8313050c0c44551860a09620d3c367034d05660ac836713b114fe36288b48a6715546cb4095812a386a223c447042b0d9c10a450d840a162a258c36513810f2630988190a190e4640c836d12010d8607a86a08663080c4c8415982b229a2163c54f0a7d0afe47189c08553087c38a417589421502055c6b515bd01de03b84f3015504ae23a84248157067c1c5815701560aa415f40ab802e0a8c0ff858a80ef01dc357801702ea02ac1b3812a81570b1c09580ab00ee0cc453180170aaa16641b08d8f0976299c1eb85f91c7e23221b0c59907221abc00b8555024212c424886c509662dac1eb83c906c217cc2fc8a5a896321d43528a670bf2232440683f50fe90d862d98c1313850cc609580ab0d6506e60cf854482eb1bb439d81748257005c198812a835f06bc534412b825601dc0bac0170926067c0ab80290a6504ae03b832900ee0b1c00b85551b720d8400b855500ee04ac1638175037215442588c5682eb0e441c3838b074a30fc0a78174896312c422b45518aaa1b7c2c94361802e155403b812b07220b1c0ff814f1b7206d41c58c3f02eb0d4c34e8c56825701dc05582c702ea04ac62583608257005c2aa8551025637241b08119031504ae09581be8aa3005c102836082eb005c37582c718aa005c03b86eb0aaa0b1c0ba8593036a36c42a8461390322462299c5550c7e36d42a242c780ee147400b41a9817202dc1d54175802e1a4c15181ff1c6d04ae08c8360824708142c940ab824601de03b8337002e1bb40cf853302560e2c055869280ff0d9c4f94077866e05d400b85750352067c198838b058e0a6403b861300fe0d9c533407f906617e436b807f07ea280c35b80828c2719c4352861306ce28e2338c6d71585184e36987448b6b14a46ca443387b22a8a198c56706610b1e1c880170aaa055c0e081c3003616d20bcc365147505d61638433002e067c1c580ab0d26184c37683370257005c2aa819f02ae006c04d838b187e00a40958175040a15a42c9843b02f2151434e83528c27067c1c5829902ae15fc35280170aaa0cdc0958205038201dc50986d3161102ae00b8555018a15ac055873888670b4c00b42c788660b1a308c06b0a52109a163c2c7160d14ce31a80170dda067c299802102ad0b1e00b88f5058e1bb431a85338aaa067c30983870716310c2b4856b1bad0b1e509839516120c3400b8555033e0e1c1c5829905fe0afc2b581ff0e72070421480771a9e3634163452b8dd614ac3df4433802e10cc226c6bf0dd636a2219c0170aaa14cc4de42bf802e067c0ab8c430042032421985690e7102163ea8526805f17c432182be802f021400b802f089a14d61b38a58889b045c1b78944810b005c042802f160110e608c8e18825f19ac60a4017825e021400b8af6825f0d9c097439989ee2b4a097c01701830cdc5274017873204bc00b84910d8a1abc06043cf80d60a4a1ccc737025d005e1cc8737002d0e660cf84390661005e1e78085033e153c1cc838707161a4c34c82a303c2150c0ba81c1002e11346304447937e29a21b0c361088d03060cf80c0887315c434943cf824604ba119c3670d6504be119812f066e) (ReplayFast.packedGroup 6 0x171c5ce85cd170e0c1402987970e16326c22e804d01b634fc4d18b6701c603240e381e10f220b945c64207840e100211cc3fd00da2e5c20e8b8f077e0614071845d170a152401b827f04722e1c1458c730672006c2a885c30d1a10044dc89070f2a0da430143fd80da2e5c20e8b8f077e2e74332841f170901b603683fc883f09fc4cf43fd87f613cc20f406d81c6013c22e804d007a20ac006801307862e4c27c865908e601b42e683fd170e0c1467880c916fe071c0f181e117322e342bb84ef17161f0439486c902ca1f0c284406d81c6013c22e8405097a130c25f8b7f1732077c0bd806d0e8a390c3fd8c2f04c22e041828b8b171a074c5c380db1cb113e601e882b07862e4c279845d07f62e740f985c717161b244da8405097a130c25f8b7f1732077c0bd88a500da053c2988c53051603e425a85ed09f126d633285c7136920ae4158b9d0b8e372c33289b58f2a1f9469489ad84fe2e12415c0e308ba196420083ff0b9a130c25f8b8716fe2e6418281df08f2390a32cc0e3009e11743c98795193630d463387ad0cb21f045c589ad13651f06071804f05f61fec3f880c919e22e645c681dd16fe375419f885e8cb3326c3d6879518ce1e4c3e080e308ba031c23c8b99097e15dc4d98b8b0d9214240aa816518e62dfc5c2826105162e1c2e6882b043232645c6833b0cb126ce06d866b090926b62bb8b9903c6032416f8301060a2e245c3821f0b9a09bc12149a7972e10745c749a38b8601d45c98073171207cc5ce830108e6268630f8660933f171c2a48dcb040f081c300499d87860f045c88419171d2656025871d104e1e740098430926f0ee45c58937170201c4413899384322e1249bc2f9131e24dc5c4499188de17b24c7c0731cd126361378b9a8ecf09ac33482f10ba211ac3b385d108d6326c63484010026302a4c5c0db05e209b406e40d781ae073c158498588ba2e524c0c53b172514f62e4826f18b61d443c189810c1614f45c949819a0221162308b948563199c2e4826f05c6247c039807100162e245c0884504860e0c17f82b70ea20ac43c186090c91247e171804b104e1c6c60a8217043e1f2415b8b890c920c9c156860902ad21e62e485dd123d14f613781518cce172405781c705c62e540f98b9100aa11bc1e6853d171a05446eb8b8918b61d443d8878310f2192421e8609087514f60ed81d307ab2e6429d8b8082a32e540f98b910c820c2433c86670b9202bc0e382e304762c7429e8b81039207440ea8b8316fe2e6427085370a62226c4c081510676374412385a50ea20f543d8843d10f12606071817d04120a546148b971b4e2a9c4ee453d8b9202bc29d853d173207645bf80f7130237ac5c48c5b0ea21e0c32649819b063162402cb950b860b8c2ee805706122c7466e845d08c2117c5c88b9d173201542438b8301d230bc5c6880516fe07b44c045dd8002002c63544878b86078c23a80550bc22e1c5cd82e304de121c0648b9501c62d9c4c285dd1725261603a845b19b92606208826f0bae170c4be833b117631d438088b302aa053c07c8dd0890f2e6c2f08b8704de0b8c2e183010caa2e24039821f18b6209c3a887b103c611d420885730aea2e54335845b090e2e4c21e82a492ff01845b345dd8bae177458e85370d4125f67258d20925b2dfc0b18cd090972e6c0f9c28503e51fde1d98b8c83e7171c173866908ba07cc496840083e719a417385c708ba07cc496840483e719a417385c708ba07cc3b3c7f70c9907ce009800d0cd20b9c06d8767061e0e5415b85c708ba013458d8b1f18d21f8c1218605170e2e1415c8b89187e182442587830f321c743d4848503e6157c27d8e208ecf171c173866908ba1d9c3cc864c92f7015c14b497987722e0a4b9c27317351fe632685630f8a1fe24b6c665172925ae23080d5050619a468b8060811302240e24967871a371236ec6dd14b1135628d8e16899b135426686a089b3136426f881492cb0a5c12e429d853a32747274963807224ca4b0c4e50d41110e2ad844e887f10fc5ed8443172910fe222843f1725257e172887692bb03545fb888492b7056c09f4959899227224aac477107a1784014841492a7072c261813e928b1174740493783ce24d61c183a8925f10fc442860b0f571eac3cd842c925b1e543e4864c9253010c0964885887e221248fc2f104ea337248ecc350e0e017a47bc46d1045234e1768dd8917f0e5c45f41f780220ffa01cc8d3007225e20fac1f703f207d44ac41f7920a07dc47b4913886e189a2dac555040a16d22c2c47d0b0912a624584a8921f0fac34649018d8e0e422a4cb850b622e3a2a2c5730a92151247fcc9b0801051608781450a22063204cc2db01c2026247dc6a30bea200a47ac5890dcf1b9433a42cb85961b9c2db48f386de0d9c48a48f198da04f2473c40d09d9238e10c82670489237e673805e91bb165c70748db88f21792083c995020e25da46cc14d004a097a1e9c30907a51c3e6d1870e813f0d9c489403f807e027a46ac63b1cc1233631d85ba8ff711e43fd4739886e1ce2151c1e90545231628e83f8863f1244362814909d90b3e167831e918712446be48c188f222b245ec6a70d5224422acc559097113e656e894709f22af245dc2ef048d22e634e834e81bb11ac06e48b784a20a3a45ac557097522a601888a89167)) (q (ReplayFast.packedGroup 6 0x2e520e1c04f01c6078418180c9172a11dc5ce866508ea2e6422c81c317160a1406d89ef0d9215dc24287ad0fc6181c20c85488387013c07181e10606032423b828b1cea0cd433a86e10dda084464481c3070621323fec1e1040d099623b80e3009e38d41808b8d019233c417781e303ba2dfc5cc83431baa1ff43938c6704ca2e124f8c3af17151ff63fe89ef88362e5a4f6c5cd0b922e446608b9c93d7036c5ca49e987662e0a4f3c37d0329278e0eb8049068627743c88c5f18d2003c12449dd8012002c5bb497d86061d9c5c3472584921c9472746cd8cd21b32435c1cb039a1db65bf863f868a2e3210dc0730bc22e440268b9b019602ec05b80b904362d9c0718717172a2e0c5c5845d0cd60b8415c827b182a0c3c0e7876d17321ec44af8945172d086e5cd80cb00620a0402e87010e12086c3b58b8b05c20ae418785df8cd62e5210dcb95043611742308b910bc22e7210dc0e717062e5406580b70e3e1e3401885c300e62c7410d8b9110c21ffc25e801110d602b417582ed171a2e742ec85df0c7e2dfc0ad84c902722e6419d85148c7f0d1431f815290d7011c41187d316fe07240e68b81171a0d146e4421b81ce2e0c5ca803109de170c38087090e1631d43f287b104362e1c2f08b9d17360a04332860110d61524133c417172d086e10d82e904ce090a458c0e516ce00c45ca80cb016e2c74058845b08ba117c2308b9317222e645ce84e1113625f42f0833b04fa32045c344d981ca2d9c01880e717062e5406580b90396056c4ee8b871162116c22e84d917262e4412c825f1136098419d84bd00b231b44ad48b1819603945b380e7170627745c3815b039600c403980bb01722c744588b9113c6096412f826106760164411870105d61c7c5c6813f068e12f416448b181ce2e0c0728b6702b6072c0398047172a032c05d80b700b6132445884bd17321c0438587050fa61ec44db82ed171a2e74672866313cb334c2b949e3819603945b380e7170600a40ad81cb008e02ec20a84bd11621c04382871f136e04fc4f0cb8d067606a226ccb1d08b6117422f8b9317222e6426c889a93bb072c174874e90a705540ad814d16fd1f065ce87238b8e2e6a32cc4bd09921962278c1d903aa073c5bf8b81170634dc3e08b6682cb0c0c58e802502ca1a8429f86c104bd059607580250262079c25e830300a61a6c2ec825904be098419d8165027a1ca461a87970e0e13c45c88853185e394c30d8869172513c60f3847701922414065897e82cb2dfc0b2815d02c22e5c5c18b6707fa038c39184f093b71e3438f89db06760d145bf8161027d276e5678c0d1722242e2e184048cff2e5c62781730d92242a0b8cb9b0cd60c240f880e900ce01a420d8b970afa05c4142867e93b313845cc49d388be32fa4e7c1ef0c3e15124e1c38303de371a484c74f170d24160728b8b120a0a145cd490581c62e0c5ca80e51716019c034841b17362e5c335815f0afa19fe48489050dda19fc3728d948f53182415a47158f5a1ea46428714937f20ac5b64717809e1c5a4dec3b1171910ae5ca80cb171e32bc3808787085526ee144840119ce01824dbc07305d61e424d7c051029226bc4db8191172a121e05380af08ba116c22f846117222e4c5cc8b9d11361fec2438b8a936f26bc5b380a7016205240aa833b172a117422d846117222e4c5ce841711362e3c2e185e1195e2e1c380827118ea091a4d7cb950292014422e845b08c22e445c98b9d113626bc36185e1069d26d61d88b82935f117c2308b99173a019c61749a391522e121fec04f01c610740f18b8f08362e445ca83bf08ba2e6c11c83fd171611e406482df06020c145c48b87043e17341378c2492bf071c0e581c916fe2e040bf84d301ee053a463cb9702fe32a2452c401105717345cd47c1809a2e2c06d827900620174380878d18ea1f045c382e30432262c1208b9d067611e42398b99172637c443481d903aa12f45bf8dc917011f065c580db04f200c402e87090ed61c043c684590f82170c4158b9d08f211cc5cc8b9300ea21a425e84c9097e2dfc5cb817d11b21d141a28b81171a074c4af482b971609e406d82e712f619a4702830f05722e223e0cc95172611cc4258b9c8f1300c46a2465982a62dfa16ac22105aa039417b8e7505b5180e2308b9c8b632e6c11184190b7a15244e94277844608845c480e517160b5415c8419173616f42a4827b135d07de5bf81f7172e09dc298c0e301ca13e65c1841f87722e2a13bc04f18e6107428d8b8f0b7a2e6c2d885c704fe2e744e48079985e01e20fbcb7f0606130c0fb8b8b01ca39d467941f784ee07dc5c3816509f2107c05882e105ca0b9c5c48b8d173a21a42028b930b86187c23986b289f3014c3c98797186a1c2c4a9813d027e2e0c00180a303ae076402c8b8d17322d9c0718c2f17360ff45ca441f82ca107c5b380d311521c0438f813d027e004405783fe883f05945ca845d01b60ffc00688c7170601b45cd4207875e2e320fbc16505c60d0410c82651cfe1d343a88c350f2e07dc09e4037877e11741fe82390b622e2c06d866b040e17345c38305006e0ffc20f8473172622146ba83da883f038c0278cf101922dfc0f18078806f16c401b83bf0f1e1e241ed8b930f2e1c2c3ca87e509de2d9c1fe823908e62e2c335841f0c0113be06a805c883f) (ReplayFast.packedGroup 6 0x191c5bf84c9027d191e0f581df0c8d19365cc864b83de192a20fc03d083d192e0f18647937a2e0a09fc13f0e521e5c1264615972e058c0b781df170518160b68b8303be18060b08b7e8b9720a45c5424d89921012010c261049a07840108b8284d3114c5b3424d971a09a412645c58e021c7c3b1424d96ce05845b38b8d137a2e0c126853d80622e12126c1dd1baa098448e87628043079c5c0807108a62d9c12680211709114e145841e849b09345cd40158c820cec05b80c304ae227412e8b89170a01cc1768449004200545b34449867e2e321fecc8b17010dee1d98b8a81df03bc03881c7067e20ba126c0c5016e030c05e8b67014a0bb41798b89171a088471a81eb03ce07bc5c18b7f170237545cc815b170a00c41408059196a1c04384833b0e3e1f9412f880b1cde170c2608b91172e105c2a4896d0c0108e602a80c91bae0c0c17c8b89170e2e2c039821f13da034c29e8e5884370bc422c864c826f171c46f8404804307840f78b8311ee2e6200ac24d0606006c01b8c73002a2e4420d840f0c29005600d824d18e608845c48b9d05da01cc12a83030b5200942e183fb08d60054202802116fe07ac558402182aa00dc5c181cb08a603645ca4015804a12f41bd8b7f002a13240f78b98802b2e145bf84c91732085c01080c908e22e545c9801516ce08e414d8b9a802b0f0c0268031192a1be43c78137002901e61108b89170a00841fe85e1043601e45c843fd84422e245c284bd005200841db8b910992130c5cc8b9708f230bc26c877901d10ede23b841487430bb45ce82e11716086c26c437b83d6054a0fbc34516fe05844dd4063973605545bf833b00c62d9c06a81870512039c03087010e3e31dc5c081f7170909fe2388b9883ef2d9c14082f700a6061c10e88ca80c72e6c5bf833b051600f41118255170a09fc0fb841d0a9216f44e8403d96fe00dc5c1886b01ca0a2c17b833b00a609642e186c3007a31cc0aa818b10b6106c5c78b9517220efc22e84010f2630d463b813f02722e0426480eb173200ac0f485a711b61c5a01ecb9b007a1a3401e8549170a2dfc01b8b830516057413f8063120d0dd65c182b7868a26f211bc0e719e1087622e803109de1c2c3d887090fca1c043cc878d01aa08745ce86650b8e372c2418601192a0efc224879f0fd2191c32682ed1a9d0876062803109de1c2c3d887010e561e3417b847308f22e4c5cc8c9510d212fc26484c50b86172c2e284bd172e2dfc10e8741170605f41ba421d8b86031405d803109de1c0c3a187010e560bdc58d8b1f0cc617c41ba817d17060edc1918807056e087411b437596362c7c0a788d90e8a03ac1a28b81103e2e341ba837b100d0cd65bf82a1868a081a14ec66517350a6e01b81f30cca2e2c072829b007a216c639429b971e0efc4cf42738516096e4258b8a83ef070c5c687c10b86117412d8b87026209945c5828b0aa2381400d822303ed099601b897884b720ac10c8037170603640ae81cb009e09143a68c35027e24dc1dc84c905e22e2c5cc8b9d01ca30ba11cc27f1735070e01b89b482f70f0c200406d867e2dfa01bcb9b02f600dc5cb806d13dd05ee0368b9117360a145c58239172901b603680e3935a2e6a036c00f163a01b40ef817b01c62e2c14582f71ce5038e12d800e80db003c0e18b8d01c601b45cc81e308ea33544f8425b8386081a036c27316fe0a7413285c3001e070c5c681d7006e2e5c260806d04b61f1c0c2425b801e38145c4829d173a11b45cd87c904b611bc5ca8b930cca234a12dc7c90efa003c7028b8900e60a745ce846d03862e3417981d700922e6c07185b119aa096c5c5833b0cce0e84325829b0eaa2e5214ec00f04e616c441e4273801e070c5c68269851627c2132cb9d08da003c0e18b8d05e62dfc0eb8b9b006e2e5c2608b950cca1fe20c2c563172901b600781c3018616c412b8d991395003e0368b97001e036e20d8b90801f01b45cb83fd173210745c78269030a09845c38b9b01c617341df846908021e5464d8c670f5a316c5c48301001e2dfc6788473172a2e4c11c8b8b01b619ac442400f970e06141308b9b0b9a01b45cb841d171e0efc1fe8b9908d210043ca8c670f2630d41a08245001e217a036cb9504d206141308b871736038c027806d172211dc1328b8905d2087c13980c919e2078c0f081dd16fe2e645c68b81054213041a187250c1232ca139c269060e0bec4f88b8c84d309a420e8b97173610644f7426997362e1c5ce818504c20cd44b68b9a830b2e1c5cd80e3053a2e740c28c73170a00f4134854912da22620c2cb9b0b920bc40c2817b172e2dfc13986c90682091c3a887e70b9225b43024335970a152444c429d970e0a745c58335172211dc071804f0ffa03241838206866b2e6c1378037134e2e5a01bcb9b172a106c5c2803717210a765cd829d172a106c11c8b90853b2e1c19a833b172e013c5cd87fb17320bec0718c45056e2e5411c8b9108ee09943f8871719e22e245c681dd16fe087c5c084c105390cd65cb804f17361fec5cc82fb0d9e2dfc2608c45056e2e5411c8b9108ee09943f8871717122e340ee821f06860a745c041c397360cd407187e318e606145cb81c313df2e444d3c06d17291f8e1308b851736070c5c88b95006f00dc03689a6866b2e6c01e8b8f170a070c13f8b91006e))))) (q (q (q (ReplayFast.packedGroup 6 0x2e145cd83b319aa0ee61d880e717050ece23b821d17210cc62e185e10ffe2e4214dc221051600f444e426983ae012402f815b0a7a097438087050f1a1c7c4ad8139097a0024008823f173a25545c8845d0ffe26dc2e18e051711097602f8cb0847f11841798790847b09b442a422397221c8c5c883bf08ba100464d87ad053a1d020f7cb8f17220efc22e804d00be003c23881ef173a088c5c18423009e039438b8cd519c20be45c38b89171a17440e688ff136d088e5c8845d00be003c01b80e716ce33545c385d105e207720f7c471001e0bec38b842283cf1e5c5c7805f02fe2e4422e8945077e34243318669080212fc5ce85c3173233943fb417f8afa05fc5cc845f03cb26cc5cd417f8afa2e6c4d9846102fe2e720e3c05f172610fc22d848082ff01541d98b8d02e230ba0b7c477001e04fe17d871681b7017c5c38b910432302c3a887b1006e2e0c14e894481a303440b78cb081b30a2c2f640d5973608745c240c380e60ae460a402188c2008200ac00f05be0b9c00a40218396012402f857d0cca1c5424240158e2e2e2a007cb95001e117c326400f972a071c0078b8301862e340f581e703de2dfc6ea8b9902ba00545cb84c102761ca43e58562802b00545b3802101b5030e00789b48037057c5cb4015801e2e0c5ca805f002a2e1c00d8071000200245c081e503ce2dfc5c6815b1a0e34ba00dcb9500be006c00a8b87038e2e6c13a8cdd05de2e340f581e704ba2dfc5c0807980c21c0438f8cfc801f2e5402f8015170e071c00781df03c22d9c5bf88e11719017e06a80d900bd006e2e1802117222e5400a8b87018a030c00d8b67006e2e0c20c841b17362e3c5cb85c90afa2e7409f8021172200545c3804b038e01e444d84bd02fe02cc3e285710ac22e620bfc02117220f3400a8b8705de0ba45c68b8903ce07bc4334079972a2e4c21f83c109021eb43c583db1709006e00d8015170e0bbc11f823d171a0974069817e8037170c00a8b8704462e5c30a8b9b04ea006c0008078844700845c88015170e071c06280c3082e2e6c5c78275044600cc5ce8877027f01cc03a8b8913422e4a010cb95002a2e1c22e802116fe07ac0ef8b8d17060bbc06c813f16ce20ac37881e984ea2e6a0eec2710de104fe5ca845d00422dfc0f28b8100e2071c00a8b870096077c5c180d903d62e341778791193607b45cc80c50186274c33181e3172e12fc20287f30b86197c5ce4021972a117400a8b870096071c0108b97027e2e0c06c81dd09922e640f781e9171a2e046ea82ef068601c43c8882f1936056c5b381e3883a2e6c6658b8e83bb2e5409f8b8301b211740ee8b8d03ce2e040f1815d1035078e0f18b95027e2e0c0ee8b8d03de2e642bd845d01b2016c5b38021172e00545c380c505e20ba45ce8b89083a10145c78c9b0f5a1204242843f0cc621720f1c01510562e1a0eecb95027e2e0c22e80d9002a2e1c177882b13c504fe5ca845d002a2e1c00781dd03c607845b38b8117322e3406a84c9102d00865ca845d002a2e1c26180211706003c0ee81e116ce2e045c680d5102d00862618b9508ba00545c3804b038e2c7c06c857d02be00843948c850f2e1ec43e1873f07fe10143f989450a12228c00683970f220b8c47d402182be00545c38953027e008212ec1e103d62e0c0ad8b7e803700545c3827500362e6403087010e0a1c7c4328b8d03d6079c5bf8b810982375443140798c2a00545c3804b038e31ec0388b8103ca079c03c422384ea0bc443c41c39bfe0ad200dc015170e071c0f681ef03c62dfc00d8b8c80f324b45c6402186862e3200dce8b1705005600d8015170600dc0ef860116cd005600a826902da006e00a801b0e3e088c5c5828b00422e344da81df00da070a02fcb83006e2d9a010c01b0e3e017c00a81c703d6079c09f8b7f1baa2e44010813b173a01e428c422387720ebc5c181e1171904fe0e381eb03ce07bc5bf8dd51cda2e6200dc0150e0204fc00d8b66827f038c3ab8b8480bf04fc5b3833b01c62e14018805f0e021c7c0bf8b8d06761c7c4da81c383be07745bf8c77170105fe0f081eb03ce2e0c1fe8b7e828f00dc27c413f802a006e01b8453170500563238015027e006c5c8413f828e00dc5c180e30b62107a00dcb9b00362e74071829b1729034e61a870700c1006e5bf801b027e034c077c16116cd034e5bf8037017b05745c1401b96fe038c05b801b04460054639817f0a3610740e18b9b0b7a15244e4401596fe2d9c05e801516fd02f60b08b8303c22e340f18b9903ba2e0406180bd04b2095c09f85c306762e7463b846d05e61c9c07787c901a6172a05ecb8303c22e340ee8b8101c6031406180bd16362c7c1108b8907120df4481833112ae0e5c477401596ce038c068815b002a2e7409f8b8500620164380871f137a071c0f380791baa04ea00acb67108a14f40ad80e3002a03440e3825d00b20024701425d8c0a011c07181c701a2005465a8c7b17020bcc0f38b8c8387106c5c884c9173207bc0e18b8c82ff00dc0c5414781c602dc061825d04ae227400d85b118e62e440a38b7f006e216c0c581c30a362e345cd868d03de15244ac8b98828f2e240f581e503da051c0bf8b8d17020e245cc8b9706fa12fc4e24285850a2e2a190c321171504fe0618259107a2e4412b833b0b86071c3258b9908d2) (q (ReplayFast.packedGroup 6 0x1c6c059879118ce1f1464d80d9097a06145c885d1080e004c38c4185897a03dc5c081d309c2135c5cc8185172d036607b8b8100e201a40e980a5170e012c1a5871b0f920efc5cc80d907fb17245cd40d980d2223c30480d8877f02945c3804b01ee2e04038806903a60d2c3c88c9b0e36319c0138d1b1722174419e82499a0609221a5c0f708da11ac2338b9917222e4c61d889a859f2e740528b87009603dc2e180d9108a18242e18b9d1702074c03880690e361f2432740d981ee2e041cf80a5170e009472b8b89067a19f43a6877f106d02960078b1d014a050c1a28b8d01b209441d783b1171639cc5c140d98352009412c826101b22e4407b8b81014a0d145c681d300e201a45ca845d075e2e2c1458b8516ce00c443b42af88d609841398b670e461bd206cc0f7014a03e458e834b0d42052c01385db1136105423a8546814b03e40128b1d04be02945c880d38bb6178c35040a5963a03e4012825f0626095c07b8b8100d20fec05280d316ce06a406c81d5173211c45c982b312f506a602f8b9482cb10c41b987a881b32c7418980d316ce2e7423582610b8601c437a40d387f600dc06c84f8814b2c7407c802504be0c4c5ce8257014a2d9c1398b94814b007c00780c901962c7407c802504be0c4c5ce846b04ae09842e180f7170201c403486f5003e07540e48b991706379c4bd4069804a2c7416f82af03522e74052825f00d22dfc07c831280d30b7c00f800f07fa06a45ce8025055e029412f86530192095c0b28b91015a03ac069806916ce05840078e6f02762e6425e84c30ae62e5c2c383da849b003c42f813902822e6425e84c30ae62e5c2c380bc81a70b7c00783fd03522e7401282af014a097c32985c302ca2e44058802700321ca43cb8401049a10141e183bf173212f42618b93171e15cc5cb86170a6e14ec4468e61118902960d48b9d055e2c7405284a10625029619d81a9173a0abc05680a505be03ac012825904c20b3c5c582e5171a0d145bf80d305d709945b340d382c2034a167c28b170a2d9c0088b94835305945c883fd055e02c405282df004a190417982ed05ce2e345c48b8b03522e4c1e182b3068a2dfc167825905162d9c5cd81610b8e26ea167cd3d04a218ac16742b39722097c12b85c304c203645c2878916cd06a61798b8d05be003c1d583fd05da2e2431082e717160bcc5c6864102ca0abc05282df004a2c7419d8345068e1a845bf80fb1702179412c826105162e145b3803102c232d20b2c3fd055e2c740b28b93055a2e7417981a917190ab601380250a32178430d853e83530b7c00f800f02ca2e4c23780c9035205945c983fd05da2e2431082af163a0d1c25086a082cb0ff415780ad014a0b7c075802508520acc19d82eb171a0d142848b7f02ca2e7417682e717122e2c1568631170a34f412c803d04c22d9c0b08031196e04e20b2cb7f004e17841db849d02ca03f2175c3fd055e009c58e82f305d62e745c485e10c3a14fe29f83b68a130dcc159833b055e02b4075834516fe14245b380371706057409c87210e5a152423b8475173a2e64176881f1712158e1c18b808a930b7c00f800f120a0322284cb95015a0acc157834516fe0cec0758161027230d4383853d04b90ace21483fd055e0b7c0138019003e009458e825f04ae14642d28d3d0bc609845ce82b30c5e2e6c1738b8b12da0a2c3508b95170a2d9c607803112ba0fe45c743fd855e0b7c075801f004a003c1fe8b9d05e60bb41738b8d17122e2c6518c3f07060dcc5c08b850a12095c130831505162e6c0648b6700622e5410e84ef17221c0423a872b103e2e62284c2af07fa2e741768b8919460bcc5c68383068a114e25080fc883f14240a043fd855e0b7c075802507fa11dc23c847317222e645c9845304be0cec20f8b7f0992217c284cc3710d1107e01282af05be114c12f8b1d01ee03e41a58345171a20fc20f448181ee0d141c3445387fa11dc5c8847317260f0c23c8b99055e02c40758b1d0b8610043c7872d08a60dcc40f831301f62e02229c3fd0b8611cc5c98479173211dc5c882af05be03ac012800f056a2e241758b8d075a17a419d881116fd10be32d831b04b10ff616f82af163a128433083138bb21e92157c2df003e00940078b8705e20b8c1748b9d17162e241fe842f055e0c4c32e442f970e0ba45c482ef171a114c1c18027003e00641fe82f1173a009458e861d085e2e64240849d11a2138c07e44818942273a217cb8705d22e241788b9d0c3e2e4c30482ef171a114c1c18b8106e60b8c5c5800f05be0ff438b8b67003e1fc45c18b95016203ac40f872f0e661c143ce8431085e001c1e184411722105c0688b9688a72e1c00782ef171a0ba463c8b8887fb2e1c1778b8d05be003c1d482f1173a11cc5c9847717220f0c23c8b9905d22e241778b8d016203ac1b983831702207c3978c9b11490ece239861b1be50cc60b98b96838f11845c9843f038e182c1e087aa84371724178827504861d443c1821a81a7034c09c4011860a00c4130805f001e2e6c1d9805d19aa1c04073831b0f1a1c7c5c1816d07fa2dfc1ed80110662197a1fecb8307fa26f220fc2eb17110ff61a281a887b72e0c0e5876313c204e214dc1d70e0a012402f89b717121c043c68131001e002400887d305de0b945c38b8b05362d9c1988e0504c2) (ReplayFast.packedGroup 6 0x6c5b3816302b6105c5c18b8f172a2e6c243803300be03dc0bd8b8b170e19ac14385e110ee19e44368251114105ee13a85dd1049006e01b841b00362e0a07bc02316fe012403480eb004e05ec17b82f905ea2e1c5c68b8903ae01cc07b81a90f2105ee0118b7f00d203ac00f800f01921c5c06580e716ce2e0c0ad81cb027220bc0b2cc35000221420a0c02316fe03ac0138025163a07640e581d117322e0c5c080370a722d9c0698259082a098425e84d102c623c403040f988b62e745c985e1055a10ba036c02300d903de6428c690282324c33e40d99a7e2e6a011c02301f22e7417d8b8b060a2e1c1358307171a0c045c48d0f004603e45ce80f717020c1c5c6830117120df406c80eb02ca1d2207cc02301f22e2c17c82f505ee2e345c48b8702f61d240ca85c3067a19f20cac02301f22e2c17b8b8701ee2e0417c8b8d05ea2e241be838917361724543417b81ee2e0401180f917160be45c682f517120df406c80eb02cb1cb40ca40f9804603e45c381518606081a07cc98d01b2008c07b8b8100e201a407c8b9908da0ff44f5898f17120bfc73b8b8c81f321144f580d901f22e340a88b67006e27a20a8c0d901ee2e0403880690046031c01381511722174473b415189c210542e18cdc81f327ac1588b9a81b3008c06380b901ee2e04034801f014602bc0ea81c903a62e645c18b8d185e00dc3f88303173a2d9c5c58b8704da036406e8b9081b3003c052c2391735008e0528b87004605ec0b28b9d01f22e4c0ee8b83046e2e2c06c81511735036600f800f004603240ee8b831bbe05945ce8237171619a4230817b019603645c680a5170e03dc5c08071043e247a0eec165173a21140ee421f82ca2e7405283fd170d077607b8b81039202945c38165173a0ff40528b87009603dc5c0807100d2007c00780230192032c059873102f603645c680eb104a0cec1d683730329061601b80dd16cd03e60b28b9d08ce007c00780230192032c06c8b8d014a2e1c02580f7170201c403480eb030a2e4407c814b18760eb45cc837303aa31c440f40f9830a2e440b28b9d08ce10a40bd801f001e008c06480cb01b22e340528b8701ee2e0407c806901d6009c20a85c303ba15145cc418582ca2e740528b870ba2087a0b2c17b001e03645c680a5170e03dc07c8027163a0aa41988b93069205941d986a10c3a0eac5c4833b0296338c3a4879b0309059600780d902ca2e321a4cb1d001e03e406c8b8d05520cc45c985c31a42087c5c843318c36059435042a982f6007c00780230192032c06c8b8d014a2e1c07c80f700d2009c58e86b30cba170c69086631722087c5c98465087610f428a8b95067611742418cbd048d087e0bd801f001e008c06480cb014a2e1c07b8b8100d2118c44981c9170600dc3788b6683bb012c03881d5104a02cc19d8731075a0dcc40f41858c12169421883b707862e420bdc023014a2e1c27c8b9a82cb0d241d54023814a2e1c4b980a5170e06a40118b8908b2012c07b8b8100e201a40b28b9108ea11bc23b8b9917262e740ea8d4b0c161c74380879d030905960528b870352008c5c4821f08b2012c07b8b8100e201a40758b1b163e05945ce847908e62e645c981d501661e4441387311936173c2e9881f10d20ddc1bf8cb882cb087c22c80f7170201a460585d10ea2263c3cb81d505522e641e184711725008e22c80a5170e03dc5c08069004607540e48b99170611e423a8037173a2e445b385d103b9008e22c80bb014a2e1c02580f7170201c403480b30e361e4438e873118ce1f2464d879d02ca2e740bd846f08e22e442e882a90026302c130898d1716008c3048c6f0c91008e01282b50672008c19242a988b210020bdc0f7170201c40348459014a2e1c02580b30e621c743ce8165173a1e4464d80eb004a2e4c15482b506e6207c0bd42a997261164038806900961c743ce87910e0a18240c2417b973211d45c885d102f5061622c843107860f045c88b8f0832105c5b38b9b066209d4030416588b203ac012847708f211cc5c88b991726207c1e1816481b302945c3804b01ee2e04038806901d600941cf81d301b206a41a587310552116423b847908e61c745c88b9917261e7440f83c306fa061421842a986961cc406c81a901ee2e040e9839f014a2e1c03880f900d200940078b1d0552170c6908b91173613e42848b891cae0efc304861f17322e4c23489948a13074c07589e689f3003c137827517161c5c5b343bf9cae187430f86a10d821512154c34b0e6203640d480f71702074c1cf80a5170e03e40758027004a0ecc1df8b930552395c4f38b88877f009c06c84f9077e2e440d480f7170201c403481d3014a2e1c02580f907661c743ce83c30cc2182421844f981b206a407b8b8100e201a40e980a5170e012c01380f907661c743ce834b0e620e7c0758025163a2e6427c8b93103e0df45c48e570c3a1824350843107862e4427283b689f32e041548465887615342a042a98096182430f82a917110ece58e84f9173211a42328b9117260edc1d9896089f30efc4c28b90877f13841db434b81b206a407b8b8103a602945c3804b00e203e40348b1d01660b3c5cc8b9508ba116c5c88b9309c2348444d42cf88be2e5206cc1a901b106163048e57171103665ce80f71702074c0528b87009601c403482cf0696))) (q (q (ReplayFast.packedGroup 6 0xd0c67440638352006c5c8802316fe130c5cb84bd007a2e1c0068b9900d2018c0e58b83006e03dc5b38b9d04e20372031c02316fe00f45c3834100362e440118b7f09862e5c25e800d173201a4075806300da2e7407c80f7017a20ba036c03d170e006c5c8802316fe012403485d101a61e4464d8c690491018e0068b99014e2e040518063171602e401e8b8700462dfc024806901d600643c8882f18d205540368b9d06022e24671826104da31cc5b3406d80362e4403485d1131a091a031c03d170e006c5c8802316fe012403482fb05ea2e745c485d100e6318c33e403d807a0bf45c4807300d20bdc5c589eb00462dfc0248303171a075c38e879d060a2e740068b99014e2e0400d8b910a7615945c9402182aa00840b1403d814e2e0407d802316fe01a40758025001e2c740d48063007a2e7418980f904be0cec62f81d702762e3201ec063172a00345cc81a900362e440118b7f01d6009401e8b6700b62e0c03685c3080a1e4c3cb8c350e16035412b833b02c204f206ac02316fe0984059c16100c101b601e8b6700362e4400f802504b209844bd80d51bcd018e5ca800d173206a40538b8100362e440118b7f00d20094031813300da2e7401e8b670a762e4c03a86f9055e170c12c406d80462dfc0318133026a00345cc81a900362e44024806901d603e423c80b3186a0932031cb950352029c5c080fb00462dfc03480eb004a2c740318b67006e2e0c0e5803d173a0c4c07c825f067620ba01ec01b1722008c012827304ae2e6c01e81f31715018e00d8b9100462dfc2618b97097a2e540068b990352029c5c0806901d60094069806d0396075c5c18b8d0a762e4c07b81370176018a09dc1a50751018e0068b990b0e2e5400d8b9100460094007813b04be09644bd8063042504ee5ce801b17220f0c5ca81a9004a170c5cd81f703e60acc5c54137897a006c5c8802316fe130c5cb80f7173a007c6f3825a81ef11e43bc40d3801a2e640538b81014701d44c0406d809220bc38e871306761e5c003825f0b861ffa006c0a7170203ec00d8b9100462dfc0128b1d0992028c5c3806d0606003419d825f04ae0c4c1308b9d01a627ac5c5828b170a2e6c5b3803102c204da069c0a7170201b4006833b004a028c5c3830304be2c7407d8313192e2e240398b9d04ae008c5bf81d900362e4403480d2801b028c5c3806d0606008c5bf81d900362e4426480a7170203ec03480eb004a2c7442f87290f2e06a462f807300ea00345c48b93080e0e0c2e18ca304be18841a386a080db06a45c6801b172203ac0118b7f00da217c3948797190a028c5c381d909920124034802518be26dc0068b89080e0bf42e1825f1b32233a051c0a300362e4407b8b9d0ba2008c5bf81d9099201a407581a913ba317a07bc0f71716008c5bf81d900362e4426480a7170201a4075800f05f606a407c8c8318be04ec0aa833b06862e0c5c680e7074e066c10540f9814e2e04012807300ea2e2407c8b92827706a40118b7f03b2006c5c884c900d203ac0ae40f780462dfc0ec801b1722132403480eb13d603dc5b38037170605945ce813b02bb0574641417f83c62e5a09dc02500e601d45c48b930276187c663416593d6008c5bf81d900362e4426480690ba2263406c413b814e2e041c187f681ef27ac07b40f98c3e069415a40f780462dfc03481d90e9d03666a68891080d034e1578b94814f064c01184528043161c109401b963a006c0108b870942034a051c02306822dfa010c02316fe0d04051401b972a009c0538415093a028c19d802316fe01a400f8b1d01ee2e6426884df00362d9c0b180210396075c0e88b83171a2e043f88b8b0d42270c2ca8b8916ce2e5c02f8b1b163e2e6c21388b30cd60a1c1eb87090ed61f9418782bb05721bcc3ec86c90b6e181a010c027014e105407b8b9909a2008c00d8b6702c6017c25e8b7f00d203ac06c838f01f22e4a00dc027014e105407b8b9909a22e5c25e802316fe01a4075803700362e0c5cd81cb004204ec5ce872902de1ec40bf8b8a81ef017c01380a7082a127425e802316fe012403480eb0aba076422f80d916ce00dc20d801b17062e6c5cb84eb0b16320c38a87410af21af447485f511ad036601380a7082a12f40118b7f00d203ac06c813b02ca320a06cc0230c01029e051833b00462dfc01280c704be0d045c340a380462dfc024806901d6028c22c847508de11dc5cc8b93172a2e740ec807500be1c7462f87b109822e5c20b8b8f1736199444240a38046028c61a870703a62d9c0538b8701ee2e2c0ca8163082e03645c7419593d6268a07cc02308be2e6429d853701f903de012800f163a03dc17b8cd5108a03e45ca40a783a62d9c0518c350e0e1c9c6338069028206545c580a701ed074e05187290f6200dc20c841b17062e545cb81e7171603dc0b78602832b01a40f480ef81de01720a0c26d047a03be00282408147008c5bf8027001e2c740ca8b8d01de028c05781d90396074407b8b9917062e045c5803701f62d9c0a08b8704da075420a81d31a42377c052c0a5173907560118b7f01d612f426881630279074e07b8b8b00d2009c0078b1d082a170c6908247173a1d4433487b113c905060518303028103be0118b7f01d604e400d80ee832b008c5bf806901d6009c00f81d71c9204e425e84150b86) (ReplayFast.packedGroup 6 0x2e2c0698b95006e05c45c140d793b22dfa069c015173a11dc027800f019200dc5c18015173a0c1c5c6816f06f500565c28b9b002a171c5c885c9170e170c02580d3017209dc12c40d39736012c00a85c30b8e2e445ca866508c2017c2e48b871c0a2e2417680371706003c20c841b171e2e5c2be8485038e1ebc237876b19aa2e2c13d806385720c3a00acb95002a2e5c06b8b91173607cc5c5866500be00dc5c1841d171e018c1118c9b17321eb40f780da802b03bc47480d717222e6c332805f08d6013401b8b83128a1eb43d88c9b080210141e184bf17262e640698471002a1c72077c0d717222e6c0f98b8b01ca199402f846b0c8200dc5c1800f0bda33540778b8f083a2e5c4a287ad1936100420283c3097e09fc5c940ef81ae2e4432085ed1736003c0f98b8b01ca3354332805f006e2e0c031822319362e643d6847101b722145c940d781ae103c06b8b9b172a199401b8b8308ea2e642bd80db15e2106c2c540db8c82035c5cd8b950cca036c07c8037170611d45cc857b08de03bc07d86e50c6e18cc31a862b038a28145738a9915de266c1ce822d0b3210fc16540fb8c8219d4374836d15e503e601b8b8308ea2e645ca857b0096103c4ea89cd01df066437686e681b7035c5ca8b9b0cca190402583090cf2036c20789d481b70c245ca80c7173609bc5c3840f014d035e5cd80d7050a035c00780e519aa25cc5c340d7801e035c5c382651716039466a40d7806e2e0c06d8b9901ae2e341bd80db173200dc5c181cf08da0054027800f01ca33845c481a9131d035e2368b9b006e2e0c00780d717160be438b40db828e013c00780e519c21c5c5c482f9171a0cf462d87490f361d2c5c0853b1726119c4ce881c809706a41328b8b170a0a2c5c3821901ca09845cd80371706013c006800f01de1c5c22c804b015a0bc41778b95173a2e340b780d508f227b45c88b9317320f0c2bd84010f261e543e28c67048a0cec32c856080972e6c0078265171603bc38b845905162e1c13080371706012c5ce816f08f22e445cc85cd039e224a025cb9b001e09945c580ef0e2e11641458b8700962e1413080371706172472a8c6901f21e440e78b9912be11d45ca80db172d03e65cd8b870b92190403a88e913222e4a077c26517160a2c5c38261173600dc5c182df05f60be417a8b9d171a2e242e481cd108a263a075c3070fed0376171845d0b9a26cc3d68c9b18d2341206ac473027d034e5c181cf03920f52068c037170600342bd857d118e2e62031c45d1985008e5c88b8705c6017c22c8767173a11cc23c8b931732008c41588928047003400781cf03b22e0c5bf803700462d9c43487950f2e319c385806101de055403140c386122e742398b9308f22e641e18075042e013402f8459001a003c58d8b1f047608845c28b8905c20ae406880c30e361e443ad866b0eb2326c14f83ff0802183432c84c7098a132434a8b7f06f218fa068c0c7001e02f427840a7971619ac4f5847708de2e745c980a704422e145c4827b0ed1029e2378b9308ea2e6423b8b9d13d6003412f825904c202f405382ea817b07640ed876c814f011c03a82e708b21b3443b8441005a0f1461940a380522e6422f805f170a00c402b847708de2e745c98b9b0502199402e895d0e162e3c3d884850aee099a014c47500ae029c5cb847500a6011c0078b8b005210542708b7f02c6065438280bd0192028c5cd40bd80be0c0c17e8305171a2e245ce81d700e608fa014c05f00520ef41e283cd171e2e4c22d80bd04c238142a88b89173a19a449740bd878a2e3c01983cd172625743358b9a814f11d420b84d1171e226c0198b931736015c5c582870cd6257202bc00f19aa00460738b8302da2e1401880e717062e5402b80cb001a029c7478c0d04c200445c48059173a1364385829d16fe1ec43a088711731029e5cd80e71706029c15b8b7e814f032c5c2828100c21c0438f80e717060cec26c8c7717122e041d88e0504422e3418a832681472e2c143805709e602e44b283af171a0d141a3818d052e19fa03ec0310196034402e8b8304f2039c5c5406d801a003c25e84c316fe0d140a9406984da0b8c4f5800d001e1c146348061028205540b180638676053202dc26d13d620145cd404996fe075c496403d82e60182011c00d001e12f425f814f02fa2e5a00fc00d001e053c25e84e100fa2e6200dc63105b9003600d8b91130a2e5403680a3173a03e40d4806300462dfc03480eb001a2e0c0e5815c801b006c5c8803d170e007c0518b9d001a2e643fd8b8b009200dc5b3882b06b501260518b9d007a2e1c0068b99003e01245c180370ff62d9c1368b8a809301b40518b9d01f206a4031803d170e006c5c8802316fe012403480eb0396016c641879116ce057c64d817e814700345cc806d0352018c00d8b9100462dfc03480eb0032003c0518b8b172a029c13080bd1706072c02d8b670e2e03942388c731726055403a8c82817b029c01e8b87006e07a45b340a780362e4401e8b870ba206a4031802316fe01a406c81cb030a2e0a051c01b172200f45c385d10352018c0118b7f00d2263406c81cb170600dc5b3898b172901b6031803d170e006c5c8802316fe01a40d4806d173a17444f18b8d05f22e2c4be8b9480db018c01e8b8700462dfc03480eb060e0c045c68b8903ae)) (q (ReplayFast.packedGroup 6 0x1e3463a882b0486004c2014007802a2d9c5c5801f170e09b400180cb001a003c0038c7d0299001e00a8b671716007c5c3826d000a12f400180cb0676001c5cc84d30079001e171801516ce09b400184690042073c5c18ddf09de05040038d1f0ea1008600180cb00a1007e5c5800f001a007c150814c803f2e2c0028003019602e405a801516ce003458e814900422e4426b84dd09ca13845cb88151ca22e6412f851904c2104c5ce802b173611b401686670046007a010c1551716000c065801516ce008438089a2806f098403040218f1a00140a484bd00422e6400a8003017200dc2e18964806f11a43c684048043001425e8003017200540068b1d09b6138c43888151bbe097c22e890a800b0034007815300422e2c00282a1170d00160028b91105600845c582e3002a2d9c1368005172200340078153029e26bc00180cb0de100860028b91001a003c0a9814f135e055419d8003019600545b38021171a0d145c3827100c21c0463a89be80430ee40014005801a003c0028057170626f4006800f029e001400a8b6702a60554001841708562e4c44d85c3171e032c657870118ea0cec1a28b8711c62e12002c00d001e053c0018015000a007e6ef8190800b0034007814f00060054002801f1715001600a8b67172e00340078153029e26bc0aa8003019602ec18480e904120a0c030870b0f6200140f2401f81ce0642002c5770ae62e62001c01516ce0034007801f009a2e445ca805f000611d423b8b99173a073c0ec8b8316fe00140108057172e15dc4b5402180be01345c8800308ea2e640ec80a316fd001602f804d1722000c23a8b9903b22dfc00a8b67001a003c0aa8173029e135c5cb400380be00545b3800f000a2dfc0ec81cb17322e0c010804d172200545b38003170e017c0028b7f03ae2e3400780551bae2e24052870118ea21ca002c063172a01240268b9100aa007c0018b8705c600545b3826d001a003c0a9814f06760554052870118ea338c1208247171200142e1889b199e03245c98b8f060200dc5ce40a5802a2d9c00f8003170e09b44f58060807b00f45cb406380c62e3402f8049009a2e4402a801516ce007c0018b8704da003c0518b7f03b22e6461780a481472e54024804d1722000c5c3801f002a2d9c26b84e1172e2e642bb80690f5a0792031c05f009a2e440eb81db01ad017e0318b89009201345c88055003e000c5c382e3002a2d9c13689eb008e003c02f879100ea2e4c23780c906022e7405185c30bb9028e0018b8707fa23a2031c049003e000c5c382e3002a2d9c4f5804700e61e4402fc01516ce007c0018b8704da2e543828033171e01345c8841700d100ce01984ee80b7072c5c14049972a0b3c5cc801f00062e1c17189eb002a2d9c136806300b601245c6804d172201542308c2f1739016e02f804d172213445ca801516ce02bc0268b91003e000c5c3845b1726016c44d4063809a2e44006800f0146018c0a740a3809a2e44006800f135e054c031c4e100bf0b3c5cc405782fa053a028c82b01b101365ca801f00062e1c171801516ce09b44f5845d10561bc2001c00302a2007a001cb9500a6007c184801516ce003c5cd8287019201340538b9103e62e74061847908e6097c5cc8b93067602f419a84c9083e21a4001805e809b2e6c026840f172101362e18459002a2d9c00f866b13d6003c0f98b9d08f211cc5cc8b93192a326c3cb87ad0e1626cc3a088b30aea2e0c0aa821280970b84031401f9716007c5cd4037887e25741e084ef0c861c043c3842c804715dc68b84ee803f00545b3801f0b8626b402b801f001e17242e68b9d17220bec1fb401f803e01440298b7f170e00dc44f801f002a2d9c01b805116fe003c5ba88e502c21b244248b970046061a01bc01f00a601441c2801f00a600545b38b8700a22dfc0078161068221040c3818d004714a41088117109d007e00a8b670512008c5ce801516ce003c025804d170e17b4178803719c203245c481a905f2316c5c6874d18ea1f14380806102aa007c5bf81d7068621140bd404d8096003c66a840f172201345c2405f8f2e1c2c277404b802a2d9c0258057970e015c5c2804d1722028c5ca404f902a0962026c01516ce08745ca404b80462e7400a8b67001e0bc401b8ce101922e240d482f918b62e343a68c750f8a1c040258b9108d61bc2025c01516ce018402e81550066007c5c7841702c500de00a8b67172a19944c9821a804700545b3800f05f62e54064805f08ee11cc5c88b93135a14f46a24015801e013c00a8b9d004614c41328b8b05f6012c32880c88047034c5c88b9b006e2e0c0268b870b9a008c05c80bb0196039427c8b8b172a0374171845d01a2350c449402381a62e445cd804d170e173400a8b9d006e2e0c027800f01b6008c5c582fb01aa2e540648b9308ba11e41e18b99080230743a04023970e034c5cd804f001e09bc07580c900462e52075c015173a00dc0758b8281b72e6c331804b0bbe2e2a025c015173a012c17d8324809b00545ce804b173600dc5c1804f001e0c144458e050aa221ac5c48b8501b603245ca82d5009a198c3358320809b00dc5c18015173a2e5423c8b9900be01cc0698b91009a012c4e982e10e6e2e2a06dc07301a62e440268b9b019603945c58b9505c20ae413d845d025d034e00a8b9d02de) (ReplayFast.packedGroup 6 0x191433640578b2e015c2f88987004101f62138ccf084901e63748e9880eb124c21c406d8b3a396c2f2830500d901ce3538e0a80e314a40c8406d88f21972034c23305a1018e5828b090c862c1a030cded0219017e2a7819f0135017631486230602197a02dc557096501661558226809f0d441a98303009d015e27a835480ab16ac67f40518d4e0d62026c0df0139012e37986890b65012607a849a808f102436284910d5e0fb420c814505862054015403d86ce293a01bc51b19d500ce3178bee80631404041402d8c620a9c16d40298c6e098a011c0a1105900861ec85b2803f1a1c3418e0a80370944161401589fa005428285071549005627e8ad109fa140c5544013802624fc49884f51271004e009873d1255004e280810080231a741a8400f8a22363a006c3e51169002e31882a70c51002621b8d14800f18f404a40058d360d3a001c6570cbe11cc3144001800a2dfc007844900122e1c071800516fe00545b380071706056c0008003019600345c28031074201645c4870104421c7c0058dd507b5003e0048b87000200145bf8003001e2e241d08b84801f003c5c68009170e038c0028b7f002a2d9c0038b8302b6000c065800d0442002c5c0853d1969003e0018b9501c600145bf801516ce001c5c1815b000202c405680cb05e614f45ce80590e020a6c5f9400b9bd60c9c2a780888013000400180b9001e0bbc1748b8d1712002449a8b80801300145bf800301c600545b380071706056c0658078800f038c000800301ce2e2c1728b8d05c22e241738b9d05c62e1c05880ad000a2dfc00a8b67000e2e44004870113b612f403684c9172e03dc5cc4009800600545b3800516fe032c059400780020b945c682e117120b9c5ce82e3170e02c4056800516fe000c06580bb002a2d9c58e85e1159e0d1c1648161097a268c4ed870080030004057800516fe000c065801516ce2e544848985172200545b3845f08c22e645ce85e100510006071800516fe00545b38161000a2dfc004805b0012004c384876b0e021d4c0028b7f03a22e04003801f170e00040088b8b0006377c5c2800b171208841c183270036328a005c00301960a7c02586090cc619a46e78b9c8013001c000800b000500060028b7f0006032c05c801516ce003c0398071015200040048b89170201641c187010e3e333409c401f800a2dfc4b98b850432007c3808c750682090200fcb85002a2d9c01889730041004e00180cb002a25fa008c00516fe000c0738b830396002e065801516ce011c62e4007800a2dfc00180cb002a2d9c5c681d700162e2c0738b8302b6001c5c381e91be9001e0028b7f002a2d9c001800b1716039c5c1815b000e2e340658b8500620044411805900121712008c01516ce2e140188003000a2dfc0738b8302b62e540eb80cb008e098444e8b89136e1c1412e400b802a2d9c00582791709002e00a8b670a7a00145bf8b8d03ae00545b380470006032c6478b85171a00545b3800516fe058400a8b67001200145bf81d70006032c19f801e800f2e340038b870016004c5c780751726000c5c2807117020024000833b000a2dfc0eb80cb002a2d9c0088b8b003e058c01187010e3e105c5c8885f0a762e62011c01516ce09e4010c0030196017200fc13918da22a2008c00516fe000c00a8b6701ce00445c1825102b6061c13e883a8027002c0048001067600145bf81d70006032c00a8b6700262e2c0738b8302b6380c6584013801600240028b7f03ae000c0098ddf13d1004e19d800516fe00545b380130e3e058409c4013802a2d9c38082830065002e5ca800516fe075c00a8b670676002c6468b8a8017000c00a8b67000a2dfc19d80e700222e0c1288268800f001411d834c800b000c00a8b67000e039c5c1816d006e007c63a8003000e0014065801516ce2c74010833b0d8a008c5c3801304c20c546718b8900160bc45ce820d0d4226fc26e8b908017008c5c3801f18ea008419d801304c2338c5c48003000e00b400286c5006e039c5c180cb002a2d9c023824100161f4c1a781c90ac5004e0118b87002a2d9c1388012806f2e54002845d08be27645c8401380462e1c002802102920cec00f8c750006001c0738b83172a032c00a8b67008e004c41d8ce30e0a2e240168037171a073445d82ef047e170c3e98b9d1ca6116c30f8b92806f00140a48003000e039c5c18383067206f41c8822b03e900b60118b87003e31d4010833b00062e1473e8c591719008e0108003000e039c1ba4021800e0014001801516ce00845c380110d82008a010c00f001a0534001800701ce001400a8021003e1e345ca8005097a117441584048047003c006814d003e1e340018007000a12f405c801516ce2c7400885c3170a00c40118e511942137410b8b9111621012011c003002a2d9c00380110b862e540738005097a098443080218322135c5c8401f8006001c0738b83000a032c00a8b67001a003c58e8701003e2e1c00886c100422e5c26788150046328442980368047000c00380e71706007c15b8b868043000c00a8b670e0201f45c2401f8e0200545b382710027000c00380e71706032c00a8b6702da0182003c005000e2e442708b9909ae2e5c00a8b671716007c5c380690f5a2e5422f857703c9001e5c5801f170e0b8c00a8b6704da001425e80070e02)))) (q (q (ReplayFast.packedGroup 6 0x92c029804903b1082e35b84fb0105082619b8232840f203440787d7009508062d9868f0959038646a80e083a3074451784fb146107de44d842082432a3c23e8aac82230484088815e83eb28040998abe83cb190c0a240a983ca08a204ac5010129009e01380a883e71b5c70640318a0200c2025c6a50095007e340801e83df287c47c81f9133107a6188828e8087010c1fc41e787260fc20f2c0170315078e1c9891683bb0e4c37b40718a5201c408580eb0045066628d819883b714a40ed407180d6081403841bf837e2bfa0edc3e71b01075636b805083a3140427b8a3e831f0e4c4b840f1832203c40c741cf83a214041cc4029811e00a20e6c8d509ce03820d1c1a30546150a0e4c06b1031064e4b2829482c7394c3b94119989604642918439092e058a0c5c393072a1dda0b6c33702d9025e00e8096830b148c2a5416d86be00541b38a1881c318dc18b80e10b81003e28884910aae016c058800e824b1a2c253403787d600da032c31500ca0a5a079c3eb0a3a05b2066c3eb00d603ca01bc5bd0b821a7c2d085a30dca02c425c4015806e3a341b380cd002a17d40924015802a0d9c0c241878c5a3982066c0cd002a00dc361825105b2396c23b88ad035603320c2c33714cd057669682a5032501b673086e50dbe1a34746859300da163a066c0cd002a05742ff85f7160505b62de85c10d3e05b20aec0cd002a277c2fa89d682af0cdc0eb40f38a46109a066c037002a03343618e5b0b3a179c2078e8d115a260a066c255006e03341f781da819b1a3401b406d882e01b200ac33701e6033400a81d6819b0cdc01b80f3019a19cc0c5821481a30d9c06840cd806e18cc0ea80f3114e1d7c37680cd063a3a3472940f3806e072401b8e8d006e18cc011802709ce02a407940e181c20b72079c337042a06140358819006e06140ae822900d618cc0118143014217042dd8e8d052e0f5c3dc81cd039e061c27980ff01e6055c3b880510d75076e35686c30b3a043a0e4c3eb036d061601b81d503ae18cc2e083ef0b7618cc0c281c883b3146c47340e199b203843b041d58ce600da0c4c10b0311074655984fb155506160c2815e83931a6c0e441cd8c6607343df41cf852e063c0e6c31b020907261a9835101421b4a0e2c0bb018a08420c5c1a902f71bb429480bf1b02333c23a847711e901ce1cd810900e504c62918da70316152a01bc17b0be600dc1b38125866e297a08dc3671485044e1b38a5e80c3297c1b48948806f00dc361811303b200dc2d485a700c1044e35784930d4101860898338806f072436181d90d6200dc12a8061024a176419c811b021d00de0e481d9038a00dc0e681cf0672175c07f81d1026207520e6c6c3039a179a092c2550d8604942f2406184aa102c03041d9838a075e363815883ab271c2fe8aba83a70e8c1d280c883930cdc0e441d195b617f44e541cf8bd607362d481258b4e0182089c1250225072e2ab814d096a12cc1f180b0829b155c24a814d01620fcc25d4147828e0e1a0e4c1c51201005618b8014838f0e5c3bd41c586ce05fc1b78337123500de0a48499006d06fe2f98b0282631b0c1a985eb02620fec26541bd9136108a0d4c51300d6222410482010352093c16141a98a2603240ccc40d017d0656289806b040a22220c9c5670579044e089802a83170f7c058418581e20ce20bfc251079d05f61b38a4082f70cdc29a417386ce29520b8c6930e2105be1b38a5082db1b9425940d38a16034a07bc56701ed059605c8c2082c706440c681fd02a505863a281be825f092c015409d81c20272087c12f021d0476097811c816304bc0584061825e0182023c12f008d0126097804882bf04bc6b9415d825e0f2a011c12f0045056e0978e2c82a304bc6f3414f825e1fc2064c12f019100ae097802a829b04bc60741478e8a0d42042c5970d72021204ac3d9012a1a1434382350b65051637e83d30cd9021e1c6812280ab04bc44681a51b0a10dc315838300aa189c61780871bc1002600483831119050623c8780801318bc21b80090c4e1694672413f9b0a1ce434f813d8a9a10dc00488ab0a8504ee09785aa80b70f8c02d413981e2053a09bc6830d161bfa09ac48b00e504ce3218582825f0cdc427412d8f0a0eea093c5970be216ca091c6a511d5005631b875e80270054009411d816212da087c6a10942127c015410d8c7a309a083c56f02b104160f0821081af035c02e4103929e0d9453241018db22a3207dc24b051903e64e0822d045e27ca07bc49909d503d652384f7147903be5828b090be22c02075c6e50dbe048a074c455198a113a049c4970125039e125829281c7148c006403b8d4a1bba012c51b0292222401d806b004a127401b86ea81bf0f9c05640dd8292135206dc55d1afd036608489aa807300e44b18997020628f201dc1490316222401d812c81af195469e40d58d8a31946cc40d3892236f2068c36f1221032e0658107020a040c51d40cb926223f4084891881870d9c18c40bd86ce289a049c093024d02d605a89b906ca241a05ac36b06c62452059c8f312860d9452b40b1821e047401540378d8200da054c025015102be288831e80a7014c43740ab8d8e02aa056c62d1a2502a600c82c6805f1b5c01740a78aa61c32052c63b1071028e36a852e812b0f64280870e8063183c01840898616) (q (ReplayFast.packedGroup 6 0x2140eb40d3849e07a2042c04b010a00960cc802501933894049c14f1b150216685803c8097075c0258093013a046c00a86cb101a021406489b11b45032640687d706ce034a025c04b0126027400a805310261f8418b811b00d60a5433c823b0c8207ec089404b8126027408d80150d96204c01e804b001218f40a9818f046e07943de404b802a012a049c075012600f2029c367119100463f680dd022a06d40fe8203029203543628053019207641d4801081a728d44d88e5c809722bc04e86cb101a1f5c407804b02a603061eb8c3c813b0d9c0e840938c7a155c1f2806b0a4612cc34f814d04960a341668456801b147419b83e518ae003408686110125022e0de844280bb18bc21b85690ad630b404580c901ae1a7c09d819d1119011e02e86228067011c34f8032812304540484047886e06e2019c55b086e00cc39c819f03460502005c0471c45002621b800b1ab61a7c0044087872e0e4c4b7403d866e00f4002853480b3092c161403d866e25d419b803d06ce28b2023c32d043100f619b805906ce011c043803d09f6291a043c209002a01641b38047044e02142918a4f148e2d8c105408586ce0212023c22706ce1b1c0ac8059041201ac06e8165038a021405788c3008e10240a880fb0139021600a808480b30824043822701820d9c08f80150d8e05640bf811f14be05ec533811f0262061412583d70076015453180591445021e113820906ce03dc00a8337147a03d404340d1866e111a060c04701a5027e07c887c812b1a8c37185850d061f3a010c597043e0424010408787b208f2042ca4f147a02545164083840e28f41ec8a2c80db2d8c04140218d16008202cc5ad00b1016e24a805a808f011c057405f8d4a021202ac6d9010d002602a8009027d001600288d500630014487800504120cdc3638031013e0e42018c209000a027c19b86c700be089436b80c10d8605b4346806d07ae02a4018406d8ce6081403640c1800a1a34002867300be0cdc114820902da0f5c04f8699018208cc11e40c1829208bc6cc409f8ce622dc12882d90526039409b405f830e001602f8005013e04442de40b786ce0fa204fc3eb00bf017c41a8337042a017c0db82090d5a055c11c806b01ba0a4c2de8297049e1a6c116832280bf017c31d80051d1a019e013802280bf0f5c0028209066e05b474683e107de070402f80a9002e03040ff84f30062019c04f80d080631b1c34c803101d9019e11c80b680bf0cdc02f83e107de08542798005066e082410280b700ce08ca05bc06b031204bc1494067832a075a02fc3d7066e05b402f818b032e001419b805f03163a3406083d7041205b4033811b0105019e0ca81de80bf0cdc1eb816d00be0fd40cb405f83823a341048005016e15541f7833707ae05b41028529023a056c0af81d3078e019c08d86cb101a204c3da86fd0372017c24480ff095607d2033c529040a0b0c444856d04a6019c72041c1866e3a341eb800504121ab431985330f4203040c581c103fe08543b7869f039e35fc37582c30436362a0ffc16d010608f428f41c1800a0cdc36385b5088d065e11e80d0816f155405b81ff032e1d1c0e041d3840a1554441858c823b066c0858143155e03f2002c005044d03061b38880806f25d40a94005806e001204ec4910a220472002c09d066e00140b68e8d023603040aec36701e903064ba8083047e19c2002c09d1d1a0824060863b106a0fbc002809881830274104833702da090427980c102ba1a62060c3670181057631d8023119a1ecc0a587d5062a1efc20681d281830cdc1048e8d013a05b4120850109e60574060424192ea1aec11fc23d07ae20d211ec6a3024a203436586830c1d04963da8124846f0e4c443409d813a089e19b8214813f1404282809e82a7020c36b883282371adc35a811a813b08241138237013a073c19b823c813b05b419b82091d1a08dc11481d71c4a08e404e802501561b2c11f808316be2034598844502a508de1138e8d04120cdc0b6876f036e1e842d083d707de08dc055823f046613cc015806b1c4a050c07887b9038a053a11fc2290d9620343da80830d16129c33842378d361a7c28d81491856009437581d901aa054471242279d1a0cdc2948227046e08fc119806b047206440788929084d08fe19b82091d1a089c11ec02503ae08e60358e2505260bdc60f42379d1a14a419b8229041205b4351820d01561b2c4068b630fe9089e2948633044e1bb4453844b0e7611dc05f42338d3213dc0d341118d3e04442ac422f829219dc20888c109d1013e34f804e83bf1a8c41080830f761a1c2538698800b328c4668831192200120a9c6a30fea1b5c55040e9832206340ef8152817310dc01980b901d1049609287f483eb2b0c0fa8ac4845b02ec19542278c661d7a111c89b076e189a110c6a31005087e1ec88dc803b007468d412b825601f210ecaa3158e2c14584805715ed07b62a081ed0425086e12787a283f7165c2ea405d88f201720fbc1f7089d06fe31a83e510f500861ec898900410146404805103f61f6c25240b9817202ec32f413785f60c8a04cc09905ad03be0df80ee803f04dc00f42198d4a0a4210bc415084106fe0df85f50bf22bea109c4af0a81000e001862481ef1b1428b814901ed0836289815c803f007c04140538fda052436282c30716) (ReplayFast.packedGroup 6 0x167c087402d8d2e00b4353805b117900b600c8e210aba128408785410e8a06843dc87a7108d0076001802d003a06c400180b50cf61b8402e402d94920d9449e401d845206c400181ef041e0b040948843166a000c4218129003a314c2798bd5005a1f44710855d15fe00cc332865717ad00b600e87f50fa21f3457f85850242249454a8081144d007635386a91465000e19b8002801b00fc0c84003801a000c0ac400d8ade0cdc001800980120d8c1b5891a801312c44864003801a0cdc01780031b760042001c01d05a600bc0048337000601440f14003805e000c004833700be00b4128867b070a06ac37081eb007225d2016c33714c600b40048975007a17c432183b50cda20043f5848d0532213201cc1b102720582016c33712cd000e01c802f00120cdc318806d1ab6362415383a30076000c016897480771aac1288c290076169426685ea805b066c09d808f005901b619b8967005d017e1c9802e807300bc19b83f4806710dc2a68d850a861a7434f8745027a0d42017c01d03620074169801d1b7600cc0048337007219ec36f86e100ba0d9435288751012298c028803d0be200bc321814513e50176128801f0e8a07b435f86ab0d3e05c201cc01d00660024629867b0a421b844a084f300120cdc352894d0dae166441087bb0072007c02bc93b1292246c49986b900a900e649d89331b8203fc0b08038806700740d8801d05a6017400e8dbb00120cdc01d8c5309e600cc01e80510be2012c02f8365148e015c61e8a2c80bf1a941eb841d11ba029c0b58b18806700f44a885f10b2e128c352891b128224ec35c805700aa249c36c8923187a00cc1eb8039014d017600e8009066e314c290859080b70d9451e405186ca299a025c365149d00f64a4836514bd00ee35f86ab04a216940b84037928e0d9452e40219296298a00ec00901a1002e0bc89308013003419b8009001614ac0084009801614ac2d7817f035205ec077804b066e00dc005803d00d605fc0d4817b003a14ac00680210c220f5c01d8009160d008658286a514d22a8c10f802100b615fa025c037001614ac049401d8a5600342d780ef158e14a4028801d07ae29a4582804b01b2029a028cac7160a10cc05380ff14d2064408482051355012e102807701220174286403d806e002c0bf852b066e00343528101035205ec563861107ae2b9424586f3007a1edc02884ad010a012a028ca650be22972025c48b0666042419789a900be269201ec6a511ba297435285b90de60ccc3ec87b70401002e19b800d001636ec01e81c90bf500f601e804980b2037402281c5019100f600581c9001636ec0068af7001a00dc00583371b76024c0bf8049007a29a2024c06b1b760f5c1ec80490c6a022c046889b089e1144370875d0cea0c6c04b83b680930034551403d8d4a2b9450984f504620142005c00d00160cdc2b78011872629a2005c56f00220f5c005851b1b01002e01b803d002205fc1eb8337001a027c0368093009229345798ad10be2122c35c80730b2e002a024c09f07ae0554006804b00e617c41eb833704c20034352833b10121bf430c8075112e0dc444a8049148a25dc3ba8089117e071c23d847f0abe1e4203ac6a510421eec2cb85f1043200341998dc115c901b60068337007a00441eb817f013e01b4039cc3d0afd01b635286f30fb22c140d7852680ab122c0c18134804b122c03989aa802315bc01b8337001a00944b4806d02fe020c09387dd0f76004403a8393009205a45224025801a2bdc19b8037007a027c006817f00aa02e402c8045004902e60068b05024e048c3ee868b0f76129c27a8ae480ab0cdc51d8abd0be2049c3ef87d70eca200402a803b14fa2b0400489ff0be208c41868133058a160c56082990c8218bc489405180a21a2434582350b6d029e2cb86a50b6623743ee868b11d9027e0068b088127003456340838726297203ac393147501b61c98a6480b70a9c42689aa809700345824049949a21fc51d403d806e05fc006856f00d600f402c80dd008a07140498296808f13d4563403d843a2b9201bc06b01ce04c200fc2510709003619b8215066e075c01b81a9008e003401b803d045200543f680ff06ce28f400f8501149d007e00f86ba808f004401b404582921b143f6851b021604540158049081213b201ecd0b189600f201bc337006e016c1b68015001a08cc1b381e7013d0076294855303ee108436f80eb1136029c2c48451003a011201bc36702fe01ac02d804b00da05ec07a800d0a52154c1b3811b002a014c40687d7008e298c71c83d703ee03ac01b40478a52154c31781f707ae16cc2ca84370172011c3f7406d802a016c04e817f0236003403680a902a501b6025805b002a0d9c04e8053101a28f40608da280b7012c006807500b6148c0df83e50701016e00680750452012c00a86c700b6069c35b852301c60f9421386fb030201b427d80ed014e1b7c613405b801a012c29183e500d6072c02d8c57049622e40bf808307a20a32041c0bb042d01d6194804b80ea0054025800d02ba014c4068367147a020c0d9848e80eb045c01e404b80ea00f2006c337042a075c0bf804b01ee075c025800d010b14a4035812b0a1900360eb804b007a18f408d8015001a14a430880bf07ba226c6168e2509fe088c0ae803680971b1c0ac804b0022))) (q (q (ReplayFast.packedGroup 5 0x2b7423e86d70c860e4c337401b81e206340f0810b042100463488ac714d23a0c2bf801100a900660678ab8802f15bc00540138016000c2b786dc8017002c1698446801b018401b400b800200cc31d800b10b2139c033400b80020034019863b000a20d442c802307ae0fac094801712d20084009800b0196075200bc8cd0d361a7c069883507de216431d86ad18a6107404c82930386051c240838301f9003627380328003000c000801f001a005c00c80c2802f005c00681a9003d003600081d70002006c00680308037000c29a8000801b007c00b8001002a000c0ed817d03ba18441eb83e5019e13dc11e40018002005c006852b02b1003622683908003000400b844d0352111a000c001002e11345344001802e006c226801f003a01c457281db00d614a40068ac70916284c4d58aa3021201ec000842707ae24a471581f101e1007e00b844d088d007600d80f3002d006e001801705a62c0200cc03107ce06ec31c86ad0d8a052402785be802f006400b8158801b1bec026800c802f000c00b8039007a007405b8177003601640a4802f1b32058c016401d802e007c01c80b7019a009400a809d02ce00740a9801d0d96203435180ad07ae049455940398032007c01e8633014200ec339802f007100ee00f803d0c66005c00a80190076008c01f80ab148e0fd422384fb019a014c35d880d09161ed425383d7015a054a01fc6ad0d8609442ce8692807b007c00b801506ce01fc1fa8a67004a3a34186811310ea298c321822080770d9c00b4025837600c200fc017000614d200bc01915ee007c00b8019004a18cc339802f014200e6011816302963664223802d81ba01140824025803e00640018a570092286a00fc01914d2005c3548019007218cc01185fb088e03340a1801f1d1a15fc5728ac71d0613d42544017802e00ec06e8059008a059460f8e24802f0064534803b02fe006457280390d5200ec06680190bf600f42bf802d002e011c012403d9d1a00e201dc019088d00b60318b070c2600b458240398032000c580402f8c66215a016c59b03e500960128ac6803b1adc35a8aca803315bc0d88dbb003a00cc16086bf189e13cc33d86e10dbe00bc355802300323a3401680170ee200e40f88aaf0d42165401d81f9123500ee354836500ad00e601d8a3d123600e439a403b8d5200e4710401980321aac0c580a90336167c06f8361013500e62ae81748067000c2f7402f8d7e1b4436f8e60803b0074016c04b1281007600481b1005a1afc00e867b028e0e9437086df004612840d28212805b06c400e822918a613cc33d86df01421b8435f86ab0582008c00c802d0ee2) (ReplayFast.packedGroup 4 0x246a004c35d0011000e1ab8002801f000415f400d806a028a005c00100d1000e001800980020d9419b8a18800b143c01a40039242000619b8001020e0024000c00100060c5c005800500520044466883502be0a5c20e84190fa90016000800300223a340e64003801a000c00580051d1a0832006c4e70007002c002822b000606a40594005801a001400680150d8e002c001801700b2003c3f680dd008a05cc0bb8087017a004c0f880190a020252007c00b002e016400680150d8e000c007817f0fda03740b78177003203fc0f886b50a021bfc2c0848901b5005e006800311e50036000800b002200340a4863b0046146c035806500361efa006c0010016004431d88d5002e06c474688350046040c006802107d60fbc2cd86430d22009c4b48099053207ca00bc4e70021004e05784090161004600186dd0362002e009800b000223342d188350c6e0c5c16e80410b4200ac746828f014a328c240869f0f720e0c6dd84e701c20f24223400b8026002c002c4e70009002e0058001002214ac009863b11aa01ac066852910b2008c3488085119a38940a180f10afe25a418487b903e21b6c1cf812c80230004009863b11aa002c00b806b019a139c42c8023000a233471280650286165418487b9003613cc584869100222a5c5708a4515a2)) (q (ReplayFast.packedGroup 2 0xc00080070002000c004800b035a1494002800e800f002c03c81b1001614b4037843500d602fc34d842700fa226c1e280c7017603140c9800d064623340038cf7008603a2007c06b023201f405d80c50019000e19b800280130cdc0074005800a002a001c00900050036629800c80170cdc00540038006) (ReplayFast.packedGroup 0 0x12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25537 : (runProg 6 (evenMask 217) (s25537,get4 s25537 0) p25537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h63 h64 h69 h82 h89 h94 h96 h100 h104 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s25537 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z791,(R (R Z5276 u63 63) u127 127),Z791,Z791⟩,⟨(R Z1788 u36 36),Z7582,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2689 u36 36)⟩,⟨⟨Z270,Z4247,Z270,Z270⟩,⟨Z986,(R (R Z5571 u63 63) u127 127),Z986,Z986⟩,(R Z2052 u36 36),(R u57 Z2933 57)⟩,⟨⟨Z450,Z4752,Z450,Z450⟩,⟨(R u71 Z1171 71),(R (R Z5862 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2254,Z3351⟩,⟨⟨Z583,Z4964,Z583,Z583⟩,⟨Z1472,Z6885,Z1472,Z1472⟩,(R (R Z2477 u46 46) u64 64),Z3611⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3876,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),Z5336,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R u100 Z1866 100) u104 104),Z2764⟩,⟨⟨(R u7 Z302 7),Z4359,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1049,(R (R Z5749 u63 63) u127 127),Z1049,Z1049⟩,(R u121 (R u109 Z2128 109) 121),(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩,⟨⟨Z484,(R (R Z4812 u63 63) u127 127),Z484,Z484⟩,⟨Z1231,Z6034,Z1231,Z1231⟩,(R u100 Z2282 100),Z3424⟩,⟨⟨(R u109 Z638 109),Z5045,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R Z1579 u63 63),Z6919,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u121 Z2541 121),Z3674⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3990,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z938,Z5384,Z938,Z938⟩,Z1928,Z2825⟩,⟨⟨(R u71 Z329 71),Z4575,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1082,Z5784,Z1082,Z1082⟩,Z2196,(R u121 Z3058 121)⟩,⟨⟨Z519,(R (R Z4888 u63 63) u127 127),Z519,Z519⟩,⟨(R u28 Z1349 28),Z6159,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R (R u109 Z2344 109) u125 125),Z3472⟩,⟨⟨(R Z702 u94 94),(R (R Z5087 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1666 1),Z6979,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2612 u82 82) u116 116),Z3729⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4111,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z970,Z5413,Z970,Z970⟩,(R u7 Z1987 7),(R Z2877 u127 127)⟩,⟨⟨(R u71 Z363 71),(R (R Z4690 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),Z5812,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2233,(R u126 Z3202 126)⟩,⟨⟨(R u28 Z554 28),Z4931,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1403 28),Z6690,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R Z2423 u45 45),Z3531⟩,⟨⟨(R u71 Z739 71),(R (R Z5192 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1741 100),(R Z7308 u82 82),(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2658,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3839,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z802,Z5298,Z802,Z802⟩,⟨(R u100 Z1793 100),(R Z7676 u116 116),(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2719⟩,⟨⟨Z287,Z4275,Z287,Z287⟩,⟨(R u28 Z990 28),Z5582,(R u28 Z990 28),(R u28 Z990 28)⟩,Z2083,(R u57 Z2942 57)⟩,⟨⟨Z459,Z4765,Z459,Z459⟩,⟨Z1182,(R (R Z5872 u63 63) u127 127),Z1182,Z1182⟩,(R Z2267 u36 36),Z3357⟩,⟨⟨Z594,Z4975,Z594,Z594⟩,⟨(R (R Z1497 u94 94) u125 125),Z6889,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R Z2501 u104 104),Z3633⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,Z5369,Z873,Z873⟩,Z1871,(R Z2770 u125 125)⟩,⟨⟨(R u7 Z308 7),Z4407,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1060,Z5759,Z1060,Z1060⟩,(R Z2159 u46 46),(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z489,Z4859,Z489,Z489⟩,⟨(R u57 Z1239 57),Z6066,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u100 Z2286 100),Z3430⟩,⟨⟨Z652,Z5054,Z652,Z652⟩,⟨(R (R Z1603 u96 96) u127 127),Z6931,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R u121 Z2548 121),Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4030,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,Z5397,Z943,Z943⟩,(R (R Z1949 u46 46) u54 54),Z2848⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4586 u63 63) u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1101 u54 54),Z5796,(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2207,(R u28 Z3091 28)⟩,⟨⟨Z529,(R (R Z4897 u63 63) u127 127),Z529,Z529⟩,⟨Z1386,Z6271,Z1386,Z1386⟩,(R u126 (R u109 Z2377 109) 126),Z3500⟩,⟨⟨(R u7 Z707 7),Z5159,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),(R Z7025 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2620,Z3756⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4126,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z974,(R (R Z5417 u63 63) u127 127),Z974,Z974⟩,(R u7 Z1995 7),Z2888⟩,⟨⟨(R Z386 u104 104),(R (R Z4707 u63 63) u127 127),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u7 Z1141 7),Z5839,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2237,(R u126 Z3301 126)⟩,⟨⟨(R u28 Z558 28),Z4938,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1410 28),Z6719,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u109 Z2429 109),Z3546⟩,⟨⟨(R u71 Z746 71),Z5198,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1751 100),Z7336,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R Z2662 u116 116),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z808 u96 96),(R (R Z5309 u63 63) u127 127),(R Z808 u96 96),(R Z808 u96 96)⟩,(R u100 Z1799 100),(R Z2741 u54 54)⟩,⟨⟨Z291,Z4298,Z291,Z291⟩,⟨(R (R Z1019 u82 82) u116 116),Z5715,(R (R Z1019 u82 82) u116 116),(R (R Z1019 u82 82) u116 116)⟩,(R u121 Z2112 121),(R u57 Z2946 57)⟩,⟨⟨Z473,Z4789,Z473,Z473⟩,⟨Z1209,Z5978,Z1209,Z1209⟩,Z2272,Z3380⟩,⟨⟨(R Z598 u92 92),Z5015,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u62 Z1510 62),Z6894,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R Z2505 u104 104),Z3645⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3939,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z882,Z5375,Z882,Z882⟩,(R Z1897 u45 45),(R u126 Z2807 126)⟩,⟨⟨(R u7 Z316 7),Z4539,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1073 u69 69),Z5772,(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z2171,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z493,Z4866,Z493,Z493⟩,⟨(R u28 Z1299 28),(R Z6095 u116 116),(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R u109 Z2323 109),Z3446⟩,⟨⟨(R Z677 u46 46),Z5074,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z6947 u82 82),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2576,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4058,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z952,Z5403,Z952,Z952⟩,(R Z1972 u104 104),Z2857⟩,⟨⟨(R u7 Z339 7),Z4651,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1112,Z5800,Z1112,Z1112⟩,Z2220,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨Z544,(R (R Z4902 u63 63) u127 127),Z544,Z544⟩,⟨(R (R Z1390 u89 89) u92 92),Z6334,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,(R u126 Z2386 126),Z3506⟩,⟨⟨(R u7 Z716 7),Z5178,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),Z7078,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2632,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4199,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z978 28),(R (R Z5498 u63 63) u127 127),(R u28 Z978 28),(R u28 Z978 28)⟩,(R u71 Z2018 71),(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u65 Z415 65),(R (R Z4719 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1148 7),Z5844,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2241,Z3318⟩,⟨⟨(R u28 Z565 28),Z4947,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1418 28),Z6767,(R u28 Z1418 28),(R u28 Z1418 28)⟩,(R u109 Z2440 109),Z3569⟩,⟨⟨Z758,Z5206,Z758,Z758⟩,⟨Z1755,Z7417,Z1755,Z1755⟩,Z2667,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R (R Z5326 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u100 Z1848 100),Z2755⟩,⟨⟨(R Z295 u69 69),(R (R Z4310 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1023,Z5733,Z1023,Z1023⟩,(R u121 (R u109 Z2121 109) 121),(R u121 Z2952 121)⟩,⟨⟨Z479,Z4797,Z479,Z479⟩,⟨Z1224,(R Z6023 u116 116),Z1224,Z1224⟩,(R u100 Z2276 100),Z3386⟩,⟨⟨(R u109 Z629 109),Z5036,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u62 Z1518 62),Z6898,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u57 Z2512 57),Z3661⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3974,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z888,Z5379,Z888,Z888⟩,(R u109 Z1908 109),(R u126 Z2815 126)⟩,⟨⟨(R u71 Z321 71),Z4562,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1077,Z5777,Z1077,Z1077⟩,Z2187,(R u57 Z3032 57)⟩,⟨⟨Z514,Z4874,Z514,Z514⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),Z6134,(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,(R u109 Z2334 109),Z3455⟩,⟨⟨Z683,Z5082,Z683,Z683⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6975,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R Z2586 u54 54),Z3712⟩⟩,⟨⟨⟨Z162,Z4094,Z162,Z162⟩,⟨Z966,(R (R Z5407 u63 63) u127 127),Z966,Z966⟩,Z1977,(R Z2873 u127 127)⟩,⟨⟨(R u7 Z343 7),(R (R Z4670 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1126 u94 94),Z5805,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2226,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u28 Z549 28),Z4914,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1398 28),(R Z6430 u104 104),(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u126 Z2393 126),Z3524⟩,⟨⟨(R u7 Z723 7),Z5188,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,Z7112,Z1729,Z1729⟩,Z2652,Z3778⟩⟩,⟨⟨⟨Z265,Z4227,Z265,Z265⟩,⟨Z982,Z5545,Z982,Z982⟩,(R u71 Z2023 71),(R (R Z2927 u104 104) u116 116)⟩,⟨⟨(R u65 Z428 65),Z4745,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1163 71),Z5855,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2246,Z3326⟩,⟨⟨Z576,(R (R Z4951 u63 63) u127 127),Z576,Z576⟩,⟨Z1458,(R Z6800 u82 82),Z1458,Z1458⟩,Z2461,Z3594⟩,⟨⟨(R u32 Z777 32),Z5261,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1763,(R Z7506 u82 82),Z1763,Z1763⟩,Z2677,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z795,(R (R Z5284 u63 63) u127 127),Z795,Z795⟩,⟨(R Z1789 u36 36),Z7599,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z2690 u36 36)⟩,⟨⟨Z272,(R (R Z4249 u63 63) u127 127),Z272,Z272⟩,⟨(R u28 Z987 28),Z5575,(R u28 Z987 28),(R u28 Z987 28)⟩,(R Z2053 u36 36),(R u57 Z2938 57)⟩,⟨⟨Z452,Z4754,Z452,Z452⟩,⟨(R u71 Z1172 71),(R (R Z5867 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2255,Z3352⟩,⟨⟨Z585,Z4969,Z585,Z585⟩,⟨Z1487,Z6886,Z1487,Z1487⟩,(R (R Z2478 u46 46) u64 64),Z3613⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3877,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R (R Z5339 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z2766 u125 125)⟩,⟨⟨(R u7 Z304 7),(R (R Z4366 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1051,(R (R Z5752 u63 63) u127 127),Z1051,Z1051⟩,Z2136,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z485,(R (R Z4825 u63 63) u127 127),Z485,Z485⟩,⟨(R Z1232 u96 96),Z6039,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u100 Z2283 100),Z3425⟩,⟨⟨(R u109 Z641 109),(R (R Z5046 u63 63) u127 127),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1590,Z6920,Z1590,Z1590⟩,(R u121 Z2542 121),Z3675⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4010,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z940,Z5385,Z940,Z940⟩,Z1931,Z2826⟩,⟨⟨(R u71 Z330 71),Z4579,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1087,(R (R Z5785 u63 63) u127 127),Z1087,Z1087⟩,Z2198,(R u121 Z3059 121)⟩,⟨⟨Z522,Z4892,Z522,Z522⟩,⟨Z1358,Z6174,Z1358,Z1358⟩,(R (R u109 Z2345 109) u125 125),Z3489⟩,⟨⟨(R Z703 u94 94),(R (R Z5101 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1672 1),(R Z6980 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2613,Z3732⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4114,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z971,(R (R Z5414 u63 63) u127 127),Z971,Z971⟩,(R u7 Z1990 7),Z2878⟩,⟨⟨(R u71 Z365 71),(R (R Z4691 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),(R (R Z5813 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2234,(R u126 Z3205 126)⟩,⟨⟨Z555,Z4935,Z555,Z555⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z6695 u116 116),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,(R Z2426 u63 63),Z3533⟩,⟨⟨(R u71 Z740 71),Z5193,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1743,(R Z7314 u82 82),Z1743,Z1743⟩,Z2659,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3854,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z805 u96 96),Z5301,(R Z805 u96 96),(R Z805 u96 96)⟩,(R u100 Z1794 100),Z2735⟩,⟨⟨Z288,Z4278,Z288,Z288⟩,⟨Z1002,(R (R Z5583 u63 63) u127 127),Z1002,Z1002⟩,(R u57 Z2086 57),(R u57 Z2943 57)⟩,⟨⟨Z467,Z4766,Z467,Z467⟩,⟨(R u32 Z1191 32),Z5954,(R u32 Z1191 32),(R u32 Z1191 32)⟩,Z2269,Z3359⟩,⟨⟨(R Z595 u92 92),Z4977,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z6890,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,(R Z2502 u104 104),Z3635⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3899,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z875,Z5371,Z875,Z875⟩,(R Z1893 u45 45),(R u126 Z2800 126)⟩,⟨⟨(R u7 Z310 7),Z4411,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1067,(R (R Z5760 u63 63) u127 127),Z1067,Z1067⟩,Z2160,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z490,Z4861,Z490,Z490⟩,⟨(R u57 Z1242 57),Z6074,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2287,Z3441⟩,⟨⟨Z663,(R (R Z5056 u63 63) u127 127),Z663,Z663⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z6932 u82 82),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u121 Z2550 121),Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4035,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z945,Z5399,Z945,Z945⟩,Z1957,(R Z2849 u63 63)⟩,⟨⟨Z334,(R (R Z4587 u63 63) u127 127),Z334,Z334⟩,⟨(R Z1102 u54 54),Z5797,(R Z1102 u54 54),(R Z1102 u54 54)⟩,Z2213,(R Z3092 u64 64)⟩,⟨⟨Z535,Z4899,Z535,Z535⟩,⟨Z1387,Z6298,Z1387,Z1387⟩,(R u126 (R u109 Z2380 109) 126),Z3501⟩,⟨⟨(R u7 Z710 7),(R (R Z5164 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),Z7026,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2621,Z3757⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4167,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u28 Z975 28),Z5454,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u7 Z1996 7),Z2897⟩,⟨⟨Z387,Z4711,Z387,Z387⟩,⟨(R u7 Z1143 7),Z5841,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2238,(R u126 Z3302 126)⟩,⟨⟨(R u28 Z560 28),Z4942,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z6731,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,(R u109 Z2431 109),Z3550⟩,⟨⟨(R u71 Z748 71),Z5201,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1752 100),Z7337,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R Z2663 u116 116),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3862,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z809 u96 96),(R (R Z5312 u63 63) u127 127),(R Z809 u96 96),(R Z809 u96 96)⟩,Z1805,(R Z2743 u54 54)⟩,⟨⟨Z292,Z4299,Z292,Z292⟩,⟨(R (R (R Z1020 u82 82) u92 92) u116 116),(R (R Z5716 u63 63) u127 127),(R (R (R Z1020 u82 82) u92 92) u116 116),(R (R (R Z1020 u82 82) u92 92) u116 116)⟩,(R u121 (R u109 Z2115 109) 121),(R u57 Z2947 57)⟩,⟨⟨Z476,Z4792,Z476,Z476⟩,⟨Z1212,Z5994,Z1212,Z1212⟩,(R u100 Z2273 100),Z3382⟩,⟨⟨Z599,Z5017,Z599,Z599⟩,⟨(R u62 (R u32 Z1513 32) 62),Z6895,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,(R Z2506 u104 104),Z3647⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3947,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z883,Z5376,Z883,Z883⟩,(R u109 Z1899 109),(R u126 Z2809 126)⟩,⟨⟨(R u7 Z317 7),Z4543,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1074 u69 69),(R (R Z5773 u63 63) u127 127),(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2183,Z3018⟩,⟨⟨Z500,(R (R Z4867 u63 63) u127 127),Z500,Z500⟩,⟨(R u28 Z1302 28),Z6110,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u109 Z2326 109),Z3449⟩,⟨⟨(R Z678 u46 46),Z5078,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u32 Z1614 32),(R Z6953 u82 82),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R Z2581 u54 54),Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4062,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z954,Z5404,Z954,Z954⟩,(R Z1973 u104 104),Z2863⟩,⟨⟨(R u7 Z340 7),Z4658,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1118,(R (R Z5801 u63 63) u127 127),Z1118,Z1118⟩,Z2222,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨Z545,(R (R Z4903 u63 63) u127 127),Z545,Z545⟩,⟨(R (R Z1391 u89 89) u92 92),Z6338,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,(R u126 Z2388 126),Z3517⟩,⟨⟨(R u7 Z719 7),(R (R Z5182 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),Z7079,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2633,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4211,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z979 28),(R (R Z5505 u63 63) u127 127),(R u28 Z979 28),(R u28 Z979 28)⟩,(R u71 Z2019 71),Z2908⟩,⟨⟨(R u65 Z418 65),Z4723,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1149 7),Z5845,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2242,Z3319⟩,⟨⟨(R u28 Z566 28),Z4948,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1447,(R Z6779 u82 82),Z1447,Z1447⟩,(R Z2452 u127 127),Z3570⟩,⟨⟨(R u32 Z768 32),(R (R Z5207 u63 63) u127 127),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1756,(R Z7421 u116 116),Z1756,Z1756⟩,Z2668,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),Z5330,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u100 Z1853 100),Z2757⟩,⟨⟨(R Z296 u69 69),(R (R Z4311 u63 63) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1032,Z5736,Z1032,Z1032⟩,(R u121 Z2123 121),(R u121 Z2955 121)⟩,⟨⟨Z480,(R (R Z4798 u63 63) u127 127),Z480,Z480⟩,⟨Z1227,Z6029,Z1227,Z1227⟩,(R u100 Z2277 100),Z3388⟩,⟨⟨Z631,Z5037,Z631,Z631⟩,⟨(R u62 Z1519 62),(R Z6899 u116 116),(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u57 Z2518 57),Z3663⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3979,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,Z5380,Z917,Z917⟩,(R Z1920 u69 69),(R u126 Z2816 126)⟩,⟨⟨(R u71 Z322 71),Z4563,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1078,(R (R Z5778 u63 63) u127 127),Z1078,Z1078⟩,Z2188,(R u121 Z3046 121)⟩,⟨⟨Z515,(R (R Z4875 u63 63) u127 127),Z515,Z515⟩,⟨Z1341,(R Z6150 u104 104),Z1341,Z1341⟩,(R u109 Z2336 109),Z3456⟩,⟨⟨Z689,Z5084,Z689,Z689⟩,⟨(R (R u32 Z1630 32) u64 64),Z6976,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R (R Z2608 u82 82) u116 116),Z3713⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4098,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z967,Z5409,Z967,Z967⟩,(R u7 Z1981 7),Z2874⟩,⟨⟨(R u7 Z344 7),Z4679,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z5806 u63 63) u127 127),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,Z2228,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨⟨Z551,Z4919,Z551,Z551⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z6582 u104 104),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R u126 Z2394 126),Z3525⟩,⟨⟨(R u7 Z725 7),(R (R Z5189 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1735 u36 36),(R Z7158 u104 104),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2655,Z3780⟩⟩,⟨⟨⟨Z267,Z4231,Z267,Z267⟩,⟨Z983,Z5547,Z983,Z983⟩,Z2038,(R Z2928 u104 104)⟩,⟨⟨(R u65 Z431 65),Z4747,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1165 71),(R (R Z5856 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2248,Z3328⟩,⟨⟨Z577,Z4952,Z577,Z577⟩,⟨Z1459,Z6823,Z1459,Z1459⟩,Z2463,Z3596⟩,⟨⟨Z780,Z5266,Z780,Z780⟩,⟨Z1765,(R Z7509 u82 82),Z1765,Z1765⟩,Z2679,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z797,Z5293,Z797,Z797⟩,⟨(R Z1790 u36 36),(R Z7673 u104 104),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R Z2691 u36 36)⟩,⟨⟨Z284,(R (R Z4251 u63 63) u127 127),Z284,Z284⟩,⟨(R u28 Z988 28),(R (R Z5576 u63 63) u127 127),(R u28 Z988 28),(R u28 Z988 28)⟩,(R Z2055 u36 36),(R u57 Z2939 57)⟩,⟨⟨Z453,Z4761,Z453,Z453⟩,⟨(R u71 Z1174 71),(R (R Z5868 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2258,Z3353⟩,⟨⟨Z590,Z4972,Z590,Z590⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z6887 u82 82),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,(R (R Z2480 u46 46) u64 64),Z3619⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),Z5366,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z2767 u125 125)⟩,⟨⟨(R u7 Z305 7),Z4383,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1054,Z5754,Z1054,Z1054⟩,Z2145,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z486,Z4853,Z486,Z486⟩,⟨(R Z1233 u96 96),Z6042,(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2284,Z3427⟩,⟨⟨(R u109 Z644 109),Z5049,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1591,Z6925,Z1591,Z1591⟩,(R u121 Z2544 121),Z3677⟩⟩,⟨⟨⟨Z88,Z4023,Z88,Z88⟩,⟨Z941,Z5388,Z941,Z941⟩,Z1937,Z2832⟩,⟨⟨(R u71 Z331 71),Z4582,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1098 u54 54),(R (R Z5787 u63 63) u127 127),(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2200,(R u121 Z3060 121)⟩,⟨⟨Z523,(R (R Z4893 u63 63) u127 127),Z523,Z523⟩,⟨Z1384,(R Z6214 u104 104),Z1384,Z1384⟩,(R (R u109 Z2346 109) u125 125),Z3491⟩,⟨⟨(R Z704 u94 94),Z5106,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1689 65),Z6986,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2616,Z3754⟩⟩,⟨⟨⟨Z184,(R (R Z4119 u63 63) u127 127),Z184,Z184⟩,⟨(R u28 Z972 28),Z5415,(R u28 Z972 28),(R u28 Z972 28)⟩,(R u7 Z1992 7),Z2884⟩,⟨⟨(R u71 Z366 71),Z4702,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1137 7),(R (R Z5816 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2235,(R u126 Z3207 126)⟩,⟨⟨(R u28 Z556 28),(R (R Z4936 u63 63) u127 127),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z6702 u116 116),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,(R (R Z2427 u45 45) u63 63),Z3534⟩,⟨⟨(R u71 Z742 71),Z5194,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1749 100),Z7326,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R Z2660 u116 116),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3859,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z806,(R (R Z5302 u63 63) u127 127),Z806,Z806⟩,(R u100 Z1796 100),Z2738⟩,⟨⟨Z289,Z4286,Z289,Z289⟩,⟨(R (R Z1017 u82 82) u92 92),(R (R Z5586 u63 63) u127 127),(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,(R u57 Z2091 57),(R u57 Z2944 57)⟩,⟨⟨Z469,(R (R Z4767 u63 63) u127 127),Z469,Z469⟩,⟨(R u32 Z1197 32),Z5958,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u100 Z2270 100),Z3372⟩,⟨⟨(R Z596 u92 92),Z5010,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z6892,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,Z2503,Z3642⟩⟩,⟨⟨⟨Z35,Z3911,Z35,Z35⟩,⟨Z877,(R (R Z5372 u63 63) u127 127),Z877,Z877⟩,Z1894,(R u126 Z2803 126)⟩,⟨⟨(R u7 Z314 7),(R (R Z4419 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1070 u69 69),Z5768,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R Z2161 u46 46),(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z491,Z4862,Z491,Z491⟩,⟨(R u28 Z1290 28),(R Z6082 u104 104),(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R u100 Z2288 100),Z3443⟩,⟨⟨(R Z675 u46 46),Z5057,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1605 u127 127),Z6934,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u121 Z2551 121),Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4039,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z947,Z5401,Z947,Z947⟩,Z1960,(R Z2850 u63 63)⟩,⟨⟨(R u7 Z335 7),Z4614,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1105,Z5798,Z1105,Z1105⟩,Z2217,Z3103⟩,⟨⟨Z540,(R (R Z4900 u63 63) u127 127),Z540,Z540⟩,⟨(R (R Z1388 u89 89) u92 92),Z6314,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,(R u126 (R u109 Z2382 109) 126),Z3503⟩,⟨⟨(R u7 Z713 7),Z5173,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),Z7038,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2623,Z3759⟩⟩,⟨⟨⟨Z188,Z4179,Z188,Z188⟩,⟨Z976,Z5458,Z976,Z976⟩,(R u7 Z1997 7),(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u1 Z389 1),Z4715,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),(R (R Z5842 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2239,(R u126 Z3304 126)⟩,⟨⟨(R u28 Z563 28),Z4945,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z6733,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,Z2432,Z3551⟩,⟨⟨(R u71 Z749 71),Z5202,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1753 100),(R Z7405 u82 82),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R Z2664 u116 116),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3863,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z810 u96 96),Z5321,(R Z810 u96 96),(R Z810 u96 96)⟩,Z1817,(R Z2744 u54 54)⟩,⟨⟨Z293,Z4305,Z293,Z293⟩,⟨(R (R Z1021 u92 92) u116 116),Z5719,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,(R u121 Z2117 121),(R u57 Z2948 57)⟩,⟨⟨Z477,Z4793,Z477,Z477⟩,⟨Z1220,Z6002,Z1220,Z1220⟩,Z2274,Z3384⟩,⟨⟨(R Z625 u45 45),Z5019,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u62 (R u32 Z1515 32) 62),(R Z6896 u104 104),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,Z2507,Z3649⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3951,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z885,Z5377,Z885,Z885⟩,(R u109 Z1902 109),(R u126 Z2812 126)⟩,⟨⟨(R u71 Z319 71),Z4547,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1075 u69 69),Z5774,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2185,(R u57 Z3020 57)⟩,⟨⟨Z503,Z4869,Z503,Z503⟩,⟨Z1313,Z6111,Z1313,Z1313⟩,(R u109 Z2330 109),Z3451⟩,⟨⟨Z679,Z5079,Z679,Z679⟩,⟨(R u32 (R u28 Z1617 28) 32),Z6965,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,(R Z2582 u54 54),Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4067,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,Z5405,Z958,Z958⟩,(R Z1974 u104 104),Z2864⟩,⟨⟨(R u7 Z341 7),Z4659,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1123 u82 82) u94 94),Z5802,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,Z2223,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨Z546,Z4905,Z546,Z546⟩,⟨(R Z1393 u89 89),(R Z6342 u116 116),(R Z1393 u89 89),(R Z1393 u89 89)⟩,(R u126 Z2390 126),Z3519⟩,⟨⟨(R u7 Z720 7),Z5184,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),(R Z7080 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2635,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4215,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z980,(R (R Z5508 u63 63) u127 127),Z980,Z980⟩,(R u71 Z2021 71),(R (R Z2925 u104 104) u116 116)⟩,⟨⟨(R u65 Z422 65),(R (R Z4730 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1158 71),(R (R Z5849 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2243,Z3322⟩,⟨⟨Z573,Z4949,Z573,Z573⟩,⟨Z1450,Z6780,Z1450,Z1450⟩,Z2454,Z3583⟩,⟨⟨(R u32 Z770 32),Z5216,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1757,Z7428,Z1757,Z1757⟩,Z2671,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z819 1),Z5333,(R u1 Z819 1),(R u1 Z819 1)⟩,(R u100 Z1859 100),Z2758⟩,⟨⟨(R Z297 u69 69),Z4330,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1044,Z5741,Z1044,Z1044⟩,(R u121 Z2125 121),(R u121 Z2956 121)⟩,⟨⟨Z481,Z4804,Z481,Z481⟩,⟨(R Z1229 u96 96),Z6030,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u100 Z2279 100),Z3390⟩,⟨⟨(R u109 Z632 109),Z5040,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u62 Z1520 62),Z6900,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u121 Z2535 121),Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3983,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z924,(R (R Z5381 u63 63) u127 127),Z924,Z924⟩,Z1924,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z327 71),Z4566,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1079,Z5781,Z1079,Z1079⟩,Z2189,(R u121 Z3047 121)⟩,⟨⟨Z517,Z4883,Z517,Z517⟩,⟨(R u28 Z1346 28),(R Z6151 u104 104),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u109 Z2339 109),Z3458⟩,⟨⟨(R Z699 u94 94),Z5085,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1659,(R Z6977 u104 104),Z1659,Z1659⟩,(R (R Z2610 u82 82) u116 116),Z3715⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4106,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z968,Z5410,Z968,Z968⟩,(R u7 Z1984 7),(R Z2875 u127 127)⟩,⟨⟨(R u71 Z361 71),Z4683,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1128 u82 82) u94 94),Z5809,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,Z2230,(R u126 Z3200 126)⟩,⟨⟨(R u28 Z552 28),Z4921,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u32 (R u28 Z1400 28) 32),(R (R Z6682 u104 104) u116 116),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,Z2401,Z3527⟩,⟨⟨(R u71 Z733 71),Z5190,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1739 100),(R Z7163 u104 104),(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2656,Z3782⟩⟩,⟨⟨⟨Z268,Z4239,Z268,Z268⟩,⟨(R u28 Z984 28),Z5549,(R u28 Z984 28),(R u28 Z984 28)⟩,Z2044,(R (R Z2929 u104 104) u116 116)⟩,⟨⟨(R Z436 u89 89),Z4749,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u71 Z1167 71),(R (R Z5859 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2249,Z3335⟩,⟨⟨Z579,Z4956,Z579,Z579⟩,⟨Z1461,Z6833,Z1461,Z1461⟩,Z2472,Z3609⟩,⟨⟨Z785,(R (R Z5267 u63 63) u127 127),Z785,Z785⟩,⟨Z1779,(R Z7516 u82 82),Z1779,Z1779⟩,Z2681,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3833,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z799,Z5296,Z799,Z799⟩,⟨Z1791,Z7675,Z1791,Z1791⟩,(R Z2692 u36 36)⟩,⟨⟨Z286,Z4274,Z286,Z286⟩,⟨Z989,(R (R Z5580 u63 63) u127 127),Z989,Z989⟩,(R Z2056 u36 36),(R u57 Z2940 57)⟩,⟨⟨Z456,Z4762,Z456,Z456⟩,⟨(R u71 Z1175 71),(R (R Z5871 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2261,Z3355⟩,⟨⟨(R Z593 u92 92),Z4973,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z6888,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,Z2487,Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z859 u82 82) u89 89),Z5367,(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z2769 u125 125)⟩,⟨⟨(R u7 Z306 7),Z4399,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1058,Z5758,Z1058,Z1058⟩,(R Z2157 u46 46),(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z487,(R (R Z4858 u63 63) u127 127),Z487,Z487⟩,⟨(R Z1234 u96 96),Z6050,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u100 Z2285 100),Z3428⟩,⟨⟨(R Z646 u69 69),(R (R Z5053 u63 63) u127 127),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1600 u96 96),Z6926,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u121 Z2547 121),Z3679⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4027,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z942,(R (R Z5389 u63 63) u127 127),Z942,Z942⟩,(R (R Z1948 u46 46) u54 54),(R Z2846 u63 63)⟩,⟨⟨(R u71 Z332 71),Z4583,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1100 u54 54),(R (R Z5788 u63 63) u127 127),(R Z1100 u54 54),(R Z1100 u54 54)⟩,Z2206,Z3071⟩,⟨⟨Z526,Z4896,Z526,Z526⟩,⟨Z1385,Z6247,Z1385,Z1385⟩,(R (R u109 Z2347 109) u125 125),Z3498⟩,⟨⟨Z705,(R (R Z5156 u63 63) u127 127),Z705,Z705⟩,⟨(R u65 Z1692 65),Z7003,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2619,Z3755⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4123,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z973,(R (R Z5416 u63 63) u127 127),Z973,Z973⟩,(R u7 Z1993 7),Z2885⟩,⟨⟨(R u71 Z368 71),(R (R Z4706 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1139 7),Z5838,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2236,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨Z557,Z4937,Z557,Z557⟩,⟨(R u32 (R u28 Z1407 28) 32),Z6713,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,(R u109 Z2428 109),Z3545⟩,⟨⟨(R u71 Z745 71),Z5197,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1750 100),Z7332,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R Z2661 u116 116),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z807 u96 96),(R (R Z5306 u63 63) u127 127),(R Z807 u96 96),(R Z807 u96 96)⟩,(R u100 Z1797 100),(R Z2740 u54 54)⟩,⟨⟨Z290,Z4290,Z290,Z290⟩,⟨(R (R (R Z1018 u82 82) u92 92) u116 116),Z5711,(R (R (R Z1018 u82 82) u92 92) u116 116),(R (R (R Z1018 u82 82) u92 92) u116 116)⟩,(R u57 Z2093 57),(R u57 Z2945 57)⟩,⟨⟨Z470,Z4773,Z470,Z470⟩,⟨Z1205,Z5962,Z1205,Z1205⟩,Z2271,Z3375⟩,⟨⟨(R Z597 u92 92),(R (R Z5011 u63 63) u127 127),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u62 Z1507 62),Z6893,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R Z2504 u104 104),Z3644⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3935,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z879,Z5373,Z879,Z879⟩,(R Z1895 u45 45),(R u126 Z2806 126)⟩,⟨⟨(R u7 Z315 7),Z4531,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1072 u69 69),Z5771,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R Z2162 u46 46),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z492,Z4864,Z492,Z492⟩,⟨(R u28 Z1291 28),Z6090,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2291,Z3445⟩,⟨⟨(R Z676 u46 46),Z5067,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6940,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2560,Z3694⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4055,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z948,(R (R Z5402 u63 63) u127 127),Z948,Z948⟩,(R Z1971 u104 104),(R Z2851 u63 63)⟩,⟨⟨(R u7 Z338 7),(R (R Z4619 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1106,Z5799,Z1106,Z1106⟩,Z2219,(R Z3118 u116 116)⟩,⟨⟨Z541,Z4901,Z541,Z541⟩,⟨(R (R Z1389 u89 89) u92 92),(R Z6330 u104 104),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,(R u126 (R u109 Z2384 109) 126),Z3505⟩,⟨⟨(R u7 Z714 7),Z5176,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),(R Z7077 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2629,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4182,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z977,(R (R Z5463 u63 63) u127 127),Z977,Z977⟩,(R u71 Z2016 71),(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R Z4718 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1146 7),Z5843,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2240,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z564,Z4946,Z564,Z564⟩,⟨(R u32 (R u28 Z1413 28) 32),Z6749,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,(R u109 Z2438 109),Z3566⟩,⟨⟨(R u71 Z751 71),Z5204,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1754 100),Z7412,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2665,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,Z5325,Z811,Z811⟩,(R u100 Z1846 100),Z2748⟩,⟨⟨(R Z294 u69 69),Z4307,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R (R Z1022 u82 82) u92 92) u116 116),Z5723,(R (R (R Z1022 u82 82) u92 92) u116 116),(R (R (R Z1022 u82 82) u92 92) u116 116)⟩,(R u121 Z2119 121),(R u121 Z2949 121)⟩,⟨⟨Z478,Z4796,Z478,Z478⟩,⟨Z1221,Z6018,Z1221,Z1221⟩,Z2275,Z3385⟩,⟨⟨Z628,(R (R Z5020 u63 63) u127 127),Z628,Z628⟩,⟨(R u62 (R u32 Z1516 32) 62),Z6897,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,(R u57 Z2509 57),Z3651⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3959,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z887,Z5378,Z887,Z887⟩,(R u109 Z1905 109),(R u126 Z2813 126)⟩,⟨⟨(R u71 Z320 71),(R (R Z4551 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1076,Z5775,Z1076,Z1076⟩,Z2186,(R u57 Z3021 57)⟩,⟨⟨Z506,Z4870,Z506,Z506⟩,⟨(R (R (R (R Z1336 u82 82) u89 89) u92 92) u94 94),Z6118,(R (R (R (R Z1336 u82 82) u89 89) u92 92) u94 94),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u94 94)⟩,(R u109 Z2332 109),Z3454⟩,⟨⟨Z680,Z5081,Z680,Z680⟩,⟨(R u32 (R u28 Z1618 28) 32),Z6974,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,(R Z2585 u54 54),Z3710⟩⟩,⟨⟨⟨Z141,Z4082,Z141,Z141⟩,⟨Z964,Z5406,Z964,Z964⟩,(R Z1976 u104 104),(R Z2872 u127 127)⟩,⟨⟨(R u7 Z342 7),Z4667,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1124 u82 82) u94 94),Z5803,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,Z2224,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z548,Z4907,Z548,Z548⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z6379 u82 82),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R u126 Z2391 126),Z3521⟩,⟨⟨(R u7 Z722 7),(R (R Z5186 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,Z7081,Z1712,Z1712⟩,Z2651,Z3776⟩⟩,⟨⟨⟨Z247,Z4219,Z247,Z247⟩,⟨(R u28 Z981 28),Z5544,(R u28 Z981 28),(R u28 Z981 28)⟩,(R u71 Z2022 71),(R Z2926 u116 116)⟩,⟨⟨(R u65 Z424 65),Z4733,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1161 71),(R (R Z5852 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2245,Z3325⟩,⟨⟨Z574,Z4950,Z574,Z574⟩,⟨Z1455,(R Z6791 u116 116),Z1455,Z1455⟩,Z2459,Z3589⟩,⟨⟨(R u32 Z774 32),(R (R Z5221 u63 63) u127 127),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1758,(R Z7442 u116 116),Z1758,Z1758⟩,Z2675,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),Z5334,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R (R u100 Z1865 100) u104 104) u116 116),Z2761⟩,⟨⟨(R Z298 u69 69),Z4350,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1046,(R (R Z5742 u63 63) u127 127),Z1046,Z1046⟩,(R u121 (R u109 Z2126 109) 121),(R u121 Z2961 121)⟩,⟨⟨Z482,Z4811,Z482,Z482⟩,⟨(R Z1230 u96 96),Z6031,(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2281,Z3422⟩,⟨⟨(R u109 Z635 109),(R (R Z5041 u63 63) u127 127),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1553,Z6905,Z1553,Z1553⟩,(R u121 Z2538 121),Z3671⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3986,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z935,Z5383,Z935,Z935⟩,Z1925,Z2821⟩,⟨⟨(R u71 Z328 71),Z4574,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1081,(R (R Z5782 u63 63) u127 127),Z1081,Z1081⟩,Z2194,(R u121 Z3048 121)⟩,⟨⟨Z518,Z4887,Z518,Z518⟩,⟨(R u28 Z1347 28),Z6158,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R (R u109 Z2342 109) u125 125),Z3471⟩,⟨⟨(R Z701 u94 94),Z5086,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1663 1),Z6978,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2611 u82 82),Z3716⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4107,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z969,(R (R Z5411 u63 63) u127 127),Z969,Z969⟩,(R u7 Z1986 7),(R Z2876 u127 127)⟩,⟨⟨(R u71 Z362 71),Z4687,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1129,(R (R Z5810 u63 63) u127 127),Z1129,Z1129⟩,Z2232,(R u126 Z3201 126)⟩,⟨⟨Z553,Z4926,Z553,Z553⟩,⟨(R u32 (R u28 Z1401 28) 32),(R (R Z6683 u104 104) u116 116),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,Z2408,Z3530⟩,⟨⟨(R u71 Z736 71),(R (R Z5191 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1740 100),Z7167,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2657,Z3783⟩⟩,⟨⟨⟨Z269,Z4243,Z269,Z269⟩,⟨(R u28 Z985 28),(R (R Z5550 u63 63) u127 127),(R u28 Z985 28),(R u28 Z985 28)⟩,Z2050,(R (R Z2930 u104 104) u116 116)⟩,⟨⟨Z440,(R (R Z4750 u63 63) u127 127),Z440,Z440⟩,⟨(R u71 Z1169 71),(R (R Z5861 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2252,Z3337⟩,⟨⟨Z581,Z4962,Z581,Z581⟩,⟨Z1464,Z6884,Z1464,Z1464⟩,(R (R Z2475 u46 46) u64 64),Z3610⟩,⟨⟨Z788,Z5275,Z788,Z788⟩,⟨(R Z1787 u36 36),(R Z7533 u82 82),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2684,Z3825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25537 ok25537)
