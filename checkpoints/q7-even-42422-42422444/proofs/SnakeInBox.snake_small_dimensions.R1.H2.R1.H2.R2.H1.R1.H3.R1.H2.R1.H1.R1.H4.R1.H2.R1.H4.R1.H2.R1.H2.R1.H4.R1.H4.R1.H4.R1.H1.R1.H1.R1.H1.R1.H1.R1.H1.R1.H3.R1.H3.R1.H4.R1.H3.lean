import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s15362 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8412697198885266473044) (lf 57349) (lf 57349)) (lf 11879702695) (lf 7047258185) (lf 109960223457352)) (node (node (lf 1187975) (lf 118756651761676) (lf 1187975) (lf 1187975)) (lf 1876163) (lf 1693419988130267224) (lf 954857684640120876)) (node (lf 85231410240267290920763402) (lf 14966989007) (lf 3260715) (lf 524340)) (node (lf 6778363941) (lf 122060489179290) (lf 3359091) (lf 786486))) (node (node (node (lf 1597587) (lf 119854821228630) (lf 1597587) (lf 1597587)) (lf 1466419) (lf 7315742821) (lf 119856096542810)) (node (node (lf 3288473609) (lf 93469628776486) (lf 3288473609) (lf 3288473609)) (lf 927851487757353094) (lf 16577716415) (lf 1026915279751872556)) (node (lf 18143888187405) (lf 114912791167120) (lf 3350935) (lf 704564)) (node (lf 3288653861) (lf 53332690018337) (lf 3391869) (lf 125356808634426))) (node (node (node (lf 188423) (lf 1053962167626055770) (lf 188423) (lf 188423)) (lf 11585104751532957909034) (lf 974947) (lf 8633850931400998748188)) (node (node (lf 14161191059) (lf 127556637229126) (lf 14161191059) (lf 14161191059)) (lf 128107668906183) (lf 3178765) (lf 1026915279752052780)) (node (lf 4228112407) (lf 118761551708308) (lf 3293521) (lf 128650914381876)) (node (lf 102816082649251) (lf 15504007331) (lf 11543085067) (lf 8053850176))) (node (node (node (lf 80999653353768227677749252) (lf 1044953869060997208) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 35738356162593) (lf 135255098540210) (lf 10469769244)) (node (lf 954848892909928580) (lf 8634058124478159274122) (lf 3227927) (lf 11543707692)) (node (lf 10625756967207516225552) (lf 53332287332425) (lf 3318163) (lf 116556286296118)) (node (lf 95119232770189) (lf 108203214782563297027211302) (lf 9060483126) (lf 1053952271081799752)))) (node (node (node (node (lf 155659) (lf 1035944469373648980) (lf 155659) (lf 155659)) (lf 16040452267) (lf 15638249700) (lf 116557561462868)) (node (node (lf 1695883) (lf 118757188632596) (lf 1695883) (lf 1695883)) (lf 15369674953) (lf 1007725) (lf 1026915279751790636)) (node (lf 102814874558611) (lf 16040714443) (lf 3375413) (lf 109957605818420)) (node (lf 125905692565667) (lf 6241869853) (lf 3539315) (lf 15301640246))) (node (node (node (lf 1409359877) (lf 786518) (lf 1409359877) (lf 1409359877)) (lf 3959873587) (lf 61030076833839) (lf 128652189450336)) (node (node (lf 5436219409) (lf 111061815083046) (lf 5436219409) (lf 5436219409)) (lf 1035941177349128326) (lf 3195139) (lf 900814489917128748)) (node (lf 88521223397525) (lf 6107619411) (lf 3522881) (lf 1053962166686400564)) (node (lf 7046832167) (lf 12986944728738600517664) (lf 3506557) (lf 1035937872303685696))) (node (node (node (lf 1630343) (lf 128650914381920) (lf 1630343) (lf 1630343)) (lf 105015911276699) (lf 1007699) (lf 1026906483658752028)) (node (node (lf 12013756563) (lf 127557308317776) (lf 12013756563) (lf 12013756563)) (lf 128107668971721) (lf 3326221) (lf 981879283209945132)) (node (lf 10805829783) (lf 65426915254343) (lf 3424597) (lf 981886979388424246)) (node (lf 8633859947400709554314) (lf 13134604257418583777378) (lf 102258474123275) (lf 983104))) (node (node (node (lf 95118293082253) (lf 11140382728) (lf 95118293082253) (lf 95118293082253)) (lf 175926222913568) (lf 958517) (lf 10469965852)) (node (lf 84023517546408279781031942) (lf 13960298636) (lf 3195163) (lf 5771804724)) (node (lf 1335331) (lf 12691792317210438565960) (lf 3490145) (lf 126450683002934)) (node (lf 95119165653132) (lf 135805324288199) (lf 9329115190) (lf 8634103157169387765832)))) (node (node (node (node (lf 1106053) (lf 125358553464916) (lf 1106053) (lf 1106053)) (lf 4362477615) (lf 59930565173291) (lf 9060483158)) (node (node (lf 1433759) (lf 127553416003606) (lf 1433759) (lf 1433759)) (lf 1876101) (lf 2023663) (lf 7379535393577343860780)) (node (lf 6862900449933387776138) (lf 8781650092566125297862) (lf 3522869) (lf 981901273039798324)) (node (lf 1026915284114751620) (lf 1826911) (lf 3424633) (lf 983094))) (node (node (node (lf 10000375941) (lf 128650914381910) (lf 10000375941) (lf 10000375941)) (lf 1387172460461703188) (lf 131407411994831) (lf 15301640203)) (node (node (lf 14027071633) (lf 127554489745446) (lf 14027071633) (lf 14027071633)) (lf 44535120453641) (lf 3514795) (lf 954857684774584364)) (node (lf 86321998758028) (lf 14698569923) (lf 3260743) (lf 128649974775860)) (node (lf 7046832137) (lf 7181475939) (lf 1105931) (lf 116554675683392))) (node (node (node (lf 221195) (lf 1053967665184194660) (lf 221195) (lf 221195)) (lf 104466155454618) (lf 679987) (lf 10469425180)) (node (lf 46732801187861) (lf 99740291233317385788735498) (lf 3260687) (lf 1026915279752134700)) (node (lf 12819095707) (lf 103367511432038939215151174) (lf 3490135) (lf 524342)) (node (lf 26941055131661) (lf 15638241507) (lf 9060401204) (lf 116561655005256))) (node (node (node (lf 10537246853) (lf 13556596744) (lf 10537246853) (lf 10537246853)) (lf 1728707) (lf 8121147447) (lf 954857684640104492)) (node (lf 14563942551) (lf 6376005711) (lf 3440925) (lf 128649974431796)) (node (lf 11476967587) (lf 52232909840411) (lf 3424613) (lf 119853210615862)) (node (lf 3288719399) (lf 1908841) (lf 1105984) (lf 128656283091016)))) (node (node (node (node (lf 1335431) (lf 14228062292) (lf 1335431) (lf 1335431)) (lf 97318457409680) (lf 130857656139978) (lf 9060679766)) (node (node (lf 1140957193) (lf 96768029491236) (lf 1140957193) (lf 1140957193)) (lf 56630687899719) (lf 1958079) (lf 8633913990591875072044)) (node (lf 1286173) (lf 1513262256791076880) (lf 3359035) (lf 14227767348)) (node (lf 95668720124038) (lf 14967070927) (lf 3539321) (lf 12482953274))) (node (node (node (lf 1220741) (lf 14630518874) (lf 1220741) (lf 1220741)) (lf 65424633159703) (lf 16040911023) (lf 983051)) (node (node (lf 1812111379) (lf 127555160834096) (lf 1812111379) (lf 1812111379)) (lf 57729796874249) (lf 3211529) (lf 8634031084182186917932)) (node (lf 4228128799) (lf 51133264076821) (lf 3244363) (lf 15301640244)) (node (lf 102816082665643) (lf 15772459235) (lf 837764092583575563) (lf 704576))) (node (node (node (lf 1269899) (lf 11141029926) (lf 1269899) (lf 1269899)) (lf 35738356244535) (lf 2023603) (lf 109961632350236)) (node (lf 117108525670547) (lf 15772246211) (lf 3195157) (lf 125355869110316)) (node (lf 1318945) (lf 66526426882133) (lf 3391835) (lf 13422362678)) (node (lf 11068532857727317475340) (lf 61029942616135) (lf 9060679732) (lf 13422477384))) (node (node (node (lf 253969) (lf 15570108424) (lf 253969) (lf 253969)) (lf 15235342531) (lf 2023655) (lf 1026915279751774252)) (node (lf 14496825494) (lf 7449731147) (lf 3277089) (lf 1026922976333217844)) (node (lf 12013887651) (lf 122610245001371) (lf 3457387) (lf 119854821228598)) (node (lf 4228243499) (lf 66527500755017) (lf 109960223260744) (lf 1026937269984608340))))) (node (node (node (node (node (lf 90117) (lf 119860995244116) (lf 90117) (lf 90117)) (lf 16040468655) (lf 8121032777) (lf 116557292945492)) (node (node (lf 1302673) (lf 127552744914956) (lf 1302673) (lf 1302673)) (lf 1745097) (lf 1007723) (lf 94563771793452)) (node (lf 85232590831888008332066826) (lf 16040730831) (lf 3309867) (lf 8053588020)) (node (lf 6778429477) (lf 120410617757850) (lf 3391859) (lf 8053850166))) (node (node (node (lf 1597603) (lf 125351037239382) (lf 1597603) (lf 1597603)) (lf 3691421747) (lf 7315742765) (lf 125353386082400)) (node (node (lf 5435957257) (lf 96768163708966) (lf 5435957257) (lf 5435957257)) (lf 8486430125394151096454) (lf 16040845503) (lf 1053936877918748716)) (node (lf 10477894764999764770828) (lf 1728595) (lf 3375425) (lf 8053768244)) (node (lf 2617548809) (lf 53332689952801) (lf 3416479) (lf 126456320278586))) (node (node (node (lf 581639) (lf 14630715482) (lf 581639) (lf 581639)) (lf 11585104751532957909018) (lf 974931) (lf 85765531271196)) (node (node (lf 10403111059) (lf 130855172161606) (lf 10403111059) (lf 10403111059)) (lf 14564335817) (lf 3195149) (lf 1053936877918928940)) (node (lf 6375596055) (lf 48934106587207) (lf 3342673) (lf 983092)) (node (lf 129205167055019) (lf 15772442819) (lf 94567060668460) (lf 15301640256))) (node (node (node (lf 9887580933094851559428) (lf 9395339272) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 175926223028272) (lf 991349) (lf 8634103132980131954716)) (node (lf 1237015) (lf 1712331) (lf 3277079) (lf 102258474139700)) (node (lf 10805829789) (lf 66526963769429) (lf 3375457) (lf 119852807929910)) (node (lf 97318390243469) (lf 128108608643271) (lf 125351036895243) (lf 13422559304)))) (node (node (node (node (lf 548875) (lf 14227865684) (lf 548875) (lf 548875)) (lf 16040452263) (lf 15638249672) (lf 1026937269984591883)) (node (node (lf 1302663) (lf 127553281785876) (lf 1302663) (lf 1302663)) (lf 15369576581) (lf 1007709) (lf 1053936877918666796)) (node (lf 120407060603027) (lf 14966972615) (lf 3391797) (lf 13422362676)) (node (lf 125905692565637) (lf 6510321749) (lf 3252619) (lf 15435874358))) (node (node (node (lf 2483101701) (lf 8053850198) (lf 2483101701) (lf 2483101701)) (lf 12550824099) (lf 1648378493627121710) (lf 1106016)) (node (node (lf 10805715085) (lf 114360350015526) (lf 10805715085) (lf 10805715085)) (lf 1646665) (lf 3260675) (lf 8486403088396713525292)) (node (lf 86322065875085) (lf 14698586323) (lf 3547567) (lf 14630469684)) (node (lf 7046750217) (lf 12986944727638820388896) (lf 3539325) (lf 1053952271081603136))) (node (node (node (lf 9740205138888510980100) (lf 983136) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 105015911211163) (lf 1007667) (lf 10469408796)) (node (node (lf 14161240211) (lf 122060286967896) (lf 14161240211) (lf 14161240211)) (lf 1663051) (lf 3162383) (lf 8634058105779951190060)) (node (lf 12819112095) (lf 48934106488855) (lf 3490133) (lf 1026922976333217846)) (node (lf 8633913991695749628042) (lf 107598678076773038304280612) (lf 109960223064116) (lf 954873077937373256))) (node (node (node (lf 10537279629) (lf 11811553288) (lf 10537279629) (lf 10537279629)) (lf 5033746499) (lf 2023543) (lf 94561624293420)) (node (lf 86871553228934) (lf 1695823) (lf 3244315) (lf 119852807667764)) (node (lf 2617548835) (lf 14564368585) (lf 3514795) (lf 128649974693942)) (node (lf 96768634421388) (lf 9076870068535266394310) (lf 954865381221548043) (lf 125357748158536)))) (node (node (node (node (lf 1204357) (lf 126458065109076) (lf 1204357) (lf 1204357)) (lf 4362477613) (lf 61030076604459) (lf 9328918614)) (node (node (lf 1695919) (lf 91269800181786) (lf 1695919) (lf 1695919)) (lf 1026937276696379524) (lf 2023647) (lf 7822257251347178405932)) (node (lf 8043492070650799079562) (lf 1712209) (lf 3359031) (lf 116554675683380)) (node (lf 125355399856260) (lf 53332690034775) (lf 3449251) (lf 109963645616186))) (node (node (node (lf 11074117765) (lf 983126) (lf 11074117765) (lf 11074117765)) (lf 11363716796102272647188) (lf 16040943823) (lf 15301959780)) (node (node (lf 14027202705) (lf 130853024677926) (lf 14027202705) (lf 14027202705)) (lf 48933166964745) (lf 3547567) (lf 8043735273822407524396)) (node (lf 87971467526284) (lf 14698569875) (lf 3342663) (lf 786484)) (node (lf 1400875) (lf 7181492323) (lf 774704900767711243) (lf 14227767360))) (node (node (node (lf 352267) (lf 15301804132) (lf 352267) (lf 352267)) (lf 104466155389082) (lf 111830139851395718072385586) (lf 102265050841116)) (node (lf 46732801122309) (lf 14698537163) (lf 3293455) (lf 1053936877919010860)) (node (lf 14966579355) (lf 1777753) (lf 3178841) (lf 8053588022)) (node (lf 26941055082509) (lf 15638241445) (lf 125351036878859) (lf 954873080219074632))) (node (node (node (lf 11610988677) (lf 13959299080) (lf 11610988677) (lf 11610988677)) (lf 1859779) (lf 7986798679) (lf 94563771777068)) (node (lf 14563942549) (lf 7449747535) (lf 3522845) (lf 442420)) (node (lf 12013838499) (lf 104576584825608357357961290) (lf 3457381) (lf 1026940568519524406)) (node (lf 4228259887) (lf 66527500755045) (lf 524299) (lf 1053952272021405768)))) (node (node (node (node (lf 1597575) (lf 119853210615894) (lf 1597575) (lf 1597575)) (lf 97318457409680) (lf 130857656139946) (lf 9329115222)) (node (node (lf 2214731789) (lf 108862657576996) (lf 2214731789) (lf 2214731789)) (lf 98530627489893313900199942) (lf 1827007) (lf 102266124582956)) (node (lf 18143888236565) (lf 12396644407632502259728) (lf 3391803) (lf 116556286296116)) (node (lf 1035923583015338118) (lf 14967070879) (lf 3187075) (lf 119859250413626))) (node (node (node (lf 1351813) (lf 119854821277786) (lf 1351813) (lf 1351813)) (lf 11437512784544503578662) (lf 1076488969238724782) (lf 1138808)) (node (node (lf 1812127763) (lf 118760007204926) (lf 1812127763) (lf 1812127763)) (lf 14027399367) (lf 3227913) (lf 116559775957036)) (node (lf 6375612447) (lf 12544308438262711230546) (lf 3178833) (lf 125352379449396)) (node (lf 102815948431523) (lf 15369789603) (lf 900814492534374444) (lf 8053768256))) (node (node (node (lf 1400971) (lf 11141079078) (lf 1400971) (lf 1400971)) (lf 35738356244511) (lf 1859795) (lf 8412670146501176623132)) (node (lf 10537312389) (lf 15772377291) (lf 3227925) (lf 1026915281094344748)) (node (lf 53330676293661) (lf 53332287348809) (lf 3440987) (lf 1026937269984591926)) (node (lf 11068532859376786243596) (lf 61029942616103) (lf 102258474139659) (lf 109959216545864))) (node (node (node (lf 385041) (lf 15972810760) (lf 385041) (lf 385041)) (lf 14295834819) (lf 13872496543863466164312) (lf 1053936877918650412)) (node (lf 14496825492) (lf 6375989319) (lf 3326241) (lf 1035930175722176564)) (node (lf 15235113123) (lf 120410684874907) (lf 3285391) (lf 125351037239350)) (node (lf 7449468971) (lf 8121032807) (lf 1053952273028038728) (lf 1035944469373567060))))) (node (node (node (node (node (lf 155653) (lf 981901275053113428) (lf 155653) (lf 155653)) (lf 11745452199) (lf 128108608659657) (lf 116557561380948)) (node (node (lf 1433745) (lf 91269397528596) (lf 1433745) (lf 1433745)) (lf 1876169) (lf 1007707) (lf 981879282806997036)) (node (lf 102815008792731) (lf 13893198023) (lf 3391789) (lf 109956934729780)) (node (lf 29140078338053) (lf 6510321755) (lf 3424627) (lf 1035953265466703926))) (node (node (node (lf 7158066364012550996100) (lf 126450683084886) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 3959857203) (lf 7315693613) (lf 126452897726560)) (node (node (lf 3288604689) (lf 104464745218086) (lf 3288604689) (lf 3288604689)) (lf 1035937878814244998) (lf 135255903944894) (lf 900814489246040108)) (node (lf 10478164982626875817996) (lf 5839167571) (lf 3408193) (lf 119853210615860)) (node (lf 7046750245) (lf 53332287299617) (lf 3441021) (lf 12483231802))) (node (node (node (lf 1237127) (lf 15301640288) (lf 1237127) (lf 1237127)) (lf 11585104749883086422042) (lf 974899) (lf 954848888547082268)) (node (node (lf 12013723795) (lf 118760812511306) (lf 12013723795) (lf 12013723795)) (lf 15638077641) (lf 3244301) (lf 11543429164)) (node (lf 6375858207) (lf 52232775721031) (lf 3375445) (lf 900822184887795766)) (node (lf 129205167022243) (lf 15772442787) (lf 94567329103916) (lf 15704342592))) (node (node (node (lf 9887652990688889487364) (lf 10066509832) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 175926223028256) (lf 958565) (lf 125354795368476)) (node (lf 10256632915856606773254) (lf 1663117) (lf 3326231) (lf 109955995058228)) (node (lf 10805813393) (lf 66526426865737) (lf 3408225) (lf 6443155510)) (node (lf 96768634470564) (lf 131407277777095) (lf 442379) (lf 109959216627784)))) (node (node (node (node (lf 548883) (lf 116556286394452) (lf 548883) (lf 548883)) (lf 16040583343) (lf 15638233288) (lf 14228185172)) (node (node (lf 1433735) (lf 91269531746326) (lf 1433735) (lf 1433735)) (lf 1876181) (lf 893021) (lf 11543167020)) (node (lf 120409073885339) (lf 16040714439) (lf 3424565) (lf 109959216431156)) (node (lf 94569074278532) (lf 6510321693) (lf 3375481) (lf 15704342582))) (node (node (node (lf 1409392645) (lf 1053967664244621398) (lf 1409392645) (lf 1409392645)) (lf 12550824083) (lf 1648378493358686254) (lf 9060679776)) (node (node (lf 11879456909) (lf 118758396592166) (lf 11879456909) (lf 11879456909)) (lf 48933703852103) (lf 3350935) (lf 8633977040986658373676)) (node (lf 87971467575444) (lf 14295916739) (lf 3162439) (lf 119854821228596)) (node (lf 3288637449) (lf 1859683) (lf 3383707) (lf 13422362688))) (node (node (node (lf 1138699) (lf 126459138850916) (lf 1138699) (lf 1138699)) (lf 102816351084699) (lf 811091) (lf 837755296490635292)) (node (node (lf 7748434236364146507923) (lf 127557845188696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12175256455500754599946) (lf 3211535) (lf 119858310889516)) (node (lf 14966595743) (lf 47834326425623) (lf 3539285) (lf 12482723894)) (node (lf 1417261) (lf 13134604257418382426148) (lf 116557292929076) (lf 954873078608461896))) (node (node (node (lf 11611021453) (lf 12751192072) (lf 11611021453) (lf 11611021453)) (lf 1630403) (lf 8121147495) (lf 837764092583641132)) (node (lf 10805764245) (lf 5436465227) (lf 3277083) (lf 6442893364)) (node (lf 2886000675) (lf 14564360392) (lf 3539297) (lf 704566)) (node (lf 1433647) (lf 9076870068535266394278) (lf 1026922976333217803) (lf 1026930674257133640)))) (node (node (node (node (lf 1335429) (lf 128657088397396) (lf 1335429) (lf 1335429)) (lf 97318457409680) (lf 109412288176133265261609002) (lf 1106006)) (node (node (lf 7600842271574581133446) (lf 91270202834976) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 1630279) (lf 2023615) (lf 837764095133827116)) (node (lf 8043618172539944263818) (lf 12396644407632502259728) (lf 3408183) (lf 1026937269984591924)) (node (lf 125355869642884) (lf 52232909938767) (lf 3473785) (lf 116560715481146))) (node (node (node (lf 1155205) (lf 1026940568519573594) (lf 1155205) (lf 1155205)) (lf 1387172460461588500) (lf 16040943791) (lf 15435874315)) (node (node (lf 1204243) (lf 127554758180906) (lf 1204243) (lf 1204243)) (lf 57729259986953) (lf 3383707) (lf 954857685445673004)) (node (lf 2214846491) (lf 981901281160872082) (lf 3162443) (lf 8053850164)) (node (lf 58827831877675) (lf 6913024035) (lf 837755296490422283) (lf 116556286296128))) (node (node (node (lf 614411) (lf 15436021862) (lf 614411) (lf 614411)) (lf 102816283967642) (lf 2023651) (lf 10469507100)) (node (lf 10182981046450943836164) (lf 15772278987) (lf 3326223) (lf 11543511084)) (node (lf 14966579351) (lf 53332287348821) (lf 3277145) (lf 109956934729782)) (node (lf 11068262641749675245580) (lf 127558718603428) (lf 425995) (lf 1026930672914841672))) (node (node (node (lf 11611119757) (lf 14496235528) (lf 11611119757) (lf 11611119757)) (lf 13624729795) (lf 7986798647) (lf 981879282806980652)) (node (lf 10738647188) (lf 5302214727) (lf 3178785) (lf 8053506100)) (node (lf 15235063971) (lf 104576584825608357357961242) (lf 3506533) (lf 1053962166686400566)) (node (lf 7449485359) (lf 57731273498697) (lf 954873081225707592) (lf 13422755912)))) (node (node (node (node (lf 1335435) (lf 1053962166686400598) (lf 1335435) (lf 1335435)) (lf 11879694480) (lf 130857655943338) (lf 1026940568519524363)) (node (node (lf 5435957261) (lf 114360215797796) (lf 5435957261) (lf 5435957261)) (lf 98531217785703672605851654) (lf 16577847519) (lf 954857684640202796)) (node (lf 18143888236557) (lf 14027448521) (lf 3440955) (lf 119852807929908)) (node (lf 126455045701766) (lf 122610177917086) (lf 3219847) (lf 12483035194))) (node (node (node (lf 1105927) (lf 125358956118106) (lf 1105927) (lf 1105927)) (lf 11437512784544503578646) (lf 1007733) (lf 774704901438930972)) (node (node (lf 10134659219) (lf 114362497499206) (lf 10134659219) (lf 10134659219)) (lf 14564270279) (lf 3260681) (lf 981879282807259180)) (node (lf 2080595991) (lf 102762974726248130400632852) (lf 3244369) (lf 15435874356)) (node (lf 129204227498147) (lf 15772475619) (lf 954857684640038923) (lf 14630469696))) (node (node (node (lf 1663115) (lf 14496522328) (lf 1663115) (lf 1663115)) (lf 12819325103) (lf 1859763) (lf 116558702215196)) (node (lf 14295474325) (lf 129207314800843) (lf 3162391) (lf 128654404042796)) (node (lf 10625612834976808796176) (lf 66526963769431) (lf 3490139) (lf 1035944469373550646)) (node (lf 97318390292645) (lf 57731273252903) (lf 116557292929078) (lf 981894676372734024))) (node (node (node (lf 81605370723245044590002182) (lf 81373255860236) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 15369576643) (lf 1693419988264583272) (lf 11543150636)) (node (lf 1269787) (lf 14027448523) (lf 3195179) (lf 12482723892)) (node (lf 1351717) (lf 122060489244874) (lf 3309935) (lf 126450683084854)) (node (lf 7449600047) (lf 66527500738633) (lf 13422878792) (lf 14227783764))))) (node (node (node (node (node (lf 548869) (lf 1026937269984690260) (lf 548869) (lf 548869)) (lf 12819226795) (lf 128108541542600) (lf 116557293027412)) (node (node (lf 1695889) (lf 114359142055956) (lf 1695889) (lf 1695889)) (lf 1646725) (lf 1007675) (lf 94564442882092)) (node (lf 120407194837147) (lf 14966972619) (lf 3457325) (lf 981894675969933364)) (node (lf 55528894341157) (lf 6241869909) (lf 3506547) (lf 1053967664244621366))) (node (node (node (lf 872488965) (lf 128649974775894) (lf 872488965) (lf 872488965)) (lf 3557187619) (lf 1957999) (lf 128651921014880)) (node (node (lf 5436088337) (lf 108862791794726) (lf 5436088337) (lf 5436088337)) (lf 1035941177416278150) (lf 3162371) (lf 8043681230626878980140)) (node (lf 10478164980977407000588) (lf 6107603027) (lf 3440961) (lf 1026940568519524404)) (node (lf 3288653833) (lf 12986944728738600517712) (lf 3473789) (lf 981894675969933376))) (node (node (node (lf 1368199) (lf 15704342624) (lf 1368199) (lf 1368199)) (lf 105015911276715) (lf 1007715) (lf 85768349843484)) (node (node (lf 14161207443) (lf 118761215164496) (lf 14161207443) (lf 14161207443)) (lf 15638143177) (lf 3293453) (lf 94566053756972)) (node (lf 10805829787) (lf 52232775720983) (lf 3391829) (lf 954865381221548086)) (node (lf 6862972516324592599178) (lf 1876069) (lf 3624304651) (lf 128650914381888))) (node (node (node (lf 9887652997285959254020) (lf 11006148616) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 1441187619047604256) (lf 958549) (lf 128653330300956)) (node (lf 10256777031044682629126) (lf 1712269) (lf 3162395) (lf 116553870131252)) (node (lf 88521290514576) (lf 66526963769417) (lf 3440993) (lf 125351037157430)) (node (lf 96768634470540) (lf 131407277777063) (lf 9060679734) (lf 8486529204579442917448)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8634103163766457532500) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1450033) (lf 1925227) (lf 116557561659476)) (node (node (lf 1695879) (lf 118757322850326) (lf 1695879) (lf 1695879)) (lf 1745029) (lf 1711434936395595868) (lf 94566053494828)) (node (lf 120409073868947) (lf 16040845519) (lf 3473717) (lf 116554004594740)) (node (lf 125355869642914) (lf 6241820701) (lf 3408249) (lf 128650914381878))) (node (node (node (lf 2483200005) (lf 15301640278) (lf 2483200005) (lf 2483200005)) (lf 1387172460461703204) (lf 16040943847) (lf 9329115232)) (node (node (lf 11879587985) (lf 122056931524646) (lf 11879587985) (lf 11879587985)) (lf 57729796874311) (lf 3449251) (lf 109962706092076)) (node (lf 87971467575436) (lf 14295916691) (lf 3227975) (lf 125351037239348)) (node (lf 7046733833) (lf 6913040483) (lf 9060401163) (lf 116554004594752))) (node (node (node (lf 106507) (lf 128658162139236) (lf 106507) (lf 106507)) (lf 104466155454634) (lf 811059) (lf 1026906483658768412)) (node (node (lf 1220629) (lf 130856380121176) (lf 1220629) (lf 1220629)) (lf 12175328513094792527882) (lf 3244303) (lf 981879284820557868)) (node (lf 10671579287) (lf 52232641372183) (lf 3359063) (lf 125351036977206)) (node (lf 26941055131685) (lf 13134604257418583777316) (lf 116553870114827) (lf 8486457146985404858440))) (node (node (node (lf 95118293049477) (lf 13288128520) (lf 95118293049477) (lf 95118293049477)) (lf 1663171) (lf 8121147479) (lf 900814488306352172)) (node (lf 14563860629) (lf 5436465223) (lf 3391773) (lf 125351036895284)) (node (lf 11208532131) (lf 1794139) (lf 3391845) (lf 8053768246)) (node (lf 3288719403) (lf 9076870067985174806694) (lf 12482723851) (lf 126457259802696)))) (node (node (node (node (lf 1138823) (lf 1053958869091172436) (lf 1138823) (lf 1138823)) (lf 11879694508) (lf 131407411765419) (lf 704523)) (node (node (lf 1187857) (lf 91270471270436) (lf 1187857) (lf 1187857)) (lf 47834058006599) (lf 1958111) (lf 8412553061706957799468)) (node (lf 8043618172539877081226) (lf 1513254010252492816) (lf 3522871) (lf 1053958868151468084)) (node (lf 6912663591) (lf 105784551419033653416149022) (lf 3506553) (lf 954865383637680186))) (node (node (node (lf 11074183301) (lf 1053962166686449754) (lf 11074183301) (lf 11074183301)) (lf 34638307581975) (lf 16040911055) (lf 1106040)) (node (node (lf 1543675923) (lf 118759067680816) (lf 1543675923) (lf 1543675923)) (lf 48933703852041) (lf 3178761) (lf 8412670155297269645356)) (node (lf 2214846487) (lf 1744981) (lf 3195211) (lf 1053967664244621364)) (node (lf 90068884478223274941366282) (lf 15504023779) (lf 94561490010123) (lf 6443155520))) (node (node (node (lf 1155211) (lf 15704457322) (lf 1155211) (lf 1155211)) (lf 1564735) (lf 2023635) (lf 900805693824106524)) (node (lf 10537312403) (lf 14698504387) (lf 3178773) (lf 8634103141776224976940)) (node (lf 14966841503) (lf 48934106603593) (lf 3359067) (lf 109957605818422)) (node (lf 11068532859376786292772) (lf 1892455) (lf 1138740) (lf 1053952271081717832))) (node (node (node (lf 6346382602072256233604) (lf 14898937864) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 14161600707) (lf 7986667575) (lf 94564442865708)) (node (lf 14496743572) (lf 6375989323) (lf 3244321) (lf 900822184887795764)) (node (lf 11476983971) (lf 104576584816600607743361050) (lf 3457383) (lf 14630469686)) (node (lf 3154468903) (lf 7047274597) (lf 109960223178824) (lf 116554675699796)))) (node (node (node (node (lf 1335443) (lf 14630469718) (lf 1335443) (lf 1335443)) (lf 11879678096) (lf 129207784521898) (lf 119855828107354)) (node (node (lf 2214731785) (lf 127554355527716) (lf 2214731785) (lf 2214731785)) (lf 98531217821735768159698950) (lf 16577847487) (lf 94564442964012)) (node (lf 15944730714125) (lf 14027399313) (lf 3522875) (lf 6443155508)) (node (lf 126455515504774) (lf 53332690018385) (lf 3375485) (lf 102262635233338))) (node (node (node (lf 73735) (lf 128657491050586) (lf 73735) (lf 73735)) (lf 11437512780695877238806) (lf 1007735) (lf 8412490002516081475612)) (node (node (lf 10403094675) (lf 118760544075846) (lf 10403094675) (lf 10403094675)) (lf 15638012103) (lf 3326217) (lf 94564443144236)) (node (lf 6375596059) (lf 14564368533) (lf 3260753) (lf 15704342580)) (node (lf 129205167038635) (lf 15504007363) (lf 981879282806915083) (lf 786496))) (node (node (node (lf 1155085) (lf 15570264168) (lf 1155085) (lf 1155085)) (lf 12819325087) (lf 1728691) (lf 1026906483659112476)) (node (lf 117108525670533) (lf 129207314768067) (lf 3211543) (lf 1053936878858616876)) (node (lf 10625756950164884652048) (lf 66526426882121) (lf 3162463) (lf 14227767350)) (node (lf 97318390292621) (lf 61029808136231) (lf 9060401206) (lf 119860189937736))) (node (node (node (lf 1187979) (lf 91268860657676) (lf 1187979) (lf 1187979)) (lf 1745091) (lf 1693419988264583256) (lf 94566053478444)) (node (lf 50031738724379) (lf 14027448519) (lf 3244331) (lf 6442975284)) (node (lf 3557138469) (lf 122060489244826) (lf 3482023) (lf 128649974775862)) (node (lf 11879702699) (lf 8121032805) (lf 13422911560) (lf 116556286312532))))))
set_option maxRecDepth 524288 in
private def p15362 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x156e1ba855b0b2211fa1bbc32706ed257e02b80ab0129161613682bd11f9138e01b819286030534058830081d301041a7858509c603a24abc3bd083105064a9804a822b050411b80e48197044408a80cb06f913861e284e084f30dbc1ce427784f209dc230494b816608724a3c2f109952516290831a9283009c08e806292530e142c3420d808a255a0abc157041923ce05e80ea85530c2c154420d841a23ca491c3b9083d241e26d84c491f7250c18a48db84da16b618588fc8b57139c0814061804e026403045a98972130c0314241844a09022d3c3250b41168e17f88fc801f039c1f4800e8ac309b447e44d989961362215c5610855168625585088b3b14a424744c791f20f32139c3d30525018603084c7036d09c6139827108c104fe09f84ca8b370bcc18b407d828601f22c9c0a91295162e17889408b0b0bdc491457f826e25122bec2ef128d134e02784d28af7011447d404b807e012a20ac48308290dce2428372879b11941e64065809e0192033c04f00cd06de02981b682070144081429d80860a72030c04f00c10b3e02a82ce8537010c14d429f80860a7a074c04101d1039e02080e681cb010407242cd80aa0b32031c04f00c508ce2348232846311a4118423588d208d219ec467067908be234822e85a30154168447d88c611f2120c48704810dde24283768af3121446d4245890e0912121c4870485120623184808677119c19d43cf88ca0f3a1e4c46507910f2e23283ca8ae3164c2c2456b8b2615c229ac5a30b4114162d1850489df168c27744db8b16136a265c59b0995129e2cd84a68a57166c29a45298a5614a228fc52b0a3d1446295851089e714ac27945698ad615a22aec56b0ab915462b585508a9715ac2a545778afe15e22b9c57f0aed150e2bf8572895716b425545218a42150a2b0c5610af915562bd855489f315ec27c44a98b3a12a2247c5ab091d16962d4848e8b43168424745898b4e123a2c3c5a5091d114e2c484528b03161c22944ab8b02114a007c4ab001d12a6254800e894f129c0074101826a0402482c46912510dd6242837491eb016c48248e180b6241a46cc0b111d50676023819c8337011c0cd419f808e067a0e5c05b0395071e02d81c68393016c0e4450780b62382151c049054503ae02280ea89fb016446c411380b2044a088c05902210a9602482a4854f0124153427584ea23d2080c0510172046c08044e187860092266c50f072b15fc283407d89fe13f42c5859d09c2133403e80e685530124154407d872a01f2273c59b09cd25760f4895b815a08724aac05902a625524acc3a50629255e0a4809489a3134403e495581660c06180809492a714b425b495180fa254426645378b3a14da4a8c59d0a6e0b324a7c03f129d247e03e891f01cd253e025800705350b8602e82e0929b11dc26a494b85620c5a269c02700c910b603e84d30ac215f42164949810e08724a3c03f05620a724a2c03f01cd250e25d853c8997132c03e45838b46160c229494187460c6a0cac07d032a058210ac1cd042924fe1d182f111d124f629d831a8a671484299493b82e20632474c07d063623a42654939926609a249bc4bb09890dd61c2832907260dd249ac0911269146e2d1851a926b020c10e4219815a0862281c0af043913262a1852109910a8602482ff04da0a82263c5030ac2131a03bc057015a078c03b49338b22149a256c4ad0a8508660f18218926311f4497c48f0b1e168c2d0492d80ea04ca258c4b10a9524ae2b383a88ab3168c2ac45918b2616422a3c5a30a8d14662348225046112d613184b50a3124a6112822e924f0c0c04a491b836e01f448d84fc924b13dc25dc58b0975238e2d685188987167426144d588a6123c471858080ef00cc03b44ad80fa12b426a44cf899e01f2297c58b0a5d248e135834f053d24862c584e0923f13842c584ce89bb166c26e491d830619f20ccc047033113b62bd84ec89d31674274452d8b3614b248dc59d0999136627a815e832b246c27a411580b204520c7c59d09b100560c780150329045e02c80c3022d246e2cd84ca9233012413682a48b3f167c247451780b2045a259c4b30a2d12c62588596921f243c28c49178b1e142e2d1850a895f1644257852704c5245610782628a4714ec18b44b5896a148a289c5ad0a25244e0ac80dd025914362868265095e149a488c23111ef123c47b850c88ff118c23f45858b0a114a2a4c5930a91155e2d68556921f16b42c6490d86a215142a7c5ad0a9d242e128825304560722278c4f11213164c2864907840e071a482c2050391159e2c885930acd240e2338357064a0cea480c17302e2095247fc083010e0e7247ec04905410006003800500020bbc156834b0536039c271c53107d315ec27143e387c60fa423048fb82aa03aa47cc48f0ae223de2c985a482eb05cc0ba846091eb012418282a091e70c3c04a40c181820cd2478c30111df05341ce48ed85da0c622afc59b0abd23ae180832091d3166c29d48e786e62396247855711c716b42cf48e182ee071a46fc46308fa0f2c46ec58f0adf168c2b748db870a0dd246cc0cb0225235e46b880b06b220a246bc35d06c61ff246ac46308e211fa196c32d065e0092469c4870452096412048d1870a12141c9832906e51d5e3ab875506ce1d923abc35d06be1d5a23dc46308f5) (q (ReplayFast.packedGroup 6 0x25da40fc325103d280e24389c788d2271a2bac54b0ae905ee0bd817107a927ee1b189f986ca1f8a4f6c14f0186044a479c47f0b1e142c2a388f293d727fc24046678cce034440a49d78a1208ba3e5c35d06ce1f2a499c269126611f22b1c5570ac516762ce8266939b02340124887910e23524d3c54d0a2227724d2c97311a9268633480d11031263623184670e3525ee28d88d28b9700442e5495983fe0872278c4f1046917d600885f481c302fc07047db82b61f221b0c36106c60d543ed494f828e059a497c4210cc923d6210884491e70cf42288230919324bc24048bd86c60d54391489d86ba258244dc73908421cfa2d7c0a30b5d08561f9821490f7028c4a74877813e057a074c14301d1164e179859290e710844ca487187e6269a2c5c0a70b15026e016809a90db10844d0486387162632269c09909a5141e10285068fdb04341c047e7821a0dfc22f82548c5b014402989648c4b0c3c10480948b2b04342ca462386161612100c201033d004e00f8013032518460b7819c8c0f0ee41ea443b91e603ea184c3090412105c21d45e18fda26943f345af856e25620c8c17103211656195837e8953118413883c187820092151c3e505450f460bb88f4855f0f4c206427387860b6420c4239837e079210ac46d075e275c23e41e383c6181c1ae860283c70d8c1ac861082d7023c2404115870e0c9c19d408f8b1e00be1c383271399006e1bc81128023023c13980450022006444d8865016e188c43982ef13f208e40a1834f055e21ac00d802d005e218c0f1886680370f4444d82ab04e6011443280b70c4621cc04782ef0472050c1a782af10d6045426f818f098628344fc804710d20234040803d0b2a006c433816b095209ac43882e510c6027410a80648b2b011443280b70116020419b80d50232059a1e8c89b13f50abe0228865008e21a40f880a90b5d08e644d808f0c4621cc4fc82af13d60d4c50185e10c5a21dc0228865008e21a40248237047221b423d858f094612842b7887b07be18941e883ee822b226c047862310e627e415789eb06a609cc0228865016e011c4348049022a21b415c8877140618b425184a110f60f7c31283ef07a2150c2f08595047211ea44dc08f056a0ac40238623115623240d189ed1139154602280f68573050c1a780e6811f282c02482ab011e02042a888c105720c8445e45518092226c505435188de0d442a8897a941b09cc067804501e9282e024886e8137048404d8062895b16542404319895a0c62504c1b511a52816237847e922f11f448b823093d701244f58a0505660ac44634a05917e0adc45e49eb809221bc43a82ad10e509ce139862a910f163c28589dc8c470aac4f544b1896211ea1e8c3ad07a20ef4311862708420f22004c5310a5e0fa4267800901cd09ce50482ab011e02041398321110d09ce13980f314120aac0478081140a282a139c04504e603e2505c321118d09ce1558a0a8037006c008827294170cfc1b64a098092280c43782b9009221bc460889b808e229c0d1889b13db0f4c4f641e387a6078c0c84a0785b61062502c36706b61862501c2ad055e18dc240858f0a8e280c306838b12061852501ca0305560a342064a03855e0ac443c4a0184d60b324dcc13d137127fe2c789fd8a1608ba483c90701a927ee027805510c60b9443845af8b5e247a4fcc04910de0abc43c49f787160ea24fac325067527ce2d0822e93e3277c11749ef834e068c44c49ed802200640c949eb811e0204190494f897a14c4158894e85470c3415149e988620ef41f540c7818e03aa4f3c46f08e21db24ebc58f0ade0f224cac3b10791110e221844513ad052e0a5899493cb01d40f341db884a060410981da91ef11a447b4413914222a420988b2932f265c1d449e3846214442cc847e93c30f2c4efc5430a1d27761118230885b033c09842f985f210b2319c3ff0c6523de47b890493b70ec41e549d980ba01642bb49d7867a08c44eac5110a9915de1958382896716242a183c8882b15dc20a423d847a12cc23e49cb88e2272a4e1c5111385274e1c2832706c6274646a89cf8b1e27362a3833a939708f423f84b3896616624e4c32105d1271e1128910926f009c025893709a515262a485869313262419d49c5890a14d24e1c59908f9066e100819a938311042268350937f05e40bd8460937b08ac4ddc46102f609520cdc16f033526e605d891e936f015417b84ca936b06c445849b382a2092c08849b1815e26be0a68094935b0c3415349ab82e2071a4d4c883005a222a4d3c3fd0fdd26961fc83f30fd5268e46e847c93430ec41e6499f932a025402c8254933b24bc46a414182820a6a4cdc04f123d266601380629287250c18b49978ad216924cac05b040e025248fc041123d264e01d899187a6064a470c14f018603aa10fc24b11c1085e10f8085042d263e3a183ff0e71263619283550679262e1118511045d26262a585a4930f151c2b783c9089a0cea4c2c075021a04c24c1c1bf04a926061dc841892ff0b6c1be497d877600924bdc59708fd15262a4833c92f3163c23f497786c60cea4bac32b06f90dde1c3837692e724cc132497181ba0d02093c0d1024d25be1ac896092db06fc20d496b891e10fc23f4969925e11ea4b3c1bf049d2596112824492c705c40e44961925e11fa092c15b0249) (ReplayFast.packedGroup 6 0x56403882d7002e0992249c36307161cfc24183df88ca0f7a17ec2330716119426a8a5d05fa161c2b5849306aa20c4363818710d9124e232838b14ba0bf42c389091312294217eca5d0716119433f87230e5a22f43a085bb0726152c2ae899705fa218c0ac80fd0925135642b823309aa0e2c23284830762161c48485e9030e1b1c3ff868e8bd3043451385e90bce006422f8801070513561c584650dea1c8c3a08477064a120c1d8870309a90c460088311084a1a84351431184661834380836307160c42381c22100311836119838b08ca1eec3e38703064a120c21083b10b0e15c43a94445884a108435c42339032004436e860d0962119422282328c1b043400c845f0706017430688008033043400c476f91ba276a00ec78f0d1e1dbc00e87788b43168436a45758aea21b22fbc10d065600641c1828f0bed206e11189f28ee320e41c3880a8b4311943c088390e6620a40c38223065211dc2d08a268b4f119451a8387030e206c3b88a2708ee169a415c0710265200608682d70af2298202fc1870446017a2b8c22308ee15c23ffc22308ee28423fbc3850e551f4e07e812c8dbb1b7421184210db11f3e1c58a1e8f970e1441e471783061052300c9bb149917ee1c586ba8bf3120c47c401784ae005a2fbc2d714c115e606d857889630e2c258458987160e144004415944e277c4ed42d3890a120c36542078b120ec420a41d991ca0dd200ec3750aba16ea00cc2d3003a293412a82510032081c12f81d885a70e641698380873b0c1c1ce431d863a283a2bbc10d0aed17d60c386cc8b97088c194894c831b00ec0c645bb890628da2adc46f0ab515e601a813089630e1440142338e2e1b9c38784830465111646b84448927033c096444b88de12c448143118f8a0c443a84445902a0c443af43df933a1bca1e8c99d0de10d861118910866b11bc4b743118906296217ec3270af105ee4b58511045e112c222896081d30fec074414b902a108c35d40e988061f3a060c47108da1d72048c22308e208ea046c38b070e20ea00bc25104a6005c115808c80230044086809109360944129845f045a016c1c18291137902460a587ec80230a3414082850522024406081c10022298453180e9003e05ec52b840a8383015c02e807f01122722008c3570bf6172c00885f5090617e42fb85bb0c020e2c2378423144103a65308a63049e125419a4091851a0a141b6855105020a4452f828d050a0d5c1b68a6114c6007c19a84790926125424882a507a229a41278091020a0704188813302ca086c04a82eb06c20bf4444888f118a22ec46588bf119e22b405b8a6507be03a21b0c889111e231c45b88bb119622fc44080b7028602740f9834f13350c4603582e505ce0c4404a401780b2005c534435786ae0d843e587d2866b007c19a889c87a3011c1e887cd94c2093a1abc7cd13f20d5a3f2c385100902360468a628f9b1fdc406835f0f99007602c801d14990d5e3f283571055024647080eb0122242a3e9c7ff06b61f4a386c70d06ce0d6c391470d8e1a29be1ae87048e3b1cb41ae871c8dd312142418728839311c423786e8811b02340e44a6d88061c2a535c463119129a6128825300b62982533c05900b6094a532c257046e093c1e888ac94c729840128109149917f600885fc94c308ac116802494bf016402b8130922311a44884a5d890a120c420496b8b3225aa516c1ff0391273623784710ec926f608682d70926126c4de89cd1215227611583bb08c120fe41f84230d9910b642b84230dc10c3618688fc846711c444e41d9945a025202fc4690b0e162448483950466076402f842c94b705fc5134a5988e228824c4c4851311295e23c84a894ab213c1fe87f08dbb213c21286dc93fb11bc51048df91be163c22789fc94a711144f846638cc6109432044c7830e131a528c6cf14521de2527c1871315293612a8251040e0722525c77b070a1dca524c46312c11f561b387d492d3118c4b4493382b624ca523c45d049d2916495847e948715ac1e64a4191ba11ea51fc6a906be1afa3f3c7e710d918fe21084230c7d1a8621086a0931711a44c54a3d9212289a50fc6b3070a1ad24d1c385143d12be257847c932b10844d189949457083c5154a3b86521ffa51cc4250a692086192882091f323e44ca4a37884616924c4c327131125e6111858312f128d61c3838b0e491a8621186a08b4f088c2d34475844611d42554a338842108c33c497d87aa0a444be491584ae24523fcc7f9100d1f9e4ef823482970b4c08687e706fe117c128820705ca07240978a2d0032052a4d3c9a710c5262623389889463061c41bc83711a927fe0c3822313fe11fa517c47f0b1e15bc4364a2d80d605940974a2b82b209a2514c187144f088c1174a2586b20d8c411498b9316123a479c36309e70344133444386c6099e22188f2824b13cc294815b04aa093c07e8257024a099c02f820f03cd288e1b688ac944311a44b04a1f84460ca426a4a1d849e054408945f9802217e241bc22313fd08c628c823104461d2a40ec83706ba20722b3c3a90ace11ea50dc46308ca1cea50cc259134917ee00885fa942f11bc44e4021803e00840e5809305c1285607e896494270d8c4bb848094230c942b84a0f863e0252506c20f04d124e649c847e8ff30d743fc4a0b82c602524bbc58f0a8e))) (q (q (ReplayFast.packedGroup 6 0xd361a684aa8c3f0ef44b6460d88be0942221c38b0885180628d85ca8bef03fc1ba45e981a227722e5c225048517162c7854713e9170e04f815d124a012a2ddc38b06c6291211dc22904b208ea162c46914350abe16282ae85f3015417c407d808201f2004c041001115fe09b84ac828321ec15883e90afe003400281408b4f01444dc45a188ca28e22cac0b1124d15d64b9847c8ae3080c4d844e989d212e2066ca610199128612c84a0865b037452f40cd865a0334012456b877606241ea455b804a04245344543836a075a0e7c1cf04c5131e02e84c68a1b1a741c5869e85a7042c16943df87720f5401d83de831b05cc0c644c784de0092256c0b701cd1286286822e877f11a44c64017802e208440240cd877e036408480cd01e204b224fc02900950c46188886713de225a23bc17f042607521fac17f12090f7e1dc841f12760f52188c311035a068443443d190f222e40d388b0877f0cb401280d906810ce6099813102c6145a19ac07505d10c4645189ef10d505960b28a0a836306c445181ab10d50b4e199837e836306a40d8886884f71bec0cb86e2843b0ee40df841f00ba106c03a829113ca0b640f482030312087404080af004a042409741d9893e11820bdc3f30e79037e1fa8854803b0c9c40f40198aea045200bc3271475004600c84ad0032004400b8851003a0d74416401d8022006400b88510dae1e1c39b817f106d005e00886dd002e007424180190f9620bc2318a16802f005c19583d0803b004442980198032117c110822b045a00740bd873110921b4c3bf8187045e14442cc801708e218a4313883708fa0d4c1fe834101be1f820bdc01908be005c0bd827b0ab6076400b83b10842007423282d30d0e1b241df86be85a70c443c0427b803200742ad81d904421bb423887250762120c232847f0b1e160c194871e83b3212c00ec01908be005c00e817b86a625c200ec1d9003209ec00e817b05a60e143ba8a310d950b4e00c81d904f600740bd822100221b74232896b0a2208bc0c382d30b4d05ee110845f021a0e0c0bd80cf13c611bc238876a803b09ec0ec86df066a156c52e8841070a007213dc1d9003219ec21287410de2005c22f846507a21ba439483851339037e06f827b0049076600b855b08ee0ec42108483067207641c283df0b2a0d741b3856a87bf11942634339802e156c23b83df0fee0ce21efc6750ce60d742504339802e156c23b83390a860f7a23bc7430762108424184650ae21a3c36384770b42268c36745a18b8a170c2fb80168ae31d0c00b83b10842120c00c822d045611940c38a430b0e0e142ad86210c3e0a3c13f80248ab7006422f801707a304341c180dd02f70b940984019803205ec42343c194a60f2a1dfc329090608cc1af82830d5105ee1d88483002e15c400c85a080bf0efc1e040198ab600640bd835d07a2017c1c284850d861094527876a8ab700640bd836706ba0f4402f8385090a005c2ad856b85061a922adc42108ca061c2c3856b10d905ee2ad83d100be0064008817a8b4f2964345417b870a12140bd86c30dba27f20bdc465084a05ea2adc3d100be006421083850b2a10842ad4595890a27f452c86828ab711940bd44d58fa60dd21e8c3d109aa150e141870c89ab006422883d180be006423284d50cf610941c2848507a1135602f83df003112861c286730cd60e4c46a855b0b2e03f42b4891307510f7e2108385090a0f7a17ec2fd079511461ae88bd0e1d11361c58718879b0d741b186b086731c7419c4311830e088c117850f0a860f3202fc05f002e00642b8883f03b3076424586cd09aa061c22683b1062211444f8886c889b13543ba881d13fd0c46232881b0eed076626a81d905a61af41ae8a2083b30ce41ae881d0ec6120c527405f802e15c4395401d88ca061c2c3856b121208bc22783cc803312843a1801901fa017a00cc385090a0dbc19a846503b200740c386c7065200620ecc335089a0ec40ec8830803b0e14242836f066a11942c38a3d0039017e2508743070a121419a846504aa06cc02f83b10622061c34785cb0d8d017e19a86df00be1e3a188c743070a121419a84650b0e24241888a270d1d0c46232858712120c42250c4a1021a210a250c0170942210a2b8c10d094309441958595094218022adc35d0ab5135623784710ec50cd621284210dbd005e00b8335095b00444224335895a005c00888110716135436b848308c60cd436044d5895a004400b881106c60e2c26a43358dba0cd226ac84f08c6120c211899d0dde27f43b344ad802e0044429449389920c5219cc42508ca0ce40bdc18702f50ce6374899d0dd50c463a18a290f210bf62a184ac85af1dbc240423388e225e20ecca5d08ca00641d881d9108100662c385a50ae215741ba8778802f005c405884b00320bf4241842105ae08ca17ec6d3104e1dfc0c38359106d0b5e24589cd08ca0ec416b81870d7e1a1c1ac832512f10b5e51783390fcd08ce2328587066a242435f8a290ec9006600b880b0e3e0c94425835908de1cc41d88421090619dc23286ed11aa26742c785a70e06160a00bc0110dba0c44119838b08ca0bf41b18017003205ec0c382d3066a1b1200cc23306220bf400b83630716119400886e9131e232200bc36307161194086849304ce25ac00c80cf0a52117c09681310706) (ReplayFast.packedGroup 6 0x43e13a86e881eb03d424b81cf021e0ee450340f5821e0ee40e78a07007a073c08780f50e3a0ee4248897f0ef20a4422f81c51075043e0878357021e0db40e783bb09c30ef42178a068777037c2038860821f073c19589d901ea0eec147827f007a082c087877e887b0eac23043bb89061fcc3eb87e10ac60a3424187e90916122421e858f0b2215bc42883fc875700f4270436b8e0a0d7438441eb885e187a0f1c4830fe1073e24287de81eb121c3c940d3890a239a054c0af12b1022e192854881030bbc14d407984b2073c469404980ea07aa023c079009501161c786b4807b00f42f88637009218ac30185630b1e142c022804701ea033c2e689dd0bb9011e0ac85cd0c56180c2b185990a52078c0238269041e177430c8836809317f40458081008a0dac2a880f901ba059a01ec03d0bb218ac2e285d1007b17f415585f1008a00f42a680cf01a618ac1c580f701ea0d4c0ac85650c6e0eec23f89390b2e16642b485290756099417880a9028a07cc30a8049009612dc2d884ca8acb011c4fb85650ada142c2948269041e16ec2f38a270c3305f418845bb877616ea024c049008a21941a7886e8a9b1534221862a8a9b186431588630a9a14444ee85e68d7f281c22d897e8d6b0d644fa469d838a09522efc461049a1a721ddc46f08e2177a104c419083e082434e416f877605bc1ea43cd879a1afc1ac86b48ce30d8c33846778da219da428ca5510ad1006200884187fe100c3f5440188021fd241fc2130dc11d4e0538752907711841998331004920e601981929063235c425883306aa2062416c7ad0cb2056c3f141b782da07dc0db4829837e079a312c05b0c4904fe028813e8c130d1c350415182a20924304482780a607bc2674821837e0f8213bc27707dd180607e8600903f181c142840a8bf311942fc44a1844a060c250481d8596206e2178956901b11b41fd847c8c031804132480584b20662323c38b0c8d20061c780d1138d194e3ca865301a21bf23edc78908421e32279c84b0fb619a2274c6650e7220442798852826b04d42744009814e00222a1c4230a851a5e0298696824f0e3c09341a7834e26d23ffc2f514011b2e1de86ca8487026412146278236189a0a3c129028d045e0a781168b3b11a42ce4415884210521cec38f11e50de61bc839c8d4304f435044178412105c4b147f787e610944b447ed925628122c3c38d0b0d171623783630716171423f47e784ba094a3f2c2db083e107422d849706f91f4e029891a8a93119c2a447cb88e2113e2318930879710940c3856f0a16113c1e545e18ef2116c105456386ba28120a0c2ef02810f9e09b815e833f0f9c0cf427784ee23f2096c3a1124a1d02018c12f006204b2223c037006604c21fec587088e0f221d4c0bf0225051e05f814702250dce1d4856306e5037e2f080df07fa0fe442640df81be214a3e3c36312d11eee0df81e8840f108410347af887e29aa183c05d060e26ba1cec153073907560ea84cd045d1e3e0df841e8eff00941e281c50ef30b6c20f40b1810202c433982e8811b02343f2880c8eeb0bc40a284ca80170294005476f814e251a2f0c5e110e21fd23b5c035098d1d9616a895683570d741b187ae801707d4267400985de04dc156834b0012002c0d54009855a04dc1a58008859302c418182c8854709b41514763827626da387c3070e1d1d5613589508ea704ec49f4741813e012a004c00905351cee290858a839726fc0e54321877a105c1f642c985920c82106c0af04191cde09c81f3099507e602981f9099d0c6e054831a85470afc1514703813224da264c0a3056e1c0a0d7c4c9062d06ae48f8009034b003414d41a3834a227c45881a310f106960d781ab034a219a0d7c897035e21a2398c25502a2093a1e8c1b107a118ce3768687030e1dea309c461048e107a304c0c9022117fe31d8633050a17fc201863a8c0b18141ac83630c251816302835d0c111cb646a890f11a51ca614281c087d711e41de83ea8dd30edc374471788421c5a392ca4110e51b5e1ff86d68cb70e341c5865a8e3b016c02e892282f705ec39c470f86f223ba386c4711386289a381c8fb009519de39781810ced1b460c1817f0da1113e227822e8df7254c31446e3884a1b8a2fcc4210bf115d6238857481c7038c07b46f587fe20ba378c225036a0912375c3bd085e106a374c17707dd1b8e0c383c08dbf06ec12a43eb885e0faa36bc183078115c618785708d9f0b6c3f646cb88f210bc1f64697807e02840f784d08cdb1a5c0c1866c8d8f27d4192890c8d87016c1048594896b234c12c84b48d631af435846c182fe060439d46bd87f60ffc42646b190a60fdc42a44018802214a015c02b00951a8605d80e689c705d427141038176040a34ec9bf038d032e0a8824b0195170e09b85c28d1f03e40aa843a832b07cc0ca42a185760a82341c26b05ea0a72121c02700950816238846f0ea90666114824282ef05dc102819884170b6c1c1419f8416067a1e0c68308820f02341c8df08f919ee068838f04cd08ce23482328ceb0bb418b4185830a2412339c03b098d081e23282068cd70dc444941c3838606e400844e9805202e408d809f020613a4025462985ea09ac14d4627817204d408143a1874204ec43b43e18772106a1a6c3e1069a08fa300c6010a49188628c89d510c5)) (q (ReplayFast.packedGroup 6 0x104411944398146012a21bc28d079d100e1948474879f0edc2dd83cf0d5a11121e7c5bb076e120c2bb83cf086e1954324872f11361ad21e7c5770b7611c41db84830d860f3c5108403087115de2dd8471076e120c336857711361cbc34c87148aef11ec3368471076e11f42cc85290b1e142c19c80110aed16ee2dd866d0cf119ee14180d28cf320bc141867a8cdb0edc35646658c960e2439545bb876e120c33686dd0cf2199433c866d002216ea33cc3b70d8519b61db86c30e720edc23d86c308e211f42cc85290b1e142c241870d06720a0c206866511ea24bc49981ad10f1199642286b50cc915de33686790aee1be2336c47108fa1634289858f0a161c343368259012119b652d866c8d3f19ec3ea88228cab120c21087ca88f711ec1db86b70e0211c423e858f0a1619542f487b28cf70d7c069447b8d6e06ac23883b708f6163c285867b06da1a9c362869f14b61bfa362c0750d8a04c447080f68d8b033c44386fe8d4f0edc35b87b30f7216ae19286a689af16ac26b467b850a19ea361c4710e491ade146867b876e1ab43e1464f876e024452d867a8b0f060c51341a18902164424184630b0e29ac32783b10842060c17e409188e2289c25781a1012102a602480a90921131e26383348d6b0e3453546ad88e22652323c3b708c6191c29a864f0bb21b8c2c346ab871618ca340c6e70eb6190e37186808b0f190c2c386ec8d531b1450487988283027c0a045e78502179a353c38b14250ff623283fc816301ac0584125871a04921b9c38506e51a661c587c6840f120c1034691814a1cda345c13b0edd11d623484748d0f121c47b460394ce180a33dc2590d3119ce2b7887284ef115c13b45b18cba19cc46b85b08ce7004432e46618f020e2c3af45b18b620e2c3d9875f102a1aec2bb87948c7b1d6c1c5877a8bb318f41c686868adb162440344a984be09742ec43f38f460fcc3d044038f8620442b68738876f0edc3398660876f19cc1db868b0cf6120c201848d07fe0a0c40884a911aa25dc19286f4880711c4141868b0952100c34846a587121dda348c3ff10211a2e1ff88448cf70ffc4274673850a0eda337c78106c61d7a331c6ed06c61b9a327c77b071a193a330c3ff0f111976330865d071a202a330c38b071e1982228c4510e650fee1fd878a8cbf11c423687848c7f2414513874a888b28943fc44398c7e111433d84388ac711b42b1465b8efa0d8c3ae46478c8e1a24210868a8c8f108c21287868c7f18fc3314445888a1adc211880e879f196c1e788068c8b0ffc3ad456388de11c43b443b7876e158a201c38b14910ede20183b70c570a3406945bb909e1e2436c87a10aee1f0a1dbc4030fa221041f88a6d08060edc1ea817d0eb227ec41b45b18022211c3df87810daa15dc3ce45a1822a1caa2bbc1b50e5915b6111847111aa19ec41b89e30b3219940be80cf0791017e02f83ec86a30ca41a845658f9e287c1c386c8806f163c5028720806700cc01b8132886f10dc322838d0e25158e20183fb0fdd15462b2855106ba158a2b2c36306b20fec412456387f620222a8c3fb0ff506ae0d587b706b21ec20c6c45d031a0f520f3c20f03cd12a625483ff0ff112a61ff8a24894309b418641e783ca20e40f3443994661cfa21bc38f0c8d0dae1c2836a87d710e421b8094879f196c1c7865e879701d409743c98a5218da182c43113d20c144ab43ad8aca255a1b5c35d0b75034e3d6870b01a619643fa87eb06d6100437186af0fc61b5c2d081eb0fde1d64236870d02fa24cc107823886d71eb406987930fd620b438584a10eb10cbe23c84a884e710bc13988fd07d5034e197856301ea0dac00883530fd61fd435787d90fc61f7c232856d06ba11bc1c2832907261fdc069881d0fdd0dae2b180dd065e1f8c3fa87d906ba261449687df02b20e142dd435385b615da19cca2713ba05f40678636865f10042b187eb06a61fd42b1832b01ba0cbc1d6833906d50eb62b1832b065e03742a8833907950d4e06e897106a61fd4240858f0ade21cc07a82050aa2292410a83cf07920eb43f183850b621e9c3d484e10f5516c60be84810b3214a42c785590a3618dc315866f0dc61a942d886ac8cdf1b9403c866e8c571d143488a310ded0dae1b586e3147e0d7435243cb81ea1204535858f0c560f2c35483850d4d18de4968a2b009118ae38483850e0d0ce603a83388aa312343c987f50aa21d62312c95d03c909de22d845f04ed00f601e8624860f00f4183405f807a017a30fc03d0ed5186601e86728c2b00f43614603807a1f322cac03d0b2915c601e85708ab700f42ad4165807a0592066c03d0199131e01e84c6863b00f418e45fd807a29822f8c03d14d1179e01e897c895300f425445dd807a26c22ecc03d133d174601e895e860300f41804157807a055a2e6c03d12a9025601e8094804b00f401245c5875625b22ddc3930fd916c635486ab085e255c50382cb11a21a9a2d0c4210fe115b621286ae8acb09d41f745638fea1f443ec832508de10043f1838b13f625dc23d45518f5a03d446a82590b1e16644d2851b0b4214a441688d30d5e153613181b3041e27922a4c183075e088c23a89d6892301d40f443bb836625ea0f1c1bf148e1e3a0e7c1cf0496082a0e7c2db09461072065c97f0d9e116c16d877901960e0207ac0f503c5) (ReplayFast.packedGroup 6 0xdb20b5c075039a103416382ab11021c0c43a41258902163c2a3850b00e6045403a81cd110621e438183c30b0e05aa08ac3c7018300540608239050610341af8183113d03061e38015008a01cc23284810b1e142c0f180c105060704206885f113e19dc29a8385041217d439540c1808a045416d881b0902163c28581e30a360f1c00a804500e6102442f889f0cee10dc1c5823f0182049438c41158902163c28581e3078e08dc08a80d3042a1ebc11b8045077a292423c842f0dd621740bb823c842b12042c7850b078e102442f85631492078e10a81e284d311c433741ab8b3214a42c7850b0356114419c866e84130cac1a982db051e082c4bf810b0756281c24e8208822b12042c78547046e09a421286cd022a1aea134c4810b1e261c21f8a6b0dc611d2092c6e30a1a122c022840f00e604641e382690d3218cc092869484d3011434983290c8508fe0868422846f15943718236847b0fbc16083ec84730f1c337845108961c32083c2db020e0e0211bca350e3108562c383da833b0f342ad40ff8dd605dc365407387fe03fc11b8072824b11c423e858d0a26163c28d82590476234c11e8575095e06dc052850109f20f9a07fc07308e211f42cc858f008a119407f864b033a049433289c50e55049629483c7084a1c0433e81bf024a1cca0cec2db1036067410a873c833b1094065867c81ff01cc022864b08e211f42c7851b0e021bf41948497100901ce37986e3008a03fc328819d078205f411c806d0d0a0e2411f406d837e1eec039806d05ae015c2fe86030e6212a421982d5083908e63718045047e032c2ec419d8ca20114246875104721ddc3c0815b06d61db207fc6f3008a03fc10a823f0f1613841ee40ff8ea2011424682390eee279c3a6865101fe11f42c7851b0ab2172c0ce84108473194416d878113ce1db41ce815b06ba1d7c1b9856683cf1eec11c80730bf904960ad812504d208ac0f3443f8902163c4c38a6b090a1aca1e6c1c50c050bf621782fc83c7109433e40cb85b61e3c0f1845b01950f0e39581150e3108e64b38915047108fe23183cd088210fc25940e38446277411f80cf01c50b5e1e182d6839f11a42a440cb839e032a26bc3ff0db1112e33b8181030619c2190c05900ba0e02145c365089509f60bf889882d71d7c337816b0eed0916145827d0ab5067e0cf8320845308a412244b18b421c621afc35f06ce29ba24bc0ff0e550c86190840a86bf1c7c1af870888f7204c3fe82990fa111d62428710822b0d9408a446f87e2181c1db437b92960dec19a446d8bf61b52103c427040d113e21783e0875b20fc3e44321877211e42178321075910ce21a8433012910de53583d9089d08f6238822904790c861f08981080a05dc190442385b6082c1c0845b092e281a0cec5f70ed905be0ce819f02dd0b6642b842110a5022e30d860f05b2022a208c79d0f7e09643c043fd883e106421a89aa812327ec04843dd8d4a19421edc4250d190ca6402832911a50f6623684710cb50f3e114825913950bf623c82fc87631e741c58794870f12c43b84373872225d2194c1b301fa178217ec3bd0836141c1f6425b84b61b8216cc6050c1e18bc1aa861a85af0b6420f42b186520dca12dc42510a5067e0bb819f07c107260e48868846308c41ed83dd118508c645383d91165072645382b11155068601c8292830b00a4013887c82c3027c0b04171809212440ff81ca804301244f2833502e2016c01d826f0c32156c1698020808b01143c68387008a06141468660830b0e1c2468045076e06840c281c90c7a198c34086ab078106160d08387091a011424183b70902163c2c88647002208c40c2863d0d020ec435582fc830b04640c283ce846312341b78385149618cc16b4185866e146c28586730dde1a243a582310de206140da80b90482035412d84d683430e1c2468045076e06840e4863d0dae198a0e4c2830ead068624681a108220ff424085990a52163c285848d01ba072431b899502fa1bbc52589850c7d1046240858f0ade21cc31e41c988de037431b81c90ece05f41e043fd8902163c1e7c56f10e61d3a1c3c387008a0edc3c0875f0b561db21c3c28d008a120c1db8387079e1dec21089cd089d0f3e1b3867a870f011424183b70fb629aa119c9e708f901161c3804504661cfc23883b708fa163c285858d0a26193c52d86a2870f011411983870e7e11c41db847d0b1e142c0088a5b0da619041ce828d0d710f3623e858f0b2215bc1fe42338466011423883b70e7e088c1c3828d0cce245a1c3c0450e7e0e1c427423788e208da1c3c471076e08de23e858f0a16161a119c04508e20edc119847d0b1e1664285852906721cfa119c0450f89052e2b68589070e20d2022c3cf008a052c1468450829701141e78471076e11f42c7850b02960a3414280910bd20d9432c414b88e211ec1db847d0b1e142c02283cf0b3214a419c828d14b60f32048c7fd06be1f42022c437076e052c048847108fa163c2a3864b0e42011438c4091829610dc1e7847b076e11c423e858f0a1627742c685130122095c12c8653050a0db414082910be2180c4708177111e08dc456414b886e0edc0a587330e4216ac38c414b886e11c423d83b708fa1664294858f0a160ce400885b108e20edc23e858f0a36120c510842302961aa434d83250e5a)))) (q (q (ReplayFast.packedGroup 6 0x21fc0d788ad10d202ac44a80ad1146019405f80c30e82000c0de803f0d220452061c0b31156074445382ef003621fc0d788ad015622541d280ad114602fc06141d1803621fc056808704da23f415f83d0803701fc0438065010a006c44a85dd1146064643480bf0e0607340e981d1112e228401d819107a6069a013c2ed1151006e4348027035e22b403280bf016622ac1d28741097212fc2618521017e02cc45580970106026c0318315110a0bb400d420d8752224a0d7c20d10fe06bc4538869016622ac17780bf012e250c12141ad90fe21a40138209098a14e447f836f012e020c04d80630ffe06b2106c0ad07a202fc1638090836b002c45284a3116506be3118065816622ac04388af00ca0e8c1cf8895115a02bc43488a3035e229c0d382c105f60a9c13b83e2835f22bc0da88a90106021404380b311560e8c44a85d110fe21a405788a305e206bc0e681d303a2225c450841712c622cc20781f50b2610ac2a041af8106021404380b311560e8c44a85d110fe21a417880bf012e06bc26941b5816622ac1d18895015e228c0418085010e174443f886905e202fc13581b509a61314260852f0a5618a41c982cc836b02cc45580bf012e02140e681d303a2225c4508963081e0b3c295852280cb22bc03281b510fd082e076888c841302fc09fc4bb0485019603288a705ca22bc45480550156225405688a3008602cc45580bf027e22840f7c1ef0ea504fe01a80ad010a0c440f0896303220f4c1ef4065915e04fc03241ff85ca21fa0dac869016622ac17880bf012e23ec05f8242827f02cc45582f1017e04fc29e84bb03fe228c05681b510fd07fe0fa8869136a0a8c459413f817e02cc45580970629019605988ab115e0bc4032887f015a02ac451813f10d2225405988ab017e025c0ebc03f0a7a14ec25d868b0006012a09fc0bf01660c6c4554065816622ac45782f1017e025c0278065111a01040a188e880cb013c05988ab115e0bc404b8087010a01fc0ff8895041a21a401f81d7027e1dd444980651149030e25f8521063501960618869004e228c05f8097048612e4261806483ff013c05988ab115e0bc40eb868b03c700fc43441d7817e02cc4558097127902fe05988ab010e0aac05f88ad055a158445341ad910a006e00d88a8817f02fc0438584817f0724059c0b3114621a40d68897055e069a00dc119023a224c05f801a837b128c45241b5848621a20d5c24b11410196032806303a204644d988a0822b14ec2d7408d8cc202340de8115036a078c10984b4822b06ac08a873e835706f408a81aa837b197404681cd022a00441d84115841202340e6865d070e062408a81bd0761045604681cd0cba0e1c0c486610762078c08a83290a3a24245148208837b0ee4046848d02fe0fd42878395070e1de40d981d70426078a0d5c1ab011a0a4c0f141ab902a0e2c423417b860e0c0419a414b826206cc50a408d82960854046414b811a11b40ff838b091a1b5c38c408d88da07fc033865d03560c140bd8305035602340ff814b0cba08fc0868985037a21241e580cf082a05644ee817d0a1601242928a0c83ff197405481148297052c11b417b82f606f40e5c259048105ee3cb838b0f3d052e0f1865d02f602a4033814a82f70edc32e823f015213841f9817b00ce090412c863c8217042c199820a831308fc008411590220e2c42240f793421d0a054c0a9125a0f2c05f8059031202a449683cb017e016408a80a9125a0f2c05f8059009203dc1488281004a06ec18e40f7809207fc05483cb125a02fc13380f7021a0dec0e54267815224b41e580bf00b2115c22c829104d2179c1428266863b24d428b4269815224b41e580bf00b20452133c32f0815062624881158502062207bc28105221c740c48115004902a614080a90e5201d4134828d01ae04c406180f7050a0db2054c3d30151090613380cf0a32142428588e30a4a1534120426780ea24b409881590c0108ce18e8287098d08161c983850b4a265c2ae815909a903d604f84d881a3034436081830cfd034636086da81231fd4068862b0121034606883f10fea034c1db860702fa1d6441b870a81a31fd438580f50f2603440be89050a221664102847c81a303d43c987ad0e16034c06886590fea08cc133828d0fa21f8c1ab84430902033c1e485988467241428885990465099e357817f0e1503d606980d10cb21fd43f18759008a08fc14687df13a61f42068c70b06ba099c07a87d1071e03441b0875884cf0d743fa848d0fa20344048826686bb0d7414687ea86bb046403987f48527084c0bf8543099a0fd20c5c2930f8506260c58189004906160c2804a86a7010c02a82f5099d0c163b0838b0f05076606583b9104206fc14882d70c0617f44c1873109fa076217dc3e51359069626e852d069e0bec0d282b88563024c4a4429384261b62134c56b004a062c2f3423d81ae059a11cc393056108de425821587162062104c44d0e65078e3df838b0f650706109867c8303060448e41bd8e6a0e2c38d41ab8f6a0e2c3e041a18e6a22f438d416b860a09ca092c293034220aa08ac1bd0921019e1ff807302320f1c08a81cd00ea049419b80dd050604c4470840d1122220c44589a9016e241c033412580e604540928269035611f2092c073022a01141e3816b119a049416d83350586) (q (ReplayFast.packedGroup 6 0x221444688690052027c02584b7034a006a031c035005a22a4000888506e204d4434403980022214090800a806b00e40ac8034807322bc3118039039222bc0318083800623aa01cc001110a21a4014809f009612e4261808305ce00e2041c8af1156188c4538001110a21a4014809f009612fc290802d11520bd418b400980022214090800880ef027c4344063855600b44548623114e09ac17a804300aa0004442800305860b1c45588691162029c014804b0bfe001c25b84eb0a5a137414e823102ae229409c869103f2228401e815302aa224c44680b9023604042e184b501c9017e1b782e0805b00b4000888505ca21fc02f88a705c622ac004809d0242047c44a889310d207240c284b701e222340d28062805b07fc0168895000222140908076805b0004442802d1126047c03bc2e3001100b6165802d00c71c3c457402d915a22a4000888510d200a41718083115500ae37d804a801300044428009016e223405c802a8013018c45688ab000222140168869056e0022031c8ab013a0004442802d10d2266400484c50556136c06a833706d9017e15e82748073026c43f4035800203ea015c8e11125009e17288a905da0aac15f88691162028c006853b099607b405681b0801b0b9401383148013090c04c85a8800b11440d040018002021416182bb000a0022005c2e710fd002643488a7115a22341a58096800b000417188a9010a000407682bb114e21a416188ad05560b9c43f8063068a1a3c45740019156021401580ed111a000417782ed114e22a415f805d00120f42000c005115e00ac0a68039001622b4042800300020d2c453826d057e0aa445884790bfe0fac11e805e800300ac01c8035001a229c000813d112604a4070400d800a22bc0a688ab010a000c15f830b116221a42ff80a3012a07b42d388930252253a000c00b115a22ac04282ab0002003425b843910d1003629684dd05360034073402b801603e405e80050af622ba002c00b115a22ac042802b023221a4002807711290016002820a80ef0aac1d0873b09f50016015811911560bc400588ad073e02141558143068e21a403b84dd0166039c44a8005025900ae45582f1001622b41cf808500562254076888d016621a403bc2ab00ed02ce1a3814309ba157c304839711260dbc0a3407781460bc41cf893c805722ac00588ad073e021415588690b1604ec053853d0a7e075c25d84f9048600ac0b0887f0422225c03b88a28017021400582bd114d002e079889501de223409b8869007e22ac053808505560bbc0a0834f115e0b1c45885ff0166224c0288007098a133c00588a3017e250443f400b8006002c0f988b302ae229205fc869007e03cc44a80ef111a04dc45580a7010a05041a788af058e02cc449805105de0aac00384cf03da02b2003c8b1052a21a429784bb0486012c43f800707a2068c2be823104060862059c8b110d20214155837902a622a405984bb048621fc1e881a3025601da059c5ff000614f41a981ed012a0c3c2cd88b2815b08640d140ab8cea22a204bc2e705c621fc03288a8810b00d41ab8a22806b033c19b803511560cfc4568283010a229c04b888d015621a4051826d0166037407c87090cae056405683690aa6155426e84bd0d42090c01584f1024502b61a380ac81670214453826d006a22ac19f88ad05060e7c056c5ad115d025e19f88ad006a22ac04b80ab856e21a204bc33f115a00d44558283010a229c46d88af073e037413a88a9115e25d43ee89ed0cd5021619f88ad006a22ac15682830121020e178807f873e1322032c2b300c71bec1214035867e09fc4568283051a21a42d188a70566034a00dc2a1114d002617982f1116615c44574003806a21fc43480ad1146006c4578009112a02cc45580bf00c6228400181e10621018e01f805303dd000e01a887f10d200fc05688a3003622bc0048895027602cc45583a305e2000c22e845908be025c0428179038e177c1238893114a01441308194806b006c4578009112a04ec05988ab07460bc405f8097062a14fc27c815f00c622140048895006a020c08c811d0419018e05988ab003622bc004889507460bc405f8097005a04842498062806b006c001845f06fe00d408c80b31156006c45782f10006020c06481510222229412681451142019443f80ad015621a445188950d2e0e8c13084f902c1019600180350232054445280c90106044412688a1003622bc0a280b311560bc404b8869007e08240fc4035806a2254004c0af001100d600d88af027602cc45583a3012e057c00d88af016622ac1d182f1017e025c4a284fa803721a4032807f01f2019444a807f111a04dc01f8003016622ac04b8623114e0bbc0d680ad006a228c00d84bb104e22840bc80c300aa014445488930192187a061c065112a188c45381ad015a228c01f807f111a04dc05988ab05de00d400d84bb018606d200dc0030622006c0b989908187019444a8623114e06b405688a3016622ac177803f017e1a4425b831100360b1c1e980d280ff000c04180c501d5019603f8087010a177445180830ba2064443f401b90d202fc121887f015a0f42004c8691146000c0d3831102e6264a001c1af115a006c43f80ab112a02cc45580ad1146020c0e888a7000622cc0fa800908762232001c0b31156074445382ef0036) (ReplayFast.packedGroup 6 0xebc1df845510660c9438b8051102e109c5034039839e122401c4055873a1d1a029c485125101460cb84730446289c28785090ae6144c1a6404f801e24ea026c3671015002e005807c80531844031402780ce20f2009c9050e1a1d22002c0cf0009002e04d85f30c72002c2c7880d0c6a004c0f580090b82020c2f240138bde014c2f985e50c7212d4005858f08e211f428a81a90475002e013817d0016004c036809a8027146c2f98051002601ec2e44013804e05f4009851b0c7218b42ed847108fa11bc0424027804e00a4005850b013618e402681d900e6025a013c0290136002c285821d004d00a628d850b0be6014404085c9144e176a013c63900ce025a009c5d50a3618b42f78013001700a400540138be6002c2cc85290a16026c02681bf05ae079c04d80cb0be60a340df817d046a08bc06782211306259c398825704ca056449680128017146c04d804d0016013c04c85eb00aa009c305405580ce18e2027c00b0ab218e4028805506ee013c04580670c39022e04d80cb0a3618e4042c0670115013e00580a90136013401380848017002c28285f3009e18c404e81db0b79027631885050be6013c0ed85b700aa01442ac83770b7e146c277809b009e18b409385b9047e16ca005c5590a3613bc0288055009e002c28285f3009e014c04e84770b9d027631c82850a8e02441b2808d13ea185a04dc0450c71026631685ce812f178c51385d28117174c31685ec810b146c0288053010a171c11485c8810b146c31684ef00a2013c2da8127051a17aa005c5b70b7a18b409383770b7216cc00585be8107088c0278053042605fc0ea40818c5a01ea03fc983037e08b4129825f002901ee40285c680ef00942fe86de807700ec0c9404380861cca032c2d9015210b2031c17704020792025c4850805011e146883c808724143ce403f82120b5c1d586030932106a01cc3af0b0e060c1fb89e0805b00b41394037827a040a01ac0090e8500b62188764805702340454029851a000a009c0130225009e05481d880370fe4048401588661712007c03b07a900361428090801702a40c440098012114401b800b08a2151c258400b8016114438086f3008a235411f87e50b1e0eec37e400b88a21ccc380864b02b6175c379804500ce11c450c873912721bf40ec81c08013019c1468738800f065c000400580ea052c2484003800a000c00386d90e7205fc3868788800f00140608002800b000c00a84d7131e019c10b818b04f9000e10b83ad002a034444c400190d200141558001110a00a400182bb1156028c02584bf0a4200b40554005800222144348029000609b415088fd11560bac18588af000a01fc4564005800609b447e830d1232001c44a80f100060c2c4578869054222ac05188b307ae00fc01688a9111a050c00288a303ea0be2002c007112a024c28140038006229c01688a90002221400288ab10d2072401480a3005500160018007112a002401688a9114e21a407888ad00ca002a001c009000e225400280030292059a002c007112a002407888a70232001c44a8009029200b400080c701d623841a080b5070622b41a288af06860d2443482b300022214014802d115209ac0218007112a015442c885b11e222ac00280a3009612dc25c852d094e063c34183b5044e0354255858306aa0d64284851501c61e0a004c88d114e00b44548001110a21a4014800d001e0024314400f801a000444288690052223405b802d1152229c13582f50086001c44a80550556072415982b5115a22c416488b3010622bc0a182b9001e137c27281690a6e14cc167829f081e104c214891f01420264451887f03be28b2006c869111a229c0038895069e22bc00682ab11b20722006c001110a00a401688a9114e0bd400688ab0146250c025400d914e001c44a802d115223c41b782e70ffe21fc09f8538801314c429983e9097e011c256400783c600d400d88ab0746029c01688a905ee04ec02a8319000e003401384a1116607d400488a2804f006c0e484bb003622ac0538001110a127c434400d803600d445583a3014e00b4454853d11d900260f6801b001221fc00181fb1142077c10d4007800e229c00d800910fe00d445583a3027600b4454805510d200fc01340078556006c004887f006a22ac1d180a7005a22a41358007115a0d14040852f0019001e155801b001221fc01a88ab0746029c1638007001b14f4006401b806a04ec00088850072018c446801b0afe248427b807703da01ec04b4077806a018c446801b0002221405b802d11520bdc09d805500ee247a00dc34f0035018e03182ab007200b4454803505ee04ec02a8869007e027c04d8893029e027445882a1010a229c1b7826b022e02b407a8353072614bc14f83d7081502b602c800303da025418188b303fa07ec0d588a4810b0a84453809b1126021401688a910d2027c01f803505ee04ec02a8754810b053c02c800303da025418188b303ea021204ec2b50035026e434809f0002221401f8039005a22a401a82f7027601541b8862709da139c26884f503da025e0ae8211010b252c45140638072018c4498059010a053c434802d115200d417b813b00022214001803f0052027c02584b7097a14b4295876309f207b40af809506060bfc45988a704d618a4341839308520b42042c0350002))) (q (q (ReplayFast.packedGroup 6 0x2c00140239302000401780350302262a010c00d011a12141df8098803b00340038015001600440e1805b0612129412f82d5012a01ac0b2812e802b002c00a800280370674012849b004d005600580110dd610bc40d800d000e1ba41428274801b002c00880150dd611e440d842f001a0a24087400d8596002c008800d090a0164162801b0e660e142d2855d0099006e00580590002004400680190082061c0298909144e00ba00cc00b00590056005802d006a00541468000802b01840058011001a109400a8385008100561d78469090a167c017804b009d00361968073001201fc01c857900f20332005c013081e002c12e8075092a0034039824b0492279413882b112960052006c07502620f2c005825f04ba003400c832d003a036404a89010161006600680750262033c1e5800b04ba02a400080130842120c0158164802b017c174400d8796056403a81310016125424d825f04ba095c05480010026108424180350112037406b80db011a01dc006802304e208cc1238357092227940be820f003216743d9400b802a06cc0dc81bb001607740ef8a6701520004009801d000e023400d82070949006e01083cb026604242e6801a804302bc0bd400b802a012401481b914ce004c207800b004205ec0a6808704f100860498020801701240dd8a67079600cc126855b001609c2049c1bb0372299c04981050c2a1294005c00b000d024e1288459094a058c2ca4029837606e4533807304a20f2c223822d016205ec006401593ca093c22c845f04a601cc08280a9002a256c312850309c604ca00ac093040609e425240138152073408c804303d606fc00986b10052102400a400d804e00340388076810301cc040408f8aae2074047409991ca023a04bc687007d024601f8a030069023e02088d1009d022e03e8080810b0a64048408386b60242006c37f001902061c0800c80ff0e0c006407d85b6003203dc2dd001901e616f800c80e70434006407186620032037c333001901a62428204809b23440264067808a0e34020406582ea00ea000c00110a5018e00080f680c3000442a402b800200aa02cc00104b5015e00084f280ab000416c4051800218ea027c001106501360008722808f00043e44045800219a2021c00110ad0106000884a807f00043d2403d8002206201bc00100c900be0008790805b0004370402785a60032004c32b001900060048000803f103401640098506002200ec4910376002e13f800a8037036c263400f86fa0032005c28f01990016482851902fa0012004c28d00ce1f0c3c48045081e024400784710232002400d82590d3e11fc39683cf1432163c2c68599008204dc28d85130a52066411d8263017607c40b681b7014a13fc28087d3124213b401b80e700160a5c1a8401b8012003c3d0802f0db1003600e884300360a34006401d804e210a00dc843000201cc0234017878a007c0e2822b00721de450e400f802e0f5c2048073105e00041418001002e003c13f83d701220a9414c88c0802f01cc4268045000211e4141840d02d5003e1eb86bc801307340014001808a00fc021800d001e207c0b7800102fa005c004879d04f620dc02a864c8013010c0078017103e05f40048837044a0fec4f54017903e05f400d400f8772001c38e8043011a0134491803d0c0e003c137817d0bfa158c2308323050a0d5c23f858f0a8e0cec00e8016809b010c0df82850772207c205804e8087001c01f8045085e113c4c0810f080a03fa01fc00d011a01cc22284e8807308ac34e400d801a00bc02280030072000c022803d850a067a01cc71d0772181c007818d127600fc12a402f808a103c08c81cd043a06fc0f58013105207a40cd84090d7a005645a8883000207dc0b6806110f1004e02b806900de01fc0848105002900360338013001a011400382db09c2042c32f844508fe165c2b4802f07220e6401c803d0832107422d845d00b610f40388287139100f61cc839b086a025401e80590bc100e6033844505b6023403582e906260c7c1d380d301be202c1458822805f0b6c190897f0d7e041c1988435086601ac1748595063e0492009c00d008a0ee405482db09c20ff440f400d801a02a4009401b8aa20f6423e858f0a16010c1b18795120a00d2009c0670f86019c009801b0b1e23543c4401b809a003403380130036149c2c888d5005e191200dc0670072006a026c00d00ce004c240858f0b3214a400d87c3007300e4017c02f0ee500e62858339005e1c9a00dc50b00ce1ecc3ad83390e29004e0338444801b000c009804d0019004e022801307e211bc17e817d050a006c39e88370f15004e24085990a52163c28d80130f6600e400b401389021664294858f0a36142c047800900a2004a026c36500990146366879b0eee01e43de40398ebe1aec03c8794803b0a140744017806a1c343af4007800e00740338811000e011401a8831003a11ac23f858d0a9e202c23c80170ffa204c3af880300960e4c4e0828508f500760468831000e0074193846b139e11fa00ec045002e1ddc00e89d0802f115422b8a07093a25fa003c0351032005c23c8855106202341df846b0f2220cc1118325000e215c24183b30b02114c2a58511067a296c4d080a90dc1001e3c8847910aa05bc003401790a61e4423c88550072005c22483f70306) (ReplayFast.packedGroup 4 0x17e2007c003000e01b400b803a801b0214027400b851a001601e8041000a001c01a8063005e269c0274005806a00fc01e8005008a121c0058800800b00fc243808d007a119c005848f0a22147c0068005006900360068001007e0234005803503021a1a006c00b007a119c01f808d0152121c01a848f0a220042005c00d0002108401a803d00b20104027800b007e004c03189a7005d002e0068035007a0164020804f0c42002c031400d801a013c01b803d008200bc01a8063134d0036027803d07721c742468831001a01f420f81b3050a0a0414889f50a8a238c40d803500c211cc04286c70722022c00780fd00de259401281c5007d00361428831007a1234020804f072627d42a2808f001900461fa802c801b018423980850d8d002e02381cd003200fc01a81cb005d001e0058011000e01cc01c800d002a01ec00e805d00360594018401d83861f9a00ac073010201fc24d860c801b01c403c807e800f002c008800700a20164006849909360f844c081c5043e0072006c011002a093c0e2800c802b08ac006c2810522156a003c027001a0084011801500160044165845d083e016c003845f0c2608ac0c682450815008e005801100420b2c006808d0052094424c8485004500a6020800d077e023424285a50aba03f41ba804e804f)) (q (ReplayFast.packedGroup 2 0xa0c20380df12322302000c04f08f20014141800f0006000400f80428003001c002828300021194207842100120104041838500d2033c0484009800a001c004806502e1003e0028283001e015402080571036020c165823900f9003e000800700ce00d40c18096800f001c03380050506000400780430802) (ReplayFast.packedGroup 0 0x2c0028283000201840068001000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15362 : (runProg 6 (evenMask 217) (s15362,get4 s15362 0) p15362).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h56 h64 h68 h76 h84 h90 h91 h98 h102 h107 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u34 := (R u98 Z1712 98)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u92 := (R (R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96) u124 124)
  have good : Claims4 f s15362 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5762,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u71 Z1161 71),(R u20 Z2682 20),(R Z4506 u124 124)⟩,⟨⟨(R u71 Z319 71),(R (R Z6997 u28 28) u92 92),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u102 (R u98 Z1744 98) 102),(R (R Z3097 u28 28) u64 64),(R Z5212 u91 91)⟩,⟨Z620,(R u71 Z2012 71),Z3522,(R (R (R (R Z5349 u56 56) u90 90) u96 96) u120 120)⟩,⟨(R u20 Z877 20),(R (R Z2345 u110 110) u125 125),Z3833,(R (R (R (R Z5491 u56 56) u91 91) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5794 u107 107) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1235,(R u62 Z2777 62),(R Z4644 u124 124)⟩,⟨⟨(R u7 Z340 7),(R (R Z7568 u28 28) u92 92),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1813 u107 107),(R u127 Z3256 127),(R Z5241 u96 96)⟩,⟨Z663,(R (R Z2081 u112 112) u120 120),Z3613,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120)⟩,⟨(R u20 Z971 20),Z2461,Z3874,(R (R Z5574 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5833 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1469 u30 30),(R u57 Z2939 57),Z4933⟩,⟨⟨(R u65 Z422 65),(R (R Z7752 u28 28) u92 92),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1852,Z3372,(R Z5279 u107 107)⟩,⟨(R u7 Z722 7),(R (R Z2185 u110 110) u122 122),Z3694,(R (R Z5413 u90 90) u124 124)⟩,⟨Z1060,(R u121 Z2548 121),(R (R Z4243 u56 56) u120 120),(R (R (R Z5636 u96 96) u112 112) u124 124)⟩⟩,⟨⟨⟨Z268,Z6695,Z268,Z268⟩,Z1614,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z5039 u56 56) u112 112) u120 120)⟩,⟨(R Z491 u90 90),Z1923,Z3425,(R (R (R Z5310 u56 56) u120 120) u124 124)⟩,⟨(R Z783 u12 12),Z2253,Z3756,(R (R Z5471 u91 91) u124 124)⟩,⟨Z1108,Z2639,(R (R Z4342 u91 91) u112 112),(R Z5689 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5769 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u71 Z1171 71),(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z4564 u112 112)⟩,⟨⟨(R u71 Z326 71),(R (R Z7133 u28 28) u92 92),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u98 Z1752 98),(R u62 Z3181 62),(R Z5216 u91 91)⟩,⟨Z631,(R u71 Z2019 71),Z3563,(R (R Z5356 u90 90) u112 112)⟩,⟨Z897,(R u62 Z2358 62),Z3841,(R (R (R Z5496 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z5799 u56 56) u107 107) u112 112) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u57 Z1248 57),Z2838,(R Z4660 u112 112)⟩,⟨⟨(R u7 Z344 7),(R (R Z7591 u28 28) u92 92),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1817 u107 107),Z3319,(R Z5251 u112 112)⟩,⟨Z679,(R u57 Z2095 57),Z3619,(R Z5393 u90 90)⟩,⟨(R u20 Z977 20),(R Z2477 u64 64),Z3878,(R Z5593 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5848 u112 112) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1485,(R u57 Z2943 57),(R Z4946 u90 90)⟩,⟨⟨(R u65 Z430 65),(R (R Z7761 u28 28) u92 92),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1861,Z3380,(R Z5285 u112 112)⟩,⟨(R u71 Z736 71),Z2197,Z3710,(R Z5423 u91 91)⟩,⟨Z1072,(R Z2581 u34 34),(R Z4259 u90 90),(R (R (R (R Z5650 u56 56) u96 96) u120 120) u124 124)⟩⟩,⟨⟨⟨Z287,(R (R (R Z6808 u28 28) u68 68) u92 92),Z287,Z287⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u62 (R u57 Z2972 57) 62),(R (R (R Z5054 u56 56) u120 120) u124 124)⟩,⟨Z519,(R (R (R u102 Z1974 102) u110 110) u118 118),Z3443,(R (R (R Z5318 u90 90) u91 91) u107 107)⟩,⟨Z811,(R Z2264 u12 12),Z3762,(R (R Z5476 u91 91) u107 107)⟩,⟨(R (R Z1127 u94 94) u118 118),Z2647,(R (R Z4364 u91 91) u124 124),Z5694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5776 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u20 Z1187 20),Z2726,(R (R Z4594 u107 107) u112 112)⟩,⟨⟨(R u71 Z330 71),(R (R Z7255 u28 28) u92 92),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u102 (R u98 Z1757 98) 102),(R u128 (R u127 Z3242 127) 128),Z5223⟩,⟨Z646,Z2024,Z3570,(R Z5374 u90 90)⟩,⟨(R Z913 u84 84),Z2401,Z3860,(R (R (R (R Z5506 u56 56) u91 91) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5812 u107 107) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1311 u28 28) u30 30),Z2863,(R (R Z4683 u56 56) u120 120)⟩,⟨⟨(R u71 Z369 71),(R (R Z7595 u28 28) u92 92),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1825,Z3337,(R Z5268 u107 107)⟩,⟨(R (R Z703 u94 94) u110 110),(R u121 Z2126 121),Z3647,(R (R Z5399 u90 90) u112 112)⟩,⟨(R u20 Z989 20),(R u57 Z2512 57),(R (R Z3963 u56 56) u120 120),(R (R Z5610 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5858 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R Z1496 u94 94) u125 125),(R u57 Z2947 57),(R (R (R Z4963 u56 56) u91 91) u120 120)⟩,⟨Z459,Z1897,Z3386,(R Z5292 u112 112)⟩,⟨(R u71 Z745 71),Z2210,Z3722,(R (R (R (R Z5440 u56 56) u91 91) u96 96) u120 120)⟩,⟨Z1079,(R u98 Z2589 98),(R (R Z4278 u90 90) u107 107),(R (R Z5669 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R (R (R Z6842 u28 28) u68 68) u92 92),(R u102 Z291 102),(R u102 Z291 102)⟩,(R u98 (R u65 Z1694 65) 98),(R u57 Z3022 57),(R Z5198 u90 90)⟩,⟨(R u76 Z579 76),(R u7 Z1986 7),Z3454,(R (R Z5323 u90 90) u91 91)⟩,⟨(R u65 Z843 65),Z2310,Z3778,(R (R Z5481 u91 91) u112 112)⟩,⟨(R u7 Z1135 7),Z2666,(R (R (R Z4458 u56 56) u96 96) u120 120),(R (R Z5702 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5786 u56 56) u120 120) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1231 u84 84) u120 120),(R (R Z2766 u118 118) u125 125),(R (R Z4614 u107 107) u124 124)⟩,⟨⟨(R u7 Z335 7),(R (R Z7512 u28 28) u92 92),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1773,(R u128 (R u127 Z3246 127) 128),Z5231⟩,⟨Z652,(R (R Z2054 u38 38) u56 56),Z3589,(R (R (R Z5379 u56 56) u90 90) u120 120)⟩,⟨(R (R Z964 u84 84) u91 91),(R u127 Z2441 127),Z3864,(R (R (R Z5556 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R (R Z5820 u56 56) u112 112) u120 120),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,Z1361,(R u127 Z2869 127),(R (R (R Z4723 u56 56) u120 120) u124 124)⟩,⟨⟨(R u1 Z392 1),(R (R Z7695 u28 28) u92 92),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1837,Z3352,Z5273⟩,⟨(R u7 Z713 7),Z2149,Z3665,(R (R (R Z5405 u56 56) u90 90) u120 120)⟩,⟨Z1051,(R u121 Z2538 121),Z4199,(R (R (R (R Z5622 u56 56) u96 96) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z6409 u28 28) u92 92),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1554,(R u121 Z2957 121),(R (R Z4999 u56 56) u120 120)⟩,⟨Z473,(R u102 Z1903 102),Z3413,(R (R Z5300 u56 56) u120 120)⟩,⟨Z758,Z2245,Z3735,(R (R (R Z5451 u56 56) u91 91) u120 120)⟩,⟨(R Z1101 u30 30),Z2619,(R (R Z4306 u90 90) u124 124),(R (R (R Z5677 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R (R Z6846 u28 28) u68 68) u92 92),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u65 Z1701 65),(R u127 (R u121 Z3055 121) 127),(R Z5202 u90 90)⟩,⟨(R (R u76 (R Z597 u68 68) 76) u92 92),(R u7 Z1993 7),Z3472,(R Z5334 u90 90)⟩,⟨(R u65 Z854 65),Z2336,Z3806,(R (R Z5486 u91 91) u124 124)⟩,⟨(R u7 Z1143 7),Z2674,(R Z4486 u112 112),(R Z5755 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5765 u56 56) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u71 Z1165 71),(R u20 Z2686 20),(R Z4554 u107 107)⟩,⟨⟨(R u71 Z320 71),(R (R Z6999 u28 28) u92 92),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u102 (R u98 Z1749 98) 102),(R u62 (R u57 Z3129 57) 62),(R (R Z5213 u91 91) u107 107)⟩,⟨Z621,(R u71 Z2013 71),Z3524,(R (R (R Z5350 u90 90) u96 96) u124 124)⟩,⟨(R u20 Z879 20),(R (R Z2346 u110 110) u125 125),Z3835,(R (R (R Z5492 u91 91) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5796 u107 107) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1239 57),(R u62 Z2781 62),(R Z4650 u112 112)⟩,⟨⟨(R u7 Z341 7),(R (R Z7578 u28 28) u92 92),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1814,(R u127 Z3257 127),(R Z5243 u96 96)⟩,⟨(R Z673 u30 30),Z2083,Z3614,(R (R (R Z5388 u90 90) u107 107) u124 124)⟩,⟨(R u20 Z973 20),Z2463,Z3875,(R (R Z5578 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5835 u56 56) u120 120) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1470 u30 30),(R u57 Z2940 57),(R (R Z4937 u90 90) u91 91)⟩,⟨⟨(R u65 Z424 65),(R (R Z7753 u28 28) u92 92),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u98 Z1855 98),Z3373,(R Z5281 u107 107)⟩,⟨(R u7 Z723 7),Z2191,Z3696,(R (R (R (R Z5415 u56 56) u90 90) u120 120) u124 124)⟩,⟨Z1064,(R u121 Z2550 121),(R Z4246 u124 124),(R (R (R Z5640 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R (R Z6721 u28 28) u68 68) u92 92),(R Z269 u38 38),(R Z269 u38 38)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u62 (R u57 Z2966 57) 62),Z5043⟩,⟨Z493,(R u102 (R u98 Z1951 98) 102),Z3427,(R (R Z5313 u90 90) u91 91)⟩,⟨(R u76 Z785 76),Z2254,Z3758,(R (R Z5473 u91 91) u107 107)⟩,⟨Z1114,Z2642,(R Z4347 u91 91),(R (R (R Z5690 u56 56) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5771 u56 56) u112 112) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u71 Z1174 71),(R (R (R Z2717 u84 84) u120 120) u124 124),Z4567⟩,⟨⟨(R u71 Z327 71),(R (R Z7135 u28 28) u92 92),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u98 Z1754 98),(R u62 Z3182 62),(R Z5218 u91 91)⟩,⟨Z632,(R u71 Z2021 71),Z3564,(R (R (R Z5360 u56 56) u90 90) u120 120)⟩,⟨Z909,(R u62 Z2360 62),Z3854,(R (R (R Z5500 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5800 u107 107) u112 112) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 Z1279 121),(R (R Z2849 u56 56) u63 63),(R (R (R Z4662 u56 56) u112 112) u120 120)⟩,⟨⟨(R u71 Z362 71),(R (R Z7592 u28 28) u92 92),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1818,Z3323,Z5253⟩,⟨Z683,(R u121 Z2115 121),Z3620,(R (R (R Z5394 u56 56) u90 90) u120 120)⟩,⟨(R u20 Z980 20),(R Z2480 u64 64),Z3879,(R Z5594 u96 96)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R (R Z5850 u56 56) u112 112) u120 120) u124 124),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1487,(R u57 Z2944 57),(R (R (R Z4949 u56 56) u90 90) u120 120)⟩,⟨⟨(R u65 Z431 65),(R (R Z7763 u28 28) u92 92),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1871,Z3382,Z5288⟩,⟨(R u71 Z739 71),Z2198,Z3713,(R Z5425 u91 91)⟩,⟨Z1075,Z2582,(R Z4266 u90 90),(R Z5663 u107 107)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R (R (R Z6829 u28 28) u68 68) u92 92),(R u102 Z288 102),(R u102 Z288 102)⟩,(R u1 Z1672 1),Z3018,(R (R Z5193 u90 90) u91 91)⟩,⟨(R (R Z545 u91 91) u107 107),Z1977,Z3445,(R (R Z5319 u90 90) u91 91)⟩,⟨(R u1 Z814 1),(R u76 Z2283 76),Z3763,(R (R Z5477 u91 91) u107 107)⟩,⟨(R (R Z1128 u94 94) u118 118),Z2660,Z4383,(R (R Z5695 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5780 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u20 Z1193 20),Z2735,(R (R Z4596 u107 107) u112 112)⟩,⟨⟨(R u71 Z332 71),(R (R Z7322 u28 28) u92 92),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u98 Z1762 98),(R u128 (R u127 Z3243 127) 128),Z5225⟩,⟨Z647,Z2030,Z3572,(R (R Z5375 u90 90) u112 112)⟩,⟨(R (R Z914 u84 84) u90 90),Z2402,Z3861,(R (R Z5529 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z5814 u56 56) u107 107) u120 120) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1312 u28 28),(R u127 Z2865 127),(R (R Z4684 u56 56) u120 120)⟩,⟨⟨(R u71 Z370 71),(R (R Z7596 u28 28) u92 92),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1827,Z3339,Z5269⟩,⟨(R (R Z704 u94 94) u110 110),(R u121 Z2128 121),Z3651,(R (R (R (R Z5400 u56 56) u90 90) u112 112) u120 120)⟩,⟨Z1023,(R u57 Z2518 57),Z4055,(R (R (R Z5614 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5860 u56 56) u120 120) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R Z1497 u94 94) u125 125),(R u57 Z2948 57),(R (R Z4976 u56 56) u120 120)⟩,⟨Z460,(R u102 Z1899 102),Z3388,(R Z5294 u112 112)⟩,⟨(R u71 Z746 71),Z2242,Z3725,(R (R (R Z5441 u91 91) u96 96) u124 124)⟩,⟨Z1088,(R u98 Z2602 98),(R Z4291 u90 90),(R Z5670 u124 124)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R (R Z6843 u28 28) u68 68) u92 92),(R u102 Z292 102),(R u102 Z292 102)⟩,(R u98 (R u65 Z1695 65) 98),(R u57 Z3032 57),(R (R Z5199 u90 90) u107 107)⟩,⟨(R u76 Z585 76),(R u7 Z1987 7),Z3458,(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120)⟩,⟨(R u65 Z845 65),Z2316,Z3780,(R Z5482 u91 91)⟩,⟨(R u7 Z1137 7),Z2668,(R (R (R Z4459 u56 56) u96 96) u120 120),(R Z5703 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5789 u107 107) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1232 u96 96) u120 120),(R (R Z2767 u118 118) u125 125),(R (R Z4616 u107 107) u124 124)⟩,⟨⟨(R u7 Z336 7),(R (R Z7524 u28 28) u92 92),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1787,(R u128 (R u127 Z3247 127) 128),(R (R Z5232 u56 56) u120 120)⟩,⟨Z653,(R Z2055 u56 56),Z3591,(R (R Z5380 u90 90) u124 124)⟩,⟨(R Z966 u84 84),(R u127 Z2443 127),Z3866,(R (R Z5563 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z5821 u112 112) u124 124),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,(R Z1363 u28 28),(R Z2874 u120 120),(R (R (R Z4724 u56 56) u120 120) u124 124)⟩,⟨⟨(R u1 Z398 1),(R (R Z7737 u28 28) u92 92),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u98 Z1845 98),Z3353,(R (R Z5274 u56 56) u120 120)⟩,⟨(R u7 Z714 7),(R Z2157 u34 34),Z3689,(R (R Z5406 u90 90) u124 124)⟩,⟨Z1054,(R u121 Z2542 121),Z4206,(R (R (R Z5623 u96 96) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z6411 u28 28) u92 92),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1556,(R u121 Z2961 121),Z5015⟩,⟨(R u76 Z477 76),(R u102 Z1905 102),Z3415,(R Z5301 u124 124)⟩,⟨Z774,Z2247,Z3737,(R Z5467 u91 91)⟩,⟨(R Z1102 u30 30),Z2620,(R Z4315 u91 91),(R (R Z5678 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R (R Z6847 u28 28) u68 68) u92 92),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u98 Z1740 98),(R Z3092 u64 64),(R Z5204 u90 90)⟩,⟨(R (R u76 (R Z598 u68 68) 76) u92 92),(R u7 Z1995 7),Z3475,(R Z5335 u90 90)⟩,⟨(R u65 Z856 65),Z2339,Z3823,(R (R Z5488 u91 91) u112 112)⟩,⟨(R u7 Z1145 7),(R u20 Z2675 20),Z4498,(R Z5756 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5766 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1167 71),Z2695,(R Z4556 u107 107)⟩,⟨⟨(R u71 Z321 71),(R (R Z7097 u28 28) u92 92),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u102 (R u98 Z1750 98) 102),(R u62 (R u57 Z3130 57) 62),(R Z5214 u91 91)⟩,⟨Z628,(R u71 Z2016 71),Z3528,(R (R Z5354 u90 90) u107 107)⟩,⟨Z881,(R u62 Z2351 62),Z3837,(R Z5494 u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5797 u107 107) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u57 Z1242 57),(R u62 Z2790 62),(R Z4654 u112 112)⟩,⟨⟨(R u7 Z342 7),(R (R Z7588 u28 28) u92 92),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1815 u107 107),(R u127 (R Z3263 u125 125) 127),(R Z5249 u107 107)⟩,⟨(R Z676 u30 30),(R u57 Z2086 57),Z3615,(R (R Z5390 u90 90) u112 112)⟩,⟨(R u20 Z974 20),Z2472,Z3876,(R (R (R Z5584 u56 56) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5840 u56 56) u112 112) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1472 u30 30),(R u57 Z2941 57),(R Z4942 u90 90)⟩,⟨⟨(R u65 Z427 65),(R (R Z7755 u28 28) u92 92),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u98 Z1856 98),Z3375,(R (R (R Z5282 u56 56) u107 107) u120 120)⟩,⟨(R u7 Z725 7),Z2194,Z3707,(R Z5419 u91 91)⟩,⟨Z1067,(R u121 Z2551 121),(R Z4248 u124 124),(R (R (R Z5647 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R (R Z6754 u28 28) u68 68) u92 92),(R Z270 u38 38),(R Z270 u38 38)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u62 (R u57 Z2970 57) 62),(R (R Z5044 u56 56) u120 120)⟩,⟨(R Z514 u12 12),(R u102 (R u98 Z1957 98) 102),Z3430,(R (R Z5315 u90 90) u91 91)⟩,⟨(R u76 Z795 76),Z2256,Z3759,(R (R (R Z5474 u91 91) u107 107) u112 112)⟩,⟨(R (R Z1124 u94 94) u118 118),Z2645,(R (R (R Z4359 u56 56) u91 91) u120 120),(R (R Z5691 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5772 u112 112) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1175 71),(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R Z4578 u56 56) u120 120)⟩,⟨⟨(R u71 Z328 71),(R (R Z7217 u28 28) u92 92),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u102 (R u98 Z1755 98) 102),(R u62 Z3191 62),(R (R (R Z5219 u56 56) u91 91) u120 120)⟩,⟨Z635,(R u71 Z2022 71),Z3566,(R (R Z5361 u90 90) u124 124)⟩,⟨(R (R Z911 u84 84) u90 90),(R u62 Z2364 62),Z3858,(R (R (R Z5503 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5803 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u121 Z1280 121),(R (R Z2850 u56 56) u63 63),(R (R Z4666 u112 112) u124 124)⟩,⟨⟨(R u71 Z363 71),(R (R Z7593 u28 28) u92 92),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1823,Z3328,Z5254⟩,⟨(R (R Z701 u94 94) u110 110),(R u121 Z2117 121),Z3642,(R (R Z5395 u90 90) u124 124)⟩,⟨(R u20 Z982 20),Z2507,Z3881,(R (R (R Z5595 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨Z194,(R (R Z5854 u56 56) u120 120),Z194,Z194⟩,Z1490,(R u57 Z2945 57),(R Z4952 u91 91)⟩,⟨⟨Z436,(R (R Z7764 u28 28) u92 92),Z436,Z436⟩,(R Z1893 u38 38),Z3384,(R (R Z5289 u56 56) u120 120)⟩,⟨(R u71 Z740 71),Z2204,Z3715,(R (R (R Z5428 u56 56) u91 91) u120 120)⟩,⟨Z1076,(R Z2585 u34 34),(R Z4274 u90 90),(R Z5665 u112 112)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R (R Z6839 u28 28) u68 68) u92 92),(R u102 Z289 102),(R u102 Z289 102)⟩,(R u98 (R u65 Z1689 65) 98),(R u57 Z3020 57),(R Z5194 u90 90)⟩,⟨(R u76 Z573 76),(R u7 Z1981 7),Z3446,(R (R (R Z5320 u90 90) u91 91) u112 112)⟩,⟨(R u1 Z823 1),(R (R (R Z2289 u107 107) u112 112) u124 124),Z3764,(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120)⟩,⟨Z1129,Z2661,Z4399,(R Z5696 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5783 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1229 u84 84) u96 96),Z2741,(R (R (R Z4610 u56 56) u107 107) u120 120)⟩,⟨⟨(R u71 Z333 71),(R (R Z7413 u28 28) u92 92),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1765,(R u128 (R u127 Z3244 127) 128),(R Z5228 u112 112)⟩,⟨Z649,(R Z2052 u38 38),Z3574,(R Z5376 u90 90)⟩,⟨(R (R Z916 u84 84) u90 90),Z2412,Z3862,(R (R Z5548 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z5817 u112 112),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,(R (R Z1314 u28 28) u30 30),(R u127 Z2866 127),(R (R Z4699 u56 56) u120 120)⟩,⟨⟨Z387,(R (R Z7650 u28 28) u92 92),Z387,Z387⟩,Z1828,Z3341,(R Z5270 u112 112)⟩,⟨(R u7 Z707 7),(R Z2131 u107 107),Z3661,(R (R (R Z5401 u90 90) u112 112) u124 124)⟩,⟨Z1032,(R u57 Z2522 57),Z4067,(R (R Z5615 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5866 u56 56) u120 120) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R Z1498 u94 94) u125 125),(R u121 Z2955 121),(R (R (R Z4988 u56 56) u96 96) u120 120)⟩,⟨(R Z462 u12 12),(R u102 Z1900 102),Z3390,(R (R (R Z5295 u56 56) u112 112) u120 120)⟩,⟨(R u71 Z749 71),Z2243,Z3729,(R (R Z5445 u91 91) u107 107)⟩,⟨(R Z1097 u30 30),(R (R Z2608 u118 118) u122 122),(R (R (R Z4303 u56 56) u90 90) u120 120),(R Z5674 u107 107)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R (R Z6844 u28 28) u68 68) u92 92),(R u102 Z293 102),(R u102 Z293 102)⟩,(R u65 Z1698 65),(R u57 Z3033 57),(R Z5200 u90 90)⟩,⟨(R (R u76 (R Z593 u68 68) 76) u92 92),(R u7 Z1990 7),Z3469,(R (R (R Z5325 u90 90) u91 91) u124 124)⟩,⟨(R u65 Z847 65),Z2318,Z3782,(R Z5484 u91 91)⟩,⟨(R u7 Z1139 7),Z2669,Z4474,(R (R (R Z5705 u56 56) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5792 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R Z2769 u118 118) u125 125),Z4627⟩,⟨⟨(R u7 Z338 7),(R (R Z7526 u28 28) u92 92),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1788,(R u127 Z3254 127),(R Z5237 u96 96)⟩,⟨Z654,(R u102 Z2057 102),Z3593,(R (R Z5382 u90 90) u107 107)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z2449 u107 107) u112 112),Z3868,(R (R (R Z5569 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨Z88,(R (R Z5825 u56 56) u120 120),Z88,Z88⟩,(R Z1364 u28 28),(R u57 Z2934 57),(R Z4922 u91 91)⟩,⟨⟨(R u65 Z415 65),(R (R Z7749 u28 28) u92 92),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u98 Z1846 98),Z3355,(R Z5277 u107 107)⟩,⟨(R u7 Z716 7),Z2159,Z3691,(R (R (R Z5409 u56 56) u90 90) u120 120)⟩,⟨Z1056,(R u121 Z2544 121),Z4215,(R (R (R Z5629 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z6555 u28 28) u92 92),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u127 Z1594 127),(R u121 Z2962 121),(R (R Z5018 u56 56) u120 120)⟩,⟨(R u76 Z479 76),Z1911,Z3422,(R (R Z5307 u56 56) u120 120)⟩,⟨(R Z779 u12 12),Z2248,Z3739,(R Z5468 u91 91)⟩,⟨Z1103,Z2623,(R Z4330 u91 91),(R Z5680 u112 112)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z6891 u28 28) u92 92),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u98 Z1741 98),(R (R Z3093 u28 28) u64 64),(R (R (R Z5205 u56 56) u90 90) u120 120)⟩,⟨Z599,(R u71 Z2007 71),Z3519,(R (R (R Z5337 u56 56) u90 90) u120 120)⟩,⟨Z864,(R (R Z2342 u110 110) u125 125),Z3824,(R (R Z5489 u91 91) u112 112)⟩,⟨(R u7 Z1149 7),Z2680,(R (R Z4502 u56 56) u120 120),(R (R (R Z5758 u56 56) u107 107) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5768 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1169 71),(R (R Z2713 u120 120) u124 124),(R Z4562 u112 112)⟩,⟨⟨(R u71 Z322 71),(R (R Z7132 u28 28) u92 92),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u102 (R u98 Z1751 98) 102),(R u62 (R u57 Z3131 57) 62),(R (R Z5215 u91 91) u112 112)⟩,⟨Z629,(R u71 Z2018 71),Z3531,(R Z5355 u90 90)⟩,⟨Z882,(R u62 Z2354 62),Z3840,(R Z5495 u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5798 u107 107) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u57 Z1244 57),Z2825,(R Z4658 u112 112)⟩,⟨⟨(R u7 Z343 7),(R (R Z7590 u28 28) u92 92),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1816 u107 107),Z3317,Z5250⟩,⟨(R Z677 u30 30),(R u57 Z2089 57),Z3616,(R Z5391 u90 90)⟩,⟨(R u20 Z976 20),(R Z2475 u64 64),Z3877,(R Z5590 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5847 u56 56) u112 112) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1484,(R u57 Z2942 57),(R (R Z4945 u90 90) u112 112)⟩,⟨⟨(R u65 Z428 65),(R (R Z7759 u28 28) u92 92),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u98 Z1858 98),Z3378,(R (R Z5283 u107 107) u124 124)⟩,⟨(R u71 Z733 71),Z2196,Z3708,(R Z5421 u91 91)⟩,⟨Z1070,Z2560,(R (R Z4255 u90 90) u91 91),(R (R Z5648 u96 96) u124 124)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R (R Z6796 u28 28) u68 68) u92 92),(R Z272 u38 38),(R Z272 u38 38)⟩,(R (R Z1630 u30 30) u64 64),(R u62 (R u57 Z2971 57) 62),(R (R Z5051 u56 56) u120 120)⟩,⟨(R Z515 u12 12),(R u102 (R u98 Z1963 98) 102),Z3441,(R (R Z5317 u90 90) u91 91)⟩,⟨(R (R Z808 u96 96) u112 112),Z2259,Z3760,(R (R Z5475 u91 91) u107 107)⟩,⟨(R (R Z1126 u94 94) u118 118),Z2646,(R (R Z4362 u91 91) u124 124),Z5693⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5775,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1182,Z2719,(R Z4584 u124 124)⟩,⟨⟨(R u71 Z329 71),(R (R Z7253 u28 28) u92 92),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u102 (R u98 Z1756 98) 102),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z5220 u91 91) u124 124)⟩,⟨Z644,(R u71 Z2023 71),Z3568,(R (R Z5373 u90 90) u107 107)⟩,⟨(R (R Z912 u84 84) u90 90),(R u62 Z2367 62),Z3859,(R (R Z5504 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1310 u28 28) u30 30),(R u127 Z2862 127),(R (R Z4668 u112 112) u124 124)⟩,⟨⟨(R u71 Z368 71),(R (R Z7594 u28 28) u92 92),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1824,Z3333,(R (R Z5255 u56 56) u120 120)⟩,⟨(R (R Z702 u94 94) u110 110),(R u121 Z2119 121),Z3645,(R (R Z5397 u90 90) u112 112)⟩,⟨(R u20 Z986 20),(R u57 Z2509 57),(R Z3939 u107 107),(R (R Z5608 u96 96) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5857 u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R Z1495 u94 94) u125 125),(R u57 Z2946 57),(R Z4960 u91 91)⟩,⟨⟨Z440,(R (R Z7765 u28 28) u92 92),Z440,Z440⟩,(R Z1894 u38 38),Z3385,(R Z5290 u124 124)⟩,⟨(R u71 Z742 71),Z2207,Z3716,(R (R Z5437 u91 91) u96 96)⟩,⟨Z1077,(R Z2586 u34 34),(R Z4275 u90 90),Z5667⟩⟩,⟨⟨⟨Z290,(R (R (R Z6841 u28 28) u68 68) u92 92),Z290,Z290⟩,(R u98 (R u65 Z1692 65) 98),(R u57 Z3021 57),(R Z5196 u90 90)⟩,⟨(R u76 Z576 76),(R u7 Z1984 7),Z3452,(R (R Z5321 u90 90) u91 91)⟩,⟨(R u65 Z840 65),Z2295,Z3776,(R (R (R Z5479 u91 91) u107 107) u124 124)⟩,⟨(R u7 Z1132 7),Z2665,(R (R Z4411 u56 56) u120 120),(R (R Z5699 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5784 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R (R Z1230 u84 84) u96 96) u120 120),Z2761,(R (R (R Z4611 u56 56) u107 107) u120 120)⟩,⟨⟨Z334,(R (R Z7491 u28 28) u92 92),Z334,Z334⟩,Z1770,(R u128 (R u127 Z3245 127) 128),Z5229⟩,⟨Z651,(R (R Z2053 u38 38) u56 56),Z3579,(R Z5378 u90 90)⟩,⟨(R u20 Z926 20),Z2423,Z3863,(R Z5549 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5819 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1358,(R u127 Z2868 127),(R (R (R Z4722 u56 56) u120 120) u124 124)⟩,⟨⟨(R u1 Z389 1),(R (R Z7693 u28 28) u92 92),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1836,Z3351,Z5271⟩,⟨(R u7 Z710 7),Z2136,Z3663,(R Z5404 u90 90)⟩,⟨Z1046,(R u121 Z2535 121),(R Z4191 u90 90),(R (R (R Z5618 u96 96) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5869 u56 56) u120 120) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1553,(R u121 Z2956 121),(R Z4995 u112 112)⟩,⟨(R u76 Z467 76),(R u102 Z1902 102),Z3412,Z5299⟩,⟨(R u71 Z751 71),Z2244,Z3733,(R (R Z5447 u91 91) u112 112)⟩,⟨(R Z1098 u30 30),Z2613,(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z5676 u107 107)⟩⟩,⟨⟨⟨Z294,(R (R (R Z6845 u28 28) u68 68) u92 92),Z294,Z294⟩,(R u65 Z1700 65),(R u57 Z3034 57),(R (R Z5201 u90 90) u112 112)⟩,⟨(R (R u76 (R Z596 u68 68) 76) u92 92),(R u7 Z1992 7),Z3471,(R Z5328 u90 90)⟩,⟨(R u65 Z849 65),Z2320,Z3789,(R (R (R Z5485 u56 56) u91 91) u120 120)⟩,⟨(R u7 Z1141 7),(R u20 Z2670 20),(R Z4478 u107 107),(R (R Z5754 u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5793 u56 56) u107 107) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R Z2770 u118 118) u125 125),(R Z4642 u124 124)⟩,⟨⟨(R u7 Z339 7),(R (R Z7529 u28 28) u92 92),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1791,(R u127 Z3255 127),(R (R Z5240 u96 96) u112 112)⟩,⟨Z657,(R u102 Z2069 102),Z3596,(R (R (R Z5383 u90 90) u107 107) u112 112)⟩,⟨(R (R Z968 u84 84) u91 91),Z2459,Z3873,(R (R Z5570 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5832 u56 56) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1365 u28 28),(R u57 Z2938 57),Z4931⟩,⟨⟨(R u65 Z418 65),(R (R Z7750 u28 28) u92 92),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u98 Z1847 98),Z3359,(R (R Z5278 u107 107) u112 112)⟩,⟨(R u7 Z720 7),(R u98 Z2177 98),Z3692,(R (R (R Z5412 u56 56) u90 90) u120 120)⟩,⟨Z1058,(R u121 Z2547 121),Z4223,(R (R (R (R Z5635 u56 56) u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨Z247,(R (R Z6563 u28 28) u92 92),Z247,Z247⟩,(R u127 Z1595 127),(R u121 Z2963 121),(R Z5036 u112 112)⟩,⟨Z484,Z1914,Z3424,(R Z5308 u124 124)⟩,⟨(R Z780 u12 12),Z2250,Z3750,(R (R (R Z5470 u56 56) u91 91) u120 120)⟩,⟨Z1105,Z2632,(R (R Z4334 u91 91) u107 107),(R (R Z5684 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z6961 u28 28) u92 92),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u102 (R u98 Z1743 98) 102),(R (R Z3094 u28 28) u64 64),(R (R Z5206 u90 90) u124 124)⟩,⟨Z609,(R u71 Z2010 71),Z3521,(R (R (R Z5345 u90 90) u96 96) u112 112)⟩,⟨(R u20 Z875 20),(R (R Z2344 u110 110) u125 125),Z3830,(R (R Z5490 u91 91) u112 112)⟩,⟨(R u71 Z1158 71),(R u20 Z2681 20),(R (R Z4504 u56 56) u120 120),(R (R Z5759 u107 107) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15362 ok15362)
