import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s35668 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 117656804573224) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 136351656640566) (lf 2617548835) (lf 2617548835)) (node (lf 119310502125705) (lf 1103500665089097736) (lf 119310502125705) (lf 119310502125705)) (node (lf 974947) (lf 90169080578056) (lf 974947) (lf 974947))) (node (node (lf 79791760605864921497911300) (lf 112163071557643) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96768634421388) (lf 17046683754) (lf 96768634421388) (lf 96768634421388)) (node (lf 101553901283135817486237712) (lf 134702523662358) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 69826438225983) (lf 118757188632596) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5436088337) (lf 116561118724180) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651925158) (lf 1035947773948379226) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384981) (lf 1130514568150859812) (lf 14564384981) (lf 14564384981)) (node (lf 3309863) (lf 972878685722574886) (lf 3309863) (lf 3309863))) (node (node (lf 14564139157) (lf 1080983764853276712) (lf 14564139157) (lf 14564139157)) (node (lf 55531042054213) (lf 8855419056655101018196) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 2007224) (lf 1892455) (lf 1892455)) (node (lf 3375461) (lf 891820483728162884) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1335429) (lf 12214255627) (lf 1335429) (lf 1335429)) (node (lf 55528088969251) (lf 119860189937736) (lf 55528088969251) (lf 55528088969251)) (node (lf 120410416455883) (lf 1103473177566429196) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056419) (lf 7969876220142187741192) (lf 2056419) (lf 2056419))) (node (node (lf 1155085) (lf 1117004867103031372) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 8412616117599299239990) (lf 11745452199) (lf 11745452199)) (node (lf 8043744303020015894674) (lf 1103473178505953306) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3285391) (lf 104463671476246) (lf 3285391) (lf 3285391))) (node (node (lf 14161191059) (lf 116559775957032) (lf 14161191059) (lf 14161191059)) (node (lf 1414164371210584090) (lf 8412670170690432434248) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 1126020867820241098) (lf 134701315129382) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3350935) (lf 108863060230186) (lf 3350935) (lf 3350935))) (node (node (lf 120407194837147) (lf 14228488276) (lf 120407194837147) (lf 120407194837147)) (node (lf 125908377247941) (lf 9371972927815693402198) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108012517094375590) (lf 1130534361507938372) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3309935) (lf 118760812511306) (lf 3309935) (lf 3309935)))) (node (node (node (lf 2483101701) (lf 14630469643) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 117661971955796) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1495239061920055308) (lf 1130485979774369812) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8523800663) (lf 84671790792716) (lf 8523800663) (lf 8523800663))) (node (node (lf 253969) (lf 1144034161448697946) (lf 253969) (lf 253969)) (node (lf 132504104607919) (lf 8855419040162426601526) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 1103472079396962336) (lf 1761367) (lf 1761367)) (node (lf 3244301) (lf 118757591285786) (lf 3244301) (lf 3244301))) (node (node (lf 117108525670533) (lf 868392) (lf 117108525670533) (lf 117108525670533)) (node (lf 1144019320927797406) (lf 9150566955237920948296) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 8523604055) (lf 1130522265135022122) (lf 8523604055) (lf 8523604055)) (node (lf 3244363) (lf 882809992917844030) (lf 3244363) (lf 3244363))) (node (node (lf 990879889489084556) (lf 1144014372453990454) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98531217785703672605851654) (lf 8855473108646722584676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826572574767) (lf 134704670638160) (lf 69826572574767) (lf 69826572574767)) (lf 3473785))) (node (node (node (lf 13221666949) (lf 17046683655) (lf 13221666949) (lf 13221666949)) (node (lf 1333088032240467976) (lf 126458467762266) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 6375989323) (lf 1130514567077117972) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161176) (lf 84672327663636) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1302663) (lf 1573020) (lf 1302663) (lf 1302663)) (node (lf 34638307680279) (lf 1117002671636545608) (lf 34638307680279) (lf 34638307680279)) (node (lf 9076770979996205891734) (lf 1103500666699710496) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277079) (lf 118757993938976) (lf 3277079) (lf 3277079))) (node (node (lf 7896026205551422750854) (lf 112157300195368) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 13624713411) (lf 7896161338824648720460) (lf 13624713411) (lf 13624713411)) (node (lf 6913024035) (lf 16845766704) (lf 6913024035) (lf 6913024035)) (node (lf 3359063) (lf 118759604600920) (lf 3359063) (lf 3359063))) (node (node (lf 12819112095) (lf 126455380787302) (lf 12819112095) (lf 12819112095)) (node (lf 8486466157489704943750) (lf 1130491476527284232) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1144046262788341934) (lf 7305541231908302716936) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 1277963)))) (node (node (node (node (lf 286727) (lf 126453166161960) (lf 286727) (lf 286727)) (node (lf 6644097059) (lf 14228652116) (lf 6644097059) (lf 6644097059)) (node (lf 110514207752328) (lf 16442785800) (lf 110514207752328) (lf 110514207752328)) (node (lf 811059) (lf 91268592222216) (lf 811059) (lf 811059))) (node (node (lf 13490004101) (lf 136352327884920) (lf 13490004101) (lf 13490004101)) (node (lf 4228259887) (lf 900825490804768822) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 1130514567211335702) (lf 6107619411) (lf 6107619411)) (node (lf 140204310388927) (lf 84672461881366) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 11879456909) (lf 981902376980660310) (lf 11879456909) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 1144034165005467738) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762026697) (lf 137999715909668) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260715) (lf 7969885243834116915238) (lf 3260715) (lf 3260715))) (node (node (lf 14564139145) (lf 125351439925288) (lf 14564139145) (lf 14564139145)) (node (lf 97926681079912863791333380) (lf 9371981933915436531796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13208400242012121219110) (lf 1130512370872401982) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3506533) (lf 13153992772) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1335431) (lf 1573003) (lf 1335431) (lf 1335431)) (node (lf 94569074278532) (lf 131954818023496) (lf 94569074278532) (lf 94569074278532)) (node (lf 927853687049044106) (lf 1130500272888872972) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859763) (lf 891787499318853640) (lf 1859763) (lf 1859763))) (node (node (lf 1207006482650996746) (lf 1035944471588290644) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 16040452263) (lf 9150503894947532996662) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522516036) (lf 134702523695130) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3482023) (lf 111060741341206) (lf 3482023) (lf 3482023))) (node (node (lf 12013756563) (lf 11543593000) (lf 12013756563) (lf 12013756563)) (node (lf 11732696719070564040734) (lf 9150539933640156676168) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1126020317460381850) (lf 137999850127398) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3342661) (lf 118758665027626) (lf 3342661) (lf 3342661))) (node (node (lf 981871590655615114) (lf 15436447846) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8412670172896167502018) (lf 9150666042126304673878) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1630363545429098570) (lf 1103500669249847366) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3457393) (lf 770128) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630618117) (lf 15301959780) (lf 4630618117) (lf 4630618117)) (node (lf 127005875298467) (lf 14227947604) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793800333) (lf 1130491477332590612) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986667575) (lf 909828289194442764) (lf 7986667575) (lf 7986667575))) (node (node (lf 385055) (lf 1144040757645852683) (lf 385055) (lf 385055)) (node (lf 132504104607889) (lf 9150620988537844842550) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232641470535) (lf 1103475377931894816) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162383) (lf 891813892027105312) (lf 3162383) (lf 3162383))) (node (node (lf 47832447049751) (lf 105565330522152) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288670369) (lf 8855464086054305038408) (lf 106115288670369) (lf 106115288670369)) (node (lf 105785658223678075989245982) (lf 1130534359763107882) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3391821) (lf 12752191550) (lf 3391821) (lf 3391821))) (node (node (lf 2214846491) (lf 1026930677746794568) (lf 2214846491) (lf 2214846491)) (node (lf 118210990497987) (lf 9372063008604333998182) (lf 118210990497987) (lf 118210990497987)) (node (lf 69826438324271) (lf 2007120) (lf 69826438324271) (lf 69826438324271)) (lf 3219847))) (node (node (node (lf 73735) (lf 105565330522123) (lf 73735) (lf 73735)) (node (lf 783720904639398026) (lf 139652607492186) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449862223) (lf 16845537300) (lf 7449862223) (lf 7449862223)) (node (lf 136905775325369) (lf 891813891221798932) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695903) (lf 14362574934) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578646) (lf 1080976073640771660) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973401685) (lf 16442982432) (lf 5973401685) (lf 5973401685)) (node (lf 3195163) (lf 7969786163542802956324) (lf 3195163) (lf 3195163))) (node (node (lf 14563860629) (lf 981901273039798312) (lf 14563860629) (lf 14563860629)) (node (lf 14161600707) (lf 9371927886321861476428) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 134703329247300) (lf 15504007363) (lf 15504007363)) (node (lf 3391835) (lf 107764890763326) (lf 3391835) (lf 3391835))) (node (node (lf 855771900802187414) (lf 139649520484458) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 40136939708425) (lf 1130496974085505032) (lf 40136939708425) (lf 40136939708425)) (node (lf 1144045712428351662) (lf 666607517010395144) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 112160656154700)))) (node (node (node (node (lf 548875) (lf 1409163) (lf 548875) (lf 548875)) (node (lf 15235063971) (lf 15436611686) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 1130484879725854732) (lf 1663051) (lf 1663051)) (node (lf 2056437) (lf 882806691161735176) (lf 2056437) (lf 2056437))) (node (node (lf 106507) (lf 954873081225707592) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 981890284097585206) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 1130522263792844822) (lf 14698586323) (lf 14698586323)) (node (lf 140204511707326) (lf 96767089967126) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 792721505079361672) (lf 1117012564825276506) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16711688377) (lf 139650862661738) (lf 16711688377) (lf 16711688377)) (node (lf 1117012018962530504) (lf 1130496976098770982) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3260721) (lf 11140726822) (lf 3260721) (lf 3260721))) (node (node (lf 972878684649324680) (lf 136347495776296) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 117111747289283) (lf 9372026969911710318676) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526567) (lf 1130522266477199422) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457383) (lf 111063962566726) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597579) (lf 14228185172) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 117661435084876) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 1130514566540247052) (lf 1679437) (lf 1679437)) (node (lf 2007269) (lf 74773099577352) (lf 2007269) (lf 2007269))) (node (node (lf 112711552868493) (lf 1035945571099918422) (lf 112711552868493) (lf 112711552868493)) (node (lf 62125695639569) (lf 9371900852629469298742) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510599237829) (lf 1130512368456482842) (lf 121510599237829) (lf 121510599237829)) (node (lf 3178761) (lf 10067099670) (lf 3178761) (lf 3178761))) (node (node (lf 151734014066692) (lf 1572904) (lf 151734014066692) (lf 151734014066692)) (node (lf 140200686117039) (lf 963880278534307912) (lf 140200686117039) (lf 140200686117039)) (node (lf 14832804045) (lf 1130500274902138922) (lf 14832804045) (lf 14832804045)) (node (lf 3260743) (lf 12349472816) (lf 3260743) (lf 3260743))) (node (node (lf 88521223397517) (lf 17047060606) (lf 88521223397517) (lf 88521223397517)) (node (lf 8412670172895966150788) (lf 1035947768177016922) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13355938164155175485482) (lf 1130534361642156102) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3391859) (lf 15972810846) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9463472261) (lf 1106026) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 119861129461846) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 990904631520952460) (lf 1130494775867523092) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712130743) (lf 104463000387596) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187979) (lf 109961632350248) (lf 1187979) (lf 1187979)) (node (lf 1080969475564880016) (lf 918844288031883336) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 103367511432038939215151126) (lf 138001058627616) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293455) (lf 855771895499833376) (lf 3293455) (lf 3293455))) (node (node (lf 10256777044239291965446) (lf 12885770280) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115624206496) (lf 9150620998433449492552) (lf 106115624206496) (lf 106115624206496)) (node (lf 5973352481) (lf 1130512369932877872) (lf 5973352481) (lf 5973352481)) (node (lf 3211601) (lf 13154844740) (lf 3211601) (lf 3211601))) (node (node (lf 2080595991) (lf 963886880033259604) (lf 2080595991) (lf 2080595991)) (node (lf 127008023060679) (lf 1103458883646619656) (lf 127008023060679) (lf 127008023060679)) (node (lf 140203907735783) (lf 138003205570648) (lf 140203907735783) (lf 140203907735783)) (lf 3408255))) (node (node (node (lf 1122439) (lf 1035927978913873974) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 136354743648356) (lf 97318390292645) (lf 97318390292645)) (node (lf 130855776895174) (lf 1103469879702585366) (lf 130855776895174) (lf 130855776895174)) (node (lf 1121531563521802424) (lf 107762072190996) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1140957193) (lf 1278058) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091751) (lf 1026937276158738516) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901719) (lf 1130496975964553252) (lf 8120901719) (lf 8120901719)) (node (lf 3211553) (lf 11006509092) (lf 3211553) (lf 3211553))) (node (node (lf 12416376969) (lf 1080980466318344232) (lf 12416376969) (lf 12416376969)) (node (lf 8338874188302428700867) (lf 9150666036628746534988) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 195719848542276) (lf 134703731900490) (lf 195719848542276) (lf 195719848542276)) (node (lf 3277151) (lf 111063425695806) (lf 3277151) (lf 3277151))) (node (node (lf 106113677910173) (lf 112162400469046) (lf 106113677910173) (lf 106113677910173)) (node (lf 48933703852101) (lf 138001058430984) (lf 48933703852101) (lf 48933703852101)) (node (lf 202317723713584) (lf 675614717204676616) (lf 202317723713584) (lf 202317723713584)) (lf 126454307283046)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543863402) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 17047224446) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 1103469879031496716) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056439) (lf 12349145096) (lf 2056439) (lf 2056439))) (node (node (lf 1155211) (lf 1035937874518523976) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 7527172402059630149686) (lf 11879702699) (lf 11879702699)) (node (lf 14430134467) (lf 1130534358420930582) (lf 14430134467) (lf 14430134467)) (node (lf 3219847) (lf 12349259798) (lf 3219847) (lf 3219847))) (node (node (lf 1812127763) (lf 131951865233514) (lf 1812127763) (lf 1812127763)) (node (lf 417819) (lf 8043699260418551283784) (lf 417819) (lf 417819)) (node (lf 1558297154224275530) (lf 1130507971215212582) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522871) (lf 1071947978162028582) (lf 3522871) (lf 3522871))) (node (node (lf 6107160603) (lf 12215222326) (lf 6107160603) (lf 6107160603)) (node (lf 125907840344261) (lf 981902373625217110) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805189808295) (lf 1130534361105285182) (lf 135805189808295) (lf 135805189808295)) (node (lf 3441003) (lf 118760544075846) (lf 3441003) (lf 3441003)))) (node (node (node (lf 7158066364012550996100) (lf 14362001419) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 13691076684) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388872717) (lf 137998105296908) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147495) (lf 9127575560) (lf 8121147495) (lf 8121147495))) (node (node (lf 112711552966797) (lf 1035947767908483083) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124826914795094032) (lf 9150548930943806783542) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9003002018649834406036) (lf 1130522264061280282) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293449) (lf 12349292570) (lf 3293449) (lf 3293449))) (node (node (lf 117108525670547) (lf 14362001448) (lf 117108525670547) (lf 117108525670547)) (node (lf 864796144030826654) (lf 8412697192288196706376) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6376087639) (lf 1130512369530224682) (lf 6376087639) (lf 6376087639)) (node (lf 3457353) (lf 111062486171696) (lf 3457353) (lf 3457353))) (node (node (lf 121506840682637) (lf 981884785868357686) (lf 121506840682637) (lf 121506840682637)) (node (lf 47834058006599) (lf 1080983764853407834) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129856929871) (lf 138002266046538) (lf 62129856929871) (lf 62129856929871)) (lf 3375481))) (node (node (node (lf 10000375941) (lf 16643981319) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 131955757547606) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465223) (lf 134702523645972) (lf 5436465223) (lf 5436465223)) (node (lf 16577781975) (lf 118756651761676) (lf 16577781975) (lf 16577781975))) (node (node (lf 1695889) (lf 126455381196902) (lf 1695889) (lf 1695889)) (node (lf 12282388643) (lf 1026930679088971848) (lf 12282388643) (lf 12282388643)) (node (lf 135804116066455) (lf 1130512368859136032) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227925) (lf 108862389141536) (lf 3227925) (lf 3227925))) (node (node (lf 14429642899) (lf 954873077803057192) (lf 14429642899) (lf 14429642899)) (node (lf 5033730115) (lf 1144024264971468872) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 1103500667773452336) (lf 1859683) (lf 1859683)) (node (lf 3391829) (lf 111063023091786) (lf 3391829) (lf 3391829))) (node (node (lf 6375596055) (lf 119858311020634) (lf 6375596055) (lf 6375596055)) (node (lf 7896134315035445444742) (lf 1103464381204840456) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 140203907735727) (lf 2056286) (lf 140203907735727) (lf 140203907735727)) (lf 1105931))) (node (node (node (lf 1122313) (lf 109964048269319) (lf 1122313) (lf 1122313)) (node (lf 792728653582860428) (lf 136354877866086) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843418185) (lf 1103473178237517846) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056413) (lf 108861583835156) (lf 2056413) (lf 2056413))) (node (node (lf 2214731785) (lf 918834390011314230) (lf 2214731785) (lf 2214731785)) (node (lf 105015642841255) (lf 1026938375670366294) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426865737) (lf 1130507971080994852) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162407) (lf 130852890460196) (lf 3162407) (lf 3162407))) (node (node (lf 12416458901) (lf 1117010363385823272) (lf 12416458901) (lf 12416458901)) (node (lf 55531042021443) (lf 8855401042256591503444) (lf 55531042021443) (lf 55531042021443)) (node (lf 134155788370116) (lf 134704671424600) (lf 134155788370116) (lf 134155788370116)) (node (lf 3440993) (lf 972881979425620030) (lf 3440993) (lf 3440993))) (node (node (lf 106113677893777) (lf 125356540198966) (lf 106113677893777) (lf 106113677893777)) (node (lf 12101460473106039095364) (lf 1130512367248523272) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16175186096) (lf 7305631303900850290696) (lf 16175186096) (lf 16175186096)) (lf 1105960))))) (node (node (node (node (node (lf 155653) (lf 125353386082344) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 139650191573046) (lf 2885984291) (lf 2885984291)) (node (lf 119310502109321) (lf 1130522262853320712) (lf 119310502109321) (lf 119310502109321)) (node (lf 974931) (lf 747672310303211528) (lf 974931) (lf 974931))) (node (node (lf 9740205152082650513412) (lf 116561118584916) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1433647) (lf 136355548954736) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 138001058545686) (lf 1728595) (lf 1728595)) (node (lf 1720444884563640414) (lf 130851816718356) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 5436219409) (lf 119859653607514) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925142) (lf 119859653197914) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136903762043081) (lf 134701180911652) (lf 136903762043081) (lf 136903762043081)) (node (lf 3457321) (lf 101166210596902) (lf 3457321) (lf 3457321))) (node (node (lf 12416458889) (lf 1117012562409111592) (lf 12416458889) (lf 12416458889)) (node (lf 55531042086981) (lf 9371972926716181774420) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808365639) (lf 2056376) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391845) (lf 7969885260326791331908) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597573) (lf 12214951990) (lf 1597573) (lf 1597573)) (node (lf 1315073083908046852) (lf 125357748158536) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 120410282221763) (lf 1130494775330652172) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056403) (lf 107761266884616) (lf 2056403) (lf 2056403))) (node (node (lf 1206973497100812292) (lf 963886877550231636) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12819226795) (lf 900819988146356278) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 1130494776270176282) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 107762206408726) (lf 3318163) (lf 3318163))) (node (node (lf 10403111059) (lf 119858310889512) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 8486457146985404858440) (lf 1564735) (lf 1564735)) (node (lf 1126020867820241050) (lf 137999850012710) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3195205) (lf 7969903260431649685546) (lf 3195205) (lf 3195205))) (node (node (lf 120407060603027) (lf 14362706006) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111747289221) (lf 9150621006130030886998) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365720617126) (lf 1130514570432561222) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375473) (lf 13556760650) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4630585349) (lf 14630871130) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952419553286) (lf 119860995244116) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121509793849541) (lf 1103466581033435156) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523800631) (lf 87970325725196) (lf 8523800631) (lf 8523800631))) (node (node (lf 385041) (lf 126453166194790) (lf 385041) (lf 385041)) (node (lf 106114751766673) (lf 9150566945342316298294) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232775721031) (lf 1130493677161185312) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260685) (lf 90170691190816) (lf 3260685) (lf 3260685))) (node (node (lf 954848892909928580) (lf 16107044904) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691389105) (lf 9371927884122838220872) (lf 106115691389105) (lf 106115691389105)) (node (lf 6376054815) (lf 138000118562858) (lf 6376054815) (lf 6376054815)) (node (lf 3260747) (lf 891817192172601406) (lf 3260747) (lf 3260747))) (node (node (lf 990878240020267148) (lf 116561118855252) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821735768226848774) (lf 9371981942711529554020) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826438324327) (lf 138003205521488) (lf 69826438324327) (lf 69826438324327)) (lf 3506553))) (node (node (node (lf 13221798021) (lf 17046757502) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 14630600794) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 134700107169812) (lf 7449731147) (lf 7449731147)) (node (lf 25233924214) (lf 87970862596116) (lf 25233924214) (lf 25233924214))) (node (node (lf 1433735) (lf 13423050824) (lf 1433735) (lf 1433735)) (node (lf 34638307581975) (lf 1144024269400817736) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108004270018969750) (lf 1130522264463933472) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3293463) (lf 10738188320) (lf 3293463) (lf 3293463))) (node (node (lf 10805764245) (lf 1080976068271767592) (lf 10805764245) (lf 10805764245)) (node (lf 14161584323) (lf 954875278302806092) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 1130534360165761072) (lf 15504023779) (lf 15504023779)) (node (lf 3424599) (lf 14497022040) (lf 3424599) (lf 3424599))) (node (node (lf 10671579287) (lf 1080990365949755494) (lf 10671579287) (lf 10671579287)) (node (lf 1646665) (lf 1103472077786349576) (lf 1646665) (lf 1646665)) (node (lf 1080995317645164718) (lf 630578719991365640) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1278091)))) (node (node (node (node (lf 548871) (lf 9329000488) (lf 548871) (lf 548871)) (node (lf 11208532131) (lf 14362869846) (lf 11208532131) (lf 11208532131)) (node (lf 972888033719779464) (lf 16845438984) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 679987) (lf 7969786148149640167432) (lf 679987) (lf 679987))) (node (node (lf 13490069641) (lf 139650862735486) (lf 13490069641) (lf 13490069641)) (node (lf 7449485359) (lf 918839889314283574) (lf 7449485359) (lf 7449485359)) (node (lf 5839151123) (lf 134700241387542) (lf 5839151123) (lf 5839151123)) (node (lf 140204511772910) (lf 87970996813846) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 10805715081) (lf 1144031963566293078) (lf 10805715081) (lf 10805715081)) (node (lf 12953526455) (lf 1144040762075234406) (lf 12953526455) (lf 12953526455)) (node (lf 14564368585) (lf 16443015204) (lf 14564368585) (lf 14564368585)) (node (lf 3178801) (lf 891803991993270310) (lf 3178801) (lf 3178801))) (node (node (lf 828750302433935496) (lf 126450951569448) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 112713432342723) (lf 1080980466318524500) (lf 112713432342723) (lf 112713432342723)) (node (lf 13208400238163494748198) (lf 1130514569895690302) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3359079) (lf 118760409858116) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597575) (lf 13422878792) (lf 1597575) (lf 1597575)) (node (lf 125355869642914) (lf 136352864600136) (lf 125355869642914) (lf 125355869642914)) (node (lf 981897982156300426) (lf 134702523580428) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1728691) (lf 108860778528776) (lf 1728691) (lf 1728691))) (node (node (lf 95117487743109) (lf 1117009264881107028) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040583343) (lf 9371864823832450269238) (lf 16040583343) (lf 16040583343)) (node (lf 1531272257522515988) (lf 138001058578458) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3514795) (lf 10066984982) (lf 3514795) (lf 3514795))) (node (node (lf 14161240211) (lf 131952938975272) (lf 14161240211) (lf 14161240211)) (node (lf 106115691372719) (lf 9371900862525073948744) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832853205) (lf 16443031590) (lf 14832853205) (lf 14832853205)) (node (lf 3162439) (lf 11409276970) (lf 3162439) (lf 3162439))) (node (node (lf 981870491076804746) (lf 1409130) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 7822338331541218279556) (lf 9372026971011221946454) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1630363545429098538) (lf 138001997611078) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3482023) (lf 15972810832) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483200005) (lf 15436144742) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 131955623329876) (lf 127005875364007) (lf 127005875364007)) (node (lf 120960038027460) (lf 1103472078591655956) (lf 120960038027460) (lf 120960038027460)) (node (lf 17114800375) (lf 101164465651724) (lf 17114800375) (lf 17114800375))) (node (node (lf 647199) (lf 136348770959466) (lf 647199) (lf 647199)) (node (lf 864788446912544912) (lf 9371981917422762115126) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 47834326425623) (lf 1130496975696117792) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211535) (lf 972878685319921696) (lf 3211535) (lf 3211535))) (node (node (lf 10256632915856606773254) (lf 981884780365135912) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 869299194036617376) (lf 9150611991234194735176) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6376071249) (lf 138001058758704) (lf 6376071249) (lf 6376071249)) (node (lf 3457357) (lf 891820490707484740) (lf 3457357) (lf 3457357))) (node (node (lf 2214846487) (lf 1035940076024807500) (lf 2214846487) (lf 2214846487)) (node (lf 127007083520195) (lf 1117024657037197418) (lf 127007083520195) (lf 127007083520195)) (node (lf 69826438291535) (lf 2056272) (lf 69826438291535) (lf 69826438291535)) (lf 3416479))) (node (node (node (lf 188423) (lf 900819990092513334) (lf 188423) (lf 188423)) (node (lf 95669055742090) (lf 126459138850916) (lf 95669055742090) (lf 95669055742090)) (node (lf 13893198023) (lf 1130534358286712852) (lf 13893198023) (lf 13893198023)) (node (lf 136905708437720) (lf 101165002522644) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1695919) (lf 14631010394) (lf 1695919) (lf 1695919)) (node (lf 11437512780695877238806) (lf 1117004870659801164) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106603593) (lf 16845635616) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244315) (lf 96768029491236) (lf 3244315) (lf 3244315))) (node (node (lf 10805764233) (lf 1026937269984591912) (lf 10805764233) (lf 10805764233)) (node (lf 15235342531) (lf 8855473095452583051340) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 138001864130628) (lf 15504007331) (lf 15504007331)) (node (lf 3440987) (lf 7969885257028256448574) (lf 3440987) (lf 3440987))) (node (node (lf 1318945) (lf 1144046258291196016) (lf 1318945) (lf 1318945)) (node (lf 48933703852103) (lf 1103478674856214536) (lf 48933703852103) (lf 48933703852103)) (node (lf 1974385) (lf 7969660047360073564168) (lf 1974385) (lf 1974385)) (lf 116558702633044)))) (node (node (node (node (lf 286739) (lf 119858310889479) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 1572970) (lf 11476983971) (lf 11476983971)) (node (lf 58829979623499) (lf 1103464381473275916) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007267) (lf 891813890416492552) (lf 2007267) (lf 2007267))) (node (node (lf 221195) (lf 954873077803057163) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 1035933479626129462) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 137998776385558) (lf 14295916739) (lf 14295916739)) (node (lf 3162371) (lf 909828289865531414) (lf 3162371) (lf 3162371))) (node (node (lf 1204243) (lf 1144034162589548634) (lf 1204243) (lf 1204243)) (node (lf 136352328261814) (lf 1117024661869101168) (lf 136352328261814) (lf 136352328261814)) (node (lf 1794139) (lf 1130500274633703462) (lf 1794139) (lf 1794139)) (node (lf 3309873) (lf 972868785286086694) (lf 3309873) (lf 3309873))) (node (node (lf 972878685320429704) (lf 139646433312808) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 125907840311491) (lf 9372062998708729348180) (lf 125907840311491) (lf 125907840311491)) (node (lf 127008828350631) (lf 138001460740158) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539303) (lf 972886377069412422) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1335443) (lf 14227767307) (lf 1335443) (lf 1335443)) (node (lf 30239321546787) (lf 119860458373196) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535388921925) (lf 134699570298892) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007253) (lf 9127460872) (lf 2007253) (lf 2007253))) (node (node (lf 95118293049477) (lf 1035945568885194763) (lf 95118293049477) (lf 95118293049477)) (node (lf 1369121227842846736) (lf 8043744286519220420662) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 119311307415701) (lf 1130514567479771162) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211529) (lf 130851950936086) (lf 3211529) (lf 3211529))) (node (node (lf 1243039678052057092) (lf 13422362664) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 140200686117023) (lf 8855401035659521736776) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832803997) (lf 138001058709546) (lf 14832803997) (lf 14832803997)) (node (lf 3293511) (lf 104465416306736) (lf 3293511) (lf 3293511))) (node (node (lf 86322065875085) (lf 900819992575541302) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670172896167501956) (lf 8855473103149164445786) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1957999) (lf 138002265931850) (lf 1957999) (lf 1957999)) (lf 3424627))) (node (node (node (lf 10000343173) (lf 868363) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652230) (lf 125358687682646) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120960037978252) (lf 1103475377126588436) (lf 120960037978252) (lf 120960037978252)) (node (lf 17114783975) (lf 108861046964236) (lf 17114783975) (lf 17114783975))) (node (node (lf 1187975) (lf 1409180) (lf 1187975) (lf 1187975)) (node (lf 1080969475564863632) (lf 954873085050912840) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 103367511405016791359471638) (lf 1103486373048336416) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326223) (lf 7969849211738563002400) (lf 3326223) (lf 3326223))) (node (node (lf 84023517546408279781031942) (lf 131954281152552) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115221553312) (lf 9371981927318366765128) (lf 106115221553312) (lf 106115221553312)) (node (lf 193520355442768) (lf 1130514568956166192) (lf 193520355442768) (lf 193520355442768)) (node (lf 3244369) (lf 108863999836230) (lf 3244369) (lf 3244369))) (node (node (lf 4228112411) (lf 1035944474071318612) (lf 4228112411) (lf 4228112411)) (node (lf 118211393151171) (lf 1130480481410842632) (lf 118211393151171) (lf 118211393151171)) (node (lf 132507192058063) (lf 16443441240) (lf 132507192058063) (lf 132507192058063)) (lf 3441023))) (node (node (node (lf 1237127) (lf 100064887128118) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 139653278580836) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843434569) (lf 1130491477466808342) (lf 62127843434569) (lf 62127843434569)) (node (lf 136905573990584) (lf 891794095449096212) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 2214731789) (lf 16107405424) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091735) (lf 1035944475413495892) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882121) (lf 1130500274499485732) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244321) (lf 972867685774458916) (lf 3244321) (lf 3244321))) (node (node (lf 14563860617) (lf 1117009263874179112) (lf 14563860617) (lf 14563860617)) (node (lf 1613893) (lf 9372062994310682837068) (lf 1613893) (lf 1613893)) (node (lf 195719848542244) (lf 138002266783818) (lf 195719848542244) (lf 195719848542244)) (node (lf 3318163) (lf 972881979022901310) (lf 3318163) (lf 3318163))) (node (node (lf 12953329823) (lf 116560447045686) (lf 12953329823) (lf 12953329823)) (node (lf 44535120437257) (lf 1130507969201946632) (lf 44535120437257) (lf 44535120437257)) (node (lf 1657386792661942320) (lf 82472499068936) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 11543052295)))) (node (node (node (node (lf 1106053) (lf 136350985707640) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 112163608428616) (lf 15235113123) (lf 15235113123)) (node (lf 99740291179273090748661770) (lf 1130491476795719692) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023651) (lf 104462731952136) (lf 2023651) (lf 2023651))) (node (node (lf 1269899) (lf 1117002667811340360) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 7822320307239519846454) (lf 11879702695) (lf 11879702695)) (node (lf 14430134419) (lf 1103469879971020826) (lf 14430134419) (lf 14430134419)) (node (lf 3227907) (lf 7305766419586253045782) (lf 3227907) (lf 3227907))) (node (node (lf 10134659219) (lf 139648446742634) (lf 10134659219) (lf 10134659219)) (node (lf 352283) (lf 9150503904843137646664) (lf 352283) (lf 352283)) (node (lf 1558297154224275482) (lf 1103489671985922086) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3391803) (lf 130853024677926) (lf 3391803) (lf 3391803))) (node (node (lf 6107127827) (lf 1573036) (lf 6107127827) (lf 6107127827)) (node (lf 125908377215173) (lf 8855419057754612645974) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720846534) (lf 134703328395332) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3457387) (lf 13288325190) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1089541) (lf 14362435670) (lf 1089541) (lf 1089541)) (node (lf 30239724199971) (lf 131955086458956) (lf 30239724199971) (lf 30239724199971)) (node (lf 1495239061920104516) (lf 16442818572) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 8121147479) (lf 130851011411976) (lf 8121147479) (lf 8121147479))) (node (node (lf 6346382602072256233604) (lf 1080983766665396314) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1369155862660448272) (lf 9371909859828724056118) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 9002984002601856041108) (lf 137999044821018) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326217) (lf 855768597904474138) (lf 3326217) (lf 3326217))) (node (node (lf 10537312389) (lf 14630469672) (lf 10537312389) (lf 10537312389)) (node (lf 1144019871287656622) (lf 8486484168583169130568) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6376087631) (lf 1130514568553513002) (lf 6376087631) (lf 6376087631)) (node (lf 3490121) (lf 11811815472) (lf 3490121) (lf 3490121))) (node (node (lf 121506572181645) (lf 1035927981396901942) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687899719) (lf 1144034160576118874) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856929839) (lf 16443326538) (lf 62129856929839) (lf 62129856929839)) (lf 3408249))) (node (node (node (lf 11074117765) (lf 16644104312) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663433) (lf 136353804124246) (lf 26940786663433) (lf 26940786663433)) (node (lf 6376005711) (lf 1103486372243030036) (lf 6376005711) (lf 6376005711)) (node (lf 16577781943) (lf 130851279847436) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302667) (lf 136350985846904) (lf 1302667) (lf 1302667)) (node (lf 12282388627) (lf 1035937878343729224) (lf 12282388627) (lf 12282388627)) (node (lf 1108004270019068102) (lf 1130514567882424352) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3162391) (lf 111061412429856) (lf 3162391) (lf 3162391))) (node (node (lf 12282224791) (lf 1026930672914726952) (lf 12282224791) (lf 12282224791)) (node (lf 5033746499) (lf 9150666034429723279432) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 1130522265537675312) (lf 6913040483) (lf 6913040483)) (node (lf 3424597) (lf 13557497930) (lf 3424597) (lf 3424597))) (node (node (lf 6375858207) (lf 1080983768879988826) (lf 6375858207) (lf 6375858207)) (node (lf 8486430125394151096454) (lf 1130485978969063432) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140203773452495) (lf 138004682096734) (lf 140203773452495) (lf 140203773452495)) (lf 11544002699))) (node (node (node (lf 40134925950981) (lf 109964048785480) (lf 40134925950981) (lf 40134925950981)) (node (lf 96768634470564) (lf 139653412798566) (lf 96768634470564) (lf 96768634470564)) (node (lf 7583965261) (lf 1130494776001740822) (lf 7583965261) (lf 7583965261)) (node (lf 2007261) (lf 972858889278717972) (lf 2007261) (lf 2007261))) (node (node (lf 3288473609) (lf 1035927980323160118) (lf 3288473609) (lf 3288473609)) (node (lf 100617327796375) (lf 1117010368217940054) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901705) (lf 1103489671851704356) (lf 8120901705) (lf 8120901705)) (node (lf 3211559) (lf 7969786164642314584102) (lf 3211559) (lf 3211559))) (node (node (lf 14563942549) (lf 1026940568519524392) (lf 14563942549) (lf 14563942549)) (node (lf 46734412161093) (lf 9150548947436481200212) (lf 46734412161093) (lf 46734412161093)) (node (lf 134155788370084) (lf 138003206307928) (lf 134155788370084) (lf 134155788370084)) (node (lf 3473761) (lf 118760007204926) (lf 3473761) (lf 3473761))) (node (node (lf 12953329809) (lf 126456051843126) (lf 12953329809) (lf 12953329809)) (node (lf 12101460473106039078920) (lf 1130514566271811592) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16175186096) (lf 720650712538939400) (lf 16175186096) (lf 16175186096)) (lf 1138728))))) (node (node (node (node (node (lf 286725) (lf 126452897726504) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 13423345736) (lf 2886000675) (lf 2886000675)) (node (lf 118760746303684) (lf 134699301978120) (lf 118760746303684) (lf 118760746303684)) (node (lf 974899) (lf 7969741112153366380552) (lf 974899) (lf 974899))) (node (node (lf 9740205152083120300038) (lf 117660630179926) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3288719403) (lf 139654083887216) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 1130507970141470742) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884563640382) (lf 7010456384819777716246) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 9731940489) (lf 12886179946) (lf 9731940489) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 1080983770222166106) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384969) (lf 1103500666968145956) (lf 14564384969) (lf 14564384969)) (node (lf 3162411) (lf 12349390886) (lf 3162411) (lf 3162411))) (node (node (lf 14563942537) (lf 1144034160575987752) (lf 14563942537) (lf 14563942537)) (node (lf 55530505150469) (lf 1035944469642133588) (lf 55530505150469) (lf 55530505150469)) (node (lf 61029808136231) (lf 138004682702958) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424613) (lf 108864805060676) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1138823) (lf 1572999) (lf 1138823) (lf 1138823)) (node (lf 125905692565667) (lf 126457259802696) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416439491) (lf 1130496974353940492) (lf 120410416439491) (lf 120410416439491)) (node (lf 2056371) (lf 891787498379329544) (lf 2056371) (lf 2056371))) (node (node (lf 9887797105876965343236) (lf 963886874261880843) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16040452267) (lf 9150485880549023481910) (lf 16040452267) (lf 16040452267)) (node (lf 48933972369477) (lf 1130496975293464602) (lf 48933972369477) (lf 48933972369477)) (node (lf 3326211) (lf 891795195900248086) (lf 3326211) (lf 3326211))) (node (node (lf 12013723795) (lf 125355869110312) (lf 12013723795) (lf 12013723795)) (node (lf 8523341879) (lf 954873079279550536) (lf 8523341879) (lf 8523341879)) (node (lf 1126020867820175514) (lf 1103500667102363686) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3227973) (lf 111062083518506) (lf 3227973) (lf 3227973))) (node (node (lf 711654513434574986) (lf 14631141466) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125907840311429) (lf 9371981935014948159574) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870067985174806694) (lf 134703462613062) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408241) (lf 130855440597066) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1409392645) (lf 15301640199) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 125358553464916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713566560397) (lf 1130488178797658132) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798679) (lf 91268860657676) (lf 7986798679) (lf 7986798679))) (node (node (lf 253963) (lf 1080990363735162982) (lf 253963) (lf 253963)) (node (lf 132504104607917) (lf 9371927874227233570870) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232775720983) (lf 1103473178908606496) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293453) (lf 91270202834976) (lf 3293453) (lf 3293453))) (node (node (lf 1237015) (lf 16643981352) (lf 1237015) (lf 1237015)) (node (lf 106115691389089) (lf 8486529204579442917448) (lf 106115691389089) (lf 106115691389089)) (node (lf 8523604047) (lf 16443064362) (lf 8523604047) (lf 8523604047)) (node (lf 3342667) (lf 909831590682116158) (lf 3342667) (lf 3342667))) (node (node (lf 990879889489035404) (lf 12886311018) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 98531217821735768159698950) (lf 1117019159479009382) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076833871) (lf 16442441808) (lf 61030076833871) (lf 61030076833871)) (lf 3539321))) (node (node (node (lf 7231862348606289805445) (lf 17046683659) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7181033515) (lf 131956025983066) (lf 7181033515) (lf 7181033515)) (node (lf 6375989319) (lf 137998642053140) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161176) (lf 93468420816916) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695879) (lf 13691486284) (lf 1695879) (lf 1695879)) (node (lf 11437260579116744491030) (lf 963882483328925772) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1108003719927611542) (lf 134700912590880) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326231) (lf 7969741127546529169444) (lf 3326231) (lf 3326231))) (node (node (lf 10134659209) (lf 1117004865827602472) (lf 10134659209) (lf 10134659209)) (node (lf 15235326147) (lf 8855392030659290234956) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 134702926594110) (lf 15369789635) (lf 15369789635)) (node (lf 3490135) (lf 1507422) (lf 3490135) (lf 3490135))) (node (node (lf 12819095707) (lf 1144040760733057126) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453701) (lf 1130493675550572552) (lf 44535120453701) (lf 44535120453701)) (node (lf 1144046262788145326) (lf 828743704423596040) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 100066028249142)))) (node (node (node (node (lf 155659) (lf 131950724382760) (lf 155659) (lf 155659)) (node (lf 11476967587) (lf 14631305306) (lf 11476967587) (lf 11476967587)) (node (lf 118760746303624) (lf 1130534357481406472) (lf 118760746303624) (lf 118760746303624)) (node (lf 1666396739890462770) (lf 96766150443016) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 900799099506311300) (lf 139650862661643) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154468903) (lf 954868686333313078) (lf 3154468903) (lf 3154468903)) (node (lf 6107586579) (lf 137998776270870) (lf 6107586579) (lf 6107586579)) (node (lf 1148555360443678910) (lf 91269531746326) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 11879456905) (lf 119857237278810) (lf 11879456905) (lf 11879456905)) (node (lf 136902151184567) (lf 131954281152618) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711885013) (lf 16845668388) (lf 16711885013) (lf 16711885013)) (node (lf 3211569) (lf 108862791794726) (lf 3211569) (lf 3211569))) (node (node (lf 972865490509791368) (lf 1144040757645852712) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 117111478853827) (lf 1144030862041235540) (lf 117111478853827) (lf 117111478853827)) (node (lf 13208400242012120989734) (lf 138001460625470) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3408231) (lf 13154107460) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1204363) (lf 13422362635) (lf 1204363) (lf 1204363)) (node (lf 125355399856260) (lf 139651399532616) (lf 125355399856260) (lf 125355399856260)) (node (lf 981896882577490058) (lf 1130507969470382092) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9224480056518695862450) (lf 909801896888844296) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 95118293082253) (lf 1144030862645379156) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 7896161326730020814902) (lf 1450033) (lf 1450033)) (node (lf 1531272257522401300) (lf 1130507970409906202) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3547567) (lf 972859989193064470) (lf 3547567) (lf 3547567))) (node (node (lf 7748434236364146507923) (lf 136350985551912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691372703) (lf 8043744296414825070664) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832853197) (lf 16845684774) (lf 14832853197) (lf 14832853197)) (node (lf 3211591) (lf 855785096081817648) (lf 3211591) (lf 3211591))) (node (node (lf 981871590588432522) (lf 16107536496) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412634141899923931268) (lf 9372062999808240975958) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1630363545428901930) (lf 16443293766) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3506545) (lf 14496284760) (lf 3506545) (lf 3506545)))) (node (node (node (lf 4630683653) (lf 15435874315) (lf 4630683653) (lf 4630683653)) (node (lf 819750800901554310) (lf 136353669906516) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713499443340) (lf 1130493676355878932) (lf 112713499443340) (lf 112713499443340)) (node (lf 16712130791) (lf 972878683977744396) (lf 16712130791) (lf 16712130791))) (node (node (lf 647215) (lf 1144050653854679160) (lf 647215) (lf 647215)) (node (lf 1080969475564880044) (lf 9372026953419035902006) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 52232641372183) (lf 1130500274231050272) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244303) (lf 12349341728) (lf 3244303) (lf 3244303))) (node (node (lf 10256777031044682629126) (lf 117660629778472) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115624272048) (lf 1035937872572366920) (lf 106115624272048) (lf 106115624272048)) (node (lf 6376071201) (lf 1130507971886301232) (lf 6376071201) (lf 6376071201)) (node (lf 3490125) (lf 909834889216999492) (lf 3490125) (lf 3490125))) (node (node (lf 4228128799) (lf 112161729626188) (lf 4228128799) (lf 4228128799)) (node (lf 118211393167559) (lf 1144050653250650218) (lf 118211393167559) (lf 118211393167559)) (node (lf 110621361578709332567638062) (lf 138004682096720) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3359103))) (node (node (node (lf 319495) (lf 954863185621057590) (lf 319495) (lf 319495)) (node (lf 94569476931722) (lf 15301689444) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040714443) (lf 1103466581167652886) (lf 16040714443) (lf 16040714443)) (node (lf 136905708437688) (lf 12349243412) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 7600842271574581133446) (lf 15302099044) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503480342) (lf 1144026468424073292) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526426882133) (lf 1130534359092019232) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277083) (lf 855785095276511268) (lf 3277083) (lf 3277083))) (node (node (lf 12416458903) (lf 1035944469373550632) (lf 12416458903) (lf 12416458903)) (node (lf 14161633475) (lf 9371981929517390020684) (lf 14161633475) (lf 14161633475)) (node (lf 1035953273856082082) (lf 134703463465030) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473755) (lf 891817186132803646) (lf 3473755) (lf 3473755))) (node (node (lf 158331889238032) (lf 12886392886) (lf 158331889238032) (lf 158331889238032)) (node (lf 44535120453641) (lf 1130500272620437512) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856716849) (lf 81372987424776) (lf 62129856716849) (lf 62129856716849)) (lf 117658214260822)))) (node (node (node (node (lf 548883) (lf 119858311290970) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 16107700336) (lf 12013854883) (lf 12013854883)) (node (lf 58829979639883) (lf 1130485979237498892) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007251) (lf 101164197216264) (lf 2007251) (lf 2007251))) (node (node (lf 352267) (lf 954873081494143048) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 1116998272918945846) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 16442900502) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 101165136740374) (lf 3187075) (lf 3187075))) (node (node (lf 1543675923) (lf 126454307045478) (lf 1543675923) (lf 1543675923)) (node (lf 516139) (lf 1144046259633373296) (lf 516139) (lf 516139)) (node (lf 52232909905995) (lf 134702523793446) (lf 52232909905995) (lf 52232909905995)) (node (lf 3359031) (lf 118758396592166) (lf 3359031) (lf 3359031))) (node (node (lf 972878685320413320) (lf 1117024657037197352) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 125908377182403) (lf 8412697199984778100822) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941351) (lf 16443228222) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359083) (lf 13288210502) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597587) (lf 14228217940) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 125358016593996) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921869) (lf 137998105182220) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023543) (lf 972852292611670024) (lf 2023543) (lf 2023543))) (node (node (lf 112710479093893) (lf 1117010364392734806) (lf 112710479093893) (lf 112710479093893)) (node (lf 11216124826914795094032) (lf 8412679167994082541622) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 121510330671253) (lf 137999044706330) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227913) (lf 93468823470106) (lf 3227913) (lf 3227913))) (node (node (lf 10537312403) (lf 13690830888) (lf 10537312403) (lf 10537312403)) (node (lf 140200551833775) (lf 9150548940839411433544) (lf 140200551833775) (lf 140200551833775)) (node (lf 14832738461) (lf 1130507971483648042) (lf 14832738461) (lf 14832738461)) (node (lf 3342663) (lf 108863462883376) (lf 3342663) (lf 3342663))) (node (node (lf 121506572230797) (lf 918834391085056054) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630279) (lf 9150621008329054142554) (lf 1630279) (lf 1630279)) (node (lf 62129856929895) (lf 1103500669518282826) (lf 62129856929895) (lf 62129856929895)) (lf 3506547))) (node (node (node (lf 11074084997) (lf 1138794) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 126458199326806) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 1130496974890811412) (lf 1695823) (lf 1695823)) (node (lf 17114783959) (lf 9395896332) (lf 17114783959) (lf 17114783959))) (node (node (lf 1302673) (lf 100067102130230) (lf 1302673) (lf 1302673)) (node (lf 450611) (lf 963880284305670216) (lf 450611) (lf 450611)) (node (lf 135804250415303) (lf 1130507970812559392) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178773) (lf 855771896439357472) (lf 3178773) (lf 3178773))) (node (node (lf 10671546515) (lf 139650862661672) (lf 10671546515) (lf 10671546515)) (node (lf 1597507) (lf 1080973869248757832) (lf 1597507) (lf 1597507)) (node (lf 193520355442720) (lf 134701986218032) (lf 193520355442720) (lf 193520355442720)) (node (lf 3342673) (lf 108863999950918) (lf 3342673) (lf 3342673))) (node (node (lf 6375596059) (lf 1144030865128407124) (lf 6375596059) (lf 6375596059)) (node (lf 127008023044291) (lf 1103463281693196296) (lf 127008023044291) (lf 127008023044291)) (node (lf 132507192058031) (lf 16846094424) (lf 132507192058031) (lf 132507192058031)) (lf 3473791))) (node (node (node (lf 1368199) (lf 1080963975456096310) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 15435907174) (lf 95119232770189) (lf 95119232770189)) (node (lf 7583965263) (lf 1103472078725873686) (lf 7583965263) (lf 7583965263)) (node (lf 2089211) (lf 7969885233938512265236) (lf 2089211) (lf 2089211))) (node (node (lf 3288473613) (lf 16644276344) (lf 3288473613) (lf 3288473613)) (node (lf 101717107859607) (lf 1117009268706312276) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385289) (lf 134702523777060) (lf 5973385289) (lf 5973385289)) (node (lf 3277089) (lf 118758262374436) (lf 3277089) (lf 3277089))) (node (node (lf 14564139159) (lf 981902372551442472) (lf 14564139159) (lf 14564139159)) (node (lf 46734412128323) (lf 8043744303011894837332) (lf 46734412128323) (lf 46734412128323)) (node (lf 195719848296484) (lf 16443179088) (lf 195719848296484) (lf 195719848296484)) (node (lf 3375457) (lf 104459913527358) (lf 3375457) (lf 3375457))) (node (node (lf 10805813393) (lf 117659958689846) (lf 10805813393) (lf 10805813393)) (node (lf 48933166948361) (lf 1130511267736879112) (lf 48933166948361) (lf 48933166948361)) (node (lf 202317723467824) (lf 7305604282303086018568) (lf 202317723467824) (lf 202317723467824)) (lf 11543052299)))) (node (node (node (node (lf 1138821) (lf 139649520590974) (lf 1138821) (lf 1138821)) (node (lf 8338730055520019054755) (lf 116561655005256) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385855918090) (lf 1103472078054785036) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023635) (lf 7305793433487435923464) (lf 2023635) (lf 2023635))) (node (node (lf 1400971) (lf 1144024265575612488) (lf 1400971) (lf 1400971)) (node (lf 12819243183) (lf 7896107283534492270646) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 1130491477735243802) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 7969849206241004863510) (lf 3252619) (lf 3252619))) (node (node (lf 10403094675) (lf 1144046257217454192) (lf 10403094675) (lf 10403094675)) (node (lf 4228276267) (lf 7896161336625625464904) (lf 4228276267) (lf 4228276267)) (node (lf 1558297154224209946) (lf 1130512369261789222) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244351) (lf 972878685991010346) (lf 3244351) (lf 3244351))) (node (node (lf 10404368998033136959498) (lf 13423181896) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 117111478853765) (lf 9150566962934502342742) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108016365720846502) (lf 1103500669115629636) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3506539) (lf 130855172161606) (lf 3506539) (lf 3506539)))) (node (node (node (lf 872488965) (lf 14630469639) (lf 872488965) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 136353133035596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1495239061920104460) (lf 1130534357749841932) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8121147447) (lf 81373255860236) (lf 8121147447) (lf 8121147447))) (node (node (lf 7526974222789667537028) (lf 1117012563684425818) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751783085) (lf 8412697182392592056374) (lf 106114751783085) (lf 106114751783085)) (node (lf 9003002017000365523092) (lf 16845586458) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178765) (lf 108861986488346) (lf 3178765) (lf 3178765))) (node (node (lf 14295474325) (lf 15301640232) (lf 14295474325) (lf 14295474325)) (node (lf 1144019871287656606) (lf 981894677043822664) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 8523604059) (lf 138000118448170) (lf 8523604059) (lf 8523604059)) (node (lf 3162443) (lf 972874282844225584) (lf 3162443) (lf 3162443))) (node (node (lf 720662262378037388) (lf 100067101720630) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 56630687883331) (lf 9372026973210245202010) (lf 56630687883331) (lf 56630687883331)) (node (lf 69826572574823) (lf 16845979722) (lf 69826572574823) (lf 69826572574823)) (lf 3424633))) (node (node (node (lf 13221601413) (lf 16643981323) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 139652339056726) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449747535) (lf 1130507970007253012) (lf 7449747535) (lf 7449747535)) (node (lf 16577650871) (lf 675621314274443284) (lf 16577650871) (lf 16577650871))) (node (node (lf 1433739) (lf 139649520730238) (lf 1433739) (lf 1433739)) (node (lf 100067571941522) (lf 109964048547912) (lf 100067571941522) (lf 100067571941522)) (node (lf 972895731106496662) (lf 134700912476192) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3211543) (lf 10738073632) (lf 3211543) (lf 3211543))) (node (node (lf 14429905047) (lf 954875276826345512) (lf 14429905047) (lf 14429905047)) (node (lf 5570617411) (lf 9372026963314640552008) (lf 5570617411) (lf 5570617411)) (node (lf 7181475939) (lf 138000521216048) (lf 7181475939) (lf 7181475939)) (node (lf 3473749) (lf 118759604551760) (lf 3473749) (lf 3473749))) (node (node (lf 10805829787) (lf 1144034163663290458) (lf 10805829787) (lf 10805829787)) (node (lf 8486466154191170060422) (lf 1130488177992351752) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140203773452463) (lf 16443621486) (lf 140203773452463) (lf 140203773452463)) (lf 1277959))) (node (node (node (lf 9740061023700435124228) (lf 109964048269323) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 96768634470540) (lf 16107044970) (lf 96768634470540) (lf 96768634470540)) (node (lf 7583965257) (lf 1130496975025029142) (lf 7583965257) (lf 7583965257)) (node (lf 16779215068) (lf 9932767252) (lf 16779215068) (lf 16779215068))) (node (node (lf 5435957257) (lf 100066027978806) (lf 5435957257) (lf 5435957257)) (node (lf 105015642742935) (lf 1144031965982212182) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441764553) (lf 1103490771363348516) (lf 119311441764553) (lf 119311441764553)) (node (lf 3227943) (lf 96768163708966) (lf 3227943) (lf 3227943))) (node (node (lf 12416360585) (lf 1035947767908483112) (lf 12416360585) (lf 12416360585)) (node (lf 55530505183301) (lf 8412697198885266473044) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099004218327990436) (lf 16443179102) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490145) (lf 12751454270) (lf 3490145) (lf 3490145))) (node (node (lf 864779649745649808) (lf 12214681654) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 119310502125765) (lf 134699301863432) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175186096) (lf 87970057289736) (lf 16175186096) (lf 16175186096)) (lf 109960223064104))))) (node (node (node (node (node (lf 548869) (lf 126450682626059) (lf 548869) (lf 548869)) (node (lf 3422871587) (lf 13691781196) (lf 3422871587) (lf 3422871587)) (node (lf 972888033719779464) (lf 137997836861448) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 811091) (lf 747672311242735624) (lf 811091) (lf 811091))) (node (node (lf 9731907717) (lf 126456723202150) (lf 9731907717) (lf 9731907717)) (node (lf 3288719399) (lf 139654620758136) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 1130512368188047382) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563509310) (lf 693636812295585814) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10805715085) (lf 963886878959517780) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651826838) (lf 1117012567241195610) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885015) (lf 134701181026340) (lf 16711885015) (lf 16711885015)) (node (lf 3195179) (lf 104464745218086) (lf 3195179) (lf 3195179))) (node (node (lf 14564139169) (lf 1035953265466703912) (lf 14564139169) (lf 14564139169)) (node (lf 97926090784102505085681668) (lf 8855473099850629562452) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13208400242012121219142) (lf 1130511271360757822) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457381) (lf 972885277557784644) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1204359) (lf 1572875) (lf 1204359) (lf 1204359)) (node (lf 125905692565637) (lf 13422641224) (lf 125905692565637) (lf 125905692565637)) (node (lf 8043708269824413548682) (lf 1103478675124649996) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859795) (lf 7969885227341442498568) (lf 1859795) (lf 1859795))) (node (node (lf 9887797105876965343236) (lf 963886877818667092) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12819226791) (lf 8855355989767643299894) (lf 12819226791) (lf 12819226791)) (node (lf 48933972254741) (lf 1130500273828397082) (lf 48933972254741) (lf 48933972254741)) (node (lf 3350935) (lf 108861718052886) (lf 3350935) (lf 3350935))) (node (node (lf 14161207443) (lf 126455380754472) (lf 14161207443) (lf 14161207443)) (node (lf 8523341871) (lf 8855392028460266979400) (lf 8523341871) (lf 8523341871)) (node (lf 9224362949183415074970) (lf 1130522264866586662) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293509) (lf 11409162282) (lf 3293509) (lf 3293509))) (node (node (lf 8043492070650799079562) (lf 15302230116) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377182341) (lf 1080981565830152278) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076604459) (lf 138001997496390) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441009) (lf 14496235600) (lf 3441009) (lf 3441009)))) (node (node (node (lf 2483134469) (lf 15301640203) (lf 2483134469) (lf 2483134469)) (node (lf 100617059360931) (lf 126458065109076) (lf 100617059360931) (lf 100617059360931)) (node (lf 121509793849485) (lf 1103469879568367636) (lf 121509793849485) (lf 121509793849485)) (node (lf 7986798647) (lf 882806691430170636) (lf 7986798647) (lf 7986798647))) (node (node (lf 253959) (lf 1144040758250029158) (lf 253959) (lf 253959)) (node (lf 132503030833297) (lf 8486529194683838267446) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106488855) (lf 1130494776672829472) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326221) (lf 96767761055776) (lf 3326221) (lf 3326221))) (node (node (lf 47832446984211) (lf 17046683688) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115691323553) (lf 1026930673317609544) (lf 106115691323553) (lf 106115691323553)) (node (lf 8523603999) (lf 16845717546) (lf 8523603999) (lf 8523603999)) (node (lf 3375437) (lf 972881985465417790) (lf 3375437) (lf 3375437))) (node (node (lf 1302559) (lf 954873083708735560) (lf 1302559) (lf 1302559)) (node (lf 113812943986883) (lf 9150666050922397696102) (lf 113812943986883) (lf 113812943986883)) (node (lf 69826438324303) (lf 16845094992) (lf 69826438324303) (lf 69826438324303)) (lf 3187075))) (node (node (node (lf 1105927) (lf 105565331185718) (lf 1105927) (lf 1105927)) (node (lf 10994736874783047434250) (lf 136354072559706) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449731143) (lf 16442884116) (lf 7449731143) (lf 7449731143)) (node (lf 25233924184) (lf 96766955749396) (lf 25233924184) (lf 25233924184))) (node (node (lf 1433759) (lf 14228357204) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578662) (lf 1026932878112227404) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1777753) (lf 137999447474208) (lf 1777753) (lf 1777753)) (node (lf 3162395) (lf 91270471270436) (lf 3162395) (lf 3162395))) (node (node (lf 12416376981) (lf 963886874261880872) (lf 12416376981) (lf 12416376981)) (node (lf 13624729795) (lf 8855419052257054507084) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 138001461477438) (lf 15369789603) (lf 15369789603)) (node (lf 3359067) (lf 15973417070) (lf 3359067) (lf 3359067))) (node (node (lf 12819095703) (lf 131952938975338) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964805) (lf 1130494775062216712) (lf 48933166964805) (lf 48933166964805)) (node (lf 9372026984762097385646) (lf 7305577260705321746440) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 109961632866376)))) (node (node (node (node (lf 286731) (lf 1409159) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 15302393956) (lf 12013838499) (lf 12013838499)) (node (lf 118760746287240) (lf 1103463281961631756) (lf 118760746287240) (lf 118760746287240)) (node (lf 2023669) (lf 855785093397463048) (lf 2023669) (lf 2023669))) (node (node (lf 1138699) (lf 954873077803057159) (lf 1138699) (lf 1138699)) (node (lf 4228243499) (lf 963875885588070454) (lf 4228243499) (lf 4228243499)) (node (lf 14430150867) (lf 1103500666028621846) (lf 14430150867) (lf 14430150867)) (node (lf 140204511772862) (lf 93468555034646) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 11879587985) (lf 1080983767806247002) (lf 11879587985) (lf 11879587985)) (node (lf 16711622839) (lf 136352327729258) (lf 16711622839) (lf 16711622839)) (node (lf 16711885001) (lf 1130534359360454692) (lf 16711885001) (lf 16711885001)) (node (lf 3244337) (lf 111061815083046) (lf 3244337) (lf 3244337))) (node (node (lf 972878685320429716) (lf 131948912394280) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 125907571876035) (lf 9150666041026793046100) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526599) (lf 1103500668712976446) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424615) (lf 130855037943876) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1335435) (lf 13691347020) (lf 1335435) (lf 1335435)) (node (lf 125355869642884) (lf 116561923440716) (lf 125355869642884) (lf 125355869642884)) (node (lf 981897982089117834) (lf 1130512367516958732) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2040053) (lf 972852292208951304) (lf 2040053) (lf 2040053))) (node (node (lf 112710479126669) (lf 981902375571374166) (lf 112710479126669) (lf 112710479126669)) (node (lf 62125695688745) (lf 8412670160794827784246) (lf 62125695688745) (lf 62125695688745)) (node (lf 119311307530437) (lf 1130511268944838682) (lf 119311307530437) (lf 119311307530437)) (node (lf 3383707) (lf 118757322850326) (lf 3383707) (lf 3383707))) (node (node (lf 1220629) (lf 139649520484392) (lf 1220629) (lf 1220629)) (node (lf 140200686117047) (lf 8486466154184659615816) (lf 140200686117047) (lf 140200686117047)) (node (lf 14832853149) (lf 1130534359494672422) (lf 14832853149) (lf 14832853149)) (node (lf 3227975) (lf 972878686393663536) (lf 3227975) (lf 3227975))) (node (node (lf 88521223397525) (lf 16644407416) (lf 88521223397525) (lf 88521223397525)) (node (lf 8412670170696942895236) (lf 9371972930014716657754) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1630361895557480490) (lf 16845946950) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3359091) (lf 130856380121176) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630814725) (lf 868359) (lf 4630814725) (lf 4630814725)) (node (lf 1035923583015338118) (lf 139652204838996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120960038027404) (lf 1103473178103300116) (lf 120960038027404) (lf 120960038027404)) (node (lf 16712130775) (lf 12349177868) (lf 16712130775) (lf 16712130775))) (node (node (lf 81605370723245044590002182) (lf 1277992) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1080961229026328720) (lf 9372062982216054931510) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103367511432038939215151174) (lf 134702523744288) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260687) (lf 1071957877122252832) (lf 3260687) (lf 3260687))) (node (node (lf 10256777044238822162438) (lf 126456722931752) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 106115624272032) (lf 8855473093253559795784) (lf 106115624272032) (lf 106115624272032)) (node (lf 6376005665) (lf 1103489672657010736) (lf 6376005665) (lf 6376005665)) (node (lf 3178833) (lf 107764488208452) (lf 3178833) (lf 3178833))) (node (node (lf 6375612447) (lf 1144026467081896012) (lf 6375612447) (lf 6375612447)) (node (lf 127007486189767) (lf 9372063014101892137072) (lf 127007486189767) (lf 127007486189767)) (node (lf 110621361578709332299202606) (lf 134704670687320) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3383707))) (node (node (node (lf 581639) (lf 963870384875814966) (lf 581639) (lf 581639)) (node (lf 95668988559498) (lf 131956697071716) (lf 95668988559498) (lf 95668988559498)) (node (lf 16040714439) (lf 1130488178931875862) (lf 16040714439) (lf 16040714439)) (node (lf 1121531563521802424) (lf 104463537258516) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1187857) (lf 15436316774) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 963886881375436884) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401673) (lf 1130494776941264932) (lf 5973401673) (lf 5973401673)) (node (lf 3178785) (lf 12349374500) (lf 3178785) (lf 3178785))) (node (node (lf 14563942551) (lf 116555346772008) (lf 14563942551) (lf 14563942551)) (node (lf 15235375299) (lf 1117004865827848268) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 138001998348358) (lf 1876069) (lf 1876069)) (node (lf 3490139) (lf 108864402407486) (lf 3490139) (lf 3490139))) (node (node (lf 10805829789) (lf 109963377180726) (lf 10805829789) (lf 10805829789)) (node (lf 48933166964745) (lf 134702523547656) (lf 48933166964745) (lf 48933166964745)) (node (lf 202317723713616) (lf 7305586267904576503816) (lf 202317723713616) (lf 202317723713616)) (lf 119857237549146)))) (node (node (node (node (lf 548899) (lf 126455381057638) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 16644571256) (lf 15235080355) (lf 15235080355)) (node (lf 58829979607107) (lf 1130488178260787212) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007219) (lf 972878683709308936) (lf 2007219) (lf 2007219))) (node (node (lf 614411) (lf 963880280480464968) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 1144019870683217974) (lf 7449600047) (lf 7449600047)) (node (lf 14698602707) (lf 16845553686) (lf 14698602707) (lf 14698602707)) (node (lf 3195139) (lf 101165136855062) (lf 3195139) (lf 3195139))) (node (node (lf 1812111379) (lf 1144040759659315302) (lf 1812111379) (lf 1812111379)) (node (lf 516123) (lf 1144050657679884408) (lf 516123) (lf 516123)) (node (lf 52232909840411) (lf 138001058676774) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424567) (lf 11140841510) (lf 3424567) (lf 3424567))) (node (node (lf 1269787) (lf 1144046255204073512) (lf 1269787) (lf 1269787)) (node (lf 117111747322053) (lf 8486484176279750525014) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143297191) (lf 16845881406) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391851) (lf 972886377472131142) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597603) (lf 14362402902) (lf 1597603) (lf 1597603)) (node (lf 56628003282983) (lf 126457528238156) (lf 56628003282983) (lf 56628003282983)) (node (lf 42336231399437) (lf 1103500665357533196) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523817079) (lf 118756383326216) (lf 8523817079) (lf 8523817079))) (node (node (lf 112711552835717) (lf 1144031962157006934) (lf 112711552835717) (lf 112711552835717)) (node (lf 1369155862660497424) (lf 8486466144289054965814) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9003002018649834406084) (lf 1103500666297057306) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260681) (lf 972878684917268506) (lf 3260681) (lf 3260681))) (node (node (lf 14295408787) (lf 14227767336) (lf 14295408787) (lf 14295408787)) (node (lf 140200551833759) (lf 9371909869724328706120) (lf 140200551833759) (lf 140200551833759)) (node (lf 995415378645057692) (lf 1130511270018580522) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3424585) (lf 909823888060923952) (lf 3424585) (lf 3424585))) (node (node (lf 88521223348365) (lf 963870387358842934) (lf 88521223348365) (lf 88521223348365)) (node (lf 47833655337027) (lf 9371981937213971415130) (lf 47833655337027) (lf 47833655337027)) (node (lf 69826572574827) (lf 1130522267282505802) (lf 69826572574827) (lf 69826572574827)) (lf 3252619))) (node (node (node (lf 13221568645) (lf 16107266160) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663461) (lf 14362165334) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465227) (lf 1130500273425743892) (lf 5436465227) (lf 5436465227)) (node (lf 17114783927) (lf 972854491634925580) (lf 17114783927) (lf 17114783927))) (node (node (lf 1433745) (lf 119858311430234) (lf 1433745) (lf 1433745)) (node (lf 3691405347) (lf 981894682815184968) (lf 3691405347) (lf 3691405347)) (node (lf 118211661586583) (lf 1103489671583268896) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195157) (lf 104464342564896) (lf 3195157) (lf 3195157))) (node (node (lf 12282159251) (lf 918844280247222312) (lf 12282159251) (lf 12282159251)) (node (lf 4765294659) (lf 1117002666804592712) (lf 4765294659) (lf 4765294659)) (node (lf 193519952724000) (lf 138000521101360) (lf 193519952724000) (lf 193519952724000)) (node (lf 3375445) (lf 13289062470) (lf 3375445) (lf 3375445))) (node (node (lf 4228112407) (lf 1144031964640034902) (lf 4228112407) (lf 4228112407)) (node (lf 127008023109831) (lf 1130484879457419272) (lf 127008023109831) (lf 127008023109831)) (node (lf 140203907735759) (lf 2007134) (lf 140203907735759) (lf 140203907735759)) (lf 3506559))) (node (node (node (lf 1630343) (lf 1144014369970962486) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 131956831289446) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448841) (lf 1130493676490096662) (lf 5436448841) (lf 5436448841)) (node (lf 2056411) (lf 891794096388620308) (lf 2056411) (lf 2056411))) (node (node (lf 5435957261) (lf 17046929534) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669479) (lf 1144030866470584404) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901717) (lf 138001058660388) (lf 8120901717) (lf 8120901717)) (node (lf 3195173) (lf 11006623780) (lf 3195173) (lf 3195173))) (node (node (lf 10805747849) (lf 117654858416168) (lf 10805747849) (lf 10805747849)) (node (lf 55530505150531) (lf 8412679184486756958292) (lf 55530505150531) (lf 55530505150531)) (node (lf 125909316706469) (lf 16845832272) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408225) (lf 12751339582) (lf 3408225) (lf 3408225))) (node (node (lf 12953329821) (lf 119858981978166) (lf 12953329821) (lf 12953329821)) (node (lf 48933703852041) (lf 1103490769484300296) (lf 48933703852041) (lf 48933703852041)) (node (lf 1974510) (lf 828750301493461000) (lf 1974510) (lf 1974510)) (lf 11543863336)))) (node (node (node (node (lf 1204357) (lf 12214919222) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 117661166649416) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 1130493675819008012) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023603) (lf 882780299124572168) (lf 2023603) (lf 2023603))) (node (node (lf 1663115) (lf 981896878281670732) (lf 1663115) (lf 1663115)) (node (lf 16040468655) (lf 8043681236124437119030) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 1130493676758532122) (lf 14698569875) (lf 14698569875)) (node (lf 3260675) (lf 855766398881218582) (lf 3260675) (lf 3260675))) (node (node (lf 12013707411) (lf 1409064) (lf 12013707411) (lf 12013707411)) (node (lf 4228210715) (lf 8043735289215570313288) (lf 4228210715) (lf 4228210715)) (node (lf 1558295504352788506) (lf 1130514568285077542) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277119) (lf 12349423658) (lf 3277119) (lf 3277119))) (node (node (lf 87421711769747) (lf 13691617356) (lf 87421711769747) (lf 87421711769747)) (node (lf 125907571875973) (lf 9371927891819419615318) (lf 125907571875973) (lf 125907571875973)) (node (lf 1071983720075411622) (lf 16443277380) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3285391) (lf 13556645962) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 14630838362) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 139651667968076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495237412451287052) (lf 1103464382010146836) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8523800679) (lf 82472767504396) (lf 8523800679) (lf 8523800679))) (node (node (lf 7527046280383705464964) (lf 1144034161180262490) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132503030849709) (lf 981884781439172662) (lf 132503030849709) (lf 132503030849709)) (node (lf 9003002018649834291348) (lf 1130534358689366042) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195149) (lf 7969903251635556663322) (lf 3195149) (lf 3195149))) (node (node (lf 14295408773) (lf 15435874344) (lf 14295408773) (lf 14295408773)) (node (lf 1144019871287591070) (lf 8855419050058031251528) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 6376054863) (lf 1103500667370799146) (lf 6376054863) (lf 6376054863)) (node (lf 3195211) (lf 118759067680816) (lf 3195211) (lf 3195211))) (node (node (lf 990879889489084564) (lf 1080963977670688822) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 98530627489893313900199942) (lf 9372063002007264231514) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826572574799) (lf 1130534361910591562) (lf 69826572574799) (lf 69826572574799)) (lf 3449251))) (node (node (node (lf 11074183301) (lf 16644137080) (lf 11074183301) (lf 11074183301)) (node (lf 1333091880732508196) (lf 125358956118106) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5302214727) (lf 1130512368053829652) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 82473304375316) (lf 2039929) (lf 2039929))) (node (node (lf 1695883) (lf 12215091254) (lf 1695883) (lf 1695883)) (node (lf 1499191) (lf 1080973874617516104) (lf 1499191) (lf 1499191)) (node (lf 1108004270019068054) (lf 137999447359520) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3227927) (lf 972865486751203360) (lf 3227927) (lf 3227927))) (node (node (lf 118209782145171) (lf 1026932871938015272) (lf 118209782145171) (lf 118209782145171)) (node (lf 13356277955) (lf 9372062992111659581512) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 16443113520) (lf 7181492323) (lf 7181492323)) (node (lf 3490133) (lf 1507408) (lf 3490133) (lf 3490133))) (node (node (lf 10805829783) (lf 1144039661221429348) (lf 10805829783) (lf 10805829783)) (node (lf 8486466157489772093574) (lf 1103469878763061256) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1144046262788341966) (lf 16846274670) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 1278087))) (node (node (node (lf 9740205138888510980100) (lf 112163071557639) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95119165653132) (lf 16643981418) (lf 95119165653132) (lf 95119165653132)) (node (lf 7583965201) (lf 1130500273559961622) (lf 7583965201) (lf 7583965201)) (node (lf 2089087) (lf 972858889681436692) (lf 2089087) (lf 2089087))) (node (node (lf 3288604689) (lf 109964048957512) (lf 3288604689) (lf 3288604689)) (node (lf 7010591510958326464662) (lf 1026940574693621850) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136903762043093) (lf 1103492970386636836) (lf 136903762043093) (lf 136903762043093)) (node (lf 3260711) (lf 909828290939273254) (lf 3260711) (lf 3260711))) (node (node (lf 14563844233) (lf 119853881704488) (lf 14563844233) (lf 14563844233)) (node (lf 42336097181701) (lf 8486484175180238897236) (lf 42336097181701) (lf 42336097181701)) (node (lf 134155788124324) (lf 16845832286) (lf 134155788124324) (lf 134155788124324)) (node (lf 3514795) (lf 130854635290686) (lf 3514795) (lf 3514795))) (node (node (lf 1335331) (lf 131953610063926) (lf 1335331) (lf 1335331)) (node (lf 110514274869385) (lf 137997836746760) (lf 110514274869385) (lf 110514274869385)) (node (lf 1974448) (lf 7969732104954111623176) (lf 1974448) (lf 1974448)) (lf 116557292929064))))))
set_option maxRecDepth 524288 in
private def p35668 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b485888131a66320c6a58cab0522074486650cf8b8626a2866c09308aa01ac83481031aed432e65281d118f9430e3e386da902719d4153834105e2433c02890cc883b10741538099217e09ec03a8ddf0cf2188430c80d5038e079c0f281e11026025414890d52186093412782f12196014404680bb037e04d401c83cb0b3543566798c77193e330c68490d381fe11a484450c39bbe0a9c04c90bf083a204c148809503c207940f381c7218633346538c7f1aba11a484481011aad42260359088a0cb419435850c39bbe0a9c04c90bf083a204c0f081e7038e01d484e90c321a303fc0818cdea19313340a950c385220254861870b0d2a1b246418d7f00d611a406750c385220ad42f68d76a1830a9c03a909d85e20932409c2a700ea09341788d32883b0a9c04c90bf04f6377c33c8677004200cc01b90851026433c06a80e9038e078405f80bb085e06fc218841d03ce430a20ec033210a07fc15390bf04f6025414890c900d643048688ca71aba354c08c84690a2e169c20e909d0339434612e89d91ae605f45fd49d98522025433b84630b4e276413387070d321b2c06780ff193a145c67350c199e6327c6618d091a02046407f90c0a19f0a9c04c90bf04f619d419f834105e2412c1a981f70175433667b90cb9a9609745f850c9854e42fc13d8675218e0d0417882fd1905431e0199085006e19dc07481e7085e31bc6448c930b4e145c4ec50c3a18631f2409c2a7013242fc13d8ddf10260924862504b8cea0354083904aa18b19d4494892f0b86249a409c033210a00dc01082a7013242fc13d86770cea415c1a080bf01d2071c0f381e1086210bc8628c7f18fa31cc6498c6f19120a2c04a80ff08d2145c4099068a18b09ec03590c3218a0a4404a8d5319b636e407f846920d143162d38928a187332c6988ca51a8634ec07f828b01260464860c4690a2e002a85fc21304dd42f633a834305e20cea85dc2df215941868308ceca1731bfc350c6a10dc2052a85bc28700da41a283ed07d0df142d60e8814aa1670a9c18250b183624252857d05f1bb542b61598ff1047942ae3e386f8a153046428b819ca14f09f4140809d0546428a852c2812147083413750a18f8e1caa3a1c45900de075406786cd0d3a1cbc29c83be8ddb1f24365400b833a1ba437686990d421b2c3a180cf0016106284fc1e10cea0a741a3833ea13b1bb43cf8742a13703fc84b504d8cea413284cc0ed08aa425e0f680cf20ca1bba84ac6772127026c0d450918c4a18640398075060a416a847c0d50595423634a86b100f9422e33a81e1068a0cfa844c119019e1b2c36686990d3a1ba436f819d0a720532843c05b013219e40828229017600cc0be81bf210b079482050838dc21e7c37f5081829601f483fc6db20fb1f1c358507b83da04c437886d78f921b5a83cc7cf0f5d08be04e822ea0ef1a8c38050758fa21e5e3e58796a0c7418c6e650738e02033c35186d0a0d719dc835422f854609aa115c22b004208ba838c67505e60d1419d506f813641aa063c0c9018e41b6102823ca0d7048c0d650698566419e067870b20cb1f1c36450638cee040c159870b0d2a1b24067845708b24172830c1011b99417e33b846508c241766d88ff51b7d416e33a80e101c60d0282cc6770cea24bc29e8922a0af19d482ac0d501ae0d02829c075054e4146105824ca09f01d4153820b049d1ea63ea85f10d531aa43d4504d81ae0434825c353067d412631b86af0d09411e03b835f0679411601180370451410e33c86230c220e6c25b50418cee40fe04d81ac9f8b18dc7e2433d8c46186426f83dc86770cf4073833aa07b1974185815d05b20c0a81dc4fb08fa400a38cc633072e14c425b46ad8d5a1c6281cc215042e18b2804c535201140de31785090cd540d6255875f0cca1aae35587c28d5f1abc3e6503382ba0c12818c6390cc140be097818ca05b18dc34346af8d5e1ee4332502b8c8a0eec26750298ca218bc186866ea04f18dc3325025842200e2811c6430d0d40863e78714a03f154c3ac87cb0eed407609e81bea03718cc24785010a6604f425c5019890e12aa80bc52d0cf940563278507201d1ece3d9860c8eb71efc3ad50138cea192c34647678f9e1d9a808c10f0595403e317866a8ec31f3c3b0500d86a2402e16482c101d940260fc80af0381401e31086131fa540161508268a0071984800c5531fff1ef43df87789ffb18c42bc4ffb89d63fe624284a89fef007c01a83aa89c70d9c2714ff5813e11ac1b3842e9fe70ad47f8c6f90f8e1c2a7f7c6750cf93fb61f58e2a9fd701dc1ed865907b13fa60a68fe78e623f963cf86e09fc7037c07280388423083c108862c9fc301dc23583d89cff01dc335864d0c9e0f8273bc61b0c4e137a72ece7f1cba131c73b46718c9a19c2339c62f0ce53f7e1688fdd81ce07f27edc071021a02327ecc29f0bcd138e04f846b084d1376271861d09b93f5e5fd8517180d3f5631186151fa714d433e4fd1854a09aa7e7c4130b593f3633185731f971eec3c1c7cb0f053f26315861d03c607941814fc78826147a7e2c6630d0a1ee47e1c7cf0f993f06313861d0b42166c154824c96f313c427b8b789f7f13ec3334fbd8c7a19927ddc493092a00e27dcc213054209527dbc539091214627d9c4ef08ee3eca7dac4f109f62b527d9c3bb07f1) (ReplayFast.packedGroup 6 0x82c68640c5864619e406285b30556422c34a817d0fea172c0f281bf1025172e33a85ca902719d446e8fc511b51fd633a83110d330c3c19d4695845e1fd400f9085217e031434c82ab21161a523fac22f018a1a64155908b0fea421485f8695a25a1a54117881320b2350a491c6750bc217a42f584550e25204e155828700da19d485b84550bd217942c085eb1fe643f23fac035005a00cc06282ab211644b434c8287046201b411786770cea08a48a1892312521fd48348455082a17a42f2842f0b0217ac88c8d3a8d3303141558675038e172e1a0830b067d03160628183055a172c0628699038e19dc83589ab1bbe08c411786210c320ad42d391550b6e170c3f98ff50b4a17ec4f147f399b6072c6444699830605c438240c5818a24a434ac25b181503162e581c71bbe0a1c118806d045e19dc31086190cea031415a85a70d2a1c148208033003e08a48a186988e0b44a463781c918e51a566ef822f0b96031415a85a7038e41ac34a86ed83aa07246734695846219dc310861917ba32cc12d8ff50b4a431215ac1c7199607240e58ca520d631f2062c5cb018a03046ef822f20e2422c06e80eb0d2a432c5f4825b05691a56143823100da19dc31086190cea169c34a825b0d33431449785810b4a16dc7fa91188d2b071c33b8bdb17f607442178bdd006a41022e5cddf050e01b4117869522aa1bb4382825b0d32060c0bc8bdb17d22f5c04a8205022a052c370879f1026172a34cc70504b6377c118822f21a21fcc5f490e50d311fce382825721a21bb48aa8ddf0d2a0a1c036822f02fa1fcc6788c77189a025410281150d431a842e547f3845e1fcc04a8091210e30923f9d0d10dda377c34a828700da08bc3f98c7d213a052c370879f0d9e033c231846722a11fce02a867902fa434437691551bbe1a54143806d0cee08148438229038a00bc01981ab0b961e7c3708c970e0f052c08c81151889172e03686cf0dfe033c2e582448e0b45546ef8287046201b433b86210c32431449487f50b4a16dc2e38ff520ce451489580ff03061c12376d1551bbe0a1c11886770c42186433a82df06760d1437690c512521fd43f985a5225603fc7fa87058b4e336a376c67505be0cec1a2822f04ae08cc8ab8d47050e01b404a87050b6e16fc13380cf0dda1c1a382c095050e01b438982b70b8e1c2c13387c70e09455e07a912d01fe306c8438cc2a2ab19d44d8515388ce118c22e91311b651a660368ddf0516025406786cb0d321c1c10286770cea188430c82670b4e2fec89f8ff50b0a16944f285b70e25454633b8d3b1fea34e28a7c2050b0a09128a6d0db20d9452e3db86fca293052c63e514781f603d45e9514581f644ac2d38bfaa287095c12d8be48d2b19d40f382f320e20d04151869502e244b234ad06b217e1a54665817102ce2fa462a81ed224e450637989938f6e1ad234ac17102ce264c34a86b10dde07b45f091271891264e036828b0cea1b2437c80cf08c6119c89f825b21fa17142e58992a27f19dc5fd8ff517f1449e036825b224d43a620e8d2c8d3b1a74874513d9a3e3fd468e513b88ba348a89cc06b019e43740a95137899a34a289ac103019d44ce0748340a26319dc897cff51b4d44b607f80fb17c144ae11780ff01f6332c0c18be8856b08bc0f29041023a3154036828b0cea0d14858833b184a0b7c02280a30d7a1afc34a86990df21c3412182b50b6a16f44f451298396074464e50c78e0e431c15a5127807e01f2892c6750c4a18640f0908b060a0d02891cd1f0b0a368a890c7c90d7d419e83382b4a23f19dc6518cb30b0a3fd465850798c1a41e43c0511d80b602ea86dd0db0df9446e2db8bb6a233347c5fd90fd01f63fca88bc0cf222b029436487c70d79444e04c8051017544460b281bea21f19e402880530385435623184671b451a9e39a80cf0d4e1b4a351c6f90e021a5435186b10e664352886c69d22171b34067510990260a2c33b90bf194a34e469e8be908ce17b45d98199220f033c36486cd0d2a1a74358872f21ab435404051058f6e1cba881c7010ee61cca880c06d00de347287fc1ff04dd43f6102823ea1f70d6c26683c4a1f300cc13750f780da08f483681ff1a6243d6151826ea1e742c466650f18cee118c23390ef9aa63fd46a850ed8b4e0d6c28b841ea0d7026c83550eb9fea36aa874c6df029542760898119210a32924edccb11fea32ca4ecc11921b1107684e8ddf083a276485389daa1cf01f4001814a8e271c4c06747f38cea24a449787f30b8e41a2872c45d17fd276e33b86750bf635dc2f68d7f13d614f44ed50d381460acc35f90c78f921c3284ecddf083a352c4ecd0a7045e0a9c03a86790cee19d4178908b0682093406d80e9038e079401b81ff038210bc84e89d9194e35748638d5293b301ac85f90e513b20a2c66d8cb321a636e2872c679038219dc6528d3b1a86431e28b88d6a13b079c06d822f218e31f220ec2a700ea1074105909d1b05438e86e80cea1b3436406750e18f6e1b7a86fc4cd1905437636f90db8f6e1b3286cc6a10d9d1c4e36882b70d461c4a86bc1d103aa324a86ac007078100261458677056641a4385800900d601bc34a8c7d190e1c147fa8267219b169c64450bf812602546524813820603ec5ff441d854e026485f80751bbe19d420e833f06820bc417e904b06a6)) (q (ReplayFast.packedGroup 6 0x11646e351c781d2039c33a845f08c636ac6ed91c18b2e17a2562cdd9158a21a28dec25d20d121a64348d2ca1ff00f401f8c23205a3142490c67712412b1607480e70cea2b1482fc46908b6119482f85e90b2e369a562c1e51b2e467c5628d46a1cf0a5c6a44ac5958a1cbc3db86cd03ba071c0348095051e472406750b9a33e41446784ac5958a0b7c07480e701c2036c33b824d006e10bc6de4ac5a33e065c3818ac50b4e351a828c0e701c24142562c2df111a039c070806904a6160487d8ddf0b2e36ba4a5c581049d22368358c9690d3252c8de906b03ca252c642829303ba31cc07c888d0c4a1864118830900d20d4463f825b10d247024a5c1dd00f2252c56280f9225a3332562c94b111a065c38181dd038e03a40738069158a096c12c8ccd19e642bc3cf86f523892b1644681c7158a0a4c840c0690d721dcc380823d00260014840494b911a071c07380db00d2471c56282932172252c35c87730e0241b411e90ff1a851ae603486b90dc6439a85cd1c7158a0a4c44681dd038e039c03480f901e2306c81691ad1892332c08a90b920d9252e8e38ac5052622340e380e901ce01a433a894b0f3e1b3c37f823d0486003c2c080cf0bd2473e234905e929722348e7894aa1b7436c121494ba38e223483581e50c4a186411883090cee252a562c88d20d60794312861904620c240ee81c700d219dc33a908719aa364c07c807d0d621adc3e3879f0db6473c0a885411589473e37081c700d214e40a851c783ba09648e491c7239b34348cd8d46a397033c19486cf0f3e1c7a661cccb2336330a8e4c0f919d5471e44681970e0607740e380e901ce01a4857879f0dea33ac8e2c1c703d922360f2888d05c6365a446c1dd03ca41ac034867518e6321407c8293237a0d448df825b23820c9444651c1a0d6324c8e081c720d1470e37781eca37b41ac64991c103ca321414981dd18e603e40e3806901ce470c06786c90f8e1bbc8de51c3812a024463e91ad1829470633b846108ca32247fa8c86a197118422d8465219546fe6a682e318fd46f60ee906b038e07b463950af851a081404a86750d9e1bfc06782450b0217142f490aea37719d414e90c899e733cc69890a3813a428a8dcc2f322bd46de14f85e8a36b46d465f519b841a466a8dac31f1a9146ce2178d528e4b1edc39251b1841a09f28d7c7210e6946b604c827304d546ae02d8275041a08a28d4c6cb019d469e14f85f68e0f19dc383814b0136044c0d551a5838e425438251a39a62468618f8d4ca33f02748b9519d82120b2a8cdc09d04e209b28ccd14103d9430610590c0a253188430c86752251313603480f12331304601e803f189a304488e8c56a333028c03f919793261b028c9c1190295464624485390a3545160879144a31b19d48c2518b80ea45928c2c1e5053a0cfa8a2c1dd2082009c019906b0136189430c909f230a0c224e2c48709511c0e38a8cbd138a1c0c8c8914500f246328c4d16f0f814516835809b0c4a18640ee90412162009c8a28303061245cc13e810f0692461614d82d101da093c8acc5d30bed1c0e4e28cbd01361c0c0ee9041216200cc8c44703a31632f483589c522b2026c38a894100f2189430c9185230618dc8c98309046245cc13f827b205a0ab40c684e70cca1f043d5870304bd464e0f285cb05460a7413d49c5997a1c5403c919323060c2c4e241a9813619e433b829b0596035408481a9232b410408e81c4a32732f404d867703ba06a40fb89c4a32341ac31286190066082c8428308a31f026c33c8677003e017c02d81ab035a07740e2518b997a1c5403c918b231b460c1858a12a31732f404d821f03ba42c4820803313564626140827f230f0a6413751858e2a32f403c9183061e0c2c5875183a0d6189430c818b0d2a0c0a38dc7cb0e35460603480f9039607b40a590e10de545fe3aa917d8e421b1a362c7730d8945ee64f9179821209dc165511d8132042413b911ca2ef427c653517583ee06fa8b9c213054209ba8b8c29b049945be3d58702a2db0fb4832c0cf20ca01fa8b5c01f00a207140d5471593fa1c5433a8325150145a60bb817d069d459e29e851a8d571aac3af5165853641428b1cfff0aa9458612e8c9ea2bf19d41a1833a8e2b1c544fe515d8c6e198a8adc09b0cee06b40d486790066007c08e822904ee07123b4c7cb0ed11c568ac871514fe184430c8d970fea19b238ac64305aa250431086191f8a198c2d987b90f9e1c5417382310472167453a51598cea2a028abc5551ffe19923dec7bf0f794556656906b1909451684f90a6a287320c89ed06b19551d663e58758a2570d0c65551298b3a168423785e4a1cb17ac2f050d18c82150434350cba262362a862c09b218943260f28340a18b09b4135803301ce410284ec11d035941ae0f1906aa05b026c33b902ca10f026c33b803d007e30b462e902d823a06cc0d547cd8f9e1f348165071994a169c65940c5818a360a826c0d5021641327ebcfd717b9416633a89e38bfe1792497c285050e3442496c06b1a8634e484e81d9219124a61ad801892431194230913c91b719d40f382f30681204e12e8cee8d2b047484240c5855a031487482ab211619e43fa85cb03ca234c0df813d03021a54490892d20b213dc6e8469582fa0ab4874869504ba302a34acd2d0556172c07082f1049a) (q (ReplayFast.packedGroup 6 0x467c85f81c701b601a433b90f11a8e372c14783ed019e1d4c36684810f6e10c4397842b07820d6c6de47538cee1d4c3aa87b70e421cbc36983c1019e0d541ad828f22c310bc69d51538a9e32d2878c009000221a48788cad217a32aa878c0e90cea039c2f48581038e365c6e581e707da325c8788dd8a263364c0f08ce6a20f42f46bf50f1823242e2875d0bd190542e603484cd029a3f9c1e150518cea4702004cd6101d2039c33a89e300111c7e0349106801321a4000919f083a002465685c7863634d2004c001233e171c43490eb22a6002464e8329863e332a004c001233e43ac43480090d0246cc65d400990d200048cf90bf083a3fcc0e38069019e1b3c3cf871f06520b7c36487c70d62077c87580092172010412e807c801321a4000919f217e071c18f905122c20022831cff51b712c4626691388b8f17fc00080e90cea039c2f2841d03d60d442e3919f1fe621a48318b11236943ae000919f10d246d2588c8690002467c85f81c700d22c4484b506390d200048cf90bf038e01a46568d991622033c8319068962319d42dc85bf16212c563408d428b8f00048cf80e90cea039c2ff85e5083a3fcc0f5835110d2071c03490bf0cea1c4c58a8b0d0b8e46d46cc506384ba1b3467c90630f6e414464286df05be464a86ad0d51b62117c6df508d8d92033a831ccf91ace0bd48284ff3a3ae0a2469a400180023762678d0bf194a081436249db8cee118423289da998742343644a9788c236ca000c00103be33ac2a78dca9243248414a82971a31248669782931b311ec68758db88e3b1ac43d846c5a0e608fa000c001192d08ce07380db03fe08141378c7c8003189430c8145000208cc49083230612330c8788ff320c603c41718323028a21a40f486c502320b8c14980e901ce036c0348675063e1c74121823d0b0207fc10085e904de33cc6788d49184a1a0488e81f1152d1c760e387010dfa1dcc3db86e30e3a054c2a08328a0c7071c171829319864202362c6c51ab93fce000823312420b8c0a286250c320c8c1848cc321e20a4c03480fb1fe6418c6ed8093052644c48d9c31f1a8544c60e380e901ce036c33b826f006e10bc83484631b71418e034829305c6330c07d8ff321e2024c0e390630d0211a48e54ff381d2039c33a85e90bca16042f58ff3048543c64348cbc998721a465e825904b643c4666831f198543c612c825b05c637640738675063e33cc54883490e1214f454b4a919a66466c67b4921800205140738d97224a33aa3d8c3db07c60202388c7cb0f621832379c20d05011b16049829301ce036c034831f1a8609bc8d681ff187208f4078803d01461b1438042338002331c694892101ce05148928d190c4a186418488691946024c0e380e901b601a433b8675046634bc2f285eb0de63444137826b006e10bc68f85170e120b1468980fb05121c4a384c6770cea2a441928b088de7000466380e7028a449468c8869063e328a119c001198e039c0a291251a3221a46518233063e3442119c001198e34a40738145224a34643408297124221a46518093038e03a406d80690cee19d41378037041a10bc6778d1f0a2e2c2468b83491a2603ec8de4001a1e20004694854f1a45000607c8869038e03a406d80690cee1c248e991db238a1bcc37a87b70f3e1a6c35a86df0dfa1b3c388800100fa096c11a8233194e35740498119019e006423083552365000607c81c700d20004001814d23be096c11a8d5d019e133422d84612262354a8efc4c101f203a407380e100d202141f191df19e6357414690fd099a16041ef8d50a3bf03e48ef51c581f247128efc2870565477612d8d60a3b703e40e3919922f5475637981eca3a71c2416f915f239b35fc2a78d768e1321a40e38d0f2392329c65583430e11472608c9180a2f701a412c804100f943c60f5814510d207a2446c9211a511c264348cbd038e343c44680f900d2024c8c986db0dc21f1c3cf86b10d9e1bfc3848c2921e200f412c807c9a1f03e412d828721011c2603481c723261b843cf86ff0db61f1c35880f901d2039c33a87091a1e420403e8295000a0104686824120bf16042f44d0f84b24732686cd492336343a384c069038e464c370879f0e12024c07c80e901ce081414690af04cd223607c81c701ce01a4446809323261b6c37087c70f3e1ac436786ff20be096c12c90f122f23432878c1c701d2039c33a8cf3040a0a34067824521e216042f48d62a0bf03e40e380e901ce01a433a908100fa0a1c1468295000a01046798241235a16042f48d48911b03e443481c701ce22348408287051a329c8d68ca4911b21a4073825b04b245ec653486990d2077407480e70cea467c8e98ac520be2232562c095158922368e981dd111a467c562cccb0a9e34f2446d1c9158a22340f281c700d24754001908702960a3c87151d7851e0a146a651d5a3a607740f281c700d247548e491d7019e0a3c8ecccd50a9e36328ebcac5111a07740e380690d921b343e387b70dde1b7c0a58115238a306c8168c48a39307748e451d581e2474c562888d03ca071c07480e100d2028c62686c10d7e0f8c3db87c90dbe1b2c0a880cf0982133414782911b1236642cb83dea3a7467c0ee81e5038e01a46c98ce71a8603e404a828f23a6033c36487c70dde47128e9c677238e36e47fa8dab23a3) (ReplayFast.packedGroup 6 0x35fa844c2fd232647ca684c06922e609bc694820d0526422468451fd81f603c46145063a0c6033a8f8c74f0901474e1f4871ea117402c1a190908e87116c0cdc06907da14e41e141998332066c8f8874321160aac4948d92a117324c00086751252364c1a082df2302339c8458d7ea2c317ac15c4743a2c2024c33b91d3013e11b4217835523fa0a0c1558d8d0e8643c28fed1d3013e19dc236842b0cf210bc1b08453005647f285cd1511a7a31f423283ed2171474e8b0851723e2066c000867523e6362c155834105be460466d908b1ae5458628b8677063e474c01480250056038c072826f22c147c60cd819923e224a46c982ab11b635fa494c093063e350c04e9173054a47ec1378d291b7207fc10682931a1209640208dc700d219d407e84570d8a033c2c086cb0bd21f242378697125236aa8f8c07323a647fc87882ab000219d419f88db0a2e19e433b91f1013e11b4215842f01da17941b082c92096114a8ffc51700e6474c33b91f1013e11b4217835523fe0a0c15591f71b1947fe28b91f1013e19dc236842b0cf210bc1b0845300e647f600086750bca03b408485fea3e3362c15588db1ae5474e28b819901260c7c8e990eb013a45cc152826f03fe08348f891fb813a0a9413780370cee11b421751f180d219d46d18db31a3e340423780fd08b60a4c12c85e90b021b128e9c31f0332474c23285170126000433c867721da027c236842b085e00dc1aa836108a647c408391f701da0a9469e50ed80d234ec6d9809d22e60a9407e90eca3f316842f451d388ca145c04980010cf219dc8e9809f08da10ac217803706aa0d8422991f123ee34f4152826ea3ef024c3a1c0fd07da1d0a8f8c283051203b413781091a61474e0348cdb1a7636cc07c809d22e60a94876c26f07da347c10682931a02422606782590082418e3668993010132168288da690d3376c2668c988b93188c30c83b509ca19dc33a8d3518fa350c6a484cd0d022e7a000c001001303f46e54001800221a407480e70cee17240048cb11fea41448e940098b9221a4000919f217e071c07480e700d2422400481df03c247c483180cf0d961f24374819d190a43b28e2cd39063e3622642c19d02320c7c6424d99800e01fa004c001233e36648e280e701d217248f88ddf0522002485e8d329b33471400080090b92418c8448869233e42fc0e38069019e366485e81e71bbe21a4000919f217e071c03480cf0d961f2439f90890cee47dc8fc8ff523f6005408c91cb191147ee8fc91f70cee3fd44348001233e42fc0e38069019e1b343db86df0d961f2439f86c90f8e1ac48448c8323c613048fd91cb1ae547ee07480e100d20d5400383d907c601fa8fcc5c91add47de000919f1a65366636587c90e7e1ba485f81c70cee067400a91e7063e36246cc8ff52396362a8fac6d3019d42262e48001233e42240f090f1063e43aa8f9cc930a2e32228f8d1f1051e0a446c490511b3147c68cf8d351a72414487351ef88ae37328f5d0e723e542262e488690002467c85f81c700d243ac83191eb23de377c14880cf0d921f1c377908903da339a844c001233e1724875886923d647bc6ef829120c642fc0e386770a2e47c47fa9089191147c62e488690002467c85f81c72112321a8f7c009000221a40f490bd0b9203a407390511add47ae00085c9233e43ac0f3831f21e1418e07480e70cee47a48e78dab238e418a8f4d0511b56116c6d3505d8cee41728e2c5c9000203a407391bda0a236ba878c6771b12364c7fa85171b1543ae8a885171a8517264348001233e42fc0e3806921e246f42e48cbf194a47ac14880ce8b9343ac2e450ed823231f2875d0ed238a43c41da8001233e19dc30c862303d607848988d351b3247a464284e5099a362c2d385171731172687691bd21e221a4000919f217e071c03491ef21d6033c1da86770c3219d431184e50b92377a875d0ed238a00244348001233e42fc0e386cb0f921ba40ce811921d632128f7d0ed237a43c44348001233e42fc0e38069033647bc8f880cea3e734d41488d98a3e300048cf81c701d2036c03486771bbe0a4463e8d43099a145c8f18d3b0dc210bc3cf835506c21cc41df83e91a6d47be36487c70dde43b4004800110d2071c0f490bd03da3342876d1c5237a43c44348001233e42fc0e3806903ce364c69a8d990522033c36587c90e7e47a48768d8aa3d321a4000919f217e46f40e38069238a43c46cc8d350522033c07480e701c2036c33b894b885e252c1b08d868b930a4463e8d43099a2e642e48b9ea38b46f487888690002467c85f81c700d2439c06786cd0d9e1edc3cf872f0ee247ac8f481df0002467c43480e901b601a433b91b5063e471469e8c7d1a8634ec1f684cd085e0d541df51eda36a0c7c63e8d430d0213342a451eba37a43c4000886901d2039c07080db0cee474c217894b06c232ba8f4c001233e0c7c8f3cd3d1996153c6a151e5886210aa8f1c0690299478607480d501b619dc21580bd1862145c61c51df8042093a8edc4cd1911474e000919f10d247463819071197d472e2d3841ea38b071c0ef8c7d1a86133434085170a91439e14790e692971b343db872f06aa00dc03483e912960f028e0c2df049946f6878846708b23732878d0f1236711948e850f181d219d407385e50bd617a42c0800110d2)))) (q (q (ReplayFast.packedGroup 6 0x34dc14c871d18ee106423d8bbc9a6f45446a0841907fa10cc69b4d278cee188430c86751b5636c42d28681176e2eec45f85b5063e2ef469c829918ed34260008675241a0a7c2f2807718ee0c7c6a34d0180d2033c36487c70d62020400286c498ef02741358c51858e03b2374c0070332024c034867708aa0c5c6c98d8903aa3fd42378d8b1242377c06786cb0f921ba439f8c51002a0672628d1cb083234d421a90eb18592da633c86770cea30e4340847708322da48a890eb089d30e66dc8d43083243ac21a8c388a931a042a447358d921f1c3588d98800f066404980690cee188430c8675076a11641f68007241a24842d287351b2634646ef81d50b0a033c5db86cd0f6e1cbc2a081628e6b0ed4003920d12420fb422c81990126065c00080690cee189430c81d3019e1b3436787b70f3e1cbc3b8816309821cd40878c51013e10bc015803501da0a648f68d0102c1314636687b70e5e1b2c3e4873f0c320ed431085a508b206640498c51240a377c89185850832472c21a8d1121d6308a628c6770cea0d6c1de8db91b7e30463408bb68e6b0ed490686cd0f6e1cbc36487c70d621cd41f684591b3248142c2922e8e6b376c2a78cec82c70ed41df83c306aa0d6c90d91231b7d001e6cb83ed08b20ab4049806903a61cd449080cf0d921b2c36687c70f921edc35886e90e5e349c2608c771822058c03f8007007e4814635858518a130460728199032e000403486790c4a186491481610602059c03f81bf0082304263bc09303a601a406786cf0f3e1dc407580df0332065c8f688691a12466c13784cd18ee07fc9058c7a9a4f1b343db872f0d921f1c35883ed08b224a603492208e6b074c22c809300d248ac39a8929019e0a4c69484cd098631ec0b78d2692531cd491581d307da0ed40cc806900f219dc33a86c90f8e1ac4916816f00fe10340018b430a8224a239ac46d03a60fb422c809300d248c4067828f052643b4688835b21d60efc6118735086a45f4053523180d21b343db872f244e0efa915c1d308b2024c034922b019e0a4c917cd290a9e331a915c46d01ca0fb422c83b50332000403480790cee189430c86cb0d9a1f243db86e90e5e489c1df84c1245a48a49158161081a0c041858ad6a45b37642668c96a45703943128619245205840ba8300a453074c04981130339489e0e9809306b60c7c8765225819e43740a652238cea278e15589e2a44301fc00383bea41f19d490751f9876a188430c867523f1487e0cb867503921c1466a921d85fa0d0290dc6772433027c217521785160a54689510980d201e46988d1104b61614884521580ea0a6c0765213986a43ac69e520d8c42186433a920ca42319d422e920f20b941461549050a37b0a6c8de51dd80d216048ee86c4a1e3074c04990f09b3301a46cc520f8552278a906c29f23f1482e034858504b21b12686c6c90f8e1ac46a4809d22e634bc8bd8d0ca3ff096c840c2e32101474e8e98da323ef115c6d351d388be11646d951c985120a4c68951ad8cea0a944f1510d80d2347469c8d51013a0a94137825b03fe08fa878c1191b430b8c89c4d879bb636841488467012601a41028d870b0a43c436251079b320f02878c25b1ab943ae14c91ac9b4334a4883841c9b0f000433a829d23fe0cfa0ccc1991bb1173629e85ed0b9a30be04f80690cee0fb40cd85b5185d330e85e8d76985f120429c8431077e0d54216491d819e1b343db872f0e85245e06c82d083330c6c0cc471f86c2042422941998332000433a83170e3e467c69a82a70682107416f82fd213e31f48e48cca8e3f066418b8ddf1986027c8e781d5012619dc617871f01d60a0c1518299085e43c468c8d4d06c2161407d825b23a6361a38fcc2f0332377c66180010cea247438f892105160a5419f8d130686345a38fc677013e09bc01b842d0862083413586191fea18842d291cf03aa024c03480cf0d921f1c35e80a70e3e11148d6853d122d24562db85bd122930be18b867719863fd40cc91cf03aa024c0348d491a2234d414a8c2f123a44346d04c2f83323524688829521d6330c04f867701d610bc1aa8c2e9b431b7c000867506820b7c4968c7d11b634ca617d1f71a79245e33c84530bf602e433a8916983f01a46978db11ac6368412d804307d2020248ec0fb01e203f469e8d57235a30d2053c03d014d245e48e891b0b6a245a38fcc35184630bc60f83ed0b0a096438f4d0182da0c02661c1990a2e473c0ea80931b6603f46618d011a760c7c6c582a7053a347c6a9908984b642da680c2a3062e362a661c5171b6603f40cc8dbf239e0754049800100d219d4661871d1a760a4406786cd0f6e1b7c37e8d01063e362c1a082df2111340614880010cea347c18f8d8b06820cfc16f92088e3b01a404e917304de347c014803703fe083414a8d01019e096402086c90d8a1f1c2c0871d2245330e28b8db301fa06646df91cf03aa024c00080690cea11c41da8cc31a760a4406786cd0f6e1bf418f90f106820cfc16f92091a3e0bc46b9520980d241b412d8d730686354a661c0df0332145c6df91cf03aa024c034917304de347c10682951a02033c12c80411985481e2ef8ff18bd6419a15cc25b05723fc4836520388ae01a41ad9202a40b01a4901c3ed07811be683686f90d4648063e385810e1645842f051ff8686) (ReplayFast.packedGroup 6 0x47ec152905f1a111c2e0498069019e1b243e3870b0cea344412d8d010b0245842ef492d800e353469891fb054a35da35acd8b0b4e2ee215dc199000e0aec8cf86b5083a0c6c2fd86770cea34d469886f99a9217b458a8bbc8d6b0aec07580010cea1ad4686921d21ad1ad623682bb233e03ac1f683b5000e066400080690cee186433a86230df20d0416f82f105fa139449686b5050a33bc1328b988d6b0fb4003809300d2033c36687b70e5e1b7c6d88cef1afe1ad48ed4cef9aba133463f492d876a350c69d8c7d06b624b426686e5235e0efa37cc46d01d6001c04980690cea1be48eb8d368df311b415d919f01d6001c04980690cea34d469882891a6d0aee1da80070332188430c82bb0bf6169437c81d51bbe330c2f68d5c998719dc33a8bbd1772170c5d946f9800e0aec60f80eb012600040348675019e1be436687b70dfa330c1a08ddf05be453c8744cc3800e0aec60f86f907da001c60f91a119860c7c68c4cc38126096c68085851bbd307e90b8dde8df3001c07580df032e0fb415d8cc304d609bc1068281006e0ed40498069019e1b243e386b10e9e1be423883ed076a19dc2168431088a12042f68c1e99870ed430c86210b4a17ec8848d488df3344c6798d630402482a15dc0eb07da001c00080690cea0aec06481d51a1a34a46ae834104b60b7c19486f91a850ca607580df04de07fc85642bb81d6001c049800100d219d4661834105be0aec6948d5d04b60a1c067914d19f10aee00382bb04c60ca4395c92f051a344a194c2bb000219d40758cc306820b7c19f846d07da001c0498069019e1b343db872f0dfa0ca435a92091a3d1ad60498069019e1b343db872f24061604491432981d601a46a9835b077e352c26688db18fd0aee0758675198611b406f83ed000e024c034832904de07fc1068cf91a4e0a1c68f8cef0082097404086b10d6a1f1c3db872b0e1e480c15d858121c9349e0758007012601a46898d5319e60d6c020825901021ac43e3872b0d260efc00c84cd0986045c63f8d5b02d2315a67cc0eb08da01a406786cd0f6e1cbc37e8cf9124641a42c0825b2406347a67cc0010cea03ac1a082df01be344c679825921ed0ca603486751a6234441438328998711b407580df07da001c04980691a4e330c137820d1aee34646a68cf9050e096c02090629aef001c04980690cea472469bc0cf1a1216042ff85e09a4f11b40758007012601a433a91d7019e34242c085e10bd60c7c68c8d4d19d7096c8334cc381d6001c04980690cea34c469a8d1105120ca612d80cf1a0248043644007800e0a6c19484550a9246cc6428cea929711946e348c19b9a20562378da686530ca40038cc30652001c2e3d19f1b1a0c7c69e4329800e0a6c000832903a6487c84f8d0c86530ca400380010cea0a6c1a082fd05be0cfc85e8d27233e066433b8d871bbe179484582c510290ca600383291a6e364a194c0071182467c4a583290b8d252e69391bd000d23066ec8d27000e0a6c8cf80750332024c03486771aee47ac06786cb0f921cfc1948d351bbe437c6c5809f12950ca669380070536467c03a8199032e000433b86750652043c07688c10d0246d2194c007233e0ca26bbcd27000e0a6c03a8199000219e433b8d770a9e335408780ed0132027c616844f1b16227e21a889e9aef001c14d8d270cea17a42c0919f00ea0664049800100d219dc194810f01da027c4608d09064e033a194c54f0651349e003829b233e000433a8d770646427c1a090bd243e0b7c17e8d271ade377c6c3c09300d234cc14880cf0d9a1edc36f9193190535be2378d6e9a4f35dc00380010cea0a6c1a082fd0646427c90f90bd233e37446ef8d271b0d437e1ad91ca9b630efc00a835b02a632226c3cd871a85349e1f683b50332024c03486190c4636c42728291019e1b343db872f21be19dc33a8d269ba335dc00390bd1afe188c6bb8007000219d414d834105fa18641da84e5213e0c8c90f919f0332024c03486771b6237440678265177615045cc4dd188da35dc00380010cea0a6c1a082fd0646427c90f80690d9a1edc36f8dd11912046486dc4cd0299374636687b70e5e1b2c3e4873f07da35dc00380010cea0a6c1a082fd067e036406f80750332024c034835b24060efc20c8581099a10c421a85e123be305416280be9b63153c6654d77800e467c18b85c69a6f0c7c8cf8d429a4f2e641e185c3173d34360e981d51b25342636687b70e5e480c90292271b1533ae8e78dc68a9311642a44a97800219d414e833f0686427c6684007800219d4003829d067e0d0c54b8d769873436c0674a97800e0a740008675067e0d0c54b8d7e96d30a348364a97800e427c548c54f19d51dc67fa8a971b8d001e0038dca8e6b1cb438ec7c90e7d1ba604e829901d9058e04f842a802f01a41f68162800f001c2a480171b2d152633b845b08ae1ec200bc6e9000e066400086770cea34244908d2700ee005c6948d2f0d02230418f854f1a22331c14c810f01d9005e33b8ff50126074c03480cf0e3a0fdc00b831f0d961f2439f819901262da4686401787c601dc04981d300d2033c367879f0ee206641aa801707b60f642c084c1063e1b148788d0d04b215245488dd102ea324a38ec735063e19dc7fa80770d961f2439f81d30332024c00086751a1a30e43408b430a96)) (q (ReplayFast.packedGroup 6 0x1c3b8846f08da115406f841700120a7c00086770c3219d43118985102a32cc6dc8095051e41ac0d68c8909ca044c2668b9f15230c9489c4985930a467c003877108aa039406f8009053e000403486770d6a41ac0d680330226093c2c092030b9e1cc4147879f1a8631f437090da930b001c3b8846d08aa037c004829f000219dc5488d1f102a32cc6dc8293012a2612548c0070ee2115406f829f000219dc35a906b035a00cc1378a91051e2c461498d1095230d6c04b83ed001201a406786cd0f6e1cbc91683be8d6b001c65e441780120a7c00380010cf219dc20b8cad1b1a026c84a81ad004e04743a1800722aa32b4843870300d21154236846f1b16364c5de8d88882f002414f8007000219e433b84170d6a25f665a892d813642540d68027023a1d0e67980ec8d6b002420b8007000219e433b86b50e864144658809b212a06b490a811d19e51d0e0038743013632f23a1c009082e483403b829f000203b40878a911bb11ad633a829f0012105c2f285eb0bd21604496828f012a001c034867708b20fb43b880cf0d6a1b2436687c70f6e1d3c3978743090232ec6dc8431013610aa20bc0070ee211bc236845501ca037c496828f012a0a7c00080690cee033c36687b70dbe105c6758b11196a371c83581ad12fa3232675c007000201a433b8cb120d606b464380330226052c16f91709623001c00080690cee1ad46598db920d606b4644897d8226436a20bc92d012a0a3c003877108aa01a406786cb0f921a5c237846d01be0a7c20b8b1112fa36ca20bc095000e1c0c00080690cee32c468e8da3035a081420b8113023a006401f8c5e9623001c3b8846d08aa037c00086770d6a32cc6dc8d1f130b41ac0d68c8902260b8c588492d853e001c00086790cee2614496919f1a7a32942a4809b212a06b408e8ceb242a33ce084810f038933ae0038ca520d631f433b809b000206b408e8c55007e1c0c034846d08de20546a1894b177b105c5ddc3ed099a01fc1df8a97a1421ac23d8c007000219dc6568d3501361ec2496c29f000219d4496920d0bca01dc63b8d46925b261414f800701be11b4237892d129620543b8829312f9261607880fd242525f622a829f0d6a372a4a5c007000219dc65887b11a7124b600380010cee328c3d88d10902b001c0008677196634ec3d8d0f903591ad6003870308261ad23b8c1d703b6324c8358cba8d6b025c1f680690cea173c06785810d9217843e385eb23e1173e03480970d4e480a003c00701f603f46ab85cf000e03e454b45cf800e03f407880fb1aae363418f9212857301a415c42bb9aa611846ae4007800e0aec33b85cf0ee2369a2e7c0070576252a2e3c6770f6106666d38ff51b65001e00381990b9e171c40a8ddf083a307c49686b500d201e433b86210c3219d44c2897f0b86169c2db897d22322ee67fa85a4925b171c2e782bb12590ca6034825b065124b669e82a3125920562e385cf0576001c000867505560d045dc828517760b7c0498d2305fa483c64688151b8e04640e88b109777173c5dc8285000219d42e382ab06820b7c15d809300d2096c83687010ee61b4406781d51b8d2ee62e382ab0b9e0aec496c0010cea0d0416f80691a7a02748b9826f1a4607fc12d82872159171e15d85c712592c5631086190b3924b62e782bb1a46363414981d312590aee2a482ba8e1719dc87742bb800e066433b870b0bf60aec6ef85cf0bda260435ac25b21d1173e0038d608577173c003870b0bf60aec0cc8b15233e0c5c33b8ddf1b1234d42f68ff50d692c56686870b0b9e24840498069162a377c68c85ed19d52c560cc870b000e17ec4968d2f0e7e34a2496c093117701a412d90688e7f19dc33a85ed0d022ef22e7c0070e1617ec15d81990cee19d46a68d511ac63fd46a98d5d0d0222ec0e9809300d20a5c06786d10ee61e8436587c90e7e1b243e386b103321a042e7847d08f6366420c48bb977616d45de470b8576001c00086750e160aac1a088bb241e0bc46b748bb800e22ec911809308de34746d5825b03aa42da45dcd5108de488a385c2bb000e1c2c8cf920f08de4712385cd0d05761c2c45d8007012601a433a892d1a3246b412d82871a6a08144f1d1dd240d24b600385ff063e19d415d870b117617941528d469177001c04980690cea03ac2378d0d1a3a3624149825b019e1b343db86fd117616047f885e09177347403490fd22191c2e00380930cea35346a881d308de46b48288d311a26472410291dd0df317fc2ef42bb800e066433b86210c3219d41da870b0bf60aec20e8ddf0b4a2c546618d130b0a446c5d842bb9a1a1c2c496919f23d6066400385fb23460aec1f6809300d219dc06786c90d961f1c3e4874f0e7e1be46ef8d350bda437c45d848123ca362a37cc70b125a467c0cc80070bf6468c18f86770cea1be2496c0070e1617ec1da8199012601a431086191242169449680cf03a6377c58a8d4c925b0ed430c86210b4a17ec1f686c90f8e1ac449689e3162b17b466149e380d22c54697492d876a186431085a50cee19d46a68d131ac635743408585176d1c2e15d80070cea278c00382bb241e34341f68007012601a438591d7019e1b243e386b1125a0c7c68c8b1584b60212496c00723411c2e003892d0e1647241438d188e1724b415d83ed012601a433a80cf0e16) (q (ReplayFast.packedGroup 6 0x25406786c90f8e1ac421583271aa6347c8938c60885700246918c65224e355a193c35b08aa005c8e480070ee2002403480eb01be19dc0008199035a00cc137906b022604745de8095019e1b343db872f07da17241df8581124633ba0ccc0070ee20024237845500d2329c6598cb5197632c4144809707da0d6c06786cd0f6e1cbc1df854b099a32e463781751955005e0038703000201a433b8327002e32b48aa8ddf013606b484380350332025414885a71b163fd42178d8908aa00246c68d9307da07648324199802e1ec414c8d34802f0c9c00086790cee066400b919f053623040cd809f085610bc38f9214802f066400380010cee005c2e7809f1fea10bc65880350359173e00b83271242066400086250c321a8483588c106120a6433b809b000206b4089906b000e1c0c03486750ee2173c44f91510b8e347c64482050d020b8c0a586e113821e7c15f86ff159a16d4122489f8cee026c00081ad022641ac003870300d2025c23185a71a2231f4171814b0dc21e7c36780cf01f203c466590b11849173e00387710cee026c00081ad022641ac0348d491bb6304404a91cf0dc21e7c36785cf019d1a860038703000201a433a8cb1197e328c659819b00ee025c231919b21d60a6463b8c9f182e1dc465d820104b203c434086c50b6a265a34ec5a71a79005e30c83270c420ed42d289210332001c00080690cee19d43b880170822027c217803506aa0d848208caf197e32ec88f83e908ce1a041e088c90e5e1edc3668009019d005e30c83270c420ed42d289210332001c38180010c4a19d431190d5002e261483588c10612139414c869d012a1a842d391231b723224340889e8d4319dc04d8001035a044c83580070ee232644348d2f05c644e42e7c0f901e22b2a00bc327076a4354003877112420664381800100d219dc312861901fa173c04d906b035a2304184811305321a743508095019e1b343db872f0dbe005c60884cd2199173e07e83b521aa001c65f8ca3196616142e748c18cf219dc496419b800e47420ccc0070e0619dc0cd897d233e30f44608d3d0b4e066261ec0eb01ca0c9c4c2867701be00040d68033049e188430c83b50b3530be63e9181199526160038cb492fb001c0cd877101d6037c19380010cee24844be8cb520d606b4019811304de44bc0048c2e92fb18641938621076a16940cd80070cea188c6e68cb51a46371c2c2906b0d023234272889f899a2e9234ec6190c420ed42d28d43130a25f20cdc45501ca037c1938007000201a433b80fd03361dc461e919f21ce227c83581ad0066044c67584111fea45446438095019e45c436682df0d3933ae8cf80070e06351c6ef85a71b7930f6003819b0ee20c9c49080fd08aa03ac06f800100d219dc44f906b035a00cc089826f185e10447fa91511a3a321c04a82e321b130be22a80070e0601a45de8095019e1b343db86df1822169c68f8a91191130460348c99152234ba5dec45501d6037c03488151a2231f404b82e3019e43748a4489f81fa1154003870300d219dc6588cbf1fea41c4659919b21d6025c64f8c17019e010421a91148b930fb407e845501d6037c03485cf102a318404a803f20c9066e193889f20d62474072867701be00040d6803301d6093c8b882df0b0209bc87383ed01fa115400380690ee2066c2e48095019e1b2436687c70f6e1ac439791068337001c3b880eb01be19dc000889f035a00cc13790e7022641ac07e845500d22ef404a80cf0d9a1edc39786df0336052c6494bbd81d6037c33b8001113e06b4019826f21ce03f422a80070ee2173c83581132172350a5ddc1d7193232245cbc5a718f92a46171814a923b41ac312861906120ed431085a501d6037c33b8001035a00cc13790e7022600d41f680fd08aa001c38180690c461dc423884e5085a10c4350891d0b92025406786c90f8e1af43a784810a9e02a454885b5159733b48588c3c952319dc33a8bb70a822e5a350c0070ee20ed430c86210b4a439c03486751bb6350c6948c93012a161410282e30d422b2a48ed0e701fa001c3818069123a261404a80cf0d921b343e387b70e9e1cbc61785391932368469749859a921614688491d876a186431085a521ce03f4034897d012a24724bec6751a92344463e868105c62b2a44fc007113e467c18a8ca4913f001c65f83b50cee188430c86750b4a328c2c28cbb1822105e0038cbf194616141da86190c42169414b80fd08aa01a433a877119761a04464891c864f001c00086790cee0a7c0048327195a363404d9095035a009c08e8743000e4554656908700d21154236846f1b16364c6c4835b17750c9e14f8007000219e433b832712fa0c9c20b8007113e26145488675053e1794003800100ea414490a900b1962043c16381a8952319d414f83270bca105c00380010c4a1864906807720161c24184906b1979261633a829f0bca0ed44c2920c913f19e433b809b0132027c60b844f113e32ca4c2c00700ea000490a900b021e0b1c0d4894b9976454c64e4327882e002400380010cee186433a862301be1154236846f0ee2252c4c28cb51b8e36cc83581ad012e32342728113099a2e7c1938a909297001c3b8846f08aa039406f8009053e00040348677129632c404a828f20d606b40678c8702261b343db86df029633ac1718d1c930b) (ReplayFast.packedGroup 6 0x6b4089803320d6003c03486750682449413782df185e025406786c90d9a1f1c3db86ef0dbe07b40a58c728333005c0038ca71966328c0cc84571969066612d80071966025c85b4017801e001c00086250c3219d414e833f06820d0c89e8304801f001c00080690cee005c0078cad1a9a455404d906b035a1a840198035022606646c58ff5085e10b46c480eb08aa11b421887b104de47ac6ef8d93012a076437c80ce8333001c0079155195a19dc04d8001035a044c0138033002e1a843818097033234648cf8d350b92169c6ef82a90b8e17340ec8d928b9b01a420b80ce8b8f115422f90511b11105e03486cd0f6e1b7c8e0814a8333025c003800f22aa32b433b809b000206b408e8c5d002e1a848438d4d224e1acc3e486bf0332072c66a8d8d216230b421a80a48333005c0078d4d000e32b433b809b000206b408e8c5d0d42449c35887c70d920a1c04b8069019e11846c9400f802e001c0cc800f233e172415d87710cee3fd420880070c3219d4311841720ba1c2c658906b1b4e17ec2e384e50bda1cfc34085391755105e33b8ff5013e000403486190c46173420b9095035a1a8401a8113023a10bc21684550862139435c86d10df2033c04a80911a8630948588ac48df301a436486cd0f8e1edc3a786df0df2323486d8dc68df30fb42f684808da301a46a48c6b1b9a025401f916c8d7319d46ae8cef18ae34c46b18d570d0200fc04a83ed189a275c05c8c28882f001c03484168b9b001c034906b082f329c85f8cbf01f6119c06786c90d9a1b443e387b70ee61d3c39787a1000e32fc2338ca701f632d42fd8cbb0b9a1cfa15dc46d241d003e0038771002e472433b81991fea1044003800f0e1632c468e80fb20d624b2007c017033210ac33b8ff5013e000431286190cea188c007906b035a0c2401a842f123a32346918dcd1b8e13941718681099a2aea007d1c9085610440038069197e329c651911f08ce03ec12d8cf10576486c1b08caf07d23404351800f047d0aee0038cbf08ce104488f8ca30cee3fd430c86210b4a0aec65a8417117110ae003800108da486c01a904119790666003870303321ae48cf819b20d62eec0cc86b9233e066c33b809b000206b408e8113006a00cc00b86a120d6439c21580690dfe368c6448c611a7600fc04a86f9019e11549088db28df301d403486c90d9a1f1c3db86b10dbe01fc0a6814b07c6130416f86f88dff066435c919f033619dc04d8001035a047408980350066005c350906b21ce10ac03480970dfe204c06746ff800e1c0c8cf86c500ea01a436486cd0f8e1edc35886df1bbe169c69c8c55229200fc16f807f029a0f8c26086f9849a03ac1ec46b9800e1dc400b81990856248435c86a120d61be438f870a8df30664490801708561ae437c86ff1027118c8f746ffa18a025c33b809b000206b408986a120d601a406786c90d9a1f1c3db86bd0d621b7c37f886921fe028c611807d04ea204a434c09711751bfe0348c7f1522344a37cc89f1bbd1ae60038cbf0336329c6598cb11946025c231877104b603ec003870300d2033c36487c70d621ae463782e3187216d483346b984b603ec00386b90236449c62246b980ee0274003806922f601f464f803b0086083401c835f195d10ae0cc8017000e1c0c215919f033641ac3508bbb21ce066c33b809b000206b4089906b076a4354003870300d21ae404b80cf0d9a1edc36f86c50df2169c434814c8df301a486d8d428d8b2e5c64c46b980d234ec6448db9012a133491245cf9aa634c42d38d628857001c3b881991242005c215809b20d61a8433b8001035a044c1da90d500d21b1406786cd0f6e1b7c2e78199002e2484215906b0d8a19dc04d8001035a044c35083b521aa22ec35c46c58c4618641da84e50c42169404b8dbf191236e489184cd11651ae66a991bf18fe33bc04b913888570ed430c86210b4a001c65f8ca30b0a001c653825b0cea32ec340898c85770274003806901d609bc0ff87710d89066600b8199241e001c3b88d2d002e066421586ff013641ac00086a10cee06b40139059054a044c01a91c90576096c49186f90d72420464446f98cea1be235cc205012a01a42c091dd21fa11843808c930ee60b8c35c42bb802e354c6a891bf18fe0aec04b9139119213041f0492da3fe321a491d08118f9232669882bb040a477237fd1c9000e32cc6518007235a32941028097194e096c07d80690cea1dc465d89db13c510ae0cc8017241e066435a906b0dfe005c35091c923f20a942158d530e3f347c8ff8c888dff001c3b846a1800203e407d90f323f910ae1ad845f012e472433b809b000206b4089906b00d2033c36486cb0d9a1f1c3e487b70d621a5c36f86fd064e10ac2e7cc7b226e0532215c677013600040d6811d022641ac0348205003200fc62b8c4104b60b8c83643278cee026c00081ad023a34c462a91271a21066600b8007000201a433b80df01ca03ac22a846f00121dc40cc906b035a00cc089811d04de17241938d511b46321c62f8097019e1b2436687c70f6e1ac436f91270296470468e4327802e03ac06f8677000206640d6803304de172408e80070ee20394193824f0b0210aa2e4d1d71fe634c2215c5c91b950c9e07580df0cee000400b8199035a00cc137811d022641ac00387710012115403491c9177a))))) (q (q (q (ReplayFast.packedGroup 6 0x19dc168881501ce4272459c09b0cf219dc8b546c98e121b1420986c91515227e377871502fa41ac4034869889602fa403cdbd0d8a075c6a385a718d6418408a8806902b19e416882d301ce09dc0e29094900f1cfc04b86c51026033c36687b70dbe052c364c2e31a22169c6974013853e0a4483586250c320c243778715013619e433b801321d609bc2278033035607148b4817d0e1235cc2bcc41319061e8454542b5812e1b22009c29f052241ac312861906121bbc08680710e7e065c38a86790c42188c0048013012a0ad410e8579069e0b2c384827f205a01440c7808d080610041b8844b0ee248347f184550226325c3d0814b0dc21e7c36780cf002e1ec62098a8a8f430b8c68b45798dde184430c81890af21dce33583128af31bbc0c485790e9f336c37ecdb30aa236da2bcc6ef0c42189410e810d053e004c04a807120d61cfc0cb809b0cf215e4028808d07c61d3c16780bf0bd610c422583ff0716483437c8fe30ee2044c64b86fd0ee60b8c66381011a451dce30c862309ca26dc9168dae8e9f0a7c33a82c5225217822bcc6790dde05f4086829f00260254038906b0e2a026c33b827f038a0b3c0d585eb003e044c04683e30cee19d42bc89dd064a26e215ac29120d6189430c83090dde043414f80090026025438a80551fb60f8c15a834f05a245e42f58d730d931c04384873f082a104c64181d7019e1bf436480030f8e445c3a7848118690ad6377861903120ad480783128af31cfc20a84130af11cfe035806d18f515e63808679038a46942bc86fd819e1b2436687c70f6e1d3c36f848102960b8c69145798cf207148d28c8d182a31cc6208101008a445a15ac0551fb60a7c30886210cea456c074920d0bca0ffc16285790455004e8358d3b1a22332c15a8c7d1a7a025c03682e308ae040406786cd0f6e1b7c37e814b00da19d4089801320820914074905e8e6710042cd472b80023f5a38fc20b04591c2e0ab812c8e070f4427047018dfe337c07b8c1a8dff04040798c348df3117c8fb46ef8002302a368c29b08aa117c8f446b588de4142351c09d1fa11a8615285e88b9b01c402a808c8b8f16d45db45c5813a4294135442fa45e348a215c4572269105e22b80cf020604046664329886a32d2065c05101aa038406d867901950c9e5f981831acd032e06580bc857700046038bff0a9e2f8215cc17d037d0a4665e83171b2d066e26680f7227106662d38dda8197112c1ff808c818f47646c940179b66040466d400f80022f840808bfe80130024147828d1a3100265888d34800f145c6bf4001801e001c0008675054e0d04178833f0d6a005c1a990b1214e0314003800f002e0004153867506820bf40048c7f03b2357200bc6b5001e001c0008675054e0d0416f909f0331001e00780010cee19d4063809f000e41ac0d68035085e03ac0cd4007818e027c00b8009018203240078007000219dc33a8ca3194e032c65282a3068209bc16f8037065210ba065c017000e329c651825b0cee031c7fa8cb10822002406580c1019201a41488ddf223e43f435183ed19690a4600480c10192003c0008675055611b41a085e505be17ac15c40c7801e000433b80c7013606b401990f5018e00048358017001e001c38182911bbe173c15d90b1214e031215dc009000e1c0c15a85a70fe50a46007800120d619d4155819b8682449416f81998cee026c00081ad022641ac004819923020764673419998e6073c64940c7802e002406080c9001e001c00080690cea328c653825b018e0274151826f068207fc85d40c784b6001c65980090182032400780010cea066c65282ab06820b7c15c80c70bd61c042f285e10ee611bc2c08733196a480c6584009801e0664004842b05220aec20e4291801e0664004842b000219d4153834105fa0b7c8cf809f0cee427c19381ad082e2304089846d185e0a446ef43278002003c00483270857066404f80010cee005c21581ad006a10bc075845508da307c2e3442b8332005c33b8ff5000e188430c8ca31962329c12d842b1bbe16942338585100e42da0ccc009001e06640008675054e0d04178833f233e17142e690950d421ae60fb83528d431734000800f0cea0d0403c909f230517360078007194a0a14653909f129517160078199000219d4153834105e20cfc03a80690cee171404d9095035a044c20b835303f203b422a85cd019e025404b88148b9b003c0008675054e0d0416f80690d9a1edc36f814b001e000433a82a706820bc40039142882f19dc04d8001035a044c019800f0cea0a9c1a082fd05be467c03a8069213e230461780d908aa025484c80cf082e31ca2e2c00f03320004193c675054e0d0417880071955066600786250c320664193906b0d42118e8c691bb06860c12193c0fb01f2003c00391771939066600780010cee189430c867503320a0c19f834105be0c9c04d906b035a4494182803302260d0c137872b185d0c9e00780010cea0a0c19f800719460a1c8958ca68333003c00086770332026c0d6803321ea0c9c00b80070e0601a403c85cd1bbe173c2338463227617142dc915104b644622e6c32708aa003c00b9222864f066400785c705460c9c04a80971a750c9e0038703002e003c0cc85c705460aac2e78ddf00d2033c36487c70d620c9c2d390891a3d171e33b809b0002) (ReplayFast.packedGroup 6 0x189431086230dde032c0289179011a05f410e81bf025a00e405e838b0895032e0048343213e19e4009c1c11209002e0098009053a19d41a1833f01b6427c8dc87050e7e025c19186790016466c87591870382008406581af02fa1c1c36d86df0f8e1edc35e86eb0336327485491308337025c0d48c170652066a0d4c097023206748f08413033703cc05440cb80022f745f08fd717ca2f4c08c804701e6028c0ce80c78d7a1f1c373400b80160994004909f23cd002e004829d0cea0d0c19f909f23721c14377801301d2025c19180c70b4e377c90680cb0e02066c64e913119be306c08c84610a2e10d400540cb80120a7433a8343067e427c33c82b90195066e07487050e7e19e40e086ff02fa1c1c370879f0d9e42bc44680ce818f332c6a181890a9a3502009c009053a19d41a1833f01d2427c8dc87050e7e19dc63d8c6f18e608cc64991f308c2031c0098b02818f00248dc834318de47cc84f86790cee43ac0e089028027025c33a8c7d0d8a0a342f48c8d0b02040483982448013031c6b98009018e359a004c29120d6031c00981dd0c4a186418187150012467c33b809b035a009c019824d05520ad2004c2910c4a186483580c706061c54004834d0026077485886790f42113c3d840138522002406388150c4a186483583030e2a0d340cd8d670af2004c8cf85c880270a4400480c7102a066c45980710c4a186483583030e2a0d3404d86790cee1c2420a8579233e06a482081ab01ce0354126820b04f602fc0e2817f0026173c66841a9916601c483586210c3200cc08e824d04a2063c06b82a90e6602320cdc291116601c4063906b0cf206a406a808d035e40b40cd818e835f19e422741a9852222cc03880c720d6026c33c8677212a06b408e81c5031e0414046819b8806112a063c00905220004063818317f62fcc04b81dd212a06bc858906b00022fb45ed914717a62f5c144806b03ae011405186bf0f921b2c2158bfe818f00040cd8001064e0024063919f0b92105c0be8189002601ac0eb85490d6a173c6248ce319ce045426281a88b9f075c2e780ff0d391ad623091c68d3b01ac04b90968b9f356c2a68d5c8a930a44004919f0b92105c00981d700d6026c33c8677212a06b40e28113020a173c2a4869d035306a40a6469d99c6131467345cf80ea115407682a910251526004919f0b92004c0eb806b012e426c1488677013606b4089803300d6025c004919f0b9241ac62b85490b9e1c5416f801703531b843cf86cf0351152603a82a90d6a09346a882df19de355c08091388027004c148441780020c545f440c780120a44835819700021cfc063915517e6362c68c8cd51a9a072c0be809701fe0a1c62e8115031236446c990cb098a4892063c001018e0c9e5fd8cdb03121bf2063c291001241ac312861906120d4406381890c221dca0d4c097082e033c6ab80ff19bd004e8358012818f1c2438a8415012e4724835873f00022fb48968bdb17c2075c84b4017822a052a004c00900ea0a44835809b0cee189430c801703ba06b4019917106060d248a24017802e031a0cdcbf30312364466a85511b19005e00b91cd19a1005e148800900ea005c8b8803320821c54377802101aa06240be81c701d20a6c1298581006e45943a7919f20d6066c8f586c500d61a744098097064e425a0cdc0970cf241ac3118611097201d404683e30536467c04d86210cea1ad436885e5002610142bd85eb00d60ec4218819b19ce36ac6e381010ea612020cdc19b0352152c671419b80d6321463286c9099a04547f440178012467c148906b05be1bbc0be819b0fe634ec6448c61051e01ac08a814b0dc21e7c367906b191201ac8cf8d3b012a1fcc00b8db30a92033a34ecccb0b4e33b20cdc00905361bbc086830b05a2066c2fb41998332350a193d06102021a720d4c54f1171066e37782911166002403a810d03120c2c0be808d07c60b7c0cb86b5080a1dc40cd8009233e0a3c6a3419b8cea19e483586230d6a1be404b829b0c2212e40d48621033645e42bd832701d217a42c0801300d6227c05c83b106aa1cbc3db86cd019e22ec671880719bd22ee0808dc7117315346e1472f80d61cbc36f83c10296045462f489f80d61ad437c80970e0e1b843cf86cf0e62033c364810119c6201e2a58ce68d9301ac33a85e90b021ad437c8c8521f6371a193c09b0cee42540d680b9006a0ec20cdd06b0cf20714380801300d6438c383401398e632442a68c9280130a4404d8677002607740d68033230e0a44009906b0c4a1864184800100120c9c33b809b03ba06b40899095021e42c438a906b100e07dc3d0819b0e7e19e422786c91a7636fc6448db3186202540eb814b08ba03dc871419b8cee026c0d68113004e065c38a906b0cf20a7c076844f08aa11bc3b887b11a7632246d98c311b72368c04a819a8f631ec438447a18f42320a40ac00117e1201e1a481830e12000433c8be717f62f6c1718413089e2a2a009c013018d15e62bc8708856b34cc2d38d8480270a4483586250c320c2437788b30026248408680710e2a026c33c8677011a0f8c40390eb053209bc01981ab038a45a40be82d10bd60ad46b94807852241ac312861906121bbc00989210e2a227c1a788150bee201a459c0531165201e086906b05a609fc8168806902b1bbc08685f70136)) (q (ReplayFast.packedGroup 6 0x2f2460c4970a4122ee0f18123034922e632a868a916703dc02487b6913f14c4319867c911b02640e1486984b21afa409c5330cf90da61b583690c59032e17180cb210608f2005c00b1e89201e2eb866e8fe70a74087834705951fbe24385188fb708048bd907d04791f3e03981e701d91f2e32a866c8f930a7c16547c789fa123c38c47bf82360582378d1210de11ede21c80a48f6b00f403e47b3806e08b23d8c21104591ebe84182448d3f05347f2869e8f570d7c1d547a1806e0eb23cfc62f0cf91e6e0a690c30da91e5638391f08bcf0aac2f34791894e04ca3c3c78706711e3e1af80128f1711bc1af83da8f0f0aac337478586ae0f02133c285218e099a3bfc535037d1df61cc90071ff91b2e0e486c38d861b2c0f6476381461d8c360477386be0eba3b8c1b90cf90d961b283630c591dbe83f86b48ecb19543374763932601f23afc6ff0aa51d56143825701ea011c3aa4307890e0dec25442ff85fe187c18342438486440c1e047558122434a3a9c091222d1d3e0488c4c867b01dc19e474d8c5e39fa3a5c10f1fbd005e0e580168e93072c8f147458396343a053c091014d1cf602f82288e77035c825473987ee3fb2040c069010101f6034807c810701a4041407f80d201fa042c069010908f6036823c84cf0254133419d812606721e0c06f0781028e04880a28837025c20d43bf80de0efa1e2c06f07890f0e03783c2848301b4120424580da091211fc06d047d090e036824282a701ac0a9414d80d605320a7c06b029d05460358150829701ac0a54419812e1062052c091014902a604880a88e6f11ec21d441f812e107a0ccc62f03311cce3df87b28e5f1efc3c747298f7e1d8a391c7bf0e6d1c5e3df87168e431efc3c247098f961d2234dc7b70d351b663db86d88e0f1f1c84646938f8e1a4a380c7c70e791bfe3bf877c8dfb1dfc3b746f98efe1d9237bc77f0ebd1bd63bf874c8ddb1dfc39d46eb8f561e6a373c7ab0f211b863d5874a8dbf1eac39c46db8f561e1a352c7cf0d491b4e3e787948da31f3c3c546cf8e421d52366c7210e511b2e3cf86f48d2f1f2434b46c98f921c8a362c7c90ded18363da860c8d4b1ebc30640198d4a006234fc69f00311a6e34d80188d2f1a5c00c46938d2600620cdc0f900d2066a35fc06d16d11ad608c869d80d642d2348c07522e11a3e04e90048ce318bc3384427813e109a05fc099017d15ee318857a849b01d41264429813e10a2216c09f0859095603a825484a301d4128424f80ea093a129c07504a509be04e826e84d30274134426b813a09aa136c09d04d91a3633a86908d1719d4346466f8cea1a2a336c6750d1d12e631984b88a4719dc29145258cee1492293c6770a4d148633b852087b701dc1ed416180e6058205ec099017902ee04c80ba8aff18c42bf457d8c6215f225fc633097d12ee31984ba896f18cc25b44bd8c6612f2046c071011919ae317866c8b9f18bc33741a78136069a0d2c09b034906ae04d81aa8a5319dc29443dd80ee0f721efc07707bd0f6603b83d8800f104400345c9813a461a2e3c1d30ee115e6000913e8a931934807446386ce3f82217c0551fb510ae03a8fb8882f000460644158002301a1f0c00118050f1e0008bfe871700045fd432980022fe2193c00117e90ae60008bec856b00045f4429180022f9a132c00117c108ce0008bda835f00045eb41ad80022f720d4c00117e5066e8cc807c8333140c327866a8197074c03682e32325004e03b83e080173bfc1718e92800f00243128619000e41ac23140078012427c14e86790cea002c1a0833b01d2001c875822f03820b142f28ddf162a066c004800b053a19d41a080e90676001c11782c50bca2c546ef8677002606a2003c00b0196001c009800922be19dc55f881500a2416c82b909f011a25fc0cc8b15176208e42174013997a00240058012800f032c65e80090016457c84f86790cee0704003890c81970024005915f102a032c028905b20ae023415a819980a2002414e8675068203a406d833b20ae19e490685e507fe0b1443440cb8012002c8af8cab001619e4004909f0382032c8af829d0cea0d04074833b0cee34cc2d38ddf0bca0b1446b40cb8012004e8af80068017002484f829d064619e430886250c3219d4005830503ce0cfc065801321d608bc0e082c502e619bc4788199000e32aa0ccc6770cea244c4878911019f16dc7e2401381960024005909f019e004c0cc419b8cea246c48a8918833319e40e088f0819f043400486190c4a0c14848909f0cf2033c8889112819f00240f3829d021a02640768051213e19e431286210c4609dc0b2808d043a06fc0ab8039017a0f1c1c583708027002484f894b0012427c14e86750c321894005830503ce0cfc0678679038219dc00985170fdd004e06f867500260662067c009213e1bb4065810d0c321894005830503ce424414e809701da11540cd8cc719ce332c60d806d051a145c2d38ddf08de1c0466f8cd9019e10d41ad86d308321c843a2419b8012427c376819a8353330c2db85c68337002430c862500160c140f3829d2122032c08680ed213e025c69985a71bbe11bc380910104ca4262065c00b1029004e2f282c50fb5002e16f8009213e19e41a1800b019643ac00940cb85be002c004829d0cea0d0c19f80d501c2036c8dc909f0cf2) (q (ReplayFast.packedGroup 6 0x204468487e301be178c06e802f049a349c7b385b510e5349e11c8f049a4714342e74d1f8ec21342292c09f013614bc2924d1d8c9a19aa68cc2dd0c59345e32a84de9a273f0c3424d118b661a32306c60d1a1f1bdc2544cb988263eda421c535089d208e28284de8fc733ac188885f1022208c3f188358132007404e802f045a09fa3f1cd0d0692026404d86310cfa20d40de87e2906b04bc3f1863d1a0214bc65c86650f761d6441a90191085343604c809d04f9342604c809d058a09f2680c099013614cc09e81c299f318f43314cf3864a3f12678c09f0132113a677c55d0ae533b604f809b0a4933ae06e80db013e19d41a0800899cf104c2d44ce38826146266fc4ff19b7193c8074cd5813e026c2958cd499b3104c2d74cd58922149a668c099013a09fa666c01d199700bc1144cc78132007404e802f1fde330e482827e995b0c446564cbd84fa037406882d099770074017822c85d30ba43e28662995f027c04d8cab892e14a23e2c6ad0f8922262178352804b00943f14883813e026c24b8526867300f403f9197014d009601680db02c232ac65788891106222401680db1956058480d80df01ba009404c809b067207dc49181c10a5e20d4417884309ee215404f809d0136104c791831b1d7d32e627b88349107220c65ac1f7069d220e65a901b09ee220a65ac09d01363adc78e831f1e8d32be04c809b02da059c0de4889805a036c6558161195e07dc0b68cad111132be01680db1956058404c809b037a059c42f8cad8c9e173a655c099013605a40b781bc994f037406882ce993f193c28385ce993b0a84109824e993341fc0a54c9385361cd24b5c05d017d25664b5895d06fa2562648c219043618b239ac20b049d107e22f835b078a1cd420f4c8d812e11843834c898a9a15447184c87821e07840764c8588de0f7a641c1e1053a0d1c19c47cd8f9a1ee263fc55d1f9931f67e586628c0b01cc3024c7b93b616aa63bc5f112231aa43e048d791ae0efa302c07709b9163e237866e85db11641f6891107850b96172860505d90dae1b5866f0b1e0f6a637d19701451e46026879098d70a9c1264c6580d6489262ec0630071315e32d862c98530b0c058827c8edb078c09181608dfb11ac61446018396438c0a842d38dfa1f5c3b686eb0b6e16a43008682859b0b4c06b82cc989314d405c81c48bcf192c32885e718ee193c326860f0c3218746248a0b11c227b42a0832521a21f443eb87590ed21bfc33e85330a6a14bc5048a0718ba2832624c311189231bc4694c49862231dc62488ef11d2237c2a0832521a21f543eb86a90dfe31941a9834d03d607cc0fd8c570aaa0d0447384e709de0a8c25d84b911c614c46354c65855a0b1463288f298ef28644d88c4911ed31ce14e834098df07dc1a78353053a0d0406a81e503ce06fc0de818b0a6a014405f4c6b84fa0e7405e4c658b7a17c261ac60f1869317624284e909523edc219855298a33f0c34147a986221ea22f3cc650622179c3d4c50d0ce5179e09786510c9e192c2f388f711d2237c47383251899179e6288c65062204bc328864f0c9607dc1a7835306460a741a080e90bce27cc5018c4d13e9179e325864f06461ea416a85e68f53268c4d08c4d1361179e156829d06461944327864b0c9a18d416285e704a6317452e87a914b1317631a8c5d18d6157c63747a98b7a1ea43424c6f989a2a0262eca4f149624dc2a08c5c98d71214352875718bd319609786510c9e192c4f688e11432282c192813d189a2822630c55b0ae5317e24284e90955317611c85bd1e313146328864f0c9619346284c5789d21504868855518ab1bfc3eb4c51825e29ec52a88ef13f604f41928a47189b121427490d109561d6c3e94c4983ee0c441a78353053a0b0c1a081e503ce06f40c7818b0166143c0464c458ca219aa620c4970a4530f608e81a4987316dc3424c358c3219f2618c6271ff930be24884b6985b0c442e74c2986ce0f6a612c5710e421e623a3c6770cf90ece3a3843e87530ea401183b2984701742228c1f86c20eaa60dc61b0af5305e2958491097130563ac87830ae2181c2544c11890a1d642544c0d892212f2605c15d0cba1392603c65d0605300e1cd8bff891e12ea1b1c6270af63ff4031836307552fee24784b897f30e842be4bf58cba057418145ad8b6e16b23a3c6d30e8d2fce3ac854117e31ddc2a94bed8cba057428084de97d30e6c7fe4be78ace00e228ec53d0a392f963e1866497c30a8c19f475187121b243a84bdd8f7619925edc52d17af18c433e4bd3828212f25dec5670aca00e25ddc4f709520dcc2294bb7892214825cbc097012a16b25b4c2bf18a12c562ec80ec962304f425c4b03858a0d42565c2c50bfd2b160c081be957f1b843b64a91858a17ea4f1c20d04d1277604b809113ad261604b80951309276e3de879893af11ec21e49b983d60d424dbd191131b1dac3de8664930b15742d7497f85aa0c94190451f890e147a4bec2a32191252e04c810701d924b600f8228924714d480480ed01320702490c35f07fa0f62378c1ed0de2028a48ec05d0179246e02f822c9233246c0e889189237246c74281d91d75246e0eb81d303b63a1a48cc1d503a63a7a48ad1210e59244654b8080921f011403580f30146005c486d0c30d792416318822c91af2a5c03f48c980a2) (ReplayFast.packedGroup 6 0x384c25980d31bf23894438c54f10e1378604a82050d2d2fde07980a481a701dc03880d3030e389a3cdc65d0611034e27a807100ee04bc6f3879b1bc22fdc19480d3003637a405e867d00ee01c42248e2507e238726f4c07100ee01cc3cd8de109ce04bc0c6807100ee2fdc19487708f3701c403b80731bde04546f48df503a21e6c6f24de981c2009c81f4de789ce01dc0398c1709ba228a6f2c0450265031e02680c69b13189c25e4c898a620e8461884bc896701c403b8e1309de389c0c38df91c4a153c6c44209991212cc1044ddb80ee01c47158e2307ca38ca6dbc0e501c201dc03980710056009c31186190cee08cc90d904109ca133439588ae9b2f24442f7474585c61d12259cddb096636dc6f244b3896601dc6cb4ddb87d212cc64480771b2e060473844b3896632240c08e7d1bb601c41f68dec9bb7376c6f2c0771cf1376e2598db7830232222d1c8150cf912ce64485a3096639b22d1c3e30b4601c440a8db69ba336f433e45a39912168c03b8ddb1ba239a47a9817b0a9e3b226edc0711c2a37940bd854f1bed37461f1802b0036322425883ab0a6a009c1f681431cd5368e31d86649b331aac2544c8980ee36646d181791b8e32226e6c077195936fe1f0867c9b4701dc6d18dbf1cea0fdc7394dbf87de0fb473d4da380ee01c46d18de69b3301dc6cc8dbe9b8f01c46d98dc707d638ca6d9c3ef1b653226656807700e237e46448e269b8f01c471b47db84b21f6a6e1c7cd22b936fe03b80711c26385c1f58e149b7b00ac00d86330c620eba6dcc007071536de015801b17ae0eba104c20900e2060470c4db387da3e9a656cf9507ee3e62104c0771cf232b41f68e7c840f082410386a49b6319846d7c6a50f71368e6f583eb1bd1168e03888710b46368c6f4400d8e6244147f2910b001a05326d1c6691b46168c0388e190b4621c403881811c5d36ae2b1857a9b4f189c30d84e0915322a47044da389f6216a2d1c8710b46364603b8f948b470fbc6c885a3030221c47d345a390e239f22cfc5a30c36167a6d0c53117f536667b183ef1ead365e7a883e91ead364e1f48f4e9b2321c47af4d8d898214426c5c6370d05362603880771c511a9e05c8452878b1a9c1e24d8786b610626c2c143031535fe295867c9aef221c7094d6780e23862656c0711bd9314603980711be51f9e0388dfc8cd319a443887e6922b192c33547e7922a1f9c287887a922b0c447b248c788620ec2364c04300fe0e2436486b29163156c2b84891890a40aa445c2c506a5221e1f683f31e95221648a80a490ef1944186866a90e301dc0388f9b10d70fb471c47e79f5a01dc03a807310d640a465683111e06173c7aa8e970c9a131c3f3486b80ee01c4206866900ee01c439c887a9003095c12c8e0a8fe301dc039848f09c119a63348fad0fe201cc75847f18fe2131c40048058c96403a400c0771f351ff603b807300e238d46f884c71c511fc63f8831100e619a403b84dd11091fc6334807300ee137403a8f611eaa3a5c78184c70b9e193432887e7916221bc11c88008eeb3c5c7cd85851f6119a640284e700ee01d4287850d0a0e1f9c1888669061e1ff43f88775110e168c43585b3116e190c6bb486b8c9201dc03a85a30b6635dc445477580ee01d4437887710e219042d185530b6631443ba47f18b02224411c886d1ace21ba3f3c5070a1a143c2738c451a3a1f9c43588708fcf201468e85070a1e139c6c287e7110e21ec32383bb1afd1f9e40285071b0a143c273866b0c6a19344638d7f0fce0eec1a781f70fe11f9e287834f03ee1f9a6bfc075116e22c42a987751f861a0c2c28f16918f0c8c6c388c7077635fc45b48c79afe231a6c3cd7f1139361603b8f549aff18d4343cd730d0d35de3418d738ebe1f5a454c2571c192266297867c900b192c33585070a1a143c32584e700ea0c4418788051e21224603a80711122226445488b110e2121432485530eee1de43ac87290952133c1f48e08912322146b988911acf359c2a94d7380ee01d41dd8f0c9acf12143bc8729205621ea402c7fd100a221c11c886b90d621bc6b3886c900b01c400d80290ffe08b4778880384b238ca3ffc07700ea35ba3fec07700ea20043fe87ff090a154c3bb87790eb21ca47fd902b070220144018d6f8ac616826b3c485205624a62a987610ee91ede03a8073065e0bfa28bc0210499067635b873107da24a2063c0f703aa145c3db80c70339358e29781c49ac30d5c1f383be9abb115c2198419070e1d0639287409ab711bc1ed4d5786c2109a0cec1170339354e32b868a9aa340e4126415383a204640a94d4d86de18b2122c28d0489230629684211181352e082808c9a9311b41b784289a8f1eec3c185709a8717446a0c6530cdd34f632e862c9a770e0469cc55d0ae134de32b832f0cd934d624b85210dfa1392699c37d0ae10b4e29e82d30c0e180c698c5a920ea1a0a169c53d05a6230a697c4f507023052696c5631ff9307e2bd8ffd00c6307a694c65d09b530962db88c58aba30942d448c38a7a146243ac5b50abe16a2439c0b904f920361c7839f0071202e15685f090130374017824d102234243f1880910ea203469388c49013204468487e310e6202406f80dd1016178c2da8f6690e7204468487e301be037404f809d10e63c7c7ad85e31186169c7b3487381ba)))) (q (q (ReplayFast.packedGroup 6 0x434c3c450f580421a4282fc64d20bd43ce2a08682a1e31b443dc50ef8c7227ea5f3c57f0af60e945f350eda34e17fa875d1b70bfd43a624b8d28a1cf19740ae84dea1cb19740ae8822a1c719641e884daa1af435c50c50cfa19e26c286fc64b0cdd437633785b30b51353631c866286db0db46a6459f9b56167c2fe895723150dbe01b802306dd37c62af85c30b510dbe1b783611be1436e02d80bca1af170c50850d58b6617da869c6f70959433682c8428a1970c2c1a650c78b6617e2862c3831ff142fe28284daa17b19642cd50bb86ce11ac21450b9855617ea85bc46d0bed42d633a86550c5942c63dd87691f6d42be01a9218972b15045ca50ad8e7228125e9c53107462f4a44dc091113521ee048887aa15300cc01a826f01d64862802c0e701d24012852c1e5067d2fc63b48bf0a13b139c6165099890e425605c8bbb89ee2eec333509183ee0d42846c3991961422e24c8038a11305746fc50878a6a1e7a841c1ef01d942061b79218977714d43dd875917750ee62af8639077141fe32985630b4941c637b8788a0b30dbc838421b843608342bd500584de00dc90c4de394864164524498d8c72378c43a47d38c6e13dc4c690048f7b1ef43e95075873234b2839c3731a5941c61b08ffca0db1eec3315059a0b2293a833c7bb0ccd41962b1904aa0c71e5c830c7a50bdd417e188866aa0bb11f42f7505b8c7e16f4341505985a6292a032c08900c92e165c28b8aa0a3193c28184daa09719342cd4b858b7a2e12820c5b70b862d3a815c50f08092e1e2db85c3170d40a62db85c314ed402627884fb1639401624388c29fe7126c3164ff1982a1eea6e1c53d1b853fb6287900e9fd3040c3ca4fe1804608b27efc1dd06a13f5e23685fa9fa313dc25647bf8f7e064a7dcc02901c609ba7d8c2c305013d2e2da8b888f9b1f3433247478a5a1d1a5f2cbe516a93d1e07180389e8b0e642be4f238b6e412278ec06308a53c661d28f03844e15f277fc39908111ef63de915c9d9307740764ebf874a114a300c06b0c013aee048882a9d2f13d427b8b4a9d270a6416849db831e100c0c545ad93b616b2743c08d03153a1615285f89cff035c06a826f0066069273dc64b0cd92cd627a84f709d22cd273ac1dd03f939ce6748dd70a9e37226f5cdeb0a9615446724e71854a1792735c6370c7a280a714c4f709d2296a6f5cce11b9f153c6e744d589ea13dc515436b89aa0daa0cec0fd033935761ac8d5c85db03f417640cb8526032a6f2c10f1bd5134e31d84d2822f045c6f24ded808e02926f0c06d1bc10b4e2db82d2990f0a746434cbf808a028a3a7c03d0e9d32ce10a8dec97ef01145fb4cb18a6a1a9a652c3111a45005e0358016814f03c4053473b82121cea651c0930cee025c6598ff519620254652919f194647ec65f86210c3238a26dbc677035600d484980e924320794004432980e201dc1948db70829352e0288d4a9cd30c4464f4e3582c610a42488361097938c607584289c5b157c2d74e298b0a16944264e0d827a12f2705c47b0aa53826105824c9c0713f425b4dfb865e354a6fcc50509b937de14d82529beb00cc00f822c9bdb0bbc1284deb869207f26f3c20b04a1378e4ed86649bb717d448886669ba318ac1824dc7a0fe01fa3dfc7bf0329091610282449b7b195424b84da9b67017c0a14d679eb63d9c2d38f1e89a713b424284d29a8f191431d8641179132b632e865b07b931461f68de696a72f945a985b516b12f962de85b71699255e32d85630b35232608682d08e73232471987391c6d23266d98cac91470e0c1c089568bc300f42f04871820a23223f3c62d06ca1d8e2b5803881cb18dc072468f84261a3a2f0c0f10ec5177e2ef80eb0bc11b562de86850fa61c5c39782e70c121622357c29b049d172e31c855b1a8e198a221c4f709e2228a1dccdaf0cc5034e29a81c48123024462880d3012201cc1f68eaa876f14c425e423b8c2a183c2724209868617fa072c6af0d0502460488dc71ace061c6de87e6812308240698d671b8e36f46ed80e510e2061c08a83e300ea01c4033802b00360ee404880451c5a380c6fd845f06b6072c07983b708620eac251850d026637b436a90c30d2608ec00b43b7808a024408a81cb01e60edc5fb43b987c601c46f18be50b963742072c01b07c6376c01583b901ca371c1d584b1243637d21dccddb0056039490d84431be90ede360912121c20ee40a680cd076e37aa6fac3e31ba2376a6f9c4e50a2137c6114857c8b97038c07085cb00110ee636e83b9235137b608a8c650e0e130436a8dec87730ee40a64ddb9b7a376a378c0f30de137b66f881329b7b034c6f683e307d20fb46de80010cf937c625185109bdb034c6b38dc707da061c76e80d307da371c104811507c637c42588be51bda37343a486691b1937b6015801b075610c401f8ded0db937c606983ed1bdf0fa47c44d99890e36626f6d12117ee39526f4c8370776212a6decdbd1b35371e6e380d29acf37a46b34deb808a024408a81cb17ee03cc36086bd21c21a6c383823b02952f96015801b08922f926f4c0d307da3d7a6e6c1d9099a0532069c07701a63d5a6c8c4b10cf9034e6c88dcd01a536460c38d909bcf3e141f98f949b23364403b8ed89b2321c46c84be589620eaa37cc4cf0df22f92259d1210145034e03880770412) (ReplayFast.packedGroup 6 0x1c328bad175251f00dc0198677207e4214074928da436002293dc05b24f602fa945c07303ce049c84581609c1b3eec7064f2f8c4619f2780ce171e5e096c780528982ba40cc6039287854e093a942c1b103660652941c2ab0bd14a0633b8bd6a4ff0c2418952778c6249ca92ac19f037e077c096524ba4ee016c92a924b24fb08a42b38ffca4f7042492f523d89ce137459a4b09a47a2c2292ad25524ed49e66ad85fca4ef492c2bf527582b204b2939c677113149c624f926f8a5e4894291842903463f8a936c1a10a4549ae32d8acfa44218b2005cacf179a2dcc5df8413001549a65028fbf0f861bfc9298a3ea4cf293c4e28a6892930c944a45265860a049c316525fa4be17ea435cf9b10d63ea2925cd4b249601742ff8109017e1114165829b1b72498e29a8bd6a4c319747f9525989ee271a910c2d924b1038e03a80e32441497e06b80d90bd1497624b9224a4b73ebc7bd86811f59496616d8038a4af0aa4127524ba496495613b85fe9d9f153c7674a95864a2a52929c4770aad49466dc867c973b15045ce524f875615942bd524b80ba02e492550d7a1ae284a926c1a103de06fa925c6310af618842b2924a97c318c415286a104de03a4236803717c20024925c813075522fe45f8539116d49261898f62a48f3864798825b1e0949160cf813503de06f2921c65d09360b6c31652418a663eec01c8139097148fe39c8a2a965707140e181ef207d2c1e58384f71655056e0ad818ca47b2b8c576837b15ed40ce32e9032a47702e4421500982ba0bfa605cc0b0a212bd66cc8ae109ea2bd26ccc4f720112c1e5af84f517252bae5838aea96132c5c5858af716123664818523985ba0d92546c32515192c1e29e8b06a46f047c090862ca46b14cc25c9233830e0712918c1f50119420e0fa9082a45f07040bd81c2a45b14d4228522ba07e06f2914c65123d1489e2888b350e7238dc3a78e58a44b14bc29051b99eae38647af8e4f07da1d3a433c0731e923c1474c82e310cd2bae5758b0715ea46e45705223940a28345038a090a7a46e2910c07301c20cfc17f521f893e148a90ec63917494596331915d22c9485e19289eca42728ec23b8a28963311f489c8b188f7b1ef46c55211815a0b0c13e44f395a613cc577520d8cb21672905ca052413157469945af84c610442d7520786be0f72902c55d0b512e6e2438485173548062428974a3ff16dc63b9026a3fb0e0c8fe50618f0641828fec381163547e62788b76a3ef402c1a9459b87aa166a8f9c6590c5a1d8e2b48762872f0e5c2254fcb8f7a44fa341c7590d051f3631b87cc93a313c427b89d09a3f347c3dc49b789e226da689c6611f9633ba3d1cd130f4547c605a80d2a3df065c0df46ed8dda1e228f6c4e9218947ae1888cb4a3d30c3c33546438c82190c4fa51e7827a143425c51e58aba16aa8f1d02923c316d453d4d2f9a5e41828efc55f0c8e16d48eec2390b11476e0b3816d037d47661cb9130a3af0f3426e51d188da0db490c51cf806e128227fc4ff10091d6e3ad9190a39b0da40094d0f8706343a8e5c42f0af547267fe91c780c608a28e2c50f1009470623e8dda936f18ec4db51bf854a1a328dec4992169244648885f48d071f4434151bb893218b27fdc5b72255378e5178a431492104c6f14bf389ea2fcc7fd51b986f611dc27a901fa03e27123adc76b0eb62712341c6410a821a0a8dbc311122946d6287913ca367150482d4b6d8b6a2db28d6c47b08ee2b7a8d3c05d038546962d990dea34720347fe4ac5830e2b128d0c37b1ff5466689489112061464e3e086e70b1145ce2b19172a31b16cc33751878bae17da8c1d0bd23030aa4126517d8ac615f28bbc30b17e945ce1e890bc8dc3121c20984f506f611dc3705171808a073c37846e1895210ec370875c957f2afc21d479b82ba1e6a7e3c4871f8d45b623d916b8b6e17ba8b4c021006e0eaa62bc6310ac6315a3e9c4130fa5459e243916698f731ec3314daf8c72157c6d790308d0b190c3424ebf8a6a02d475f4b2b89f62caa36ac6430da9459631c8a7a89ab135451584f51499135626a84fb1439402627d8ad296f7352c0c54b35966a40245bd51619f4e3b848adc54f1f592dee5bd84ef165145562868804a2a711ec23e8a1aa2a313c450f4bf1a32214e45f8514f8abe16d42d5514d8c7a18ec4fa5149a29229a429c8a5ca293150429e8a509eeb28cc29c8a309ee707840df4ed5891e42d2768ced11eea154476a4ed18a9a152c7684ed39da63dcc2a78f78911b026c44651458c7a18ec547513b882644ea8a1c29904d144fe2db8d8a85a7104c169513d862219ca89dc53917e23eda4ecc06b13b144e623d8477167d44de23d847716a944d66cb9026a26314cc09e850b097d43f609e90fca25f1874257900ea25731dc8ae51298b7a17ba893c5a10b3a11bc1ec512587423ff2891c2110451447e2878670a237121c5dd511986c210b25cac53d1729445e32d856b0c5944562998e0ca223189c30e9110874714c405a83a308a5444e23b8552a22309242d2510d9f961982884c6590c59441e28584b88fcf196c3f3510382c610b42368a9106dd4006800902698fb31f469c4d0f9a1e34e287fc3811a76343e6878788a16342c433050fd83ee0712341d0d50d0543ee2e1863f0d0543e61c18c14a1ef183c309859aa1a7)) (q (ReplayFast.packedGroup 6 0x14cc1ca83e1074e00e409c81c50e7a20542998bd687c3159c112857a8437086c13740c59bc2003c0628dab044a0f8413e85fd0baa09ba1f0c0c51a5a0f841c985351bc2082400788430b4736ac2178631013e168c6d58225044e0c4c32d87ff007249148ac8b6887c303142b18c1f1a5a37846d5822707560d7c015803106c63fdc1128209001e18c43f38be104fa10bc2d1923111362cd41f047e7818a158c6968de11b56089c1d5835f005600c41b18ff7044a082400786310cf2465415f842f11362bac8c587e712ae0bec2e990831816064a575c5a10cb2308a44dc3130cb61f9c17785a08e1b077481f40c5801e3784386889b018a451c11282270a6a2bac13e809d04de03ac584922d1ffa15948408039034604d40e14b099bc2003c575827d0e1a226c0629147044a09bc15282a3013a089c29a839324f200e409a8c490386048c543923d0d012bae00780c50a6a114c062800f041237848a3842f044a089c3868393220614d444d923b0dfa0adc24d8aea818b003c6f080c5050209f41069194818b1c346f08209001e3f5c5849101044e08942178ffd0aca0314881c51107ba48fa062c89b018a220c9388038973b14f45ce4fd79bc20824007921d044e10bc1d5836306be2c249138aeba46246e2062caeb018936fe0f081bc8e1b37840078dbf04fa1c3491d85fd1fae1a826dfcde1001e1c348a391030c6210bc29a8511166a36fa8a3c5350c620a0488082c7074a023484780330cfa19dc193881502f22caa881c70d1bc2003c8a38227044a440c13e809d1f7209bc075919b245a3ff431386290aca420401c81a32391466e38691471bc20894007910304fa09bc06b85cd1f72327404e82270a6a08241c992790072126c9188f051c9e3cc49118e18a2071c3429a800f08a6003c1048de10e1a451c31882270726324c21782bf0a6a168c1898d3d2206466c04d80772441466e881862b2461451e29a8de10412003c318827f0502440464e82c7057e0e94046908f0432440c2d14be1a336451a43dc0e902c60022386c00f1bc246ec8fd870d044a18c42888b3510f609f42178dbe90f7466c8ca470d801e08246f091bb23f608941138be11ffa1594386888324e221ec01c51038626440c69e4be18412003c6f091bb23f6089c3188577183e2f8413e842f19264942918c3130cba0574270818124652f868cd8be10bf9488e12d85e0a43f144459a8f628e1b488c386521d9bc2003c8fdd08f23a7159c2bd437189320dc28e4c13524e946ee297870d041214bc911519584fa451e742826ea20742943cd510184fe0a042be82bf0ace09ba856c65d23751c2e09a870a8e1b2c1c38690669a8f351c90e4ef59dea38dc12c8f14961308242978af524462c22847c27f05020afc13750858452082c8194ad58ffe3eea279c4f309da13e456a50058742114a7f9c6591fe50ade04f82b687c300241f09085245d3786104899a9a7b07040bc81c29947034406e82ca984714448564b938a223d8a340d25b030e3d947b386811e912dce0d1921e96bf125c69e492d8cfa46540e0436f86de10a22bcc0eb0af1236e6058d288e7b015c918470586463f122e3c0e7211d15e606c82ca8413003c2f58631041214cc33e86770e0a0b140d790a704fa089c112800906a2467c13791fb215248c42088ff5200a44041418417207e0ae40d4857908ce328c8a385c70e251c1629981f70c6219f431083270e7a15f2104c00f0c620824382867d11b60b14853909091b707dc39ec1c1038a4a3c39e470583ee1c1239fc629041e4722382cacb0e091cee0f2903e8e0b14d41048705027608a401b856707563ff2382c52f0a6a082400781bd078e40fc06a80e90b9a078c073818d0a220d8c2fb85e91a5a196403183ab06be13921e3c03312590cf60318ffc8413003c31882090cfa18842be81f7064f0ca40e081c501364a3c08e869500c2002415bc361007108260fb8208856b10b42b283610af903160628b928413003c2fb8dab0a6a14bc2bd857f0bfe15947fb82c1075617a407480612455076e08a814c835f0b1414040c5979a2d7c5b986e1177d003e9258631184614cc33e86770c42003c5fc91030012352c06283451029031692586310a6619f400486210afa01745fc80c511161cec05f40c5a49618c4299867d1a960e2c04b80090c4215f41ca8dab0bd60d0c15c912d018a09ec93382b7193a4a3c46d8291035e1c1439f833d050e474c389400fa49618c461185330cfa352c40a8209001d06be2998ac4801f18c4299867d23560ad404a86770bd606a4004828f0822440c2bc83c708620e840378459035e0c9c20a81b707ca076c00787949847492c6f08c230a6a49ee2bf805d249d499e162827b22eb0d44823c2a304dd308e6d58d4b0c6219f431088150afa308c0048343068a0ae48ba81bf02ce1864311818107c22cd482384e0a2eb308c00490851fee02e40624de180b6492c6a58de122ea14d41d58037159608a28bacc230c6219f440a8209001137866a586311bc206ec0d9867d102a1864311818123b60f8426f8b349bc334b49258d4b035e14d4565927a8e1b1d649338a4f145a0dec51f42b785562a420d7d1ab00b617ac318867d0cee0c9c40a82b5035e01348ba822901720b1488182b900120e2c14290c1068a0d6414881bf225a421415b81131bc2) (q (ReplayFast.packedGroup 6 0x5740c842238df61b141114fd98a6612f2701c48f1c053ad633d81be961702540498eb495272c2c1928a929f2f082c17e8c6a9ec3131c46b4f5581e2020279ec1cd020247d2789c66d0bbd0a96152826e9e1f3bbc79882571e093c2e7878f910b0a3e92784c05522453bce020807e8fc70c2c3f14edf839607b2769c35b08be0f02768c03d00fd3ab609381609d4b007c01a83ac9cbb00dc01a92388d8f1b343634e5780aa3ff411642a19da23b4a109c21305420932703c10d05360b426f4c46b06ce004a6e3c29f122e3f62234c46908ba154a6b0c2a904a534be0ae81929a3f14e42aa4cb388ae1202626c24904512c4633b88cd8a5e1e7a45fc5bd19e522de21985ee915b3eec25b48ab83e60cb41a547d58dce1f5244ec30b03ee0d2a2d5c5b70abe45747e287bb0f2e0c542d546eb8206116c83446db8aba1b6c37591470ae51c162db870506a20ab48954897a0c616a2431c063056d212e27691028fef07740d247d9813a026413c87f68f5f32cc00991cd006e0bdc128474583b213140ed466988ca3582305c45f06b60efa302c30b0f6d132e23e8d2e85270d1c336420781f60202033c207052620dc43184e71b461ee47e190d10a82039414b8ebb0fb21f0c37f87610f761d6431d807500e2019c2858831090a317c7fc91570aa61344267848b0396040422c910b200a264c68f921c85d703e400b803f1b8d0a4e33482072392143c44b42078c1601dc03a80730c0a1d1431b884b204e1ee47e188370a8243447cb8f131d5a397417582930996488c08a81d70296081c3d7414d88ce0f0c08a81d70e623f940a6484b8e8a1ff627888368e8b18143a285410cd319a442d474585ae403c45a46058c160b5c0398071031a07ac302900f11991816048889d116e01dc03884f11b461eec3e187590dfe155445f8c170c0a22b2305c863025e01d4039801b0052182c41b85410ffa19a48528f131d5a3d840bc80911dbe03e442582eb05261d143ed8f3d1de608a413b874f1cad212e2a087cd189a22aa305c13d0fbd1826273856108850b5e16b88248c0b47ec7fc448b822a122c26845618a662c42175c07500e63c4c1718eac85cb14cc09e910685af181441b82d71d4a450427886350cca1f043dc86e7204215847aa8657103e194c425863505d60b9430483230d1a16cc2c445618c6a194c4258657103e133478584f10cca1ee481087c10dce15842c6c32305cf0b5417345618d1a16cc2c642d79d4a4504302883709e218d403b80751eaa0b5c7848ebb1b46142c3dc88310ec20ef624284ce85af18148a08ea51eaa195c40f883709e218d403a80710cca1ee481083bd05ae381a1dec60b09960baa16bc6352282181441b84f11d4a194c4258657103e37a441586650f721d841de87d900ce13440a3856105ae20c22b0c605106e45042788ea51eaa01d42858f1285af13c43dd87b90f861d6437f8ff90aaa010c07c807f0d621a4c16b85610d493d5632b881f0ca6212c785c2390ff13a968a08605106e13c44318541244e01d403b8f0b00e63a943e68f5505c60c2c40f52278c0a20dc4318541228213c403a8f170c6a488c425865b103e347c24284cb106201cc756850b1d75488e2c280e49a3f1f341718d1f1b454506302885b106e19a4325854110c507b607c81ed228201fa90ec19d1c0d47ee1b98406917f22fc2a0853d115d225e04888970a8222728f3c50b23cd47264668541116918168e48604a2af13dc8ab51e780ee01c420651c98a0a3aea8ddc65500ee01cc8dcc49709c91fc627e87f090171aa4405519b8a561482001c4cd000546563c1879718c2451e8f2821f04c609ea881d027220330443dd50eb9b1215f286cc39b1a594296260844309d222aa84fc59724ad420605c922ca04714cc8f343978a620e5a6f6c67517ad03d607a8dec997f03cc65f4b738a5e2dca617c52b185d401603590d8801b01ac00648d78396076a0cec3f3008601fa03ec07d000a08fa001c19d07da3f943a480150006235a7ebc05520493ec6282840c9e8f0b0c15e80ec9c1b194c2ee868a922324443314de18b6617ba58ac5d7162934f62108520984719b460fc333066203b25f0d0eb0bed2c260ae850503212bae27b84fb16492b56140827f057a09ba567c53d2045226e0568fb090cf026404f84508fff057c18247e7a442498239ec15706091a0608280be8b4715941ca8ffc804b00940c94595a49e15fa104c0dd1e8d038e84f800881c318a430d8302818b1654316400f8cb61682005c00f018a14cc802800f0412378406280e11a5a0e9c6d582251a021f9c1ca85630a6618c409e81c50e7a205400580e30cb63eec567400b9d7603142998de1001e04f40e281c31a0203846d582251a5a0e9c1ca80390346002c2e985d52105002e062901b01c234b42998de1001e04f40e2873d04120e9c6d582251a021f9c0e1876d0322139c19d81eb072a17f48c585a30d0249a400547e7862604f432d8ad524691a862488495207d038675d8de1001e03848808225018a340411385331c190bfe216800881c303142998209001e1f9c17f802701c2038c69e813d207e124491a42ff841237840628d01001e14cc1ca83e1074e3eec01c81390386048c91a82ff01d60afc13e86a10bf90bfe852824f05fd1f9e1048de1018a34041f08313067609444338de1001e) (ReplayFast.packedGroup 6 0x46c95b8cb7255a323c3b78ef280074adc00180fd1ae9000e091811b19024adc16282c70c6237d467a8003004e00b45b480cb199e01e4089862f0c66064c6ba8dc525821ac48618d8d0e91032e09a81fc800703a4091811b1902047465486311bea33d495b8079004e00b4019867b0c2a0afc0658c871afa148c66780f90326000c6b492c102aa1ac410090c31a2a1ad416f8690800703e401a801f0c6218cc1d783fd1ada000c6ba4155a56e009c01682bf0066048c08d86311bea33d408e8ca90196321c66780f91902024c020806902264b0435890c30d2637341ac8d6d1fea35c2065cc810c1e185c1818d65049a345412c82010195048e95b80790c6237d408986170c5e18541628123038e055409681dd03160c4c16f845b189631d4660803f029603e4240cfe50d6e4ab403f445ba56e010401981230c2e18540aa812d03ca183c162862f256e01e40ee818b06260c2416f81c7257a044c31992bf0902302c1f1845b00fe32646454481a13e17da22dc1230c2e18540aa812d256e077433d9255058e17ac1f1845a82474af495b86311bea00cc15f848102ae05bc0ba8123049a3ad467a8d1504b2233a240c1130c6237d495b92bd004e00b45b492bf006a007c2f58da51a06312c63a803f09020f8c962807f19fa1ac48618dcd1a0d120622a86310c1e18bc3198615075e33ec1f9819d0d761b3c240843319fe144423584e49b4b185495b92bd004e00b45b492bf0c1e18bc3198da51b8a17dc2378df29b8b4adc020845500f200d400f86310c6617ac1f192c500fe1aec36784810862496a6d2d2b702264af4013802d16d24afc64592c30d62430c9628da51b9a3712962c46f0bed4b0e95b92c1a55a3bca95fc0fd01f233740c38d74a57b4af46e940c185be032406081d70fb6363c1788d24a57b183c30a84e7257a056426f52bda56e0b1c162862f0c662cd41f18c630c2e185495e812d02da4aec62c52bd9cea06c43a78c0f25774ae40ef4c6398c64ae6317863309d213c45264c6383be318c2a88c46a56f0b1c00f8c09011a0b14013802d057e17dc95b85d301da05540e3858107c6044c6e4924b192a0b7c0a586e5235e4ae42cb8dad08b20f0c1e084c706ae374c2018d9ea573183c30b861523ea0c140f2817d02594ade16282bf181200cc3078617049e492c0ab8305192a05f40c48dd718ce374c95ac4c503bd335e317831317dd116e3188df508b6010495a445b81fa01fc35d86cf1bae116c01a801f0c6218cc2a78481086202f41d88c190872335a8bfd17f09014ad601f8c4aa49718bc9254cc3806e008c661490d921a0542956cdc9255a0fc41f98dd318124ace0c48d80a55b0f8c9568d4b116a4ac66cf92af80ba4872956c3e30cf618c431982bf1b3e0ea4956844f04fe0d841d7802104dd4ab633d86310c660ea4031844f06c20eba955cc65001a00541df52a99dde3c1412c8e188007116c00152a78e7e08aa952c12903494a8e94f85fea5430fb41f28e22a53f043494ec05701194a6e06e80d101320274168827c914f13dc27888a6a53311ec2ab5297890a13b425548678a620e8443352958bc619ba949c09f01320e642265073a0e63fe2948c28f200949fe6868228a4f320140c489149e7b46bc79e525b8762102291fc037006a0b727dcc5331bd9362629883a11b122fe2374c27f05023ee4374510da21a34e2612c453089e0dcc2088c248de702e40d181a1007248fc3798872a47f3d1c210844e9e070e9c781523d84fe48ce08480bca42b18c491e48b5981222d46e45197a32e029a446c88d149937ae1f683f31bd547ee68488109bd748cc6d648b587da36b2446c38314791826017809d003a0264661881083bf18240ef8d808c13139c317861523f61fb430488b483bf485491f8deb09ce04bc307861524b649e40ef84e1079a223293cc62f0c6638a45205275879a1382934c0fd01f6355292dcdeb0306496c91f862f181232546af803f022a03ec93452158c6618bc26a488d8cf63794087888d242949a603f86b12186076c0a78d9505be0d1418952158c1e185c3178c870692485493f525b9bd636040c18c0907ee3722928d2150b39493e08a814e8483080412c8240a4970c4c6c0523f9bd605b46c047b380c61ecc1d7523d84ee08aa91ccd4b085e09f283cd0790ae148ce6cf8063243948c6100823f850e08fa6f5c4e71bd633742a685511b8948b622283b0910b03dc30584351109076e0eb81daa44f110c45a52238bee43b48fd860f0c2a03b423784daa43b18c4319877283bf183c30a81df09bd47ee307861500e601dc27047438cf61d0a8fac65b0611477632391dc98f735846fb85f885c73c1474c82e31e9122de2af85b518f521d62da88b710e947260568280a28f0ab436d48138c66204a8a0d2370071437660a8bdc8da715742098d390f021b4c86e47a180421e8277ec4790be93bae29883a1096d1f9e3f380388f8b0c9431e82e70f8a4572773c52d0a410b9e11c82e69c0318c43b848a99dce22a47004ee79dce096c12c8eea9dcf3b9c12e8efc83ab07440ea8eb0a257082c48d5107891e34a26bfc6330cee35fa6c5c53d1b15440e31d8539200522b629988ac8e830d6420d874107111a060288680939b10dc4e65069a51a0d840044bed891e2fb269dcd3b09f24432831c061096d338e2448ce28d8b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f165e28bc70b862f2a5e2c5b70b7a2f123fbcbc9179e16d45e644518a5a108c1c98450825304a43fb422384ae080402382229bcb1964270424388ce16141214dcf8abe170c2c447cd839e07343e64dc5824a0b726dfc3991ff936d62db90611a711e8e3d185ee9b5314c425b4da58ac644226c6d23f06d100461818305054e0042652c64b1949322e0ae90451916488484247a785aa1c42363c7a70e5e47721c3c049070e1b1c0524d7d861e327a6bccc4f0b3935c62788da29a2b08ac8d8822c9a0f4054189419b8396066a681c62905b60b648d14cff983e1f2a67ec65312bf176c3374959873215fa0d5c5210355228e451895912bd33ee1b483d899cb00cc01b916917ce0eba66eca2312b7286c1c18a1c92b32564451837b12b5228e451895899a7114c29692190899333e2db91e499930c2c65a4ae38ca619b23c3c7870cd907f61928ae281b7034406d81fc998b04848454cc3820e02f602c80bc99830da41ee47038a0a1c0a58ccb1922722d9a659c47b0bdd32a678d8ef904b238ea401c8031d863bdc2a78ef09007200c65482591d8a153c78b4ca99bfa153c71c480390063c42650c50f0ca2173a130c6632312098264dc3830ae1166e2b4859a9917017c02a81908e930bbc12490c120d249843a44c819e923c7c18f8eb898f30f446b74c75865e1f2a638c61d0c560c0a636c33907e6389a55fc413157e338a577c07515dd318e2478eea97f714045fd4c31873630c425d4c5d8c362fa262dc4ed218931661b98cb098a704d46244c4f8c52186c18040bf8212016c05f8fd3223911162229118988f07946df4c438416324c11591c71a5930fe06b824c95df082c3a44a9589e213dc57746cf80860fcc36747858426462c13f42418482010454a4011a072093a006c45903960fac263800d00224aaa006c3eb0396131c006423d88b20f943c2400584b63064002823c987b4864214852d0a4530de2c985990c5903162c880c49857196c124859c983b0b6488891169833096c103400d801a0efa609c4cd0785303e23780129817079c0b04c0783ae1dba602c07505f618b41b281271f7612825eac2fd069d0f061ad83c0962f17b47f44a95a0fa0202434c071021a03b23b7c095051e442a3a4c36518b91b8e06c808c8d9f03f404045178a2e023235fd0f501191a5e05681c4890312e42b08c3c86ab2c542fd4339867238841f68f8686730f941f48e2e85e72a5458b4203a442301a0efc52f24d905e629a844a80ff03dc21a845722fe028a001c00300fe080c5ef82f302f2061c0b68bd518022f640ef84c518090bce0018bef0407080c03f82f3030606240b88c4719c231c40ef84c519c90bce03f8ccf05e606146bc42f38406316403f8ccf03be05ac64084c51af9080e03f817d02ee333a03fc00300fe2ff42a78c0480ff4acc6c0800300fe07ac1018dcf1b81080e0be8c62818318c438f40838396131c0a8407f980215445fe4003810603e46c082c50c5e0c4c10182f305e20b7c03f82730672000c9568ef30d62430c85580c104b21afc6a240c18c6631e400b86b5189e32840d986ce81073604162862f0626080c17880c105be01fc13983390082332466282590d7e42ac3588082840703046748d81040605d464a8d810406060463380f906720b143178d8106260b7c0208481002d080e03f82731a8a01fc03c862f058a3604060833904e60c4c1018355031a18cc00186cf03661b8c07c86968dc7334c18f8c9a8d2f01fc31782c51b02030419c82730626080c1aa8d9500fe01e4060818d0c66000c36781b30d2e0c7c65b469780fe01e4060818d0c66000c36781b30d2e0c7c6364697839a0ce4162862f1b020c4c16f8041257212040a8435585be059c17a8c4718a6316c62780f9051e1f6a101c0c1058a18bc6c0831305be01fc139833900f204bc0c682f52576338469f8d2501f20a343ed41b1812a4a42060cd810c5e0b140b6817906260b7c03f827306720b1c0608c53187e080c0d88c430d6a1b8c18f907718b60bc44348c4e8407379473a81e118860c7c62d40c19b0218bc162816d030e0c4c16f807f04e60ce40208069058e4aec69f8c8f012a080c08a80c102961b7434b83551bca39d40f08cb7063e363a1aac3550c6218cc05980b9076236741ab83591b5242ec6da4083a55a020a03fc33900820b14956874901fa01fc35890c30ede30ac317831318160b7c6078c1d030e05d460c8017182530766058c0f257630da605c62f06260b7c0c0816702f230dc6098c192572072c0a84749a55a302a19cd2ad06721d2461d48c780c60ec222dc46d08510ce660e8749118e09c4661845b067210e46cf433981fa0ce222dc0fd0c6218cc031845a989703c419c4c1da55a1d24605c74f1865231e3a48c1d0edf4ab43a7474984ee342a367c0590285048e02e86310c66048a22dc8c706710556030814282470d8491640cb886632ca001c6311bea048c00181790302032c6828cc10aa2340a065c123000605e495b845b0c6618c40aa801f006a0ebc091862f058a000c0bc83e306260b7c08d92b70226032c77992b90d62430c0a78c710aa2322a0aad2b70006048c0bc845b02aa367a22dc0fd01f233720aac2c50c5e000c18982df0246046c95b811301960fd477986b121864ae40a78c9481970b14317800306260b7c0918181023a) (ReplayFast.packedGroup 6 0x6de0db8cc2900f195440341e383c641ba428c0711fad213e16d92648faf007c93847cd827a48d23dfc331237d1e8e33b8b5e8eff18dc6a347638a5e49323afc2d9222d1c66596854116851bce231844e8ddb041c48e4687891e406c8cd81a68bbb017c812429584a2093c16f8283200902fe13b80be84870a54121459f8c3a37421f7c5d3079e167a19cc5dd06720fbc1f583e71c3d17762ee868707ea0fc471246879f020fdc70e45dd978e3e0a2dfcd771ea515ce30d86290c4233022a2c14102721d8a29fc2a704a506762ad84ed033914661c184f721b9122e28c841102f111fe7f886668147028c50943218dda3eca173c55b23da41c464d42af8a821a1a0a3c5332039028e0518a571c5e388453e814715020abc53f80a314ae150407286410cc21f0c37f85bf0b82213c42990010aaa11fc3e69096855f028c52b8147150215047108a7d0ebe1f5a0a3c0a314ae0abc51c81470a72298c17388f0828f388453e847b0642051c53f864b0146295c2a987770eb232946168a490a1e46845134321828e29fc325909c85cf19d40a388cd14fd0abe0a38a7f0c5e19d47e988f0828f19d417381470c2a0abc80b8a38855f388453e847b055d0b9e0518a570c7613c453182e7147219843dd87691f6e10444d5923b11e10b9e7108a7d08f60c820a3c1470146295c31d84f11c4229f433087c10d520abc51c8de105cd0abe7108a7d0146295c278863b0cc21f0c37f85530a7e150c2ab87c10d52213c4298cb30bea0a2c84d4147855e028c52b863b09e219d47108a7d08fa11ec5138a390cc214b43dd87590a1629242428ff9091634dc29089fd08421e9c0a3855b17ae29b20a3ce2114fa11f4513867510a2215453a81470ca6308c0fd808b17be19f2245c0a314ae13c47108a7d0c7619843dd875908fa289c2858a491ff2121481a804d0f721d8423f854f09a2122c0e5907a855f028c52b863b09e2388453e884f10a60abc51c847b0cc21f043e186a90dfe32cc2fa85530aae11a414580ff0a86425a190c0a314ae13c48818a62855f0abc0518a570c7613c433087bb0f861da437f8321144e1c645248485206a04bc2a28a631a3e46440f581970efe23c22a2c2af05cf19d417344238c1e19ba190ce2114fa028c52b84f10cea11f48818a6305cf0c8433742af8146295c31d84f11c4229f42d982af144e11f45e642af8b66028c52b84f11c4229f417382af0bb611bc53a90310f761f043ac86a9196628e438c8a491ff20dcc20242e78b66028c52b84f11c4229f419885dd053e29d481887c10d5232cc51c8719149219d40518a5705ce14e43368a630643183c80b42e78146295c31d89b922ad0abe71085e30ca60b9c0518a570c7613c4428885511e20b948418a49090a0abc1858c2316e6077c81a808b02c240ba173c0a314ae298c29c88f105ca1e8a157c66d06a60ccc1978c1f021a1efa051cbc9014613dc15740a3814619d433b8a8114c614f46ec40a39cd229fc05188f105ce1964211832114c626ac05c881322362922190ce6914fe23c4051853510a2215424b88c10a46308c3368d37032e0c8c4fe8fbd05aa1eec38d83211cea26aa211c2e7135639a453f88f11c4229f40518a81204e1eec3ac87690f861bfc2a28a63092e077c92e84230a6a148c460878310a2215405c8f470de621cc1408e71233e087c113920d14da15642b945458c6e14d429e8555207607ac5138c6d1b2d0b9e173894086ff07e41a942e79cd229fc53a90310f7240841738e2114fa29d447880a30a6a34dc54085df0b7a377433e42e79cd229fc53a86391c4227f43e28a810caa3b0c78988b8847b191c17340a394720abc7108a7d08f623c442788530cce1eec3e087c30e121aa437f85530aae073c77b8a810a7a15145318cb30bea497411e85c101fe104451391a90e6e275c890837f01453bde7108a7d0caa3bce33785b319653b0e19182e69d6b0b242ff4e7584c630a26d1c5d11bf51e8e0988a488d27458c6d14571841a0a92269c6751025133e2998e0286f30cbc1a642af9cd229fa11ec43124ba42ec24b847b20a229fc11e8a750c7214146de90e9150227f419285bd0f4508f632c90be846b19348328d6f1b560aa4704419d8ae23fe20a3c3f3144e03f453a819d0d62428411e82af0a1629241b983f3144e01e41bc8a57090a052453f84f10c7603f40ce86b12186213c4298da30f761ee43ac8761252e134c26781150a7e150c383814b028e08d44a042af87e6289c03c8373081d0526287840e828f03f40ce86b1128213c46d187b90ec21f048b783f3144e010c07e807906e6051c12f84f10c92213c429840f0a16292426984850292133c2a0853f15021c1c6a182af14f90de628283d1080d051e3dc876106e6051c524913111e1051e31e884f10a6134c2428147099e15045408d4314fa11ec51c907514da0de411086928263121431d84f70cca455c3dd87b90f861d643b086ff252e3fe4268848b0aa601340e5813102021b648ea4e3b881e1e3c2064e2f89e213bc53f87d7a36a289a3afc47d06221d7c3eb91b31a3a29d23afc4ef0ebd389e24882e4873b04fc1ce84ba9c432b2c4d5421d849208726cbc7c7149131de63b866298db121c80c851b025e47ba183c4f9060d2f3e2ad91dc979b365c3304571a0e215c25e4ca49203623c25e3cc6d1f25)) (q (ReplayFast.packedGroup 6 0xe6421440cd86c20154038820b056e027c06082a908da382490792211aae0e6438f407f841601540388c9323160a6c1168d23071e0e6403f80cd08da486a03fc0550806005c090814b23160034105822d07360e641c78c431926348c2c889fd04ee0a6c1ff80c100e201fc2f588c902320d241a3816b01c631c471f8ea924d6379421a88a7114101fe1f1814d02d6397c71f807f1d5105361f18e631c863b6c03fc04500fd052e770816b1d5d0486201855122b504668c5829b11920c2c4ed8f97069d030e75381711ead005e006840307fe0f8c10580170186084c8c5824d20a6379c15481191db2060c7ab41198b0201ac0a584590242053426383c3220a053c7328e67023239ba0a7c1db1dae060c7a4414d9dc2060c7b1412188b21b9487091af0242131c1e1414b9cfa3e9c7bb8fab098e0532061c00d08060ffc1f180550182082c03882df018639f47d38f951b96131c927822d0dca0e3c1cc91af0c163e7c04f82b716be355c4ab8e31049d030e16f840307fe0f8c105805500e2030c3578c9d049e4a1c92b80dd01d608b41c78399101a10a4089814b1f3a3cd47908f6f08ba040c0eb81b0829705dc0a7814b098e075c7bd417788b201ac37290e1235e0484263860b1e4a3ce408c8f70824301ac79f8f291ef604660818c068187100c1f185810186116408c86e5235e295c1e184c71f590466691859105be003420180550182082c03886b5045a046492784c71baa020c760411998d2020c73040c388060ffc06140cd813e11b42138b5f1c5d030e7cc854b1f35020e1c7809b101a04ac9354017a33e0f8c1ff84030186033416f81eb028a0034105805502421cd42c08d23010608b40c7830b071e0e6486088c90ba610a400b85511d01005e08081cb022a005c7f3811881070f8c1ff84030186033409087351a46160416f8101039607ac0a2800d00aa01c438f838f0732063c8608289022a005c37291af0232020c2368677084d046608c8f211ede3e4422b81b08233116408c412187fe100c06180cd05be04040e581eb028a003402a807101d60a9c14d90690512020c2a881151f423e647948f7b08be06c2066c101039601ac10582132316093414182a915f615447cc8f291f5e116404a85ed0e25030e0e5800d08060ffc1058e7d1f4e3e5408a84c70186084c8c5824d1e4e3cec14182a9012a03fc63284671f55030e1f183ff1f2a100c7d384c7001a39f47b086e5235e182c7cf8dcb03d6051402a80710107082c15b82db018208b40c7857707320bdc316849f22310036006817d1ebd00360068e3d129a05dc20183ff07c6020c2a88f988107044c0e582df02961b948d78101023a0b6c02a820b08b2020c2c083c3098e37540904083993a2c2c14a400d80e2082c431894d02ee0b7c71e840307fe0f8c02a8db30136037439a8581001a3e547cf845f01050036061808f013605f44a6817705be38f420183ff020200347ab40c381ba1cd42c08099013625340bb82df1c7a100c1ff83e3019a020c0618f94810704643988fe501061ad4760411987860f042638fa08187030c7298f911d7a10d436580a8801b072c22c800d200a04647604afb95f63cd2090c12118ae08b24a6c16502fa3a620bbce3d02ee100c1ff820b043e08c403c80712316414c6f381651f8205f41a5911f0e0638747ab894d098e3d8a57dcf3b001a3cfa4a6c94d15f645141304e3d82ee05f47664db3901a08b2691cd230e3d0a267378e811cfa39e4733828900191c7e02a871e9a47255c1ff8d2c8be711ec8d285f282ab36cc0aa857c97530c3c3288d22971f112448e48b78c7222da466c05b04591bae5bc8ba909d22e3a040c1d90dd500fe04088cd007e38f2717c0750072093c126849f18ad355e23692571aae127c0624e259cee483259bc53d0a722cda710c4330b51387e31c910c939b3d6c7278f511ace273270eceaf0aa23aaa6ecc1cf03b23a2a6e7cdcf1bb23b726f0c06b00da3a326ecc54b22c130fe61f808c9ba301c402991409b9f15348b04d979f5a3b8c2a88fa89b0f04d40de4d7780ae0ec26a3c49709bd34ce52e84ed149d2c5e22e8b16978b2f140de4d1f837a0714297873a978b358c0f147f7978a1fda601cc0307c22032261c4c3098a3a6a661c55b1a65330667d85a4994b3bac3138bf8994311ec2fa41438a0a05740c781430066126c08f87032511326e27b901898db07843e54c2d82161732609cd5324ae1e6a19fc33f053a42e2601cc031ff92f2600d802700e22f220a1c15d031e34bc029814298072ef4113857e979b0f848d14bbf81ba48845df4bc9828606425e3cff702a92efe32e90b304051ed607887b48ea710d422b8752976f0b4413c40118c5200425afc62905b6468a5a1cc9d11512cb624b8c410caa22ec26f4abb892e310432a866d216a0794952461f9a6a22ec62045278c52187c312862b1922467c152859c835706ac2934a81864a434237cc63b091214e437c4a7f8c7a18dc55d4a75973a2efa536c137027e00e2531c63f1b9d1c0e32c870294af1194609400d82020032524c64121e51f5e01987d69473117c6c34a278a160e722b9c6130ae527f61878ca08b3719642cd46bf821a1afa4dcc0f11da126ae162827a919b00f47aa48b98a02441a334c4c30cd122ae18588aa90ab13f4601477f8cbe1dfa429c52b176d) (q (ReplayFast.packedGroup 6 0x1072213cfbd0f761d64418841d98be20da1ebc8250c0a0a221e1d0a51ff10a0e80c8282878314ac60643658a0620121b0c459077d0bee289842685ef18e42da8c768233046474f429581720a02144c07700e637e4033428580e601c4282819285074a5c45742618ab6464a12ac4851b6109362da85ee842f0974702421582323a72101c061234d076e31d863d10dd075623b837d088106c60d88e331bde3e520d8cc51254238aa0d2c5b908e617ba0c7c533097d05de71085ee829f142c61841458ace082c2bd4083866e1f2a03fc4f7134101ae21a80a6805b00b42cb85f68093026c764402d828a020c6a5814f049605dc0868e07059e023400e801f00a600b40b9818500d603a4235834f1a3e0694024807e82533b7472a890f1cf901ae0c280711e8e0cb41a7402d828a01c401683d91e8e05740f9818e805b16642cb808308d60f5c0168bd5031d00b643b816b068e07dc1818c71025212ec48c807f166a01ac016417782ee020c6a58463089a165c0a281b10d1e27320d8cd4b002e0a020bbc0170106165c0a28d4b07ae05dc140868e82ef09e466990bb139900b60168fa6829f051435f814f069a051435f82a7049a0084046810b06a5053e35f814f1a96005c1098083028a0f6413c8177187e00ec0298e4f036205cc0c28e991d9a3d940ec86f0836339b47a88bff1ec6129c4e14177802e020c0a2814f07b2492c2cb86bf02ee352c10982790b3240e424b8ff5089a27320bbc41d2519053e07580d90a2d05160c48125830604866e78d9682070714297922a8107005c02b83ff06be020c04680d902fa06241ed810307b1020e1af83ff00ae01c404181450242092404680d102ae00e2090c01700ae0ffc1af8083028a038c90e812107b205940b980e902c2049475684b90cf230da090c3ff0d7e020c0a28057002e01c41eb8120828b0ffc02b921d06be005c038920707b6136426b80df01d605940ae825519ca40e433c8bfa81070ffc02b921d06be005c0388083028a10ac90383db0dfa037c07580e904aa00cc10a821719ca1a1c24790b5068232020a2c3ff01061afc02b801700e21b8c090c35f01c616642cb921d07b2123c2808103026e048481c8039056e027404c82791ace2062090c41d20d1040e0718da11b560eb2071cdab075d020e02b83ff011a0d7c1ff8cad00ae487403880d101b248841ed83d9060609242c9904d0241005e038805504160304006808d187e034406b80d90e6a196c00b859301060d7c910803907b2055c3a48121209a080a062cf8b1f320f947d34017820601c402a820b0182003461f808d01a2035c39a80170b2210bc06c920f0106196c06280e305be30b46a5817d03123abc7708e59121e3a02081c20b001a10bc02a808d01ae1cd400b808300e2030461f80d10cb6164406c920f018a040c6168ecd05be352c74c890f1c9d040e081817f1cd9040e7b180e380e2015410580c1001a30fc04680d109ce035c39a865b002e164421780d9241e30b404180c502ee08b407183650c5a37447dd818f061e2cd2071c4e705de488433885a31669031617d815d018a301200bc20b00aa003461f808d01ae005c39a408f81262762024ceb91ea23b3472781d100921bc2006c0e3028a0034105808f1bce4a1c0a78189020505de32e84e11b4e188c3158120829f053c10580e3028a003473b8e56829f082c0478de700aa093c075928701c6051400680c10206395c31087af0809053631d8a7e805b39647d78f7b1d023e8407b82970059052e7dd84bc824342b43f34119823213342628f6a82333db42638f7881c7003410580e30106082c02a80711bce093c0ab822d01ba2ef472b40e3801a082c0478de7250e038c0be810281c7023c6f389fd0416495c94380e3001a087c118807902060c2c0c48e570c4e12ec7598ea31cbe046457984a71d5d04660908119162616d4587412192a616d44a841198c720982081c0e11cad038e006820b0106082c066c6af24ae17f2063ca6d0975031633b862d0187127c24e8038811f0034105808380aa08b42b18e5680ff3a8c7558e3f1d12397c75880c71d5101160228884805b01143a940178416255c116400d802e003475581711ebd003602a820b045a467c1cd838f0416038c92b858100fe03341f183ff001a005c06184590106026406f920f005a397c7548e911c7e0f04081804509661cb2016c055005a0aa4704820b24ae1604060816b1f2e05c40ae82fb018a12842898f1f02323b1c79c8f3302020a3c047411982060a147ad808f8132023c04d845900de0f0439691050e3a442c51c84351ca2074c7204083871e038c1548e090416495c2c8807f019a0ffc00b80c300aa0304038880d01063e5c093800924d5020e92b85910b02116403783e3192e3aa47488e8f0106025c1e08103050a3a2488281d52215038e03f80cd002e100c02a80c1041601c42fe80e31a463274127928701ba03ac834822d13fa15dc1cd880d2486055c7578ea91d223acc74785a70bda2f2c5d384ed1715038e03f80cd07c60ffc00b80c30416379c07184030ce20ffc2fe8055045a15dc1cd90bd1e623d9c7b185ed0dd5038e6f3858104160934141905308b201bc0c181711d163aa475080971e7a0f02066c20b00aa033408c824d01d608b41b080e282330d8410580551a46093c075822d01c7) (ReplayFast.packedGroup 6 0x1e3631b853d20051e262a0813081230c2c048478187a242223b3c65b053a0a7c6bc473d85b61cf23aac249001d1d4e19680ec81cb150427880e48e9312642c4474394561c4e4718077940a1c4c3a1874909ce04f42b080770c46227a3a4c72f204e1ee47e18749064a2b3c6bf8a208e9335fc81387b91f862a7c6c585b3152226ca3a1c4d50e2628144f7872f064a41242d98a9113391cbe00c8a2c8e4314bc620471f817214d40e047139456238c4f7871f003226745168a290e26139c09e86e48e270c9438946e580ee02e4372471f945600645168a2913de0c9426a87139e46028a0edc5b703b507f60fe8a888e1b324413646fda1b6041c1a840c989e2032200cc01911c51bde789868a8dd7035c7ee46e58a66305c25c849516551b8e37186e5086a10cc72346e59e9a10e472446e39c963d6421b8f4e897f204426241ed8396010c0f642038caa257a03bc533182e12e425f849509260eb4101805d00ed1b5639d87ca803319d440980188da739741d6420384060eb235fc787188e19b235ac27b04fe1a4e08482d08d0f48fc67d461f8c4e18ac660454b83ca3dca0a5c8070a95006e00d814a8093006c02440c38036030a063c01b018d177600d85dc8c17006c53646058036300a2e7c01b177d172e00d8bcc8b73006c6454545803615122ccc01b1a05164e00d8ce48b23006c6624589803647ca2c3c01b2019152e00d8cfe86ab006c1aa451b803649aa28bc01b1779140e00d874289e7006c61144d9803622b2263c01b1e8d131600d8c1e8967006c58a449f8036420a15bc01b056d123600d924088e7006c910446780362f9a221c01b101910ae00d8c86884f006c5b4441d8036252a1e1c01b12450efe00d900a81db006c0764039803600e2194c01b1f75066e3c691dc819314e4349401991c60064064852f0335032647183bf01920ca44ce43bf91c6006c50280c9003214bc1df84970caa32bc403925d1a86077c61190bb1a6a07e46de817523ed0efe00c8b350a2214bc1d48fef19ba36721c1c6550c3d06761c1819c872335742f740c9872246dc0644391819200643178675113223fa064c0c914550e1613182ad10e503260648a23140a135469b8a1d070a18f44f743858cc2238c4ce87bb18b23052064ca1d07520e1458d8b5b019211ec7c44385944613541418a1a86ef1f04405835086c343e45ee43298cea3f4c307800305af0a54439820d054709bc15282a30d15006616b862f003219d47e988e285af28745158a210032121c4ce909511c50b2605c827e83b71aa48a385f0803300648db8ad115a600645118ad706522b7200cca1b03b610746a1842700322c7c5a08b3b0c72146200cc42705ae2ca4591863900322a444e3401980362c942ae8413111e225444985b30bae0f0c902816306ee0e143cc879d0e421cbc37a8c610b0e162410083910912123458e801919fe46bc16483bf06c2119421e87551e6d0b5e2158b570aba121c1c18d3905ae1e0431a86570d4a0b54552442b890e0e0c22183c31a1e0b5c2d984ed0cae19542158b2e88870e0c5a6855b0c72067483c8b3105aa31d4551442b8706156c31c819d20f20b543b28a9c884f2ce45908b4708562d142e884268857121c5a5855f0c7210ac2d984268857104c2d487991a6e1ccc16a8aa0884f2a444e4441d95ae076c56c8ad31a860e0c5708add15b6387c27982890787104c46241db83b6286a1bfc01b0cda0ccc6118f4706fd076e0ed8a2087231ccc16a8d371535076e0ed8a2301462874194c3830826469446241db9436076c50e42d788260e0c16b41db94420ea40ed8a230706194c36980a285af463446241db86520e0c0ed8b3f16aa2d6c5a78413033a231459982898b661d920edc38303b62d042e58b3a83b70e0c16b848703b62d345a884f71a1d076e24383831162076c14442d795b62b5c56e841305ad0ca659c8b4716962d245a284131d2e263216bc5b511890a263c486f70f021d9c24389c50a36152c7c442858066473a141d0f920cd076e2ad88b10f020c6418b86a51ed218e4323832f1549066e33a879e81932ca48fe8b4a81230cbc65a40778e1a071203ac0f10fb645ec0648c9880e30e446d44067803602e414a82bf058e14d462481c3009248ec210908f00661c32014c10f1d25006e412801b0622006c16b80910b9e143c41540278082066a00dc7f91d76009c014852b051246ec194801b104a0c2c297885b03b619943dd87590fda019c1b983c30fd5019e03b8071081100a6144801b104a0c2c16b80270052216c418881f107e13dc7de87bb0eb227141b980670a0a20dc039c5390261019e03b8071080d00a603b80710a1600a425a840a80370b5c00d87f1104a01cc282828503ee2f2200dc02710b6209403382d700ea01c43fe841d0a16006c14992468037209403387b703b619943dd875900e601c400d818b0a5e04bc1418830883b209403a807300e2064c1498f0087af13c48814029904a01cc038818d068a19b2013d1e70051006e0398071004e006c6c24329a14a489a014c7df104a07dc014402b84721b52014c85b00ee01c47d883d7088600a40c081c5101e0ca403b80710056006c05c867d0c62496a014c3290cfa01d4038801b005224146008d2504b234121ebc3d700e601c414281930316139c097885b0cce109c3dd886d0eb2)))) (q (q (ReplayFast.packedGroup 6 0x7d60fa8696895718f403b8361096e129426786630f861bfc05c853509ce141491784ab189207ac0f781f50d4e22dc84c855708fa2b5a45bd09916091a9e05c88c103461ba475f822516a9133e4158a08894b238403b8361094a133a2c4c55d18fa22dc67742f7942a0bdc84c8b00894b18f433187bb0f2e0b54507855d18fa2d242528710896f266c25b83610cbe1a9c47044b7896e01dc1b08adf00ee18f432f8a0f120213dc69d858911fd12de03b836115be140424787c70a6212dc1b9863d141e23fc27d910c95bf18f480d8adf0cc61eec5728aff21322bc2572c78318b234e256fc1df106a23042138295043e18f433187bb0f0633bc5074a958abe170c8ee46eda5161372303c6ed05010d86470836100ee13dc2674361933618f433087c30dfe1eec3ac870906c201dc472860711fe2b7c480837b152a12b256fc8e511fe11dc280865f06263d7254ad11308ee494c8b884408c0f181c03b4883807a1bc2440d25d217636f21b0c63d0cc21eec3ac87b906c201dc26782d524ee283424389c50d4a157c5088b0f140a0dec503487f99a2109c8e480ec8c0f197c2c4c505249112ae3e086e70f761d64318812f026a04ec25684ab20320dcc2418607141a19dc29788830a2e15f411282dd216a16245a68a1090fb181453f44cfa03628221b0c0770c7a21f42678a0f12020d8447244cf941e18f433087bb0f06133a43ec07710f3406c47046a78a6a29fc6df89590ace3afc16482288a8714cc4498a7e887b13dc2788a4087730dcc2bf407780ee23820c7c3251e4501de0c78077152a2824505863d0cc21eec3ac8ff906e634b42428a1105aa0ee20c7c63d00ee063c54a899b0cc21eec3cb8b4901722bc457c84851775063e03b8a95141e18f433087bb0eb22d3a03bc63d00ee3ed4836913106e6389c3c187691a72150a03bc63d0cc21eec3b4813d087a305c0c78373221a01dc2a1d1d911262b9c57c8cb915fd10f628580778a6618cc32f84d300ee002c21e83a11e5e445203bc0770d4e283a03bc65f00ed10f631e86610f861bfc3e086a90f761c2443c843d11022b9443f8ae9034a11f481d85ef0bea155c2a18b56887b14cc09e9253235a07ac0e280a1088210f41b984130782283243cc87910fa2b7c56891ad253232cc70585f5039e11a45abc5bb21351a9e31e86610f761e0c2998c7d24120dcc4cd86a7140d1e561f18794859314d48468a7e80530a5401482c88273050409c851696ab32c415b923a96a3157c3d344cf9a720dcc31e8b51099e281c28c8a0896a3482c5034b4f9416281c62d8a08969b24c486b91dc969716d46594b499a26157488688b7843e0dcc2d74385815a03b217bc8b7070a0bda37cc3bb0df10dae59f836a8ecf0a6c3b34b4789ee0a0a37cc4f10df1149e30b85268b2700bc2c94b4587c637aa5a0c56b18552cfe32a858e8faf00d43eb43278cf20c9a4e3c565138d0146028910e96770a0459cc5c904fd014600f8db70cf219dc028805316552c5e1458b168b2700842c94005850e0012120c2590481120635084808b5f0b242d79080966731fc0514b3189f64962483c4f709e2241a389c65f0ade1c4c69d860321fd2cbe03083b0965345740ed87c08a8b158489885450c3a0ffc2d04b258b6e29220c9c659230245ca08dc1930236302a49bc4f7126d2ab627b84f115592c8e52384ed14a92c8627b89f2963f14148714b1d973612a258dc4f714952c5631d863d15692c4e2db8bc2961f0f441f085632306196208dc1950236064a585c4fd17fd079e84781bb0c4e18a430d812d03ce19b257dc49b09c92bce27b8a44958f18f431c8ac695df05646fc4ae189ee47e256dc63d21dd2a8631c8aa095b313dc5c44ad389ee291a05dc05b01752ade0f384dc954b142c61746598cb231e2550c63b0c7a2ada54ecfb900152a6e0ac8e76906f20dc13d4a89852a0a04059859494ff37b40054a6d820e09f24ebc41313ad295e2b191248c17182c5fd4a399cba0eaa50ec9c514c927f632f87128bfb0efc2fe49d9869a0d3c0f983be939b05ec0c0834e895f18c42bb84ae9393303c33749c787263ff24e1c109017921be64e886e8603195c18583009367016c02f81c492bf158c6b7835f224d254e3148567182525461b188da929b0cd42ec8d528fe30e543f8494b81861482491ca3b0146104c53249198f36490c577490f873615fa462c0e7115f035416748ad81ae2472437c86f049d1f7e27b87de801b00342be47f18ac60e9c3f8489981b238ea44ac5171ff9224e1cd9130911f110c20448858a0a49d2437c29b04f521b60be840e8bab196c2ea824b0b39218e1ff80171add064691b8190817702ec88e925e90b7303c2fb483f9dfe016c6f4844c895f12bc3164837a1b609f2181c62906051cfe314873e8607186c181482599a642dc22644678afe0e4c233473f8e7e15ea181c305104a0c0a418c5a3074232247fe85670c1520ae2808c62904b0514943481f8cae0cdc336480f871a1232406c4270bfd077e24b81de9017497445d8caa8ffb01740e244b98c6618b433c84b88ff30a742fc47f18c660ca428d400d801a10223f6cc110fa11fae1b98ff88fcf061c0b783048fbf13c44b347db80b606f22b4c56b0ad1151629986270a8a12e22b4c6270ad2182c25c47b784f6233413e47af8006171a3ccd0630971) (ReplayFast.packedGroup 6 0x18c432f807b031e14cc4ff8fef12c6250a0c7c18f042e01dc523807b0c7a10fc4a086630f821aa46d5893f049a11ec49a49639b562d4221fc631087e3fbc4a181af23a606e4933443f9596258a1fdc8ff07f610fc220913708262c624b1c971131e265c4b187d313012d4649f88bf128d2bf6051899f169626a2523c07b123d23e647c867c916f23e440945fd88fa1e321fdcafd16cd0f5e2b3851701662b520c7d277042d01ee31e82170c62028c2fe818f0a663fbc33187c10d5201ec51d8a3f16ca16dc51b905d21b2286a03dc63d0bfa085c0c785330c620f5c7f786630f821aa4051807b16ca2e7486c8b8a80f718f433187c30dfe1f0437386df0f761c245428ba30ac643642be8b8d14520dcc889847707f622dc220854700f61bc21ebc18f042e0f5c4498b9087af267c31e85fd031e2e1c05189ad16ca0f5c1cd917d13510f5e33087c10d523bcc32983d6831f028c2fe82170c7a063c93b8a470cc21eec3e087c30d521bfc5d38dab1736292c5328a77090e2d425d3ca3b16ca36ac51b4a479b5613dc5258b65148d2e6e5b28ef31c16298432a853914a9287650e8a4a831f18f42fe80a30cc61f0437386a9173628ec5178a3f09ee063a5cdc0a31b562e6c5d1ca85152a29da5cdcb65171745b453d4b878146267c33187c1135a26c4354916c8bfb085c32f85fd13ff14cc4878a7e8bfb01dc565865f042e01dc8e98dab101223f44ff84d51d6a15fc221918712d649142fe49ff9b5618f433087c10dce028c4d4855f21aa477247ec0a322ca1f044d889a90dce2a5247cc6210af5085e47082171d6a15fc48e81af11a5119643888a8842f23cc232821713e6119447e88f909ee11ec33387c10d5209346d588fa88cb028c4678b651b5623ba1ebca25146e0f5c4d4435d88ca0d724c3c9ff13e227ec051898713ed2e165b28ca1146d244649a894301462d2c49f4217921e085a37cc50b018d0f5e5cd82ad08f2244210bc8cf11c2234c37c89f113de13ec23b8b85035e26ac1628d7f1a96084c4fb821707ae14044fa4b85974627fa37cc8cf11c2234c31e86630f761e5c37c8b8b174e36ac4d58d7f170e098c5c280a3082638b25d3cb8d173b454c5ce89108df3233c47088d3174e36ac0d789ab058a35fc6a58213042e14045d68a1b146e28cc37c8a30975b238c47588e908ee0f5a5d3c63d174b198c3e186ff0f821aa447988e50fc21f741454ba39bb62e761568b9b850209ec6a5821311512e4627d899c971b13ec5144b8b89f6286a5c4c4fb11c52e1e27d8a24970b13ec51047a794ee299452c89ff0abe12243d347b589f6454235ad1970f69091e64e82470d692d8e0ba8df295932bdc05e80d704dd22b656a88ad04dd26d65b289c092df1f144da40198362102400c496d8a5a3fba4b4c09d0132034406e8bb68fb322a43ec49618752031400c46ed8a022ffa26dc6ed09b50c6e3b4879706363f1a4aec769033a25843d38ac912ba25b44b4851513190c6e18d8fce92cf11ec5b1495d92ce25bc4ae8ce312d1261e2af898696d319d464882a293170cc4706498986861bda174c63d05aa0ba24c3c5b5082611ec44b4977857e17ea490c9211add25862ae855f130d06764b7898912c2262c0ce897695bf157c56f823c96cb33e487891de9593121c900419b8aba46540cd46498c922ae43228ac88c93191c3248ba292e71f7c4bc84e912e517f625985fc96bf125c85a4b5d8e761a325add09303ca19b257ec9c516c9102e205833900311d0623e87408fa343ec2e191950fa12a3e64285f695170c94545436986d23f8c8e643eb87d62e1c5c243f195fa0c9454743eb97223d2c5c640c5818a0fc47c483eb1f090fc61f883e71f292d6670d8f7707da3dba57bd23d04f52a365468af696af14a485b8c3c96ab14e45d74b138b6a2c4a53ac4e308091d0e5ce8a750a722eb2387c6790cee0024834870e84670ea43a141c981aa0d020d6c1c9039606b4835823285673e841598f28969b3b741f68ed88e931ce43d583f487ef3fcc3a4803887eb2d341fb83f507e238ca1fbce2307ee3e225a9c035075d2d3e73b857c969b3e2c7d383f31c6d2bc688c8009214e415c86d490195e224025a4cf5f1ea210e472748019c6e03ee07d8f148e8706c43a14217842e20046ff825b1dd1085e77d82171dc92cde03083ae9327165c642411b868e046a387c45302c50ace2d38fae81f7096c79f407d81f60a1c159870f1326452c03e4719966e1c62578cb5315e12c9e79585a71f45221e7af8e1907e63d422dfc5bf110e364c70a4b059f5e3cfc2f68fa6960338647af83ed1ead2bfe2db85b517492be664290de95eb259420989828da31b443ab4af1a0822d72443c88707ca3842573c0eb22652b9614f85e295bf0c8c68891dc8997463426548b1a1a622c2480cbe516b122be1a9834f18e60a7445746c78d8e32ca47fc4f709f62c9a264c3a702820f021e2c1a300710d76037835d09920f1245bc4fb24a63ffc7df482b90ce36245fc86a7826e04fc28b436186c243aa03bc07713d9133e04c8cbc896f06040b384ab892e345a252c50b073615f431384ba88d313dc2ab407780ee284a145c47b19664a6470585f508d20a2c0e7909a86c3089c00d42f78a5a2cb203bc99b11c20d8429a84a5250212ac03b8361096e1294267865f10560bdc83a8af52491)) (q (ReplayFast.packedGroup 6 0x91e2768254839330046ac825d1a09065631e8ab0809f013c0088a73147e06545a38a4f03ee051c80d819714ba26dc6bf8a68832b013c47b417781ae07241a8404f848e06548ae87bb0f821e0c3cb86a906b60f5c0518d3919de013c1b684a302ee28ec7e585b70a7a41741c8920482ef45743dd87831a720dcc3cb855d0f821aa4904817707f744c4514436da2ba1eec3dc8fc30f821aa43cb863706da28ec667831518710f5e0ca824706b60b148488323218e3f121add15d0f821aa43dd80a307ae23943c180a31a7215741ad43d7a2ba0e9e18487c086f3431c6c5436da2da0da2184c2c506110da65a38a4a86b71e5c47981778b6e05da184d0c70db5091e0ca8247002228d48ae87c10d52075415a8a6f060745b405142b5858a0382153c705014509b61858d80848f004451a915d0f723f0c00889f9048e075480d8a8114a5091e0088195108e21148ae87c30dfe1f043548af303aa091c1458a6e848f27e48ae87b91f860b144d59091064625f456790d114be1c8452941d5802223b20d7c2c5135606bc1098464832b26c412381d504da45743e186ff0f821b7c3dd87090f06267c153899d11a6142c0ca42a799860a9a155c99f168e2682136c011134d07564d8899f002209b44d3915d0f761c240ea88d2854f13ec889847706fa482429e85410876107c1fc41d58a66406c09e861f03ee028434081bf0eda063428581d513f909b6008824713be273c5a389d4848f00444d38637134214644cf424384a60a9c1a642179a1634ac12c8c0883cf0aac1a841b5a47e0db20cfcd810cf905a64c7866282af0efc2ff40119b5600420a1d27711c101ee33b8cd50922146a032c2b7129500460cf814302d2091c008807b0486055c10b89690cea01920abc247073e0e3c03d8011033e05a40a1824312d211cc32b82170af6159c28b815706120cd4823827f04f602b4168406597ae15f42b3861b0c52189c032851702ae1c2c18481b5208e09fa0cfc14302d2091c03d91d3048615ec6688605129a37b48c3887f033e079a121c143048e05a4668860523a615ec008807b0c3618a4313886f02ae1c2c18491850485091e0a1824709a615fc0a1816922d249ec59c8a88848f050c45b80110cbe050c00592771b32199c3dd87c10eb21aa450a8a19140a0ee482e83eb0b7a16dc4e28bb08487411c13d4065816604ec0324217848e21ba0c7c13b0ff905a6008899a80b3016456440c7891e1404063414391c200466d5801081c30c2c35c4011831e038444980108273189c09c8fd881c301ec008809101c2090c1918143055a49dc136857f06e6085c3bf86610f761f043dc87590d523f0c3bf8169138a3fe458e8b9f18722e62136c30b12c5050e03d82430656050c10d827a848701ec6648010842f2de469980a30b562c8a0b4c3eb0be2292a0a1c0e100f600440c78143065605a44e8899682d307dc1858505042e022c16783528287024444e83fb055a274434740e1802207dc03d80910616063c1f182df0c6215ec5658eb50afe474c1d39273019a0c0c15a86210c52186c2b2896b073e0cb439e815d2456110c7f1836902d2059445392831f324aa47d78f151f420d6c12140119b56063c070807b06162fb42859043073618c4252857d027e04dc314861b0ace00441b48165080d038603d80e1065e063c1bc83470686050c3bf82ad07ae09b433087c10d5223cc47885f10e0a32845b643d78af60c0c47c86270aca22ec5ab85368023189c310801086f301ec18588d306f209ea070c18f121e36ac03d80e107ae241c1fdc30b201240f435740e180f634dc6d5807b031e0c2c1d383d7055a03843bf86610f821aa447888f3194217c48ff8b6c81c30c2c804815d207a45dc070824f05b615f406e844287af432c03d43a78af6474c0668c4e84db1dfc4798c7711e20fac2768afe831f01ec0c78091087d063e0c784e700f6197c1fd843f09ae0b0c2bf929d0d8a0e9c1ca826d0132123401983d689af063c273843f0cbe002c03d81950cbe23fc5758b0703ee1c121fdc18f09ce01ec1fd843f0a6622ac09e81f7090206fa0cac30b027a07dc30f8681032910fe5c4818e87f7063c03d865f07f60a0421f889b01660234362443f87f6063c03d865f050221c42738b35087e05745a743fb9662063e03d818f0122135a0c7c4d7031e01ec1fd86a3058615fc94e86e10e1909b615e826c8e1b0c2c09e81f7028e078c0c546e18fae33541ebc3d70af50506299801f02822caa30fc53321f90fee32f84d70016063c15686310d4615fc1b9916915aa028493983fb0146378c51f8a690dc228b21fdd0270f761c243ac861f07f51a8e32f84d70016063c156868f935a26c430fd1ff0145055691b815489af063c46982c3057a15fc48e826d843609fa0c7cdab031d087616c821c8433196c117868f04da09ac351870d043203ac60e91f509ae187a1bcd19f0af60f848238c4e831f063c45b8970831f22b40c7807b06f217fc4c048f98c6223e24cbc0910efe19844c7c7c10d522bf44d64971831e197c4b88b92915b09ec2bf83e11159260647988dd11b2267423e919886070c0c2bd497180f6063c4b1d1d3251218a42bd46c589ce2cd410bc1f7042d10fe2738b35178e0c2c3624217861634ba0c7c30b00f701ec10b818f24ee36ac4c3418f80ee2b2c4cc807b842e) (q (ReplayFast.packedGroup 6 0x76e7148a4c839b324457b41c982ba37ec197903d201231c484f8d28838f40a4051419f8106201c4064141816605020bcc533027a07d20b3c0e701d217a2079c80f09b102d605c8295016a3452067c3af166e47c205ac535016a3c7203fc02700ed01c6038848c809714d406981c1026a1cea01ed0af207d009e0ed81f7007a009c80d81da807b00f401383b103b6227c6bf8fd5001204f430f8445076d00f601e81db076214d4013813d037e152c0a686a1090212f42738373221a028a01ec1db09a6009e0ed83b100fe009c29a8c35198e3fbc05c82d705860a4c0e0803d00961314079403d8a6a3fbc2b78c49087a00f46c08343019d009e0ed81f7004d02be237868c804f01fc0ed83b10a6a19d433e819f06a615bc115816706660cc40bc8027009612fc05780d3026a12dc81f404b91822cfc0f1823a804f076c1d8807f02ce0cc4199856f0456067c32f83530a6a19d433e817913a21db433387bb0f06012c1a98181004d012e6e981890a220f8c0e383730aea33a464a8c671812012c76f41c787c607b20bcc3530a6a06fc1e18ac523b6009c21e8b3f0475009e1a9817d02f2009a0cfc07f02ce19d40ed83b10a6a067a0b3c1db076201fc080c53501e730d4336407f83b607dc03f40a987ae177203fc1db076201fc05c853503823124054897d0d2a067c43940a983b60ec403f80b9086200f4273843d02023b347278f49039a03cc36180a8820314d462481671faa30d426f40cf90e60a54106891a807b02e462480cf1ec63b347a48e4f02fe0734378803d1c31033e0be81811dc23dec72c8e37039a220a03fc1db0762102c8038101014626b403f8323019e26c203fc101135a028c03f866706ee16dc4d8410182020c8c2fb85b31f8a26c20bcc35303020722080c1db076214d461a834101ce09ac0e380e9086210fc21d856f045617ac84881df063e16843488037251a486433e817919d236546e48d451b7636b40718101012a0a3c22b806f0f290c7e29a8ff5001205e433e877307fa33a46e485511ba5077e0ed927303be1d8c0d0843d139a32dc6c7831f1a7d0d0621f881108ca31cc85c834088cb45642c3443f923e23f44cc4027991e3004682802719c1067e1a1819e887704ec8f8440b83ee076a1d8c1db0816134c027821f07622c8431e8b328817013c10f8e6b16650f5e01b8fe08763013c1d3c21f0cce0e463dd878306db33bc051435b8f861bfc3e086a90f761c244ee828a83db33a46cf8c0903da3252180c22b009d0aae72285851ca5091e7b785851e0d047e08f82dc83b7238415582470a6218cc0ed8fef11ed091e47888df0c7a15740ed82ab11ee239c12382d509ee198c38987bb0e22121c475852d0a0a2cb2123d14d11be239c47482d5048d076e47888d322ba1f040ed88f322ba23c41d388d285d3150448442af8a82382a155c8df0c7a0a1c10f8b3280b3016459d4287809e238213cc8eb154a239a119c871123a101a10ec6390c7a23ea0fcc56b043907563198ed480e3124c03841d198ba40da0e2c50b0a8906be1978300811f074404740bf8c820aba040d215017d013e02781af01220d6c0408c8306863d940cececd0a9e3d7a040c35b009e067415581af1a1a02042ed81f88103004402781af0556197c686835b033a1a2419181d51ac209e444d84f308da07147b28f311e0a3c3c7ad8f5f00da0a1c04b808105d2261a0e2c35b009e067400881af0d120aac32f8d0d03aa09e444d84f3066611bc6b0843f04662a8433187bb038a261c1c8840a84670db47d8823286db05c40c484dc84f30cc429785e308da11bc9128853093a07dc1a98279046610240c783b0833b013c6a0804f0cea00440d7819d07ae204c15681d50eca0db208ec11d03810db655086630f7607144c3836d08150f5e0278d41033a013c1ad8011035e075415583330a7e10ec21f8f0f1ece0f5c4a1443f8a660d1430f813d028e02cc39d84810d4200d428583ad1fb110ee0ce8011009e0d6c0ea853f0cde18d432a86630f76261c0e2840b07223c3a205c7df12b90e4633187c30dfe1f0435488a902e237840518b65109a2b4c1458a36838b1e9c53e411d838a047439d419d86b606bc0ce83431b0249ca0cec04f1a8206720fcc89b0989067602781af03aa0d6c3b2853f1542067424881f90cc61f04354891083f33c3c45481890ac10676027876506b614fc0ea8011035e0aac686852f03f21314337861d0a42104485d84250722250c3ef819d131a24fa1c8cf0f115209e60c48d77080a25820fcc0d903f202b434b835304f2411c0c0817d027600dc00983b108150d6e0278ae3009e00440d781d521220e442d982ad0cea3c4c409863506b5107e2f18f1308da187491243d7928216d449f43918d1a013a1b6c6630f761f04354898701462e143d3435b98ee0d6c53742ab8022013c0d7867510260aac4d341d5809e06bc048804f035e07541628d0911364244199836989662a420eac04f06d2174448f8adb03a90da60278d43009e247c3b28aa103ab028c4cc89a90cc61f043dc86e720422b7a0d7c04f1a6e233c46f81af03aa028c2ae863d0cc63f343e087b911e6239435490211942095c2c6804f11a606bc33187c10d5223944798cb3194216cc156868b04f60a04329887116850d6e1b48a3a84ab33bc47841af809e34dc46781af11a5) (ReplayFast.packedGroup 6 0x82c0af858107a2064c16f849d03de026c04e8099013e393c70c8f1f1eb63d5c75c80f11da6117c39891051fca054c74c82fd1e92074e0e9876e83df18c40af8563008a082c0c98033102a490c1e8888e82bf01146f3873501ba082c0af8ffd008a379c827862917e9011602280331b5607bc5f083cd1f6107be2bd862721ca07bc01980451b5615ec2b380cd2552341c75a8809029507be4ac80110332251207bc51b1aa101164ac8011033226bc0cc89590022011401983e10afe15ec1b9839f0886156430d856314f221bc07b80a104c609ec57b87d704e607bc2d987650fed07be9548ca903de26242ef4273932226544b28af50b6a0ecc2d442638142098c13988a9132226544b2914f0f3a1bd423d844081ef0f8459d4033806615fc2bd83ff073e100c6d380f702b2145a07bc03312b200440cc8045813a026413f881a8067066400b80550cb2011415580330136027404c809f01ba037c94985e9199619d46578d0917ae133c16f815d011e060c0be8855037a14da047cf051ebe3d6c7278f1f1d723a6422b80f7051a023a267c09f062601dc7ad88bd1196104c45040338556011401980170cb2015428b85cb1ffa0ffc20184cf1d6a17fc2b485850296059c63984dd02d60d3a2c2c17109b915a618585b8899f0114267810d0bfd133e022803300aa145c2e58569055717dc022c0170cb2015428285c507fe011404e8ccb099e1f8c4048d2902ba167a022c5c5071e0e6401980170cb2066410c85d307c6141404583ff008a05a60b489a8808b25ac1558605002e16143fb8a790982011478591191ac623d2155ca79002e13046de842d1e161614155460582d613722c2c16509b90aae2c28045055610d45b885b516dd174e2e2838f0066022c1cc821912d60ffc28280170cb2181455b84dd0bbe05940b58dbd0ba5181600b86590f96177a2e9d22b11a5171600b86590b8a015400b802f013a332c2678e570fc618a481988088b8b0154019889482d318e40b440458b0a3e7474180451cb516167888fab0b0a3e52019c03307fe2bba2b8cf1b1f1e396c7d28239086e2aa2019c50502b2126c26f80330c36395a275c0d7053e49421b3c36708d6118c7f584eb1a8e069a275c36708d63fac231812b09bd0e1e3a28fe70cd1005645986c10db203dc2538791002a0e1a240c1151b9911468e585fe83b710f40ed43c588620ea2054ccbb01510e1e21c838687271ac44dc432798d2319c33e42d781723092164c5df1ecd02ce059828084af0a542b8887283df32a412b88a8838713ac44841a38c423c647fe8399034606b66a586ee83471bbc046929f01ae04d62e2827c80cf06b413240298c6202e40148fd30c420c9c7fe403d8a6a1e7c1644029890202e429a81ef1d7e32c44218cf1072604d40e18029044a08640d1803d215203ac23688730bee12da014c067005104d665883930a6a33c409a82d6807b00f422883c48903120404f923a890307dc24045a58a66122c53f4215a0ea433208cc119042915a63e485fe8a9715046b98a48825b189c314812c84c318e41308d4c897b10d472743a5936608a21d1c8c51fbd0e5e01186ef065319d46a5808d01b2415438742a98c62102a14cc5630c9a449c70480eb05520f64832425789b22b92124c21f009d08be192823c81c7196c2b189c714ae3ff41d29127189a038a0a1d059028610b2111c99b0433089c1128038841f2d346fe4143828618c49398acb11a507e61078dc482b741640ad41c5847227ba0adc42908da1a32083c10721b5032e21980cb06b21d420a0c2010446095c11f40f384fe0a0414c88c880e3218c696401b80fe196c6bf801a80bb018c02e8b3a803701fc038813d043215bc07984e70cce1eec3c188350282056c00d817986e607e200dc533097a006c31586a104921f9c0df415b80e204f429980e90a9638d4004881281e705e441a8533182e1b942b4814101e62d042ea82490ba60714076849f02b508662b7822b009e266a0fccd39014501c66bf900704322f4c299856f19e201fc0fc8071113e1bbc0c48d8283f318cc01b875f049207e490c8ff50ba616920fcc009247608bc0fc42198a6618cc2b786230c560e8c678807f065209243028397043118168e88bb884330e8c2998cf10652188c319923b043207e611581f88a8b1d0c01385448bbb2ed45618239130515162a28b951741173e42d84088b1b356c2fb458b89e242c22c3c68707b115f62ad858a8ae7406c6d0891c850b0a1410845518a1e2dea2a2cb9516a907860f08e7a8987039c2a24119898604622a2c0d505a114664a4895489b303ac48b44d7803e2d4a25bc10f05a1129629f8d6120251276034806f1c25123604e8d671195057e1cf838f02be110a1b0c533027a0d82245c39b02723ff2240c9c718a60b5a233c74b0c0d0ba629e82e885af0f8401c822708cd02de0108227016e2b520afc15f05ae173c127412982523aaa232c567044a15f2227c6271e060ca221fca6d106d0b5e32e82d6887718bc205c6751fa50f0e3189075073225646df89c7078e189c310861b0a2e214441f414f97d21a9c0a743b786e6122a1d8c54106810dde2b992071ff90d062a98c5520b50ade15b844e86433f24350431f8162044216bc2db0ffd0a3e1c08a2e84d70df41908cc283eb11f405f41ed8fda29220efc47717e5))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc5cb85b31bf6219209fc107012e02542d6915c820f041c413413784b624ca083c10710ba210489e850d0a1e0c4473481370ed61ca441c882d106614e40e18d1d109904de04980970a3e3edc452410790ba18bc082d2730fc1031e18581c8817b0cac3a940ab9b1a0f6a054c077142d016627f80a917da406c02c80768153406c47a40598caa19d402c8bed091e18cc44f8b69015609fc13e8211018e04fc09b80a905ba02f417e8808818f10bc31986550cea140437680630da615dc0ea81f905260632055c5010cea227c05582c3138615cc37640ab8cea227c43880990a0219545f6848f0c6610fc41b827b015608443db80bd02b204dc0c640bd8c6600e416e85172379016616c84fd0f8e2fb424786332036289c16d8e0316162a9409b833505d6343408280c708ca238402c8d150152436c083823280b30a0402c80bd036e08ce32a8176820b0f2402283d70502041411942eb85d60f441e683c9091e289c3e3901b246613f416d8b0b154a0cd409b8bed0f0a0cdc89e82c515ca0d941b8838d0dc61fa21c6c28700fe0864476437197da29e43b287f70ae225121b2c4fd05b621b45854337891e289c3e3901b24660b6c5f6878505d60f4427e8b0b154a0cd403b8cdb062629e437189651a4e2aa2175c4fd05b60bac585433589c60bae20381651bf10b6e80d84fd0f8e0b6c1438879227a23d216dc2d90736123c51386330f62193c80d8bed073623d403f88ec85b313f43e38bed091e19d430c86210c4a19dc33c8ceb0972380c3cc838d2232002457390572036182c16d80bd15ee0a04374821305b10b6e33b9119001219d42cf820b18e60b666dc83ff156d07367c68fa907e638e202cc1cd00b1088e4018930839b00840e6419f85b20b6c2cd803881170bac64a4083901646e2022c56506e100c60188083100e067c2ff83bf133500c601880451a120cbc666857b0c5245da022c67524c62382018cd7d008a00c42fb85d11ab622e44a84045808a0cbc0454045808a022e414808a808b022c06f80dd1bf62b8c2f18d09199a0112045c2230afe0d941978223011611944cd408b8b220d941978337066a057428291d701da022c0c6849f11c1164602f859121c90d961b2856312a50d961b2805500be18441858b088c23089c4cd4499805223821b2c36507921264239c5051a51041605681050a6e13f420343658cea18c492184730072082c3cd42238cae19d4318838f073e11cc11183650aee24621b2c36507321844315463b873e0e3c239863107a2158c2b583f68c230e7c1c7847322ee088e33a86310c22490c1c7832f06ca088c1cc862b8022285a308c5770089181e0f88350837306e41a94605841623322f3c5410c091586151827c89e3084c6fb827a89371ce490383f48167126424d8219016600e2277c3d7118e103a24ac28100aa3452028c051065107d627781f4885710ac3364321887a13c427d8a1f0642224c3084321864201fc5294493892a124c10c85e68643139c303830b0c56184429983210ac118ae09e861189e223a2303c4f11415181629c891287874a4c1e144b3896603b43fc868a8bf30afc2ec85f8853313bc14c45e9938e0f5a2f3cca50021174e1928684853311f41d841ef9a5a07bc14c45518a6a06fc0698d4b250a1544283876c80e301c46d5458b8c76162a0efc37b03bd15ae2b587548b8b219c41845b98a5a34f22d4caa10c910e960328a82863718446db8679251e0e9413b892d03ca19dc8c7822d063621ea2cfc67715e116161f1874880f718cc03d407d84b601f21cbc30b1ec50bfe33b839705fd0a6614c8d2d09ba0e5411a45698abe339a14ccdab138e0a62164c9150591146e1c78d2c8a13257c7fe432183ee0c840df44dd853236aa267cdbf0c363fb224ec5310635117e18885e70cd5115e11c8f05048737dc1214435a3c617c201fc0f118de00fa20fc60f1fdd102e571841f0d190fee5fc80108767175c27943ad8426414c13d43a7805e007493f433d867a15ea1d0c1670bed0c6e0d18bd6860b037406f85e885fb18c46d24269841a09a216bd0fb0faa298a134c26922863a12155c53505ad0a36555847b159904e689283a110ce04e2032c0a3051a0aac525806514ca0bf447982a91476248c58d86670f761da418d8fb70b661d9452c428d950a0aac52582fd074e16cc0e3830506e6212c1468a5909f245cc51443a7950a45743dc8fc300ca362c5324305950a0bf469681c6851b019415590270d562872032c2ab149613dc17e828d002226b433387bb0f2e215c1128227014618c4479852f0fae3fbc542878914b2497403284111be234b453b428d91e60a3417ec2ab149613dc5378b470cce28ec3dd879705fa0c141b980a30aba26b42d788f2860b0aac52584f708fe29ba17ec2ab149613dc1d38a6e855723cc17e8a6f1f722a148ae87c30dfe0bf45378305055628ec278854101ca444c0e390d914510bf617e8305a036296217ec2ab14760bf41b9837d07f50bf631d8c7d01450aae47982fd05562a1217ec8f30c66102a155d15d0f761e5c3c1863701460a34537858913590a3601489ac84e716dc89a426380c60eb428488c6846b34b46d5823500c61eaa0f7c3fd0469057e8808d7082a705740a9815f0cba1664182415f813e3d6c04c8e4f25263d7c21a882e82a7011401984c107c6) (ReplayFast.packedGroup 6 0x1d6432f883b148212a44e2848314a219dc3168599001623a207bc7c30dfe1f0435480f7060628c207bc5411c161e2451740c794ba34cc8398a4e812b02545f68667018e13dc50440cb8c7634b2063c66709ce198c31c915d0cbe031c583878115b1026e31881548127024c145409781260d72037c093162d01ae04986008087024c632400f81261c1a006c1af133500166d58563000a003c00b8f570ad600340218408800b41d485d8f5b1ebe0f8c2b7800507fa10047a88e1906b210cc07e86c8800b0014006907521763d6c7af8d830cb6158c3188597109e19c403585cb013212f4450406b9a5a16041ff8e1907c600342cb8f0505be3d7c07e82411dde0e6c7b1867107a20f3c6c1856300d617544b989e3248e3c7c04082451c9e42ac1c9406b9ec619c4035924712e501ae32d82cd194e1d9c04b81af0bc9003600285630cb616744ab8b4104960f2c83a90bb1a5a0ff41ff85630b3a360c3188671081e0e7c24680f70886049c0c84005800a45cc1354005800a158c083856b001e3d5c0068043802e38647af80431eb611b410a404381fa116403783e30b023b4c3968731220a44847f280430b32149c17c809b1e3e3d240e98eb88087360c62b8043088602640358e4e80870b7c089812702563a6434e8eb8800b054c13585b320ea0f3c1e585971e0a3d7c19083e30ade0b7c7b183fd08023d4470c8429008603f47ad80cb06b210cc33383890f821c9c36686a920ee1aec00285f084d7158c4ab83211ec60ff47fe42098412093a110cca30fb1086e8a9921283f7379c27841e188ca411a0eec409030a10120d5c95b06fa0a3a0d3cd1d0c5e19ac56592730c3a186c2bd8ffd067a41141e383ab0a5a06ac2108be0828305048db899a828319fc0a0856f034e086c1628d090bf6175c2ec81e103ba07ec1aa41e183c20ccc581421b834e10ec481420183ca39ea0eec42701da0c7c0588494834f19fc0858141034e350c5288a6104d628ca0d3c67f0282042c1f1864b0cea15bc317880700b220d43cf8d430bf214dc2838d7d093e02ac2598427015a125408840ab900e19d43e580ab156d06764fb8a61047a24ea0a0ca65028229a4325810b0996290a0a0d15514d1042e085814082d70f8410d82a512ed05065328a0d02672b2c4d2410b94d2042c5108a0d14ce04cc47580910552009c52f413394ce04cc2518d37004e297c1cd889304f104ce5338a43026634dc4fb4133812628cc41e8cf90f821f0c35486ff02662944276828a8267195408bc7c10d523bca085d1c51441005600a8f5f02163b342a78f64802b352c727808d253a014c7a88e6d1eca00547ab82210d82045c7b18185197e3b3208bc3870a9a3a640b58ecc802b3d940468053003e4a746a58133002a3d447368f63094e393c0a0816b1d321d1436e871d0dae045c75c81dd034e0d9c2898f5b086e0d64230841882830b647b141339eca06140ce401581263d9404680531cda4a747a885cd1dde00ec011801d1a96393c00a83db07b200b42608f0500da08040a08f6302e6061474c8dd91d9a045446b869f0dba448436b8bf706ea04ca0a0ceef1c9e160478281411e623d9427382cf05b3153476642cf893e05ac14f8e24802b023494e80211a960b3c7ab80151ebd088688290e10cd23d8c0b984811d310056049929d1ea20d5c037808d00a639b42e68eef0076352c727843911660f943608933002a1c947b1838902e63a6411081150d350b3e22a80eb1ea2393c235846f1eb63d7c5a4835911661af4380841b04de359a0e4c6570ca614fc0e442c19e2e3b14138c54f1e21072632b86531ac21a32087c64b0392043c0ea88f521220af420541d5883e14ac29789070c1e25b420f852f0c6a043c0ea866511ca1f741ad4233804e23b20eac64b0749072630781b7a4e6234a0adc64b135d043e3078675021e2c0c33e852f11a5056632b861d0eda14a2087c6570092194c404834903f607cc1aa408f8c9623d2024c60f0c3a0d3c1a6810f011e05640db82c11fde14b40ad868d0a52175c02441b782b2023c329865704863c141a68ded055a192c32b86350a5a14ac29781b714022ab433287c10d5223cc65089f0836f0ab40db82390ca6070e29788ee836f14bc295852d0c96250c4b988f50cce1f043548ca11269056604786530cae090c1a7860f0cea056433e8d7f0a5a192c90f82e302de05ac7b184ef255225ca0acc6570c96280401389f8811f056432b86530c96090c7828f65027e009c1a7834d03d60c8404781b702de3d8a047c68d0ca6195c40481f3098e11b465a8c1b04e209dc8498f6302de0b8c04741b785c62af40648ab482b3195c329834d0d1a0a7c1a7810f10120b3c2eb89d8827f29e42ee85391572349c4bc41079e8a0042082c55f0b6a225a04bc6290b321422049c107012e024c31e88208127041c0498662812f041c049915d10ca34dc41340958642199a049c827027e024c3dd8159108d024e3dd81b70c621e5c083865f012e02541d280931bf6368c2d980a3109a157c2d840938f761da4049809710ca14740828840836f1c6c0e187e10ed2134c93b8093012e06da09fc7bb0ed2209c0838093012e04fc01381c9108e1f842699277036d07263dd871b0387024c04a882112fe21920dbc8330a3e210209fc13f104d05663cb8985014504fe3dd80a30f2e)) (q (ReplayFast.packedGroup 6 0x19541a48048810f021c041805d0cea20d41a8834f098e02bc336861d0c1e3f4c08b804f015a0f5c0a287cd118d051681f8111837a05f400c4087810607dc08780270106017441a808701b2044405080b906d205541018ac7028a198a0aacb15064219940a2c7bb0e12297c03280a313ae28d208bc277009d04460418331021e009c02e811d0a6a14cc08881bd026a0d0c02783d7165e10b43718a348223020c02e811d0a6a1cec056cdf5009d021e04184c7098a02b4088808300ba012c0438d15009d043e048808281130a7c0f340839a6e08ca03ec4c50d15017603e8d37004e017442480830a5a3fbc30a860f0b72148c336866f098a0b0c61482571cfd020e69b802700ba27e416a863d0146212403e865f11da35fc52284f70cc2020c52986550eca125c92e888108da42ec2828b6306fd020e3dd8a45146a1214388855f14d6350c329811700c901f602e8d37004e269a02ec05d1596007202ec07d0112004402e8083021e194c67e898b1a5a3824490410f9bda020c087407d81060cbc048801711a62b2c03e408380ba18c469b85050eca1f2c1998083028a14b415483830ac62aea041c65524ba32ac04192a506d62d7a0a2c6550c6219d40da845a80bb18c402e8d370eca12ac4058145002235240fc8b5e828b0aa417b410f8c620c84939852d00fa0cbc5508ba480fb075437b405d8c6249cc02e8907028a0f84318896d0022043c113839724e601740aa8c6b1e2a01f41a18f6280fb3cfc13e883710e2036471b858504b601f446885811c7505560ea866c821f0a8c823810e828b18c40db40898c6225b202ec52b1bd900c602e90150f5200c48da83110cd6186c7fe8619067a02241d59087003a069c0668f64823320548af82fe81a3046452a82471efd03362f382e91215022601190450b46271c2ca405d933600c62ff82c7006218840b580890afe033402e827f171e2f5a02ec57f07c200a4409805d0b290336044857f02d6133c1cf8af70062186c80780890afe100c31083e10ac60334565908f1c02088a044c0310ac615942bb80890332216c8154089806202242ff82770aee17dc2b18acb028a059c19f922901a10516018861b0cd6403c565922903021afa044c0310aee188431886290c3602242fb91d10bfe09dc2268bd7201e143429b4089a4ee04fa018c13f00520cf47fe86312452051401886750c96471451c40319ffa0514914901516222b2c2bd8373067602242a4867300620e3c0aa85f70b66303c2ff840d04ee060c6c382a1032e0fc454684e903da1d6c53441559ffa0e3c2a4833d07c23f8c5f040318a9200c2044d229202a143c0f7803188a22b2c19d857b0bfe0afc0188a93011105168979022828715941f08219007201742bf403d8a4a00f2054cacb015104fe56588e080870764021412b824e14e40ce412794aa24e411e89f481f7199c3e086a901f629ec0938129805223ba093ca77146e071c65940fb838637b201ec6770a5e00f43eb887c8063044c0448519022602240fe9179022600c463d8b0110d61ce40ba81870302083c13882390a9e04a2068c113011200c40d881fc811300c480a80890a5e3df45ac8718811306a45eb4031951e16341e98be0803b266c8db80fb230e3ad400684bf23f600c400e90ed01da247c071808903e617dc1e1836f1a8603441b9812b024e29340a1813f076605640f4413f801a350c095803106e6022406891871d6a12fc00e80e323f643b4076891f024e29340a181f303d205d4782813f1ec9050e53c81f309ce19fc0cb866d0582043c11c810b0eb62ae2093c91f01f600742ff82ad09ce02241e18d43001a16a433080110f82087c8b7825f135208e44cc401d81f6461c0448d43003a38ea07dc0e301122cd428880d1126600c400e812b01c619d471b8ef501f641140318081075639642188c4a81a346dc6a1808907c60ddc00e80e30a221ce2044c8111d6a052a018c01d001a18c42bf8ffd199a189c30d9187020e00c404480e701aa1f2c636814b0f9e341c0c54089933615fc666918702ad00c66a1857f208a3ff430d89c9003a06c44ce857f208a00746a185ce803b43b42ff810d059617dc2eb91fb10d207cc01880e324f2007409040318caa00cc95186750c6215fc7fe86271e1100762888403011249f42bf400d801a21dc4cd400d903e00344cd9187129a007475a80ec803b04ac00e80d1199a0234093857a801b26bc095803107860044953800c825705146a180cc824f18a40d78220822710bc94f857e820f017c06d40e389a6234a06dc6752245031e82283c70941026e185899a802f026c86c80c70ac6026c1fd865b1a5a1ed42d1833d12be01ec00b91490dde3eb47b282ef095d031e04a87c10d52031c6fd8da30b6601942f7915308fa0aa447140c78cea158c04d83fb133623841128d010fe20d8204dc09b018e34dc24c899a8137026c06390750cbe144459a83968137197c06390750a222cd47b180c720ea197c2888b350ac6196c04a87c30dfe15ec19e80e30bd237540148225224e026c17a801705de063462b81eb01b6030c8a48554818f031c6a18065018e196c07e8d37140d03f608b809481ef2c948b68a30818f025421e87bb0eb2031c07b80651a5a0dcc2b1833d0baa196c05180fd01ca16cc0a1895716821eac1fe826f056503f631880950f76) (q (ReplayFast.packedGroup 6 0x170c2c080311446156c0fd863f1a621f442098007210e2a62053c0870146170c040899d126600c45118b110472066c16b82c50a7a2b5a048ca29010e267401482ab1445023e2c08456810f28b4041ca051a6e02044998581094a0c440e28f048103020404188e2810302042b7872e81070204515807f012a1eec3c180a31a720dcc31b8797133a16240d591150c46204a040c0a311c628ac4ce8a23005228140098acb145228b48ae87c10d52086c8b5405d890e14f41db89c4801b011409f800c80b7016c02e80448067154c01987ee80bb020402e8049005202543dd8797004a350c93b866f0b66004c5038a110026028c2b48a0c8103017402480290026009450a80fd140d01760248013141213dc02e407394122d1c503405d9412283c141847f06e632c450340158312005202dc01311c10126009899a804b195c0128045802601da019c4750e8100963258657004a0e94054815a804b192c4d7864b128a194c53c8a4d0caa296c32b8a01004a18d40228a71006628f423d808f24ee299c29c8bf11c160c5c3bc8717047900ce3258635004a194c53c86571402195452d8a4d008a00cc538404585aa12142ad82e70c1a28f462c88f4806700a404740258caa192c0ed401d8cea28e2009c013004a011401980250092004c00e8d4b07c2044c2b04045804a004c00e8045093a0044112805b085e30b48ba923880b7004c00e849d002208940248d3721b20e6c404844f0a161be42b2805a808b017400e8acb00ca01240228d37229a19943e086a91de6020447388e900e623aa040c01300ba0aa45188a2f1eea04c202dc6310cea124c1cd862d023e12ea022c4e700260c840228dab002600740228011016e33440248d37159618c42bd86270ace2da413d80810ded011601280490026007411282a3006648e2012c0491a6e004c00e8083008a0d0c1a38091044a089c02d84e706420094040c333010e131a02dc01d1596019433a80450106024404083470686016c053812f178a062a053c01300b60aa402286670f821aa43dd8759015e0ab4024805d0cfe3bcc6ed847d0216326c517405b80b6011404183331a6e0074053863d043a1f9410184c6814f011402d82ad051231da02dc0af002637b402e85370862020c022809100922d6c33a8081068e0d0c32f867f014e14441f1839900b6042a053ce4d1d6e385c76580f10d96029a057c013008a00745658675055a127440980590642199c3e086a911e632844724091802601142bf801300220aa400e82c31bda2e3c13f857b0ace1722022c083002600746f68045002209ec140844903c10116048801d002608946868083066201246f68acb00ba411c13e8045098a02c429b8059252a0c8486c86670cde1f042d986a911e602b682e88e2808b00740098083044a411c13e80911a6e02b41a98227075a34340248ded00ba03642c78837171e127422380af008a136c10c817515f502be32f867f064202bc28883e30216239c03988e8815f103419c8e371e2a04dc79f40919a6e004c00e80ad06a6089c1128083075a34341998331064601246f6863100ba19d41548813208e09f490881bb01da163c063809102ea4a2c0fc840d0c5a16140a1893315360c844004091831a02bc27284e70cce1ee481087bb0ed2197c33f8090815f139c33387b920421eec3b48d0d0cbe19fc05980918a220f8c048810a815b004c00e8225010601246f68345015a06e42b040ad809201745ad8083068a007400982251a6e0eb46868333066237b432f80ad208e09f421f8449083a111c24e858f015e07742888f01067224ca063c5db20fd02be1138225008a136c7f1816f02f604b47fe40ad8106139c00e8013044e089468683330662012469b8321208e09f420e80878b1e136a041c66d0093004c30d80491ff9016e041844c809319d4009801d1596186c329857b00b602041128d371012072432a8ded00ba19fc1b9804907c60e641cd8443021614dc19081f71b0e065c0f18de10cce1eec3e087c30eb21aa437f89c5136e292c0498b608093004c32a8ded0cbe02bc009861b0af6016c21786551a6e021c0248120810f0d0c08d405b8026007430d86530af634dc40481c90caa37b402e865f00b609f40438d4b1ffa0ddc2248321088a02b43448471015e13147948f151e7e2c141598e3701de081412d8266815f12c428840ada1221bf2043c05d0cfe0f8c0858655010e42441a881eb019223a2043c05d0cfe0f8c08580130ca634dc32a867506460c8433387bb0f721da481080870552204c048c0a3024e04ac6718131145d021e32a83210cce017469b86530f724084191867f07c6042c0518127091226dc47783191b5d020e208858b11d1016e009861b0af61efc851401d8026007415488d2803b234c048805d002600441e38ccd010618c404386270a2e041c00e805b03ee06f468f83a32455021e02e80130022020c3188675102602b41e38675010d02b60fb801300220f1c02e86d5015a04ec3ed40ad8026004433a8813010618c411480db041600741b1865902d1021e14280c71a31020e46986550026017415480a3133e26944d184130b15004e041808706660404041808703e20ccc3e5860701d2039c02e83011606045c02780ad07ae187c4638ae3069e178c0098b5d0221021e0878027134e020c0fb80868093) (ReplayFast.packedGroup 6 0x18c411587b703fe160404286b1215608fc695403f805a01f4604825b1a5500ee0018047041a46ac4828063007635545f58c27007e353a01dc03b008e08344828063235600b4604825b1a42308468d803f88720fcc625403b808e46ac106890500c6017c01d8c090cf6114c318863300a230cc6cd88a307c600fa028cd9f0d9e1acc89088b31875011e0018d5f008330240168d2b005e00b410b8d0b0082160491886fb215644843588c1907c622d46e480470d9e4ac2017c02d181234ac6e480031abe096c4a185ed1bba00bc3178944805f18cc02d85de805b000c318862f046200bc64e8c091abe37240168d0b04f609744d7892b124e24942f68260805b000c318820b005900be604802f00a201f4318822b0b0218cc87b85b31b9236b403a8d0b00b6097402089b101ca0bb2017c07d0c62165c6048dc91bba01a42f6894304ba36046858b4500d61814860802f1b3e30ec6ca806f1929014660480511b5901be21c81d700dd014603e85810006372445a8007081201ac1408d0b024601040288dbb152e480a03ec0031abd01ae03180c080a3097410340479a16000c6af86310c5e0a0461d899b135e0c0421880f4805f000c318820b05ea084c016c7b70455000e001802f005a01ac4c98051008d01ae0288003005e184c307806b224e30240118fda80d700b40288003005e3214023cdad1812352c2178046805b01440018007005e00b4604810d253e02346cf802307ba36b41f392b31ba500b602880030c26183c2ce90f718120434046802300590146017800300d6118c33d807d00a21bca03ec02f000601e400386310c5e18cc1d4851107e901ae6d68003000e0fb46e44051a55e112a023c0070cf618c43198dc918120f946cf83a909ae164c02b82b6800718241f18003021a0424604874f1875000e0358051008e183c03a8003057a020c03e90f709e61792041c05100ea0af41368047005e19ec31786150106094c87b85db08da14843a18dd68107014403a8003008e184c30785a1010e0a4c739406b80a201ac309860f0c5e01d400182d109b20a7414f84eb0d16020a028c3e3005e19ec04882df1b0201440c48187030205d46048ce901160c9a048c047005e02441b9840925661012048c0910c6618c403f8ae102be294a048c63300b60534318807f15c219943dc8fc316ee2e0c5408aae808f00bc02383211b02374c0c38e72808f18bc0238003135d011e023860f079e163c04340478122026c03a82bd005e01f4076867b0c26183c30a809d0bca167404f832d03ca375c2918046813f07cc1a78d950616084c18a8d44813b183c279407d8c1e2b9403e808681370b0c03a40918c5e285a040d2c509b101461908dd2808f18c43178544805f00bc6c083491ce500be04080471336000c26c929b00d600bc30a829d10d21a4c3c28b1f00a102060178ae3008e18bc1898d6500ee0bca023c04700d71ebc26140478c2e011c14e829b0f35011e16f802f098218c430a806b000615e48ce822b20220b2c651886901de0574381800701022f445f18bdf17b22ff402381cb08ee2434052408180d6000c8088ca30af221a430a802f02ba1c0c0408615005e1c0c0038ca30af218c4307862f0c6626bc27d88d30a0604ec0c08dc109c20fcc3b98d9c8103001c31886331aea2fbc1f983ed1ad235b446983a906be033a035c4b705be00bc26082d10d26232407780910102001c6748dc9116a36042cb82f105ea37746ca8c9508ba0a5c03540818c2a0202048c61500a202061e8847280a318c431980071b9230ec60483f3168a367c10b83c50d6900be02880811b020d0c017860f0cda021a03ac62f135d014601780750982183c26c924b05be057464a8091085633a40e581511fca1adc211829f11921a4c0288c0918760f8c4dc4091805e0204043c62f0bbe020e3fb8ddc810300bc319805b0bbe37741568081014618cc02d863101062c4c5e040838c66016c317807f012a1f04354843507490206319805b0146170c2da8a8480eb027404f80dd01be35146dd85e31bba169c051402f8c66000c017808100b60c1440c881d102e170c6ee402f805e01d4041808721da21a2043d2c50475020e017817300ea00bc086922280eb00bc08680030b8e052c1d040519b9230240418006805f00bc00186310c5e014403a822b042e26bc013893c810722d43c583f31b3d0206001862f103501d6028802f000618c4317822b0626335c7828cf504b224c2028c0030c2e00bc3cd829d20660c2c8ce86310456057416f861521ce06046958c0918ce342c61d8c95022a01d2017c003005e014414d824f004200dc28286310c66001c1d78d9f181216341f48dac805f0a6c30786150d5e0434010802f011a094c165815d207a221405e40518536000c129809b0c2e34bc3f98bf4800f0204003905f1409001e51288e300a2001c4ce8083140a07dc4454083861e0202028c0070b02020c040890100a20c34502405185920202003c0830b02001c2ef8901010e014420b40878102421c04880071452021c05380af1436020489e84e7010616044808a29010e02c459e853d226e0d02058ca290abe1b1c49940af95ba2b5c1698ad0814f2c440404091800e28a404380810c5e2a8c0488a9905a649cc54f4007810e020458880a7153e14f4040899d1622029c54f80870146)))) (q (q (ReplayFast.packedGroup 6 0x1aa40518a1922da281a024c00d11ed01161fa8006808314ac33b8bd70027004c00d88ec8027028c0098041001a45743e086a90036197c1d2916d00a9010600d800d14e5004e009804b056a0102009c01b134d0036009804f00b63ee4006401380b6012402c8013008a013c00b85c5142a011404a87c10d52004c5098a0716962842027c0130083006c50740098012010446781390082002432f87fb119e16944a189310026251c8ae87c10d5224d48b689408083006c49e4009803624f402d865f0ff624dc4a388cf204e1f043e186a90dfe013c00889350082250c23d8e0b1262247c894878d0a8200241128227127e00ec49c80c30ac6027c937923f0a360f5446d404180b6251c49b90270f723f0c46789310082247a027c8cf0052247a016c02d00d1006e03f80950f761e0c00d804f00e20a1a027c04f0c46204c033404f80fe006c027828700ce04f4033801b009e0a1c04a87bb0f0605e47ec404f809e02543dd878300ce087c2ba8373222a2382038c21f04a9019e03f801b00e6013e00d804f043e0e4404a401b80fe02543e0801b0146019c184806700fe028c00d80651652004c04a80a300361eec3c18d3906e60db410f87970aba16bc47b406780fe02543dd878306da087c3cb80a30036157469c83730b5e238200dc01b0145009e052803a8037266c00989b100da00ec4cd8027012a1eec03387b91f861da400988d31b16370c86783170036459c4d0406d814a234a033c99b004e02543dc8fc30f761e5c3c1801300ca028c2ae8cef043e013c4d886370b6e3f2c6678c39240a0c7420886a509061454773803a805f0b7c5458aec801319d433b86790076019c004829504f607dc070835106a62b9c4be8163037e05f4395400983ee0aec03381f700da352c33c8009037e05f48da817f028e059430c86231af6137c0ed400980ce07dc03680b9057a1884311902d20d601c46a591b505ca15ec004830b19ee276c0428d6a801319dc33a90c9069e00240c4802e80e341ac81686770c3219d4311818b082a0c2c18881170232208c3a1406d8cf22cec94781c080cf19e40fb80af03ee19e433b867501c20d445739053023a02e413a816300e2099403382b9052210541c5912d125e01b464691c280e307dc33c867706a2047413a867501c20d4c3fa8323136600ec30c8623065205c40be8823037e065c94790c90e2a1edc0448acb00e2377c3fb8dc3136e2bfc5d540af84ee0c6c0e04085843e013c4468a7080ab28d44d388ed016a0ab47fd8a72803b008400f802300aa0b7425080848007000c00e40ab800625b2054c0030155029e0018586814b000c939409f80060fda04ec0031cb9026e0018fd2812f000c3b8409180061e8a047c003246d022e0018210810b000c3164083867603441f88a930a721dd203ac0031fdd015601080230ad900fe03a808500aa10bc0418c2d011a00fc04588e0807f197c01f8312811730b444440858096171400384fb0109021e001867c810b000c04286ef010e36447d3408780d2086a042c077000e021428083f4810b004c0418085000e30bc1e08181110d021600380cd0399020e00180770a66187c0d6867c80eb012c008882b0096004403a802900d2001c1dc84fb008a199c3dd89a10f861bfc3e086a90dbe1d642548603136226b423e903b08d217bc2fa83f92332151c2e080ff012d01f602d915d032a198a03ac04b002220ac003807509f201a402280a311e6199c3e086a9015a16dc47b4075800e13ec034865f074a001c02280a3149e11f413940698096197c034805b001602a4469406b91ba236454a88d480d3012c03480e30cbe002c46940698096197c5658a9d11c1012e03f804b141d014600187468097009c025801314e645743dc8fc311da004c53989a70083000c16283790081012e009802714e629bc11981f7054d0106939803a807f004c0bb403b941a012c028913d09ce01ac475800700761ea473491eb16ea0c8c01f8477017e0504534403b808201d40288e6912ea23ac02891eb062239a4025806b000e0dec2518431227a139c03491a10eb21ddc01d847900fa3fdc68e8c0b240e3a5470584cd1ea500ee025806b000e077c0288a6914ca050401d404180960144475806900d6001c73481f706222acc1a991a103be0ab43ae8a690d5205042f9804080eb01d402880691cd20c4468e808f14a901d6025806b000e0dec251843100a223ac8d0875d03ee0c443548353055a01d41d4807d809601ac00384771e9d01d6025805100d201ac00380311a3a090c78282391dfa2eca025c06b00a223ac0348133146601d4154804a80eb297c02888eb00d201ac0a0804b83ee0c448f58551009622bc0d9871e80df16fc003406b80a246d45064069a4520142031c5b70145014650689a500c6299c028802711d60ad4532406394ce01440098a6911d626940518027012a1eec3c18cef05560922028ca5f134a23ac014805114ce004c534915d0f821aa4051916d146501465658a64808f0e040034041957a00c4560403fa36a001c73483110f522df45ba80311a3a2e045bf91b7053229a201dc03112f500be88c8a74805b256483a8399138e02ec4124003800636040be818902e219ec1938dd3192a4ad46eb4003805a000c2ff402d8006357c01f803b005e00b40208c091b92000c9348b450006) (q (ReplayFast.packedGroup 6 0x403c326801c801301840224005807a001400480750a6a0032004c00d014600242608069003219d400d804f002238a489d80648013002401e80270146005c69b80130eca16cc00680330036009401f855f0d8e002a012c01700d2009433683310666080c2638063026901a6269800c80bb017470c4067a036337c006404f809e0e92032c02d010d018e04c838480bb01547af400787f2001a02dc3e5000d01661f4800680ab0fb4003405187e6001a026c47d000d01261dd8006807713d40034039834200ea016c52f007500a6295803a801f125c01d4005800a002602483a4800b003c0028029007500160028051003500162f5800d001211ec218800f005a001402680071c4e004401c8055004e497420887370dea1eb42f7405589d2152a016c0550036003c02c8049001a005c1d2802d007e11ec02d805d24ba104423d81050145017601381db0761016e019901b004e0a642458006805b0e942b1802d0022124480d84c9004e445402d8395064a01ec009402d874a006c23d86770066128c01687090eb2018c02e800709aa0dec22084ad014204bc0fb8d6280c7128c01381db20e500b625180330eee00b402e802703b60aba02ec0cb161d00b63d28777094600b426a809280b707d4449800680b3012401d800f00520e9202ac055074a003c014803b03462f6a02acacb002d013e23d801a8053028c169801b009e00a4006404f800a0b4c00d82ab0019013623c800f06fa36d405140198032195c8f48048809710140628006803b126c00340198092192c335900f0cea350c018804b009a013c00e91c5003219d402a404f809206643258d430a0e02a40278786809b0124325804d201d015604e83ae809f46dc024404b8092192c7f6804a809b1434024404b80924554024864b0cd6403c01880ab0752350c80a801995f2062400c4049802e2b2c01e404188ee001a002c00514e100fe0028a78807b00144d74039800a2232019c00510bd00b60028858804f001452d401b800a28f200bc005142d004e0028a0080230014526400f800a2a1a006c00511e9002e0028944801300145438063074900160028013001600245f68016801700140208013000a002c01e865f001a47ec2d2400d80760024009800b012a1ee47e1800d001e00a400d400f9362071c6c5400b801635fc002400b8092234c0048005007a00345658bed019a071c3de40098026001401f8009007a20240a740098026001486c803e800b00240068013007a001400580110146197c56583a5004e13dc33387bb0f821ee43e187590d523f0c37f802d10c2280c31e8033000e40ec23e905d238206942ab85bb0562073c00791c280672c3c69687eb14b900b62db905d000e2c3c83a80f6804f004c008865f007a2b2c1d2800d000a002c0518dab044a293c03e85b70f8203943548a4120ba064c0034011814600344d880110b6e00146798998802300344d889ad0026002c2b1800500d236fc6d583ef04d24334036915d0f723f0c01d853d164e362a005c00500260034008800b005a009c8b287b913c227947e18a770b6e174c4dd402d801600440948012801700440068005007a004c004800b159600a4479803311e1002e01391650f724084016800b137e08bc4f5402d93ce27a445f89bc804f01a43be802c80230034002803d001200445658027007227a43e289bc807300e44b789ce8073157c8b287b920421f0437387bb0f2e01ac052803b082633646f88315047a2702013c9d313c2272c4f287d3004e2362008c65f22ca1f0435483a50146004451b85ab16ca0a3412640338b562d94501400b8b5626d2002c00d002602543e086a90016001432f83a5014623dc2d585b722da23bc056907511c9001601e830b0009006e04a87c10d52197c1d280a30022013c51f4011996645b48f04005800a0c8400984fb02a6001a002c03316e60034019803d001602543e186ff0f821aa43dd8759002600ec00280110052019402d82ad00aa326c4e2804d0036019a008c03b001a02543dd87690eb2004c4d089b1078e01740084033801a002c01e80130096001402c8038803702543dd8759138a121c3e186ff0f723f0c3b4801b00ca230c29e878d086644fc01940598bbe02543e186ff0052019402d82ad00b2019e51f929903d60d4a02dc0950f821aa465085f1147e16f451b400580260014003800d007602543dd87590026016c2fe8a4f13620c1c0148a3e80b7002c032404b807a003400580130a5e33b40258563002e0014048800700ce016c0324067802600a439f405b802e02543e186ff0f821aa4008847d20ba155c2d981eb1366067a025c04b025e00e42978ced0052004411282270432030c03280950bbe14bc3e186ff0f821aa402c8a3f253232840f582ad0a421a5c1a58425017901660e38f6680ab292c52783eb0bde32cc4b3804f8b5628da025c5df012a1f043548039005207dc0258a4b149e0fac2f78ecf0f79012e04a87c10d521eec3cb87590cbe3f441d280a301f616ac43a8a3e807326c44d689a90b56028a005c03d00262b2c006865f014626c440889a111a60294005803b0fa6267a005c00b12b236fc4e383c70ace3afc01c403d8096197c0068013009e266c0148a19140e284c2a18a090fa600f401d404f809604fc4cd404b801a004c4cd8a1511c200a403b80950f82) (ReplayFast.packedGroup 5 0x1ecc9544083847223ba010c25304a2035c04180211d0d022e007801080b73d0402d8f4280b301347af404b808200ba018c05900d500be017808b1555002e0128f88800339f47af818100023d7c73e817d0076002a000ce7d1ebe05f40008e32805f012c01740058062001204ec2010009026626e8004812b098c0024093846a0012048c4a50009023e62280048117012c545408995f20012042c04b1429020e02586ea81033fb4002407f900a001203ec549000901ee807800480f3193400240778c96001203ac04b141501ce0258ae880e3012c508406d8096283a035c04b143101a60258b0c80cf012c4f6405f8096253a000c005000201e4287840f081a0d7c002804b01021d32000c0011e75003e28780048003017c000825b00c6003c4a3405f9cfa04f402840018002017c032c04b1261017e12e8ef08003001403c81491cfa0ab40008f11000a082c8958577071e017c326808f074e110a02fc0050416017c6f382090ca2023a031d1c500090176286800480774054002400f800a3d7c187800780ba013c031800f0eee1de43bd87590e461aa4002803b033200140258007141e00c450a916b0145001e002864f008e12a4241850709c20ed4003400f800a018c327805d009e00ec2a9853d001e141c26f406380960014031804f0076190c4f68a0b0a82152c24285530b661de439483bd09a20ed417087330ab2160c8258a108077012c274803b1415018e0318f7680bb3d7c0b680631ebe01640ba82a08077017401d4063800a012c33f86991ebd0186025833a80bb066400240598096485a02bd2290009015664f800480a7141c002405180962382027ca090097117c002404580920ef201fc915000900f602388b0806718fc3208a5480530f6c0374027809a14e4322804912520ef200ec01d1c46016c71540259f2a0164719401d80a201547c2401b80ba3d5a00bcd1d0009004e7078eed04ba3cb2006cf1100aa3c32004c0050ce60494006801300110036002900f001219340338a8f001a002a009c005201e193403385f7081a11bc71d400da546012a004c0050ce6403c30e853311a60014004800d005214c4033913d1752004c00d8467002d006e0028679227a37d4116808b0f42082c106864b0c9a006c13e84c309b2371c0b0878f0105006e5c788711131005e0028067001a14c425a8ba90026006c5c7887101aa036400b818c803700140068ba90a62019c25a8013227a03cc140818d0986136400bc1611d4a152471d4013800a019c0e88125001500463398004801b001425d80670ce6403c326886d02fa0072004c39d001a12ec0298008801b015c033800b800a))) (q (ReplayFast.packedGroup 4 0x1740048c3500f5006e2e180a2801f06240074017830e003a00ac175001d004e007818700f9002e204800a8023024c4e3809880170074005400f811e004402980130022003c00b80150036004c0b98010802b0f741ef803501d20582009c0170022003c00f80150042004c0118005102a204c04383a91146384401481bb0bc2391a014ce11102a17840c580971c8d008e00f80210026001401183d70022001404a8011005201ba011c01f0042004c0028023255100a602983dc8047094c12880eb006e1e8401440139ebe00bc78280910a7e37dc6f380591286012c0094021802a007c40a809a803f004402e8015001e014c0bf8185003e00146a580d307523d7c00c80410066023401183dd00c20082019cf5f0082036482a83df0041007e6a5801f01ae094c7af8f0501a600be020805912862dac11c8aa6803f352c0de929d011a008c1ee801f01d20274623803901a63d7c17d86e30041007e046801f1a96040a010c02f00b50056008805d002a00144798f5f0116013200ac0170116015400a88cf004200fc473801109ce00f401988ed008e12b43ab876111d200442738541008a01c201eca7b14ba29cc11c86470092317c368857c8043004427389f313f600f44fc40158116005c0978021119e3c14008808313e627e402380151ea2) (q (ReplayFast.packedGroup 3 0x1a001c06b0003018c03f803b0006000404284e7009a002403a804f00da14e4023901e80030004005802311e5002e0008003007601d4039821b0a72002c55f8068801701fc007803b00ae19d403b8373003e002a000c0030042009c004807f002e003c00a803b00ae01340008eab1c663b7408a80f9002238cc03f84e700ae02240488025001a407c29d8539008608dc52a402780120084001803b00fe139c02b8075004e004402f40238cea026a010c009009d000e02886750136002403f8017001e015c03b802100160144016818f0005008601d80570cea01dc00fc08919fa029a00ec075009e011c3418ff88013) (ReplayFast.packedGroup 2 0x300320002001c06b000a01b4003807100d6000c004807900fa020427380530039001e03680650036015c0338bcf0f261ab41174005800a000e042800300ae000403280310016001c038400b8056019a003c0130012015c000803100c2000c76b8f7d0a9e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35668 : (runProg 6 (evenMask 217) (s35668,get4 s35668 0) p35668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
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
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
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
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h48 h52 h64 h76 h84 h90 h93 h104 h111 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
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
  have u94 := (R u30 Z1500 30)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u32 := (R u62 (R u30 (R u29 Z1504 29) 30) 62)
  have u26 := (R u62 (R u30 (R u29 Z1507 29) 30) 62)
  have u22 := (R u62 (R u30 (R u29 Z1509 29) 30) 62)
  have u14 := (R u62 (R u30 (R u29 Z1510 29) 30) 62)
  have good : Claims4 f s35668 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4154 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R (R Z5325 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1853,Z6014,Z1853,Z1853⟩,⟨(R u57 Z2939 57),(R (R Z6804 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z164,(R Z4427 u32 32),Z164,Z164⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R Z5414 u26 26) u90 90) u117 117),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2053,(R Z6194 u28 28),Z2053,Z2053⟩,⟨Z3231,(R (R Z7168 u52 52) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4981 u14 14) u32 32),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1389,(R Z5627 u32 32),Z1389,Z1389⟩,⟨(R u76 Z2272 76),Z6380,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3505,(R Z7593 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z588 76),(R Z5169 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1726,Z5765,Z1726,Z1726⟩,⟨Z2613,(R (R (R Z6562 u28 28) u52 52) u116 116),Z2613,Z2613⟩,⟨Z3775,(R Z7798 u104 104),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4255 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z868,(R (R Z5355 u26 26) u90 90),Z868,Z868⟩,⟨Z1899,Z6050,Z1899,Z1899⟩,⟨(R u121 Z2958 121),Z6859,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z247,Z4548,Z247,Z247⟩,⟨(R u71 Z1167 71),Z5448,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2131,Z6242,Z2131,Z2131⟩,⟨Z3324,(R (R Z7263 u52 52) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5063 u22 22) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u29 Z1473 29) u61 61),Z5666,(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨(R Z2342 u111 111),(R Z6430 u104 104),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3613,(R (R Z7671 u52 52) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z629,(R (R (R Z5198 u22 22) u26 26) u90 90),Z629,Z629⟩,⟨Z1755,Z5806,Z1755,Z1755⟩,⟨(R Z2663 u116 116),Z6628,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3824,(R (R Z7838 u52 52) u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4283 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z941,(R (R Z5373 u26 26) u90 90),Z941,Z941⟩,⟨(R (R Z1950 u46 46) u54 54),Z6104,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3030 57),(R (R Z6930 u52 52) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4648,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1217,Z5485,Z1217,Z1217⟩,⟨Z2189,Z6294,Z2189,Z2189⟩,⟨Z3375,(R (R Z7393 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z484,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z484,Z484⟩,⟨(R Z1605 u93 93),Z5685,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u48 Z2407 48),Z6480,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3665,(R Z7733 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R Z702 u94 94),(R Z5221 u22 22),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1788,Z5854,Z1788,Z1788⟩,⟨Z2834,(R Z6674 u104 104),Z2834,Z2834⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4309 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5392 u26 26) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1992 7),Z6148,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7066 u52 52) u116 116),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R (R Z4939 u14 14) u26 26) u32 32) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1353,(R Z5596 u32 32),Z1353,Z1353⟩,⟨Z2239,Z6334,Z2239,Z2239⟩,⟨Z3427,(R (R Z7484 u52 52) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z545,(R (R Z5144 u84 84) u117 117),Z545,Z545⟩,⟨(R u65 Z1692 65),Z5708,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2522 57),(R (R Z6528 u52 52) u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3716,(R (R Z7763 u28 28) u111 111),Z3716,Z3716⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5303 u22 22) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1817,Z5972,Z1817,Z1817⟩,⟨(R Z2873 u117 117),Z6724,(R Z2873 u117 117),(R Z2873 u117 117)⟩,(R (R (R Z4059 u14 14) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4172 u84 84),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z827 1),(R (R (R Z5342 u26 26) u32 32) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z6022 u52 52) u116 116),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u57 Z2946 57),(R (R Z6816 u52 52) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z182 76),(R Z4464 u32 32),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u7 Z1137 7),(R Z5431 u32 32),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),Z6212,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3255,(R (R Z7186 u52 52) u116 116),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z363 71),(R Z5021 u14 14),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1393,(R Z5631 u32 32),Z1393,Z1393⟩,⟨Z2282,(R Z6392 u111 111),Z2282,Z2282⟩,⟨Z3522,Z7614,Z3522,Z3522⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5179 u84 84) u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1735,Z5782,Z1735,Z1735⟩,⟨(R Z2635 u52 52),Z6576,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3782,(R (R (R Z7810 u52 52) u104 104) u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4264 u26 26) u32 32) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5360 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),Z6060,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2962 121),(R Z6866 u111 111),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z4570,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u71 Z1174 71),Z5462,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6254 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3335,(R (R Z7281 u52 52) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5069 u22 22) u84 84) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1578 u32 32),Z5670,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R Z2347 u111 111),(R Z6440 u111 111),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3641,(R (R Z7683 u52 52) u116 116),Z3641,Z3641⟩⟩,⟨⟨(R Z649 u93 93),(R (R (R Z5203 u22 22) u26 26) u90 90),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1759,Z5814,Z1759,Z1759⟩,⟨(R (R Z2740 u54 54) u61 61),Z6638,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3829,(R (R (R (R Z7846 u52 52) u104 104) u111 111) u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4292 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z958,(R (R (R Z5378 u26 26) u90 90) u117 117),Z958,Z958⟩,⟨Z1968,Z6112,Z1968,Z1968⟩,⟨(R u57 Z3034 57),(R Z6995 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4707,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1228,Z5501,Z1228,Z1228⟩,⟨Z2200,Z6302,Z2200,Z2200⟩,⟨Z3382,(R Z7446 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z512,(R (R Z5089 u32 32) u84 84),Z512,Z512⟩,⟨Z1649,Z5695,Z1649,Z1649⟩,⟨Z2427,Z6492,Z2427,Z2427⟩,⟨Z3672,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3672,Z3672⟩⟩,⟨⟨(R u7 Z707 7),(R Z5252 u22 22),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1793,Z5868,Z1793,Z1793⟩,⟨Z2840,(R (R (R Z6682 u52 52) u104 104) u116 116),Z2840,Z2840⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4319 u32 32),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z5396 u26 26) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1997 7),(R (R Z6164 u52 52) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3107,(R Z7130 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4943 u14 14) u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1364 u28 28),(R Z5605 u32 32),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u48 Z2243 48),(R (R Z6342 u52 52) u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3443,Z7518,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z576 76),(R Z5149 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u65 Z1700 65),Z5731,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),(R Z6538 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3735,(R (R Z7774 u52 52) u116 116),Z3735,Z3735⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z5309 u22 22) u117 117),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1822,Z5984,Z1822,Z1822⟩,⟨(R Z2877 u117 117),(R Z6743 u104 104),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R Z4080 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4192 u22 22) u26 26) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),(R (R (R Z5347 u26 26) u32 32) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,Z6032,Z1871,Z1871⟩,⟨(R u121 Z2950 121),(R Z6840 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4474,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5435 u32 32),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),Z6220,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3261 u111 111) u128 128),(R (R Z7246 u52 52) u116 116),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨(R Z386 u104 104),(R Z5034 u14 14),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u76 Z1439 76),(R (R Z5649 u32 32) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2289 u112 112),Z6404,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3548,(R (R (R Z7625 u52 52) u104 104) u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5188 u84 84) u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1743,Z5787,Z1743,Z1743⟩,⟨Z2652,Z6588,Z2652,Z2652⟩,⟨Z3789,(R (R Z7821 u52 52) u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4274 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R (R Z5364 u26 26) u90 90),Z917,Z917⟩,⟨Z1924,Z6080,Z1924,Z1924⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6875 u104 104) u111 111),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z289,Z4602,Z289,Z289⟩,⟨Z1201,Z5472,Z1201,Z1201⟩,⟨Z2173,Z6268,Z2173,Z2173⟩,⟨Z3351,(R (R (R Z7290 u52 52) u111 111) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z461 u12 12) u14 14) u26 26),(R (R (R (R Z5075 u26 26) u32 32) u84 84) u90 90),(R (R (R Z461 u12 12) u14 14) u26 26),(R (R (R Z461 u12 12) u14 14) u26 26)⟩,⟨Z1588,(R Z5676 u117 117),Z1588,Z1588⟩,⟨(R u126 Z2391 126),Z6452,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3647,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3647,Z3647⟩⟩,⟨⟨Z680,(R (R (R Z5207 u22 22) u26 26) u90 90),Z680,Z680⟩,⟨Z1763,(R Z5828 u117 117),Z1763,Z1763⟩,⟨(R Z2745 u61 61),Z6652,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3835,(R (R (R Z7852 u52 52) u111 111) u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4298 u26 26) u90 90) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),(R (R Z5382 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1975 u118 118),Z6120,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3048 121),(R (R Z7007 u52 52) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4909 u14 14) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1233 u84 84),(R Z5587 u32 32),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2212,(R Z6312 u28 28),Z2212,Z2212⟩,⟨Z3388,(R Z7456 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z5123 u32 32) u84 84) u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5700,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u48 Z2472 48),Z6508,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3690,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3690,Z3690⟩⟩,⟨⟨(R u7 Z716 7),(R Z5268 u22 22),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1799,Z5954,Z1799,Z1799⟩,⟨Z2856,(R Z6692 u111 111),Z2856,Z2856⟩,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4350,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,(R (R Z5406 u26 26) u90 90),Z1103,Z1103⟩,⟨(R (R Z2024 u104 104) u111 111),Z6174,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R Z3121 u116 116),(R (R Z7150 u52 52) u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R (R Z4948 u14 14) u26 26) u90 90) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1372,(R Z5611 u32 32),Z1372,Z1372⟩,⟨(R u48 Z2248 48),Z6356,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3470,(R (R (R Z7559 u52 52) u104 104) u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z580 76),(R Z5154 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1706,Z5750,Z1706,Z1706⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6546 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3754,(R (R Z7785 u52 52) u116 116),Z3754,Z3754⟩⟩,⟨⟨Z787,(R (R Z5316 u26 26) u90 90),Z787,Z787⟩,⟨Z1829,(R Z5992 u28 28),Z1829,Z1829⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6761 u111 111),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4102 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4240 u22 22) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5351 u26 26) u32 32) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,Z6042,Z1893,Z1893⟩,⟨(R u121 Z2954 121),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4494,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),Z5443,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2123 121),Z6232,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3320,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5051 u14 14) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 (R u29 Z1453 29) 30),Z5655,(R u30 (R u29 Z1453 29) 30),(R u30 (R u29 Z1453 29) 30)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6416,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3579,(R Z7631 u111 111),Z3579,Z3579⟩⟩,⟨⟨(R u29 Z615 29),(R (R (R Z5193 u22 22) u26 26) u90 90),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1750,(R Z5792 u117 117),Z1750,Z1750⟩,⟨Z2659,Z6600,Z2659,Z2659⟩,⟨Z3805,(R (R Z7828 u52 52) u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4279 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,(R (R (R Z5369 u26 26) u90 90) u117 117),Z926,Z926⟩,⟨Z1937,(R Z6092 u111 111),Z1937,Z1937⟩,⟨(R u57 Z3020 57),(R (R (R Z6881 u52 52) u111 111) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z293,Z4631,Z293,Z293⟩,⟨(R Z1207 u32 32),Z5479,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2185,Z6280,Z2185,Z2185⟩,⟨Z3357,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z473,(R (R (R Z5079 u26 26) u84 84) u90 90),Z473,Z473⟩,⟨(R Z1600 u93 93),Z5681,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u48 Z2402 48),Z6468,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3656,(R (R Z7721 u52 52) u116 116),Z3656,Z3656⟩⟩,⟨⟨Z693,(R Z5214 u22 22),Z693,Z693⟩,⟨Z1770,(R Z5832 u117 117),Z1770,Z1770⟩,⟨Z2828,(R Z6664 u111 111),Z2828,Z2828⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4305 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z973,(R (R Z5387 u26 26) u90 90),Z973,Z973⟩,⟨(R u7 Z1984 7),(R Z6130 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3058 121),(R (R Z7032 u52 52) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4932 u14 14) u22 22),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),(R Z5592 u32 32),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2235,Z6324,Z2235,Z2235⟩,⟨Z3415,(R (R Z7472 u52 52) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z523 76),(R Z5128 u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u1 Z1666 1),(R Z5704 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z6518,Z2507,Z2507⟩,⟨Z3708,(R (R Z7754 u28 28) u104 104),Z3708,Z3708⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5288 u22 22) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1813,Z5962,Z1813,Z1813⟩,⟨Z2860,(R (R (R Z6704 u52 52) u111 111) u116 116),Z2860,Z2860⟩,(R (R Z3911 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,(R Z4421 u32 32),Z141,Z141⟩,⟨(R Z1123 u94 94),(R (R Z5410 u26 26) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2042,Z6182,Z2042,Z2042⟩,⟨(R u126 Z3198 126),(R (R Z7156 u52 52) u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4955 u14 14),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1378,(R Z5619 u32 32),Z1378,Z1378⟩,⟨Z2256,Z6368,Z2256,Z2256⟩,⟨Z3498,(R (R Z7566 u52 52) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z584 76),(R Z5163 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1720,Z5758,Z1720,Z1720⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6554 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3760,(R Z7791 u111 111),Z3760,Z3760⟩⟩,⟨⟨Z798,(R (R Z5321 u26 26) u90 90),Z798,Z798⟩,⟨(R Z1839 u52 52),Z6004,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6786,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4166 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R (R Z5326 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1859,Z6016,Z1859,Z1859⟩,⟨(R u57 Z2940 57),(R Z6813 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z165 u12 12),(R Z4432 u32 32),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1129,(R (R Z5415 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2083,(R Z6196 u28 28),Z2083,Z2083⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7172 u52 52) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4983 u14 14) u32 32),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1390,(R (R Z5628 u32 32) u117 117),Z1390,Z1390⟩,⟨Z2276,(R Z6382 u104 104),Z2276,Z2276⟩,⟨Z3512,(R (R Z7594 u28 28) u111 111),Z3512,Z3512⟩⟩,⟨⟨(R u76 Z589 76),(R Z5170 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1729,Z5778,Z1729,Z1729⟩,⟨Z2625,(R (R (R Z6564 u28 28) u52 52) u116 116),Z2625,Z2625⟩,⟨Z3776,Z7799,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4256 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z5357 u26 26) u90 90),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1902,Z6052,Z1902,Z1902⟩,⟨(R u121 Z2959 121),(R (R Z6861 u52 52) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4554,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u71 Z1169 71),(R Z5450 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2136,Z6244,Z2136,Z2136⟩,⟨Z3326,(R (R Z7270 u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5065 u22 22) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,Z5667,Z1553,Z1553⟩,⟨(R Z2344 u111 111),(R Z6432 u104 104),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3633,Z7674,Z3633,Z3633⟩⟩,⟨⟨Z632,(R (R (R Z5199 u22 22) u26 26) u90 90),Z632,Z632⟩,⟨Z1756,Z5809,Z1756,Z1756⟩,⟨(R Z2664 u116 116),Z6632,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3826,(R (R (R Z7840 u52 52) u111 111) u116 116),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4284 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z942,(R (R Z5374 u26 26) u90 90),Z942,Z942⟩,⟨Z1955,Z6106,Z1955,Z1955⟩,⟨(R u57 Z3031 57),(R (R Z6944 u52 52) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4696 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1222,Z5486,Z1222,Z1222⟩,⟨Z2194,Z6296,Z2194,Z2194⟩,⟨Z3376,(R (R Z7409 u52 52) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5085 u26 26) u84 84) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1637,Z5686,Z1637,Z1637⟩,⟨(R u48 Z2408 48),(R Z6484 u111 111),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3666,(R Z7734 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5237 u22 22) u32 32),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1790,Z5856,Z1790,Z1790⟩,⟨Z2836,(R Z6676 u104 104),Z2836,Z2836⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4310 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,(R (R (R Z5393 u26 26) u90 90) u117 117),Z1023,Z1023⟩,⟨(R u7 Z1993 7),(R Z6150 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7080 u52 52) u116 116),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4940 u14 14) u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1358,(R Z5597 u32 32),Z1358,Z1358⟩,⟨(R Z2240 u111 111),Z6336,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3428,(R (R (R Z7486 u52 52) u111 111) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z573 76),(R Z5145 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u65 Z1694 65),(R Z5713 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),Z6532,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3719,(R (R (R Z7764 u28 28) u52 52) u116 116),Z3719,Z3719⟩⟩,⟨⟨(R u71 Z742 71),(R Z5304 u22 22),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1818,Z5974,Z1818,Z1818⟩,⟨(R Z2874 u117 117),(R Z6726 u104 104),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R (R (R Z4060 u14 14) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4176 u84 84) u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z840 65),(R (R (R Z5343 u26 26) u32 32) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1868 u116 116),(R (R Z6024 u52 52) u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z2947 57),Z6835,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z185 76),(R Z4466 u32 32),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u7 Z1139 7),(R Z5432 u32 32),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2099 57),(R Z6214 u104 104),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R Z7200 u52 52) u116 116),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),(R Z5028 u14 14),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u76 Z1426 76),(R Z5646 u32 32),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2283 76),(R (R Z6394 u52 52) u116 116),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3545,(R Z7615 u111 111),Z3545,Z3545⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5183 u84 84) u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1739,(R Z5783 u117 117),Z1739,Z1739⟩,⟨(R Z2637 u52 52),Z6580,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3784,(R (R Z7813 u52 52) u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4266 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5361 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),(R Z6062 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2963 121),(R (R Z6867 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z285,Z4582,Z285,Z285⟩,⟨(R u71 Z1175 71),Z5463,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6256 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3337,(R (R (R Z7285 u52 52) u104 104) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5070 u22 22) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1584,Z5671,Z1584,Z1584⟩,⟨(R u126 Z2380 126),(R (R Z6442 u52 52) u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3642,(R (R (R Z7685 u52 52) u111 111) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R (R Z5204 u22 22) u26 26) u90 90) u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1760,Z5815,Z1760,Z1760⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6644 u111 111),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3830,(R (R (R Z7848 u52 52) u104 104) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4294 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z961,(R (R Z5379 u26 26) u90 90),Z961,Z961⟩,⟨(R (R Z1971 u104 104) u118 118),Z6114,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z3045 121),(R (R Z6996 u28 28) u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4716 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1229 u84 84),Z5502,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2204,Z6304,Z2204,Z2204⟩,⟨Z3384,(R Z7449 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z514 u12 12),(R Z5094 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1653 u94 94),Z5696,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u48 Z2459 48),(R Z6496 u28 28),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3675,(R Z7741 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u7 Z710 7),(R Z5263 u22 22),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1794,(R Z5869 u117 117),Z1794,Z1794⟩,⟨Z2842,(R (R (R Z6684 u52 52) u104 104) u116 116),Z2842,Z2842⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4322,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5403 u26 26) u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2016 71),Z6168,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z7132 u28 28) u104 104),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4944 u14 14) u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1365 u28 28),(R Z5606 u32 32),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2244,(R (R Z6344 u52 52) u116 116),Z2244,Z2244⟩,⟨Z3445,(R (R Z7520 u52 52) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z577 76),(R Z5151 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u65 Z1701 65),Z5744,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),(R Z6540 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3737,Z7778,Z3737,Z3737⟩⟩,⟨⟨Z758,(R Z5311 u22 22),Z758,Z758⟩,⟨Z1823,Z5986,Z1823,Z1823⟩,⟨Z2878,Z6744,Z2878,Z2878⟩,(R Z4082 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4221 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R (R (R (R Z5348 u26 26) u32 32) u90 90) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1879,Z6034,Z1879,Z1879⟩,⟨(R u121 Z2951 121),(R Z6841 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4475,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5438 u32 32),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),(R Z6224 u111 111),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3317,(R Z7251 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z387,(R Z5035 u14 14),Z387,Z387⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5650 u32 32),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2295,Z6408,Z2295,Z2295⟩,⟨Z3550,(R Z7627 u111 111),Z3550,Z3550⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z5189 u84 84) u117 117),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1744,Z5788,Z1744,Z1744⟩,⟨Z2655,(R Z6592 u111 111),Z2655,Z2655⟩,⟨Z3792,(R Z7823 u104 104),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4275 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z919,(R (R Z5365 u26 26) u90 90),Z919,Z919⟩,⟨Z1925,(R Z6082 u104 104),Z1925,Z1925⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R (R Z6876 u52 52) u104 104) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z290,Z4603,Z290,Z290⟩,⟨(R (R Z1203 u22 22) u32 32),Z5473,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2177,Z6272,Z2177,Z2177⟩,⟨Z3352,(R (R Z7292 u52 52) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R (R (R Z5076 u26 26) u84 84) u90 90),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1589,Z5677,Z1589,Z1589⟩,⟨(R u126 Z2393 126),(R Z6456 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3649,(R (R Z7703 u52 52) u116 116),Z3649,Z3649⟩⟩,⟨⟨Z683,(R Z5210 u22 22),Z683,Z683⟩,⟨Z1764,Z5829,Z1764,Z1764⟩,⟨Z2825,(R Z6656 u104 104),Z2825,Z2825⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4299 u26 26) u90 90) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z968 u84 84),(R (R Z5384 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6122,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z3055 121),(R (R Z7020 u52 52) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R (R Z4921 u14 14) u22 22) u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1234 u84 84),(R Z5588 u32 32),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2213,Z6314,Z2213,Z2213⟩,⟨Z3390,Z7457,Z3390,Z3390⟩⟩,⟨⟨Z519,(R (R Z5124 u32 32) u84 84),Z519,Z519⟩,⟨(R (R Z1658 u94 94) u128 128),Z5701,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z6512,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3691,(R (R Z7749 u28 28) u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z719 7),(R Z5272 u22 22),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1802,Z5956,Z1802,Z1802⟩,⟨Z2857,(R (R Z6694 u52 52) u116 116),Z2857,Z2857⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4356 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,(R (R Z5407 u26 26) u90 90),Z1105,Z1105⟩,⟨Z2036,Z6176,Z2036,Z2036⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7153 u104 104),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4949 u14 14) u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1373,(R Z5612 u32 32),Z1373,Z1373⟩,⟨Z2250,Z6360,Z2250,Z2250⟩,⟨Z3471,(R Z7561 u111 111),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z581 76),(R Z5155 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1712,Z5752,Z1712,Z1712⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6548 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3756,(R Z7787 u104 104),Z3756,Z3756⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5317 u26 26) u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1831,Z5996,Z1831,Z1831⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z6762 u52 52) u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R (R Z4121 u22 22) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4248 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R (R Z5352 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1894,Z6044,Z1894,Z1894⟩,⟨(R u121 Z2955 121),(R (R Z6854 u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4506,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),Z5444,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2125 121),Z6234,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3321,Z7258,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5053 u14 14) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u30 (R u29 Z1455 29) 30),Z5661,(R u30 (R u29 Z1455 29) 30),(R u30 (R u29 Z1455 29) 30)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6418,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3591,(R (R Z7632 u52 52) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u29 Z618 29),(R (R (R (R Z5195 u22 22) u26 26) u32 32) u90 90),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1752,Z5793,Z1752,Z1752⟩,⟨(R Z2660 u116 116),(R Z6610 u104 104),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3806,(R (R (R Z7830 u52 52) u111 111) u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4280 u26 26) u90 90),Z35,Z35⟩,⟨Z928,(R (R Z5370 u26 26) u90 90),Z928,Z928⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z6094 u52 52) u116 116),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z3021 57),(R (R Z6883 u52 52) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z294,Z4640,Z294,Z294⟩,⟨(R (R Z1208 u22 22) u32 32),Z5480,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2186,(R Z6284 u111 111),Z2186,Z2186⟩,⟨Z3359,(R Z7367 u111 111),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1601 u93 93),Z5682,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u48 Z2403 48),Z6472,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3658,(R (R (R Z7725 u52 52) u104 104) u116 116),Z3658,Z3658⟩⟩,⟨⟨Z696,(R Z5217 u22 22),Z696,Z696⟩,⟨Z1773,(R Z5834 u117 117),Z1773,Z1773⟩,⟨Z2829,(R (R Z6666 u52 52) u116 116),Z2829,Z2829⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4306 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z976,(R (R Z5388 u26 26) u90 90),Z976,Z976⟩,⟨(R u7 Z1986 7),Z6134,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3059 121),(R (R Z7036 u52 52) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4935 u14 14) u22 22),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),(R Z5593 u32 32),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2236 u111 111),Z6328,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3422,(R (R Z7477 u52 52) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z525 76),(R Z5132 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u1 Z1672 1),Z5705,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),Z6520,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3710,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u7 Z725 7),(R Z5289 u22 22),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1814,Z5964,Z1814,Z1814⟩,⟨Z2868,(R Z6708 u111 111),Z2868,Z2868⟩,(R (R Z4056 u14 14) u22 22)⟩⟩,⟨⟨⟨Z157,(R Z4422 u32 32),Z157,Z157⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5411 u26 26) u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u48 Z2044 48),Z6184,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u126 Z3205 126),(R Z7163 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4961 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1381,(R Z5623 u32 32),Z1381,Z1381⟩,⟨(R u48 Z2259 48),Z6370,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3500,Z7584,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z585 76),(R Z5166 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1723,Z5759,Z1723,Z1723⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6556 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3761,(R (R Z7792 u52 52) u116 116),Z3761,Z3761⟩⟩,⟨⟨(R u76 Z801 76),(R (R Z5322 u26 26) u90 90),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1844 u52 52),Z6008,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z6788 u104 104),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,(R (R (R Z4128 u26 26) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4170 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R (R (R Z5340 u26 26) u32 32) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6018 u111 111),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u57 Z2941 57),Z6814,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z166 u12 12),(R Z4434 u32 32),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1132 7),(R (R Z5416 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),Z6200,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7179,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4987 u14 14) u32 32) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1391,(R Z5629 u32 32),Z1391,Z1391⟩,⟨(R u76 Z2277 76),Z6386,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3517,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z590 76),(R Z5171 u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1731,(R Z5779 u117 117),Z1731,Z1731⟩,⟨Z2632,(R Z6568 u28 28),Z2632,Z2632⟩,⟨Z3778,(R (R Z7801 u52 52) u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4262 u26 26) u32 32) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z897,(R (R Z5358 u26 26) u90 90),Z897,Z897⟩,⟨Z1908,Z6056,Z1908,Z1908⟩,⟨(R u121 Z2960 121),(R Z6864 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z269 u14 14),Z4555,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1171 71),Z5452,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2138,Z6248,Z2138,Z2138⟩,⟨Z3327,(R Z7275 u111 111),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5067 u22 22) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u29 Z1566 29),(R Z5668 u117 117),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2345 u111 111),Z6434,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3635,(R (R Z7676 u52 52) u116 116),Z3635,Z3635⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5200 u22 22) u26 26) u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1757,Z5810,Z1757,Z1757⟩,⟨Z2665,(R Z6634 u104 104),Z2665,Z2665⟩,⟨Z3827,(R (R Z7842 u52 52) u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4289 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z943,(R (R Z5376 u26 26) u90 90),Z943,Z943⟩,⟨Z1957,Z6108,Z1957,Z1957⟩,⟨(R u57 Z3032 57),(R (R Z6969 u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4700,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1223,Z5487,Z1223,Z1223⟩,⟨Z2196,Z6298,Z2196,Z2196⟩,⟨Z3378,(R (R Z7421 u52 52) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z493,(R (R (R Z5086 u26 26) u84 84) u90 90),Z493,Z493⟩,⟨Z1638,Z5693,Z1638,Z1638⟩,⟨(R u48 Z2409 48),(R (R Z6486 u52 52) u116 116),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3670,(R Z7735 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z5243 u22 22) u32 32) u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1791,(R Z5864 u117 117),Z1791,Z1791⟩,⟨Z2837,(R (R Z6678 u104 104) u111 111),Z2837,Z2837⟩,Z3864⟩⟩,⟨⟨⟨Z87,(R (R Z4311 u26 26) u90 90),Z87,Z87⟩,⟨(R u29 Z1038 29),(R (R Z5394 u26 26) u90 90),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u7 Z1995 7),(R Z6152 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7116 u52 52) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4941 u14 14) u26 26) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1362 u28 28),(R Z5599 u32 32),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2241 u111 111),(R Z6338 u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3430,Z7497,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z574 76),(R Z5146 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1695 65),Z5714,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),(R Z6534 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3722,(R (R (R (R Z7766 u28 28) u52 52) u111 111) u116 116),Z3722,Z3722⟩⟩,⟨⟨(R u71 Z745 71),(R Z5306 u22 22),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1819,Z5976,Z1819,Z1819⟩,⟨(R Z2875 u117 117),(R Z6738 u28 28),(R Z2875 u117 117),(R Z2875 u117 117)⟩,(R Z4064 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4180 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5344 u26 26) u32 32) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6028,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6837 u52 52) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4467 u32 32),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1141 7),(R Z5433 u32 32),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2102 57),(R Z6216 u104 104),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3259 u128 128),(R (R Z7225 u52 52) u116 116),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5032 u14 14) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1427,(R (R Z5647 u32 32) u117 117),Z1427,Z1427⟩,⟨(R u76 Z2284 76),(R (R Z6396 u52 52) u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3546,(R (R Z7616 u52 52) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u76 Z594 76),(R Z5186 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1740,(R Z5785 u117 117),Z1740,Z1740⟩,⟨(R Z2638 u52 52),(R Z6584 u104 104),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3786,(R (R (R Z7815 u52 52) u111 111) u116 116),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4267 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5362 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1922 u117 117),Z6068,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2964 121),(R Z6869 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z287,Z4586,Z287,Z287⟩,⟨Z1182,Z5464,Z1182,Z1182⟩,⟨(R (R Z2162 u46 46) u58 58),Z6260,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3339,(R Z7287 u111 111),Z3339,Z3339⟩⟩,⟨⟨Z436,(R (R Z5071 u22 22) u84 84),Z436,Z436⟩,⟨Z1585,Z5672,Z1585,Z1585⟩,⟨(R u126 Z2382 126),(R (R Z6444 u52 52) u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3644,(R Z7688 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5205 u22 22) u26 26) u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1761,Z5816,Z1761,Z1761⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6646 u52 52) u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3831,(R (R (R Z7849 u52 52) u111 111) u116 116),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4295 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z964 u84 84),(R (R Z5380 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6116,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z3046 121),(R Z6997 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4730,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1230 u84 84),Z5507,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2207,Z6308,Z2207,Z2207⟩,⟨Z3385,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z5118 u32 32) u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5698 u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u48 Z2461 48),Z6500,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3677,(R Z7742 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5264 u22 22) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1796,(R Z5871 u117 117),Z1796,Z1796⟩,⟨Z2849,(R Z6688 u104 104),Z2849,Z2849⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4330,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5404 u26 26) u90 90) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2019 71),Z6170,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R (R Z7135 u28 28) u52 52) u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4946 u14 14) u26 26) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1366 u28 28),(R Z5607 u32 32),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2245,Z6348,Z2245,Z2245⟩,⟨Z3446,(R Z7522 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u76 Z578 76),(R Z5152 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u65 Z1703 65),Z5746,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2556 u117 117),(R Z6542 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3738,(R Z7779 u111 111),Z3738,Z3738⟩⟩,⟨⟨(R (R (R Z779 u12 12) u14 14) u32 32),(R (R (R Z5314 u26 26) u32 32) u90 90),(R (R (R Z779 u12 12) u14 14) u32 32),(R (R (R Z779 u12 12) u14 14) u32 32)⟩,⟨Z1825,Z5988,Z1825,Z1825⟩,⟨Z2888,(R (R Z6746 u52 52) u116 116),Z2888,Z2888⟩,(R Z4086 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4224 u22 22),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5349 u26 26) u32 32) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1885,Z6036,Z1885,Z1885⟩,⟨(R u121 Z2952 121),(R (R Z6843 u28 28) u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4476,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5441 u32 32),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),(R (R Z6226 u52 52) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,(R (R Z7252 u28 28) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5047 u14 14) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u30 (R u29 Z1449 29) 30),(R Z5651 u32 32),(R u30 (R u29 Z1449 29) 30),(R u30 (R u29 Z1449 29) 30)⟩,⟨Z2306,(R Z6410 u28 28),Z2306,Z2306⟩,⟨Z3572,(R (R Z7628 u52 52) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u76 Z598 76),(R Z5190 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1746,Z5790,Z1746,Z1746⟩,⟨Z2657,(R (R Z6594 u52 52) u116 116),Z2657,Z2657⟩,⟨Z3801,(R (R (R Z7825 u52 52) u104 104) u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4276 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z922,(R (R Z5367 u26 26) u90 90),Z922,Z922⟩,⟨Z1928,(R Z6084 u104 104),Z1928,Z1928⟩,⟨Z3018,(R Z6878 u111 111),Z3018,Z3018⟩⟩,⟨⟨Z291,Z4614,Z291,Z291⟩,⟨(R Z1205 u22 22),Z5475,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2180,(R Z6276 u104 104),Z2180,Z2180⟩,⟨Z3353,(R (R Z7341 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1597,Z5678,Z1597,Z1597⟩,⟨(R u126 Z2394 126),Z6460,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3651,(R (R Z7716 u52 52) u116 116),Z3651,Z3651⟩⟩,⟨⟨Z687,(R Z5211 u22 22),Z687,Z687⟩,⟨Z1765,Z5830,Z1765,Z1765⟩,⟨Z2826,Z6658,Z2826,Z2826⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4300 u26 26) u90 90) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,(R (R Z5385 u26 26) u90 90),Z969,Z969⟩,⟨Z1977,Z6124,Z1977,Z1977⟩,⟨(R u121 Z3056 121),(R (R (R Z7029 u52 52) u104 104) u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4922 u14 14) u22 22),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5589 u32 32),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2223,Z6316,Z2223,Z2223⟩,⟨Z3412,(R Z7458 u111 111),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z5126 u32 32) u84 84),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1659,(R Z5702 u117 117),Z1659,Z1659⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),(R Z6514 u104 104),(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3696,(R (R Z7751 u28 28) u111 111),Z3696,Z3696⟩⟩,⟨⟨(R u7 Z720 7),(R Z5276 u22 22),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1805,Z5958,Z1805,Z1805⟩,⟨Z2858,(R (R Z6696 u52 52) u116 116),Z2858,Z2858⟩,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4360,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1108,Z1108⟩,⟨(R u48 Z2038 48),Z6178,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7154,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4950 u14 14) u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1375,(R Z5615 u32 32),Z1375,Z1375⟩,⟨(R u48 Z2253 48),(R Z6362 u28 28),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3472,(R (R Z7562 u52 52) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z582 76),(R Z5157 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1717,Z5753,Z1717,Z1717⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6550 u28 28) u104 104),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3758,(R (R Z7788 u104 104) u111 111),Z3758,Z3758⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5318 u26 26) u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1833,Z6000,Z1833,Z1833⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6772,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R Z4123 u22 22) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4252 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z859,(R (R Z5353 u26 26) u90 90),Z859,Z859⟩,⟨Z1895,Z6046,Z1895,Z1895⟩,⟨(R u121 Z2956 121),Z6856,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4510,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),Z5445,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),Z6236,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,Z7261,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z418 65),(R Z5055 u14 14),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u29 Z1458 29),Z5663,(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6424,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3609,(R Z7648 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R Z5196 u22 22) u26 26) u90 90),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1753,Z5794,Z1753,Z1753⟩,⟨(R Z2661 u116 116),Z6614,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3808,(R (R Z7832 u52 52) u116 116),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4281 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z938,(R (R Z5371 u26 26) u90 90),Z938,Z938⟩,⟨(R (R Z1948 u46 46) u54 54),Z6100,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3022 57),(R (R Z6899 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z295,Z4644,Z295,Z295⟩,⟨Z1210,Z5482,Z1210,Z1210⟩,⟨Z2187,(R (R Z6288 u52 52) u116 116),Z2187,Z2187⟩,⟨Z3372,(R (R Z7381 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1602 u93 93),(R Z5683 u117 117),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u48 Z2404 48),(R Z6476 u104 104),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3661,(R Z7727 u111 111),Z3661,Z3661⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z5218 u22 22) u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1779,Z5836,Z1779,Z1779⟩,⟨Z2830,(R (R Z6668 u52 52) u116 116),Z2830,Z2830⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4307 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z982,(R (R Z5389 u26 26) u90 90),Z982,Z982⟩,⟨(R u7 Z1987 7),Z6136,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3060 121),(R Z7050 u111 111),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4936 u14 14) u22 22),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5594 u32 32) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2237 u111 111),(R Z6330 u104 104),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3424,(R (R (R Z7481 u52 52) u104 104) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z529 76),(R Z5138 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u1 Z1674 1),Z5706,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2512 57),(R Z6524 u111 111),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3712,(R (R Z7759 u28 28) u104 104),Z3712,Z3712⟩⟩,⟨⟨(R u71 Z733 71),(R Z5291 u22 22),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1815,Z5968,Z1815,Z1815⟩,⟨Z2869,(R (R Z6710 u52 52) u116 116),Z2869,Z2869⟩,(R (R (R Z4057 u14 14) u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4423 u32 32),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z5412 u26 26) u90 90) u117 117),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u48 Z2047 48),Z6188,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R (R Z7165 u52 52) u104 104) u116 116),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4962 u14 14) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1384,(R Z5624 u32 32),Z1384,Z1384⟩,⟨Z2270,Z6374,Z2270,Z2270⟩,⟨Z3501,(R (R Z7586 u52 52) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z586 76),(R Z5167 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1724,Z5762,Z1724,Z1724⟩,⟨(R Z2611 u118 118),(R (R Z6558 u28 28) u111 111),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3762,(R (R (R Z7794 u52 52) u111 111) u116 116),Z3762,Z3762⟩⟩,⟨⟨(R Z808 u112 112),(R (R (R Z5323 u26 26) u90 90) u117 117),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1846,(R Z6010 u104 104),Z1846,Z1846⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z6791 u52 52) u116 116),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R Z4142 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4171 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z825 1),(R (R (R Z5341 u26 26) u32 32) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1866 u104 104),(R Z6020 u111 111),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z2945 57),(R Z6815 u111 111),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z178 76),(R Z4450 u32 32),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u7 Z1135 7),(R (R Z5417 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z6208,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7185 u111 111),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z5012 u14 14),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1392,(R Z5630 u32 32),Z1392,Z1392⟩,⟨(R u76 Z2278 76),(R Z6390 u111 111),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3519,(R (R Z7603 u52 52) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z591 76),(R Z5178 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1734,Z5780,Z1734,Z1734⟩,⟨(R Z2634 u52 52),Z6572,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3780,(R Z7808 u104 104),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4263 u26 26) u32 32) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z909,(R (R (R Z5359 u26 26) u90 90) u117 117),Z909,Z909⟩,⟨Z1919,Z6058,Z1919,Z1919⟩,⟨(R u121 Z2961 121),Z6865,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z270 u22 22),Z4556,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u71 Z1172 71),Z5461,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2151,Z6252,Z2151,Z2151⟩,⟨Z3328,(R (R Z7276 u52 52) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5068 u22 22) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u29 Z1568 29),Z5669,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2346,Z6436,Z2346,Z2346⟩,⟨Z3639,(R (R (R Z7680 u52 52) u104 104) u116 116),Z3639,Z3639⟩⟩,⟨⟨Z647,(R (R (R Z5202 u22 22) u26 26) u90 90),Z647,Z647⟩,⟨Z1758,(R Z5811 u117 117),Z1758,Z1758⟩,⟨Z2735,(R Z6636 u104 104),Z2735,Z2735⟩,⟨Z3828,(R (R (R Z7844 u52 52) u104 104) u116 116),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4291 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z954,(R (R Z5377 u26 26) u90 90),Z954,Z954⟩,⟨Z1959,Z6110,Z1959,Z1959⟩,⟨(R u57 Z3033 57),(R Z6993 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z311 7),Z4706,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1224,Z5494,Z1224,Z1224⟩,⟨Z2198,Z6300,Z2198,Z2198⟩,⟨Z3380,(R (R Z7442 u52 52) u116 116),Z3380,Z3380⟩⟩,⟨⟨Z509,(R (R (R Z5087 u26 26) u84 84) u90 90),Z509,Z509⟩,⟨Z1640,(R Z5694 u117 117),Z1640,Z1640⟩,⟨(R u48 Z2411 48),(R (R Z6488 u52 52) u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3671,(R Z7737 u28 28),Z3671,Z3671⟩⟩,⟨⟨Z705,(R Z5248 u22 22),Z705,Z705⟩,⟨Z1792,Z5866,Z1792,Z1792⟩,⟨Z2839,(R (R Z6680 u104 104) u111 111),Z2839,Z2839⟩,Z3866⟩⟩,⟨⟨⟨Z88,(R Z4318 u32 32),Z88,Z88⟩,⟨(R Z1046 u22 22),(R (R Z5395 u26 26) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u7 Z1996 7),(R (R Z6162 u52 52) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7126 u52 52) u116 116),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4942 u14 14) u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1363 u28 28),(R Z5602 u32 32),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2242,(R Z6340 u111 111),Z2242,Z2242⟩,⟨Z3441,(R (R Z7499 u52 52) u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z575 76),(R Z5148 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u65 Z1698 65),Z5729,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),(R Z6536 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3733,(R (R (R Z7768 u28 28) u52 52) u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5307 u22 22) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1820,Z5980,Z1820,Z1820⟩,⟨Z2876,Z6741,Z2876,Z2876⟩,(R Z4074 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4190 u22 22) u26 26) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5346 u26 26) u32 32) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6030,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u121 Z2949 121),(R Z6839 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z194,Z4473,Z194,Z194⟩,⟨(R u7 Z1143 7),(R Z5434 u32 32),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2112 121),Z6218,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R Z7236 u52 52) u116 116),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R Z5033 u14 14),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u76 Z1430 76),(R (R Z5648 u32 32) u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2288 76),Z6400,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3547,(R (R Z7621 u52 52) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5187 u84 84) u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1741,Z5786,Z1741,Z1741⟩,⟨Z2651,Z6586,Z2651,Z2651⟩,⟨Z3787,(R (R Z7817 u52 52) u116 116),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4272 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5363 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),Z6076,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6874 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z288,Z4590,Z288,Z288⟩,⟨Z1189,Z5467,Z1189,Z1189⟩,⟨Z2164,Z6264,Z2164,Z2164⟩,⟨Z3341,(R (R Z7288 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z440,(R (R Z5072 u22 22) u84 84),Z440,Z440⟩,⟨Z1586,Z5675,Z1586,Z1586⟩,⟨(R u126 Z2384 126),Z6448,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3645,(R Z7693 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z679,(R (R (R Z5206 u22 22) u26 26) u90 90),Z679,Z679⟩,⟨Z1762,Z5827,Z1762,Z1762⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6648 u52 52) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3833,(R (R Z7851 u52 52) u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4297 u26 26) u90 90) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z966 u84 84),(R (R Z5381 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6118,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z3047 121),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R (R Z4905 u14 14) u26 26) u84 84) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1231 u84 84),Z5508,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2210,(R Z6310 u28 28),Z2210,Z2210⟩,⟨Z3386,(R Z7452 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z5122 u32 32) u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5699,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u48 Z2463 48),Z6502,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3689,(R (R Z7743 u28 28) u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z714 7),(R Z5267 u22 22),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1797,Z5872,Z1797,Z1797⟩,⟨Z2850,(R Z6690 u111 111),Z2850,Z2850⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4334,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5405 u26 26) u90 90),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2022 71),Z6172,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3120 u128 128),(R (R Z7143 u52 52) u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z334,(R (R (R Z4947 u14 14) u26 26) u90 90),Z334,Z334⟩,⟨Z1369,(R Z5608 u32 32),Z1369,Z1369⟩,⟨(R u48 Z2247 48),Z6352,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3469,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z5153 u84 84) u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u65 Z1704 65),(R Z5748 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,(R Z6544 u28 28),Z2560,Z2560⟩,⟨Z3739,(R (R Z7780 u52 52) u116 116),Z3739,Z3739⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5315 u26 26) u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1827,(R Z5990 u28 28),Z1827,Z1827⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6757,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4092 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4236 u22 22),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5350 u26 26) u32 32) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1888,Z6040,Z1888,Z1888⟩,⟨(R u121 Z2953 121),(R Z6844 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4478,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5442 u32 32),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2121 121),(R (R Z6228 u52 52) u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3319,(R (R Z7254 u28 28) u111 111),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z392 1),(R Z5050 u14 14),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 (R u29 Z1450 29) 30),(R Z5652 u32 32),(R u30 (R u29 Z1450 29) 30),(R u30 (R u29 Z1450 29) 30)⟩,⟨Z2310,(R Z6412 u28 28),Z2310,Z2310⟩,⟨Z3575,(R (R (R Z7630 u52 52) u111 111) u116 116),Z3575,Z3575⟩⟩,⟨⟨Z599,(R Z5191 u84 84),Z599,Z599⟩,⟨Z1749,Z5791,Z1749,Z1749⟩,⟨Z2658,(R (R Z6596 u52 52) u116 116),Z2658,Z2658⟩,⟨Z3803,(R Z7827 u111 111),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4278 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z924,(R (R Z5368 u26 26) u90 90),Z924,Z924⟩,⟨Z1931,Z6086,Z1931,Z1931⟩,⟨(R u57 Z3019 57),(R (R Z6879 u52 52) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z292,Z4618,Z292,Z292⟩,⟨(R (R Z1206 u22 22) u32 32),Z5476,(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2183,Z6278,Z2183,Z2183⟩,⟨Z3355,(R Z7358 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1598,Z5679,Z1598,Z1598⟩,⟨(R Z2396 u112 112),Z6464,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3654,(R Z7720 u111 111),Z3654,Z3654⟩⟩,⟨⟨Z689,(R Z5213 u22 22),Z689,Z689⟩,⟨Z1767,Z5831,Z1767,Z1767⟩,⟨Z2827,Z6660,Z2827,Z2827⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4304 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z971,(R (R (R Z5386 u26 26) u90 90) u117 117),Z971,Z971⟩,⟨(R u7 Z1981 7),Z6128,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3057 121),(R Z7031 u111 111),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4929 u14 14) u22 22),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1250 57),(R Z5590 u32 32),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2230,Z6318,Z2230,Z2230⟩,⟨Z3413,(R (R Z7459 u52 52) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z522 76),(R Z5127 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u1 Z1663 1),(R Z5703 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R Z6516 u104 104),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3707,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3707,Z3707⟩⟩,⟨⟨(R u7 Z722 7),(R Z5284 u22 22),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1808,Z5960,Z1808,Z1808⟩,⟨Z2859,(R (R (R Z6702 u52 52) u111 111) u116 116),Z2859,Z2859⟩,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4366,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,(R (R Z5409 u26 26) u90 90),Z1114,Z1114⟩,⟨(R u48 Z2041 48),Z6180,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7155 u111 111),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4951 u14 14) u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1376,(R Z5616 u32 32),Z1376,Z1376⟩,⟨(R u48 Z2254 48),(R Z6364 u28 28),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3489,(R (R (R Z7564 u52 52) u111 111) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5161 u84 84) u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1718,Z5755,Z1718,Z1718⟩,⟨Z2596,(R (R Z6552 u28 28) u104 104),Z2596,Z2596⟩,⟨Z3759,(R (R (R Z7789 u52 52) u104 104) u116 116),Z3759,Z3759⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5319 u26 26) u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1836,Z6002,Z1836,Z1836⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R Z6783 u28 28),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩,(R (R Z4124 u22 22) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4254 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,(R (R Z5354 u26 26) u90 90),Z864,Z864⟩,⟨Z1897,Z6048,Z1897,Z1897⟩,⟨(R u121 Z2957 121),(R Z6858 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4524,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),Z5446,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),Z6240,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3323,(R Z7262 u111 111),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z5057 u22 22) u26 26) u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u29 Z1461 29),Z5664,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6428,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3610,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3610,Z3610⟩⟩,⟨⟨Z626,(R (R (R Z5197 u22 22) u26 26) u90 90),Z626,Z626⟩,⟨Z1754,Z5795,Z1754,Z1754⟩,⟨(R Z2662 u116 116),(R (R Z6622 u52 52) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3823,(R (R (R Z7835 u52 52) u104 104) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4282 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z940,(R (R Z5372 u26 26) u90 90),Z940,Z940⟩,⟨(R (R Z1949 u46 46) u54 54),Z6102,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3029 57),(R (R Z6915 u52 52) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z296,Z4646,Z296,Z296⟩,⟨Z1212,(R Z5484 u117 117),Z1212,Z1212⟩,⟨Z2188,Z6292,Z2188,Z2188⟩,⟨Z3373,Z7384,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1603 u93 93),Z5684,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u48 Z2406 48),Z6478,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3663,(R (R Z7728 u52 52) u116 116),Z3663,Z3663⟩⟩,⟨⟨(R Z701 u94 94),(R Z5219 u22 22),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1787,Z5837,Z1787,Z1787⟩,⟨Z2833,Z6672,Z2833,Z2833⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4308 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5391 u26 26) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1990 7),Z6144,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,(R (R Z7051 u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4937 u14 14) u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1341,(R Z5595 u32 32),Z1341,Z1341⟩,⟨(R Z2238 u111 111),(R Z6332 u104 104),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3425,(R Z7483 u111 111),Z3425,Z3425⟩⟩,⟨⟨Z535,(R Z5142 u84 84),Z535,Z535⟩,⟨(R u65 Z1689 65),Z5707,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),(R (R Z6526 u52 52) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3713,(R (R (R (R Z7761 u28 28) u52 52) u104 104) u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u71 Z736 71),(R Z5302 u22 22),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1816,Z5970,Z1816,Z1816⟩,⟨(R Z2872 u117 117),(R (R Z6712 u52 52) u116 116),(R Z2872 u117 117),(R Z2872 u117 117)⟩,(R (R (R Z4058 u14 14) u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4425 u32 32),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z5413 u26 26) u90 90) u117 117),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u48 Z2050 48),Z6192,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3211,(R Z7167 u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4979 u14 14) u32 32),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1388,(R Z5626 u32 32),Z1388,Z1388⟩,⟨Z2271,Z6378,Z2271,Z2271⟩,⟨Z3503,(R Z7591 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5168 u84 84) u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1725,Z5763,Z1725,Z1725⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z6560 u28 28) u111 111),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3763,(R (R Z7796 u52 52) u116 116),Z3763,Z3763⟩⟩,⟨⟨Z811,(R (R Z5324 u26 26) u90 90),Z811,Z811⟩,⟨Z1848,(R Z6012 u104 104),Z1848,Z1848⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),Z6802,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩,(R Z4150 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35668 ok35668)
