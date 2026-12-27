import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s33513 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136348502523928) (lf 7674737324360576057356) (lf 155653)) (node (lf 1008911880453079196) (lf 9150359765465805717532) (lf 972885284000301124) (lf 1008911880453079196)) (node (lf 15235326147) (lf 131953878499400) (lf 15235326147) (lf 15235326147)) (node (lf 62129454227529) (lf 114359142055956) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1269899) (lf 105562176553024) (lf 7674728321559367811092) (lf 1269899)) (node (lf 101166882259080) (lf 125354795368476) (lf 101166882259080) (lf 101166882259080)) (node (lf 120410282221763) (lf 119860458258504) (lf 120410282221763) (lf 120410282221763)) (node (lf 1144050661371723958) (lf 1103490773510832196) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1812127763) (lf 1117024657037197319) (lf 7305631313796454940698) (lf 1812127763)) (node (lf 11216124835161333661712) (lf 1080958476085805100) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1080978823360118928) (lf 8855446078252865290324) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3277089) (lf 7453178234893030866952) (lf 3277089) (lf 3277089))) (node (node (lf 102815008776339) (lf 131948912115736) (lf 882806693040783396) (lf 102815008776339)) (node (lf 136901614297269) (lf 139652607934516) (lf 136901614297269) (lf 136901614297269)) (node (lf 17114603727) (lf 1144046262183395430) (lf 17114603727) (lf 17114603727)) (node (lf 3318163) (lf 7674512144379207122956) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597575) (lf 102266125246508) (lf 7453160227091591118868) (lf 1597575)) (node (lf 8338730055520019054755) (lf 119859250954268) (lf 7674737351848366751806) (lf 8338730055520019054755)) (node (lf 125908377247941) (lf 131953878499414) (lf 125908377247941) (lf 125908377247941)) (node (lf 140203907735759) (lf 12349292570) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7526974222789667537028) (lf 131950455947336) (lf 828750302432985110) (lf 7526974222789667537028)) (node (lf 26941055131685) (lf 98967589650476) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323595) (lf 15033172040) (lf 130306155323595) (lf 130306155323595)) (node (lf 17114783935) (lf 1103512764549021776) (lf 17114783935) (lf 17114783935))) (node (node (lf 83418980732527781374738436) (lf 918828887084204056) (lf 7231871362397781671968) (lf 83418980732527781374738436)) (node (lf 132504104607889) (lf 9150611975841031946284) (lf 132504104607889) (lf 132504104607889)) (node (lf 117112149942421) (lf 15033172054) (lf 117112149942421) (lf 117112149942421)) (node (lf 3506477) (lf 6272631650169745866760) (lf 3506477) (lf 3506477))) (node (node (lf 1279039888305586188) (lf 14227767320) (lf 909828290939273254) (lf 1279039888305586188)) (node (lf 102816283967642) (lf 136351522422836) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101206689) (lf 1103464381204840456) (lf 15101206689) (lf 15101206689)) (node (lf 3309935) (lf 6125039685380314759180) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9463472261) (lf 119858848161844) (lf 7453205263087864905748) (lf 9463472261)) (node (lf 125906229502117) (lf 981896879422406684) (lf 8781587036667273412678) (lf 125906229502117)) (node (lf 113263053914246) (lf 2080954) (lf 113263053914246) (lf 113263053914246)) (node (lf 1657386792662138928) (lf 12349374500) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1302663) (lf 123154362794070) (lf 7305658333195195957270) (lf 1302663)) (node (lf 792728653582860428) (lf 119859251085356) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449747535) (lf 8486457149184428113996) (lf 7449747535) (lf 7449747535)) (node (lf 3178765) (lf 5534689829625983565832) (lf 3178765) (lf 3178765))) (node (node (lf 47832446984211) (lf 119858847449112) (lf 936849888300892192) (lf 47832446984211)) (node (lf 169328347742228) (lf 981890283963154484) (lf 169328347742228) (lf 169328347742228)) (node (lf 48934106603545) (lf 1035953273251348580) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244351) (lf 7453277314084833198088) (lf 3244351) (lf 3244351))) (node (node (lf 4228112407) (lf 17047437336) (lf 891813892698193962) (lf 4228112407)) (node (lf 105015911309471) (lf 12214403126) (lf 105015911309471) (lf 105015911309471)) (node (lf 130307497681093) (lf 9127657480) (lf 130307497681093) (lf 130307497681093)) (node (lf 3416479) (lf 7969732107153134878732) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1237127) (lf 12214951990) (lf 7453250299084138692628) (lf 1237127)) (node (lf 8486322024707295297670) (lf 10469687324) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 1035947773948379200) (lf 57729796874309) (lf 57729796874309)) (node (lf 2023635) (lf 1103489672254357546) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 1035951068658057312) (lf 936849887629803542) (lf 5436088337)) (node (lf 11879702695) (lf 981896880496148524) (lf 11879702695) (lf 11879702695)) (node (lf 53331750395977) (lf 136353133035596) (lf 53331750395977) (lf 53331750395977)) (node (lf 3293463) (lf 828744803935240200) (lf 3293463) (lf 3293463))) (node (node (lf 48930482233365) (lf 136351925075992) (lf 7969930276531855818784) (lf 48930482233365)) (node (lf 101717107957911) (lf 8265096207105371308084) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426767385) (lf 17047486560) (lf 66526426767385) (lf 66526426767385)) (node (lf 3342667) (lf 7674737322161552801800) (lf 3342667) (lf 3342667))) (node (node (lf 53330676293661) (lf 16107044888) (lf 7674728336952530599984) (lf 53330676293661)) (node (lf 1441187619047604256) (lf 8486529194683838267446) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 135805726941351) (lf 134699570495500) (lf 135805726941351) (lf 135805726941351)) (node (lf 116557292929048) (lf 7453277316283856453644) (lf 116557292929048) (lf 116557292929048))))) (node (node (node (node (lf 548875) (lf 810733703893778460) (lf 7969930265536739541004) (lf 548875)) (node (lf 2617548835) (lf 981883685282676764) (lf 108864000032838) (lf 2617548835)) (node (lf 14161633475) (lf 112162668986444) (lf 14161633475) (lf 14161633475)) (node (lf 16175177957) (lf 87970996813846) (lf 16175177957) (lf 16175177957))) (node (node (lf 42334217805837) (lf 1035933476472012864) (lf 891794097059708948) (lf 42334217805837)) (node (lf 1342097980676988938) (lf 126454307012636) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 981897982156300426) (lf 139651667558472) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 25233924184) (lf 134703328591940) (lf 25233924184) (lf 25233924184))) (node (node (lf 14161191059) (lf 819740897712504856) (lf 101165405372442) (lf 14161191059)) (node (lf 12953460911) (lf 1035947772606201900) (lf 12953460911) (lf 12953460911)) (node (lf 14295916739) (lf 9150611997831264501844) (lf 14295916739) (lf 14295916739)) (node (lf 3162407) (lf 8781343808202534502408) (lf 3162407) (lf 3162407))) (node (node (lf 8043492070650799079562) (lf 112155958018072) (lf 101166076461092) (lf 8043492070650799079562)) (node (lf 12953526453) (lf 8855446060660679245876) (lf 12953526453) (lf 12953526453)) (node (lf 139653010899150) (lf 1144050660901060720) (lf 139653010899150) (lf 139653010899150)) (node (lf 3490145) (lf 6124994649384040972300) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335443) (lf 1026915282369413164) (lf 8781325800401094754324) (lf 1335443)) (node (lf 11611185315) (lf 139650460254236) (lf 7969930293024530235454) (lf 11611185315)) (node (lf 1026937276964839618) (lf 1786042) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1144046262788341966) (lf 1103473178908606496) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 385055) (lf 112159514869836) (lf 7674566193072293806102) (lf 385055)) (node (lf 1351106279510458404) (lf 837769597792206892) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130306155323589) (lf 1080989262411497544) (lf 130306155323589) (lf 130306155323589)) (node (lf 3195139) (lf 5460866824533992112136) (lf 3195139) (lf 3195139))) (node (node (lf 99516339626117) (lf 1008900880973791256) (lf 7231889376796291186720) (lf 99516339626117)) (node (lf 12148170915) (lf 136350985551916) (lf 12148170915) (lf 12148170915)) (node (lf 9002984002601856041108) (lf 15301640278) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260721) (lf 738665112659066888) (lf 3260721) (lf 3260721))) (node (node (lf 88521223348365) (lf 123151745466392) (lf 1071957877524906022) (lf 88521223348365)) (node (lf 1432179870104141854) (lf 1144050656874528820) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 15369789635) (lf 1103473177297993736) (lf 15369789635) (lf 15369789635)) (node (lf 3506545) (lf 7453205258689818394636) (lf 3506545) (lf 3506545)))) (node (node (node (lf 10000375941) (lf 12080734260) (lf 6125057704176870785044) (lf 10000375941)) (node (lf 1368103) (lf 1144026466007744540) (lf 1368103) (lf 1368103)) (node (lf 1035941177349128326) (lf 8265060184905422045248) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507191877809) (lf 1103496268921569316) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1695903) (lf 126453166162006) (lf 6494019608349008805910) (lf 1695903)) (node (lf 1062946280693858444) (lf 1080966176693944364) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448523) (lf 1008926176989413452) (lf 14027448523) (lf 14027448523)) (node (lf 3293453) (lf 7010429355525432049672) (lf 3293453) (lf 3293453))) (node (node (lf 819742003734659206) (lf 12080021528) (lf 7969849211738563002400) (lf 819742003734659206)) (node (lf 101716973625493) (lf 12080185396) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882121) (lf 16107913328) (lf 66526426882121) (lf 66526426882121)) (node (lf 3408193) (lf 882806691161735176) (lf 3408193) (lf 3408193))) (node (node (lf 1319071) (lf 1080987063388209176) (lf 7453376411968333201450) (lf 1319071)) (node (lf 140200551833775) (lf 1144026467752575030) (lf 140200551833775) (lf 140200551833775)) (node (lf 1099008066820260004) (lf 84671790792716) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 85771235328024) (lf 828753600296828940) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 9739988966106397196292) (lf 12483387464) (lf 7674638249566820237332) (lf 9739988966106397196292)) (node (lf 12416589991) (lf 1035947771532460060) (lf 12416589991) (lf 12416589991)) (node (lf 57729259970569) (lf 8486511185782886891584) (lf 57729259970569) (lf 57729259970569)) (node (lf 1728691) (lf 1103496269726875696) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 1117015860944044043) (lf 7305793441184017317910) (lf 11879456909)) (node (lf 12819226795) (lf 1144026467081486380) (lf 12819226795) (lf 12819226795)) (node (lf 101553310987325458780586000) (lf 119860995211348) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3522841) (lf 7453160220494521352200) (lf 3522841) (lf 3522841))) (node (node (lf 10330573015638421454868) (lf 1026926274868150296) (lf 7674593222366639472676) (lf 10330573015638421454868)) (node (lf 101717107859607) (lf 8855392017465150701620) (lf 101717107859607) (lf 101717107859607)) (node (lf 15034163412) (lf 8855473108646722584676) (lf 15034163412) (lf 15034163412)) (node (lf 3539277) (lf 7969903241739952013320) (lf 3539277) (lf 3539277))) (node (node (lf 87046201075363972919820304) (lf 139654083772440) (lf 7969885249331675054128) (lf 87046201075363972919820304)) (node (lf 106115691323553) (lf 126456051843126) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108016365720846502) (lf 84672327663636) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 14629928971) (lf 8781442889593360089100) (lf 14629928971) (lf 14629928971))))) (node (node (node (node (lf 1106053) (lf 954848891969896476) (lf 1071933684510949388) (lf 1106053)) (node (lf 11476967587) (lf 8855247889082935050268) (lf 114361558171728) (lf 11476967587)) (node (lf 46734412161093) (lf 1117004870257147980) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676909) (lf 12349259798) (lf 15906676909) (lf 15906676909))) (node (node (lf 86321394720901) (lf 1116998270033264704) (lf 936830093333495828) (lf 86321394720901)) (node (lf 102815948431523) (lf 131951865233436) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921869) (lf 1080980466318344264) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905708437688) (lf 134703462809670) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12013756563) (lf 1035913683047514136) (lf 972862188887408666) (lf 12013756563)) (node (lf 11879686289) (lf 8412724198492798189612) (lf 11879686289) (lf 11879686289)) (node (lf 981901281160872082) (lf 136353669906516) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3309863) (lf 6493974564656153624584) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236565) (lf 1080976068271767576) (lf 7674737337554715590692) (lf 18143888236565)) (node (lf 1116998273120780468) (lf 8855464075059188760628) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 139652608147614) (lf 16443113520) (lf 139652608147614) (lf 139652608147614)) (node (lf 3424613) (lf 7305586270103599759372) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1089541) (lf 1116987274916986924) (lf 7674539170375017906196) (lf 1089541)) (node (lf 125906229436579) (lf 105563585773596) (lf 7969885260326791331908) (lf 125906229436579)) (node (lf 8412670172895966150788) (lf 15302344804) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9372026984762097385646) (lf 108862389141536) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1187979) (lf 119860995194891) (lf 6272631657866327261206) (lf 1187979)) (node (lf 97318390292645) (lf 8264961094718503436332) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963875027697860) (lf 1117019159478976584) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3482023) (lf 6051162634893771505672) (lf 3482023) (lf 3482023))) (node (node (lf 810733704834072708) (lf 1080958476085461016) (lf 7231916398394055458848) (lf 810733704834072708)) (node (lf 12282388627) (lf 7822239241346715402292) (lf 12282388627) (lf 12282388627)) (node (lf 188022394642502) (lf 16643981398) (lf 188022394642502) (lf 188022394642502)) (node (lf 3391797) (lf 7453232278088559411208) (lf 3391797) (lf 3391797))) (node (node (lf 86321998758028) (lf 136347495612440) (lf 7674737338654227218470) (lf 86321998758028)) (node (lf 106115691405471) (lf 102266795900982) (lf 106115691405471) (lf 106115691405471)) (node (lf 1035953273856082082) (lf 1103486371437723656) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408249) (lf 6125057699778824273932) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221666949) (lf 864791193073483830) (lf 7453223277486374420500) (lf 13221666949)) (node (lf 10847144912193109417990) (lf 8412670146501176623132) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 40136939708425) (lf 8265096213702441074752) (lf 40136939708425) (lf 40136939708425)) (node (lf 1085498367919390896) (lf 1103486373450989606) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1140957193) (lf 136348770959446) (lf 828759098526138390) (lf 1140957193)) (node (lf 4228259887) (lf 8412580083304722071596) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 8855446073854818779212) (lf 13893198023) (lf 13893198023)) (node (lf 3260687) (lf 7969660047360073564168) (lf 3260687) (lf 3260687))) (node (node (lf 819742003734659206) (lf 918834384642424856) (lf 7969876233336327274528) (lf 819742003734659206)) (node (lf 1098979476296204436) (lf 8265060178308352278580) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 66526963769429) (lf 139654084640880) (lf 66526963769429) (lf 66526963769429)) (node (lf 3547567) (lf 101164197412872) (lf 3547567) (lf 3547567))) (node (node (lf 12819095703) (lf 15301640216) (lf 891813893100847152) (lf 12819095703)) (node (lf 9371810785588751548574) (lf 1026920777310191670) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1892455) (lf 1103475376589717516) (lf 1892455) (lf 1892455)) (node (lf 100064618266648) (lf 8781397853597086302220) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 9731907717) (lf 123157785698400) (lf 882806691967041556) (lf 9731907717)) (node (lf 11879620745) (lf 139652607737884) (lf 11879620745) (lf 11879620745)) (node (lf 57730333745161) (lf 1144037463540105280) (lf 57730333745161) (lf 57730333745161)) (node (lf 2007253) (lf 134703463465030) (lf 2007253) (lf 2007253))) (node (node (lf 14026940553) (lf 15436177510) (lf 7969885235038023893014) (lf 14026940553)) (node (lf 16040583343) (lf 116559775957036) (lf 16040583343) (lf 16040583343)) (node (lf 132505178595533) (lf 14227783764) (lf 132505178595533) (lf 132505178595533)) (node (lf 3326235) (lf 8781325793804024987656) (lf 3326235) (lf 3326235))) (node (node (lf 10404098780955983101962) (lf 1116998268757737496) (lf 7969759141945038684196) (lf 10404098780955983101962)) (node (lf 7010591510958326464662) (lf 1008905279020646452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354476007636) (lf 136354743648356) (lf 136354476007636) (lf 136354476007636)) (node (lf 3424597) (lf 8781623031379431981064) (lf 3424597) (lf 3424597))) (node (node (lf 123705863954589) (lf 7527046286976412385308) (lf 972874283515314224) (lf 123705863954589)) (node (lf 106115624206496) (lf 136351656640566) (lf 106115624206496) (lf 106115624206496)) (node (lf 9076870067985174806694) (lf 1103473178103300116) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 125353654517784) (lf 909828289194442764) (lf 125353654517784) (lf 125353654517784))))) (node (node (node (node (lf 1597573) (lf 1026906486007955484) (lf 6272568606372032331796) (lf 1597573)) (node (lf 12013854883) (lf 7822239228152575868956) (lf 7674728344649111994430) (lf 12013854883)) (node (lf 55531042086981) (lf 1117009268303659092) (lf 55531042086981) (lf 55531042086981)) (node (lf 13503521126143398363182) (lf 118757322850326) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 95118293049477) (lf 14630871112) (lf 7969687076654419230742) (lf 95118293049477)) (node (lf 837765199746654346) (lf 7527082324569524437036) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1495239061920104460) (lf 136347495612488) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2007277) (lf 1103500669920936016) (lf 2007277) (lf 2007277))) (node (node (lf 29139004497941) (lf 139648445939736) (lf 7674584212968361459744) (lf 29139004497941)) (node (lf 132503030833297) (lf 9150593961442522431532) (lf 132503030833297) (lf 132503030833297)) (node (lf 186922681532436) (lf 123159932829782) (lf 186922681532436) (lf 186922681532436)) (node (lf 3309867) (lf 7305631303900850290696) (lf 3309867) (lf 3309867))) (node (node (lf 10477894764999764770828) (lf 119860995194904) (lf 936838889426518052) (lf 10477894764999764770828)) (node (lf 102816351084699) (lf 8855473082258443518004) (lf 102816351084699) (lf 102816351084699)) (node (lf 193520556703776) (lf 2007144) (lf 193520556703776) (lf 193520556703776)) (node (lf 3457383) (lf 8781325796003048243212) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630585349) (lf 864790093830291508) (lf 6272613642368306118676) (lf 4630585349)) (node (lf 12148056197) (lf 119857237000220) (lf 972885278631592004) (lf 12148056197)) (node (lf 47834058006599) (lf 1117019163908309094) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129856913457) (lf 10738270240) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1695889) (lf 14228217940) (lf 7674584207470803320854) (lf 1695889)) (node (lf 130303739125901) (lf 8855256905078282829868) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062963875027648652) (lf 1117024657037197384) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3227913) (lf 7305541231908302716936) (lf 3227913) (lf 3227913))) (node (node (lf 7822230220957683957892) (lf 98960878764056) (lf 792721502327144480) (lf 7822230220957683957892)) (node (lf 1482805) (lf 1144014372990271540) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 1035951074228093024) (lf 1777753) (lf 1777753)) (node (lf 3522869) (lf 7305676339897124077576) (lf 3522869) (lf 3522869))) (node (node (lf 2214846487) (lf 126458467762200) (lf 7010555475006696325162) (lf 2214846487)) (node (lf 140200686117047) (lf 981890284097372214) (lf 140200686117047) (lf 140200686117047)) (node (lf 195720049893412) (lf 1103492968507588616) (lf 195720049893412) (lf 195720049893412)) (node (lf 3506553) (lf 7010501415318493364236) (lf 3506553) (lf 3506553)))) (node (node (node (lf 188423) (lf 1008906381149601846) (lf 6494001592850987663380) (lf 188423)) (node (lf 12282355879) (lf 9150539909450900865052) (lf 12282355879) (lf 12282355879)) (node (lf 57730333745223) (lf 12885606464) (lf 57730333745223) (lf 57730333745223)) (node (lf 2007267) (lf 134701315325990) (lf 2007267) (lf 2007267))) (node (node (lf 2214731785) (lf 131956026204272) (lf 792716004769005590) (lf 2214731785)) (node (lf 4228243495) (lf 11543314476) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 125358016593996) (lf 16040714439) (lf 16040714439)) (node (lf 3227925) (lf 6051207670890045292552) (lf 3227925) (lf 3227925))) (node (node (lf 18143619768329) (lf 116560715481112) (lf 7969885240535582031904) (lf 18143619768329)) (node (lf 170428463505446) (lf 9150503893848021368884) (lf 170428463505446) (lf 170428463505446)) (node (lf 66526426865689) (lf 126458870415456) (lf 66526426865689) (lf 66526426865689)) (node (lf 3457353) (lf 7674728314962298044424) (lf 3457353) (lf 3457353))) (node (node (lf 18144022470681) (lf 15435874328) (lf 1071957878195994672) (lf 18144022470681)) (node (lf 1581121) (lf 1035947773277290550) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 1103489670241091596) (lf 61029808136231) (lf 61029808136231)) (node (lf 105557411430411) (lf 7969759128750899150860) (lf 105557411430411) (lf 105557411430411)))) (node (node (node (lf 221195) (lf 131953878720624) (lf 101165002719252) (lf 221195)) (node (lf 101166882275492) (lf 8855446047466539712540) (lf 101166882275492) (lf 101166882275492)) (node (lf 12175202411205714526218) (lf 131954281152576) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16712130743) (lf 14497022040) (lf 16712130743) (lf 16712130743))) (node (node (lf 7674638256168252833928) (lf 16107266160) (lf 936831192845123606) (lf 7674638256168252833928)) (node (lf 62126769446957) (lf 119858310856748) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178579089) (lf 14631469140) (lf 132505178579089) (lf 132505178579089)) (node (lf 3522845) (lf 6493947543058389352456) (lf 3522845) (lf 3522845))) (node (node (lf 120407194837147) (lf 14630322200) (lf 7305703376888051138596) (lf 120407194837147)) (node (lf 9076653869361651826838) (lf 1035947773143072820) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410617757850) (lf 131956831289446) (lf 120410617757850) (lf 120410617757850)) (node (lf 3408215) (lf 6272559594774731063308) (lf 3408215) (lf 3408215))) (node (node (lf 123708011454621) (lf 8412490002516081475612) (lf 1071961177267748926) (lf 123708011454621)) (node (lf 5033746499) (lf 12886425664) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642343) (lf 1103486372243030036) (lf 66528037642343) (lf 66528037642343)) (node (lf 196619) (lf 1071957875780075532) (lf 196619) (lf 196619)))))) (node (node (node (node (node (lf 286725) (lf 136348770959384) (lf 7969885229540465754124) (lf 286725)) (node (lf 8265006124671624773776) (lf 1144008873821437980) (lf 107764488405060) (lf 8265006124671624773776)) (node (lf 13624729795) (lf 136351925076040) (lf 13624729795) (lf 13624729795)) (node (lf 66527500738633) (lf 118757188632596) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1400971) (lf 105562444988480) (lf 882786897804951572) (lf 1400971)) (node (lf 1400875) (lf 8855464061865049227292) (lf 1400875) (lf 1400875)) (node (lf 120410416439491) (lf 1035940071326974024) (lf 120410416439491) (lf 120410416439491)) (node (lf 2039929) (lf 1103496271069052996) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 139654620708875) (lf 7674566195271317061658) (lf 10134659219)) (node (lf 11879702701) (lf 139649520156716) (lf 11879702701) (lf 11879702701)) (node (lf 1080987069898670224) (lf 9150593983432754987092) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3293473) (lf 7674539163777948139528) (lf 3293473) (lf 3293473))) (node (node (lf 120409073901723) (lf 136347495497752) (lf 909828290805055524) (lf 120409073901723)) (node (lf 12953526455) (lf 8412724202890844700724) (lf 12953526455) (lf 12953526455)) (node (lf 17114603679) (lf 136355548954736) (lf 17114603679) (lf 17114603679)) (node (lf 3408225) (lf 666609717644263436) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1204363) (lf 864785695783780396) (lf 7674521155976508391444) (lf 1204363)) (node (lf 1351717) (lf 1026922980091658268) (lf 7969885257028256448574) (lf 1351717)) (node (lf 117111747289221) (lf 17047175254) (lf 117111747289221) (lf 117111747289221)) (node (lf 140203907735727) (lf 114359544709146) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7527046280383705464964) (lf 136348502523976) (lf 7010483406417541988374) (lf 7527046280383705464964)) (node (lf 26941055131661) (lf 8855247897879028072492) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871749) (lf 1117015860944044104) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718399) (lf 134704670769240) (lf 17114718399) (lf 17114718399))) (node (node (lf 99516339626131) (lf 954857684640038936) (lf 7305658338692754096160) (lf 99516339626131)) (node (lf 8855301943827497320592) (lf 126455380754476) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 119311307415701) (lf 1080987063388209238) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178801) (lf 6493992579054663139336) (lf 3178801) (lf 3178801))) (node (node (lf 88521223397525) (lf 1080980466318344216) (lf 936849888703545382) (lf 88521223397525)) (node (lf 855786745484361882) (lf 17047126068) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709622460577) (lf 82472499068936) (lf 123709622460577) (lf 123709622460577)) (node (lf 3408241) (lf 6272613637970259607564) (lf 3408241) (lf 3408241)))) (node (node (node (lf 10000343173) (lf 1008905281906409524) (lf 7674566191972782178324) (lf 10000343173)) (node (lf 125905692565637) (lf 8265060165114212745244) (lf 972886378143219782) (lf 125905692565637)) (node (lf 1035941177349128326) (lf 1117024661466447984) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1657386792259289136) (lf 1103486373316771876) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1433735) (lf 123154631229526) (lf 7674593214670058078230) (lf 1433735)) (node (lf 1062946280693907620) (lf 1026922981165400108) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5302214727) (lf 9150539935839179931724) (lf 5302214727) (lf 5302214727)) (node (lf 3195149) (lf 5682263782215928414216) (lf 3195149) (lf 3195149))) (node (node (lf 84022336846697872777953286) (lf 1008905279020367896) (lf 972878685319921696) (lf 84022336846697872777953286)) (node (lf 101716973740197) (lf 105565196386356) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348809) (lf 15302606948) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277119) (lf 7674638242969750470664) (lf 3277119) (lf 3277119))) (node (node (lf 10805829787) (lf 1026943867054456856) (lf 972878685991010346) (lf 10805829787)) (node (lf 140200551866551) (lf 1116992771199664182) (lf 140200551866551) (lf 140200551866551)) (node (lf 125909316706469) (lf 1103512759717183496) (lf 125909316706469) (lf 125909316706469)) (node (lf 3383707) (lf 738667311682322444) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1368199) (lf 1080963975456096310) (lf 7674611227969055965204) (lf 1368199)) (node (lf 11879637157) (lf 1116978477548617756) (lf 11879637157) (lf 11879637157)) (node (lf 44535120437257) (lf 14631305280) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023603) (lf 1103490771766001706) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 15033171979) (lf 972878684648833046) (lf 5436219409)) (node (lf 12819243183) (lf 8265060173910305767468) (lf 12819243183) (lf 12819243183)) (node (lf 62127843418185) (lf 17047322700) (lf 62127843418185) (lf 62127843418185)) (node (lf 3408153) (lf 7010438362724686807048) (lf 3408153) (lf 3408153))) (node (node (lf 48929945329673) (lf 17047175192) (lf 936836690403262496) (lf 48929945329673)) (node (lf 105015777091751) (lf 8412670159695316156468) (lf 105015777091751) (lf 105015777091751)) (node (lf 103971162662587912732344344) (lf 9150666047623862812768) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3391821) (lf 7969885227341442498568) (lf 3391821) (lf 3391821))) (node (node (lf 53330676293657) (lf 16643981336) (lf 7969876242132420296752) (lf 53330676293657)) (node (lf 175926222913568) (lf 125356540198966) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407143297191) (lf 9396092940) (lf 131407143297191) (lf 131407143297191)) (node (lf 116557561364504) (lf 7674638245168773726220) (lf 116557561364504) (lf 116557561364504))))) (node (node (node (node (lf 286739) (lf 810733704162213916) (lf 936825695286984716) (lf 286739)) (node (lf 2885984291) (lf 8412526031313100505116) (lf 936859785516154954) (lf 2885984291)) (node (lf 15235375299) (lf 119860459159628) (lf 15235375299) (lf 15235375299)) (node (lf 16175177933) (lf 1103473178237517846) (lf 16175177933) (lf 16175177933))) (node (node (lf 80999653353768227677749252) (lf 1035933476740448320) (lf 8781541973183208931348) (lf 80999653353768227677749252)) (node (lf 1342096881098178570) (lf 8855473069064303984668) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 981897982089117834) (lf 116554004594760) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 206716307046488) (lf 1103496271203270726) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10403111059) (lf 85766739034136) (lf 7674737332057157451802) (lf 10403111059)) (node (lf 16174686383) (lf 14631141420) (lf 16174686383) (lf 16174686383)) (node (lf 14295916691) (lf 1144039663905570900) (lf 14295916691) (lf 14295916691)) (node (lf 3211559) (lf 6051252706886319079432) (lf 3211559) (lf 3211559))) (node (node (lf 8043618171440365453450) (lf 1008918473160097816) (lf 7305793448880598712356) (lf 8043618171440365453450)) (node (lf 136902151184565) (lf 1144037462734798900) (lf 136902151184565) (lf 136902151184565)) (node (lf 123159933730974) (lf 16442785800) (lf 123159933730974) (lf 123159933730974)) (node (lf 3514795) (lf 6272568601973985820684) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 1035922481624170540) (lf 5903651739295679725588) (lf 1597587)) (node (lf 12148056227) (lf 864776896133988380) (lf 936853183077679166) (lf 12148056227)) (node (lf 954875284410613892) (lf 131956026589296) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1144046262788341934) (lf 1103478676466827296) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 647199) (lf 13690830859) (lf 7969714098252183502870) (lf 647199)) (node (lf 1351106279510458380) (lf 7527091331768779194412) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912724033677) (lf 1117018059967332424) (lf 114912724033677) (lf 114912724033677)) (node (lf 3318163) (lf 5534653800828964536328) (lf 3318163) (lf 3318163))) (node (node (lf 117108525670533) (lf 1026915279751708696) (lf 7305676353091263610912) (lf 117108525670533)) (node (lf 12148170899) (lf 17047060524) (lf 12148170899) (lf 12148170899)) (node (lf 1098995421161226388) (lf 139653278367830) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3309873) (lf 6272640657369000624136) (lf 3309873) (lf 3309873))) (node (node (lf 720662262378037388) (lf 125351037157400) (lf 7305766428382346068006) (lf 720662262378037388)) (node (lf 1432179319744348190) (lf 864793395250855990) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15369789603) (lf 1103475376321282056) (lf 15369789603) (lf 15369789603)) (node (lf 3539313) (lf 7674566187574735667212) (lf 3539313) (lf 3539313)))) (node (node (node (lf 11074117765) (lf 1116991671687872523) (lf 6272631656766815633428) (lf 11074117765)) (node (lf 30239724199971) (lf 954848888681562140) (lf 30239724199971) (lf 30239724199971)) (node (lf 44535120453701) (lf 112163071557696) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507057660081) (lf 1103500666968145956) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1695919) (lf 131950724382806) (lf 828755799991205910) (lf 1695919)) (node (lf 1433647) (lf 1116994973712973868) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 14631403596) (lf 14027448519) (lf 14027448519)) (node (lf 3326221) (lf 7231790284410349322248) (lf 3326221) (lf 3326221))) (node (node (lf 86871553228934) (lf 1080962874132037656) (lf 855771897110446112) (lf 86871553228934)) (node (lf 1098979476296319140) (lf 1080962874132201524) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48934106505241) (lf 16644784248) (lf 48934106505241) (lf 48934106505241)) (node (lf 3440961) (lf 891813890416492552) (lf 3440961) (lf 3440961))) (node (node (lf 10671579287) (lf 1117015860944044056) (lf 7674737340853250474026) (lf 10671579287)) (node (lf 140200551833759) (lf 981901279213813814) (lf 140200551833759) (lf 140200551833759)) (node (lf 1099004218327990436) (lf 87970325725196) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 94567328481304) (lf 7305658327697637818380) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 79791760533807327459983364) (lf 116560715931732) (lf 7969786154746709934100) (lf 79791760533807327459983364)) (node (lf 11879637129) (lf 14631010332) (lf 11879637129) (lf 11879637129)) (node (lf 57730333810761) (lf 123158187999296) (lf 57730333810761) (lf 57730333810761)) (node (lf 1108019663920054450) (lf 1103500667773452336) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14026940557) (lf 15301640203) (lf 7674728322658879438870) (lf 14026940557)) (node (lf 16040452267) (lf 954857684774584364) (lf 16040452267) (lf 16040452267)) (node (lf 101553901350691461298487312) (lf 1008922871206690900) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3162395) (lf 7674521149379438624776) (lf 3162395) (lf 3162395))) (node (node (lf 10330573015638421454856) (lf 1035933474257109016) (lf 747687705076613156) (lf 10330573015638421454856)) (node (lf 135802102669463) (lf 9150539922645040398388) (lf 135802102669463) (lf 135802102669463)) (node (lf 136354476007636) (lf 9150621013826612281444) (lf 136354476007636) (lf 136354476007636)) (node (lf 3342673) (lf 7969930263337716285448) (lf 3342673) (lf 3342673))) (node (node (lf 87046201075363972919787536) (lf 6641602571436743295004) (lf 891809490222497840) (lf 87046201075363972919787536)) (node (lf 106115288670369) (lf 8855473083357955145782) (lf 106115288670369) (lf 106115288670369)) (node (lf 1071983720075411622) (lf 1103469879568367636) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 14630871064) (lf 855785093665898508) (lf 14630871064) (lf 14630871064))))) (node (node (node (node (lf 1138821) (lf 954848892238331932) (lf 5682272796012252938260) (lf 1138821)) (node (lf 12013838499) (lf 9150395794262824747036) (lf 118759604682840) (lf 12013838499)) (node (lf 55530505183301) (lf 1008922877246570580) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906480301) (lf 1103489670912180246) (lf 15906480301) (lf 15906480301))) (node (node (lf 95118293082253) (lf 112159514787912) (lf 8781587009179482718228) (lf 95118293082253)) (node (lf 102816082649251) (lf 136349911810076) (lf 102816082649251) (lf 102816082649251)) (node (lf 42336231399437) (lf 1117009263874179144) (lf 42336231399437) (lf 42336231399437)) (node (lf 1121531563521802424) (lf 13288407110) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161240211) (lf 10469212184) (lf 6125057710773940551712) (lf 14161240211)) (node (lf 16174686381) (lf 8486511174787770613804) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 17047388244) (lf 1744981) (lf 1744981)) (node (lf 3162411) (lf 828750301493461000) (lf 3162411) (lf 3162411))) (node (node (lf 18143888236557) (lf 1117004865827602456) (lf 7969885242734605287460) (lf 18143888236557)) (node (lf 105015911276715) (lf 9150611980239078457396) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843297) (lf 2007224) (lf 1843297) (lf 1843297)) (node (lf 3457381) (lf 7674521151578461880332) (lf 3457381) (lf 3457381)))) (node (node (node (lf 872488965) (lf 139649520590892) (lf 7969687075554907602964) (lf 872488965)) (node (lf 12148121765) (lf 8855301932278463594524) (lf 891820485338775620) (lf 12148121765)) (node (lf 1026937276964839556) (lf 1117018064396681316) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1144045712428351662) (lf 114359947362336) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1187975) (lf 1008922873824018516) (lf 6493992586751244533782) (lf 1187975)) (node (lf 97318390292621) (lf 8412535047308448284716) (lf 97318390292621) (lf 97318390292621)) (node (lf 936861435992506508) (lf 16107044936) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3514795) (lf 6124949611188743929864) (lf 3514795) (lf 3514795))) (node (node (lf 954848892909928580) (lf 1116987273641295896) (lf 7305703374689027883040) (lf 954848892909928580)) (node (lf 12550824099) (lf 981884786404933684) (lf 12550824099) (lf 12550824099)) (node (lf 188022394642454) (lf 2080854) (lf 188022394642454) (lf 188022394642454)) (node (lf 3424565) (lf 747672311913824264) (lf 3424565) (lf 3424565))) (node (node (lf 87971467526284) (lf 17046355992) (lf 891803992664358950) (lf 87971467526284)) (node (lf 140200686117051) (lf 1035930181091246134) (lf 140200686117051) (lf 140200686117051)) (node (lf 1876069) (lf 1103489669972656136) (lf 1876069) (lf 1876069)) (node (lf 3424633) (lf 6272631652368769122316) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221798021) (lf 864791193341919286) (lf 7674584206371291693076) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 8486457122796149047324) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852103) (lf 116561118134336) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507124760752) (lf 1103489671985922086) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 2214731789) (lf 1785991) (lf 7305703369191469744150) (lf 2214731789)) (node (lf 7449485359) (lf 8486367059599694495788) (lf 7449485359) (lf 7449485359)) (node (lf 1695947) (lf 9150593979034708475980) (lf 1695947) (lf 1695947)) (node (lf 3293455) (lf 666607518621007880) (lf 3293455) (lf 3293455))) (node (node (lf 18143619768341) (lf 954863182198259736) (lf 882793494874718240) (lf 18143619768341)) (node (lf 1499191) (lf 8486421107193269551156) (lf 1499191) (lf 1499191)) (node (lf 53332287332377) (lf 139654621511800) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162439) (lf 7305766411889671651336) (lf 3162439) (lf 3162439))) (node (node (lf 1302679) (lf 1080989262411497496) (lf 909828291610361904) (lf 1302679)) (node (lf 9371810785588751483038) (lf 12214517814) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 61029942616135) (lf 1103478675124649996) (lf 61029942616135) (lf 61029942616135)) (node (lf 12483354648) (lf 6494019602851450667020) (lf 12483354648) (lf 12483354648)))) (node (node (node (lf 79174032212100) (lf 125356808953956) (lf 891813891221798932) (lf 79174032212100)) (node (lf 12416491657) (lf 8412724189696705167388) (lf 12416491657) (lf 12416491657)) (node (lf 99135754527527676485877828) (lf 125357211287616) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2007221) (lf 134704134553680) (lf 2007221) (lf 2007221))) (node (node (lf 11879587985) (lf 1117019160754192486) (lf 891795196571336726) (lf 11879587985)) (node (lf 1450033) (lf 8855392013067104190508) (lf 1450033) (lf 1450033)) (node (lf 132506252353743) (lf 1117009263874195540) (lf 132506252353743) (lf 132506252353743)) (node (lf 3391773) (lf 5903651732698609958920) (lf 3391773) (lf 3391773))) (node (node (lf 1270031589472165898) (lf 139650862153752) (lf 765702103586127908) (lf 1270031589472165898)) (node (lf 9076653869361651925158) (lf 12080300084) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698569931) (lf 17047519332) (lf 14698569931) (lf 14698569931)) (node (lf 3490133) (lf 1071931485487693832) (lf 3490133) (lf 3490133))) (node (node (lf 123708011454623) (lf 7822194192156302082076) (lf 909831590682116158) (lf 123708011454623)) (node (lf 869299194036617376) (lf 17047142454) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 62129454243941) (lf 1103478675661520916) (lf 62129454243941) (lf 62129454243941)) (node (lf 126452897726488) (lf 936849886958714892) (lf 126452897726488) (lf 126452897726488))))) (node (node (node (node (lf 1138823) (lf 10469212171) (lf 828744804740546580) (lf 1138823)) (node (lf 15235080355) (lf 100066027552796) (lf 7969876249829001691198) (lf 15235080355)) (node (lf 117111747289283) (lf 139652205330516) (lf 117111747289283) (lf 117111747289283)) (node (lf 140203907735783) (lf 134700241584150) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 112710479093893) (lf 123154362794056) (lf 693636812966674454) (lf 112710479093893)) (node (lf 837764100167843978) (lf 7822230229749414133804) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1495237412451287052) (lf 1785928) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1999084) (lf 118761215164496) (lf 1999084) (lf 1999084))) (node (node (lf 46731190542357) (lf 810742494416699416) (lf 7969732118148251156512) (lf 46731190542357)) (node (lf 12953460881) (lf 1144037462197927980) (lf 12953460881) (lf 12953460881)) (node (lf 1531272257522401300) (lf 126458467762262) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3391789) (lf 7674566185375712411656) (lf 3391789) (lf 3391789))) (node (node (lf 1279039888305635348) (lf 1008922871206674456) (lf 972867686445547556) (lf 1279039888305635348)) (node (lf 104466155454634) (lf 9150620987438333214772) (lf 104466155454634) (lf 104466155454634)) (node (lf 1585320401054597152) (lf 1103458883646619656) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3228009) (lf 6272586616372495335436) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1409392645) (lf 954862086109429812) (lf 828750302298767380) (lf 1409392645)) (node (lf 15369412773) (lf 10469572636) (lf 909835983359918150) (lf 15369412773)) (node (lf 56630687899719) (lf 139653413290086) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856716849) (lf 1103473179177041956) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302667) (lf 1117009263874179083) (lf 7969732112650693017622) (lf 1302667)) (node (lf 97318390243469) (lf 9150404810258172526636) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 139654083772488) (lf 1695823) (lf 1695823)) (node (lf 3260681) (lf 7453115184498247565320) (lf 3260681) (lf 3260681))) (node (node (lf 954862087519248516) (lf 918833285130780696) (lf 882806692772347936) (lf 954862087519248516)) (node (lf 20669964324) (lf 119859251150900) (lf 20669964324) (lf 20669964324)) (node (lf 53332287348821) (lf 15034171488) (lf 53332287348821) (lf 53332287348821)) (node (lf 3359031) (lf 7453250292487068925960) (lf 3359031) (lf 3359031))) (node (node (lf 4228128799) (lf 1785880) (lf 7305703380186586021930) (lf 4228128799)) (node (lf 140200686117039) (lf 105565330604086) (lf 140200686117039) (lf 140200686117039)) (node (lf 1603338648727093284) (lf 1103496267042521096) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3539321) (lf 7305649320498383061004) (lf 3539321) (lf 3539321)))) (node (node (node (lf 319495) (lf 1026920779927552054) (lf 7305658332095684329492) (lf 319495)) (node (lf 15503581351) (lf 1144030864054321180) (lf 15503581351) (lf 15503581351)) (node (lf 48933166964745) (lf 1116998268757917760) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007251) (lf 1103512761730449446) (lf 2007251) (lf 2007251))) (node (node (lf 3288473609) (lf 136354072559627) (lf 8781442895090918227990) (lf 3288473609)) (node (lf 7449468967) (lf 1116987273641525292) (lf 7449468967) (lf 7449468967)) (node (lf 1958095) (lf 9150611993433217990732) (lf 1958095) (lf 1958095)) (node (lf 3277077) (lf 6124994647185017716744) (lf 3277077) (lf 3277077))) (node (node (lf 48930482233367) (lf 14631256088) (lf 891800694129475616) (lf 48930482233367)) (node (lf 170428463505430) (lf 1144026467618357300) (lf 170428463505430) (lf 170428463505430)) (node (lf 66526963769417) (lf 1144040764222521440) (lf 66526963769417) (lf 66526963769417)) (node (lf 3490121) (lf 7969876220142187741192) (lf 3490121) (lf 3490121))) (node (node (lf 35736342749209) (lf 1080990361923141656) (lf 7305766433879904206896) (lf 35736342749209)) (node (lf 35738356162593) (lf 14631223350) (lf 35738356162593) (lf 35738356162593)) (node (lf 1612345848116068390) (lf 1103490769752735756) (lf 1612345848116068390) (lf 1612345848116068390)) (node (lf 9060286488) (lf 765688909446594572) (lf 9060286488) (lf 9060286488)))) (node (node (node (lf 352267) (lf 136351925075979) (lf 1071957876316946452) (lf 352267)) (node (lf 96768164659336) (lf 9150593952646429409308) (lf 96768164659336) (lf 96768164659336)) (node (lf 1486230763019452426) (lf 136352327729216) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 17114783975) (lf 16443179112) (lf 17114783975) (lf 17114783975))) (node (node (lf 1204243) (lf 16644137080) (lf 8781587010278994346006) (lf 1204243)) (node (lf 11215908654132681342992) (lf 1008900880974135340) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 132506252353681) (lf 1080983771564343380) (lf 132506252353681) (lf 132506252353681)) (node (lf 3178785) (lf 828747002958528520) (lf 3178785) (lf 3178785))) (node (node (lf 102814874558611) (lf 123151745351704) (lf 7969786163542802956324) (lf 102814874558611)) (node (lf 9076653868811560468630) (lf 14631206964) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101288655) (lf 136354877866086) (lf 15101288655) (lf 15101288655)) (node (lf 3424599) (lf 7231790286609372577804) (lf 3424599) (lf 3424599))) (node (node (lf 123708011454609) (lf 8486276978811053899804) (lf 891820490707484740) (lf 123708011454609)) (node (lf 13356277955) (lf 1116998273187381312) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243913) (lf 1103489670777962516) (lf 62129454243913) (lf 62129454243913)) (node (lf 1138712) (lf 7305793435686459179020) (lf 1138712) (lf 1138712)))))) (node (node (node (node (node (lf 548869) (lf 17046757400) (lf 891789699013197836) (lf 548869)) (node (lf 1008911880453079184) (lf 6715425576528734748700) (lf 936857586492899398) (lf 1008911880453079184)) (node (lf 14161600707) (lf 17047175240) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642313) (lf 134700107366420) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1663115) (lf 105562176667712) (lf 7674737328758622568468) (lf 1663115)) (node (lf 10994466657705893576714) (lf 9150611967044938924060) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8043708269824413548682) (lf 13690830920) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 206716307046488) (lf 1103500669115629636) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10403094675) (lf 139654620864632) (lf 882806692369694746) (lf 10403094675)) (node (lf 106114751783085) (lf 1008926174841929772) (lf 106114751783085) (lf 106114751783085)) (node (lf 1080987069898653840) (lf 8486529211176512684116) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3195173) (lf 7969687068957837836296) (lf 3195173) (lf 3195173))) (node (node (lf 120409073868947) (lf 17046241304) (lf 936849888569327652) (lf 120409073868947)) (node (lf 136902151184567) (lf 8486511179185817124916) (lf 136902151184567) (lf 136902151184567)) (node (lf 17114554575) (lf 17047617648) (lf 17114554575) (lf 17114554575)) (node (lf 3440993) (lf 5903633720499123699724) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335435) (lf 94567060275244) (lf 7969669061156398088212) (lf 1335435)) (node (lf 55528894341157) (lf 12483526684) (lf 891817186803892286) (lf 55528894341157)) (node (lf 125907840311429) (lf 125358956822628) (lf 125907840311429) (lf 125907840311429)) (node (lf 140203773452495) (lf 134700510019610) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7527046286980976582794) (lf 17046757448) (lf 7231844335302459260950) (lf 7527046286980976582794)) (node (lf 24741897609229) (lf 9150395803058917769260) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 1035953265466703944) (lf 112713566560397) (lf 112713566560397)) (node (lf 140204243271870) (lf 14496366680) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 117108525670547) (lf 94563771711512) (lf 7674593220167616217120) (lf 117108525670547)) (node (lf 12282405043) (lf 9150620983040286703660) (lf 12282405043) (lf 12282405043)) (node (lf 1098997070630109380) (lf 1117015860944044118) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3211569) (lf 7305649318299359805448) (lf 3211569) (lf 3211569))) (node (node (lf 88521223397517) (lf 1117009263874179096) (lf 972878685722574886) (lf 88521223397517)) (node (lf 1564735) (lf 9150666023434607001652) (lf 1564735) (lf 1564735)) (node (lf 123709555343520) (lf 1103469878763061256) (lf 123709555343520) (lf 123709555343520)) (node (lf 3457393) (lf 7231844329804901122060) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11074084997) (lf 12080701492) (lf 7969714097152671875092) (lf 11074084997)) (node (lf 125906229436549) (lf 8412634117704157593628) (lf 972891875701358672) (lf 125906229436549)) (node (lf 126457193447558) (lf 139654621249656) (lf 126457193447558) (lf 126457193447558)) (node (lf 132507192107217) (lf 1103489671851704356) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1695879) (lf 125353654517846) (lf 747680008495218710) (lf 1695879)) (node (lf 1062946280693907596) (lf 1035930180420157484) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731147) (lf 13690912844) (lf 7449731147) (lf 7449731147)) (node (lf 3244301) (lf 5903624711100845686792) (lf 3244301) (lf 3244301))) (node (node (lf 84023517438318590189256710) (lf 1026919677798285336) (lf 101165808025632) (lf 84023517438318590189256710)) (node (lf 101716973740181) (lf 918833285130944564) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769431) (lf 1080989269525135460) (lf 66526963769431) (lf 66526963769431)) (node (lf 3309887) (lf 7969786148149640167432) (lf 3309887) (lf 3309887))) (node (node (lf 10805829783) (lf 1035951066443415576) (lf 101166479114282) (lf 10805829783)) (node (lf 140200551866543) (lf 7822338321638029361206) (lf 140200551866543) (lf 140200551866543)) (node (lf 130307497435301) (lf 81373255860236) (lf 130307497435301) (lf 130307497435301)) (node (lf 9059893259) (lf 6272640659568023879692) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 1630343) (lf 1116992771199516683) (lf 828759098391920660) (lf 1630343)) (node (lf 12416508069) (lf 1008926173768187932) (lf 12416508069) (lf 12416508069)) (node (lf 57730333745221) (lf 1080983770222166080) (lf 57730333745221) (lf 57730333745221)) (node (lf 1859795) (lf 134701583761450) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 15033524320) (lf 101165136936982) (lf 9731940489)) (node (lf 16040468655) (lf 112161729380396) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192781) (lf 9150666036628746534988) (lf 62128917192781) (lf 62128917192781)) (node (lf 3424537) (lf 7231799291609604079624) (lf 3424537) (lf 3424537))) (node (node (lf 48930482233353) (lf 105558888153112) (lf 972865487422292000) (lf 48930482233353)) (node (lf 105015777091735) (lf 8486457135990288580660) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930389) (lf 1144046261780742240) (lf 136904298930389) (lf 136904298930389)) (node (lf 3457357) (lf 891787499989942280) (lf 3457357) (lf 3457357))) (node (node (lf 87045020344130017658339344) (lf 2080792) (lf 882802290967740464) (lf 87045020344130017658339344)) (node (lf 106115691389105) (lf 8855464076158700388406) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805189808295) (lf 1103464382010146836) (lf 135805189808295) (lf 135805189808295)) (node (lf 9060401176) (lf 7969786150348663422988) (lf 9060401176) (lf 9060401176))))) (node (node (node (node (lf 548899) (lf 819740903416971292) (lf 8781587004781436207116) (lf 548899)) (node (lf 2886000675) (lf 8486313007608072929308) (lf 111063023288394) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 13691732044) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177901) (lf 1103478675795738646) (lf 16175177901) (lf 16175177901))) (node (node (lf 81000833945388945089052676) (lf 12885426187) (lf 7674755343157132083220) (lf 81000833945388945089052676)) (node (lf 1342097980609806346) (lf 9150620974244193681436) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1679437) (lf 1008922871206674504) (lf 1679437) (lf 1679437)) (node (lf 136905775325369) (lf 1103500669249847366) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013723795) (lf 85767678558232) (lf 7969885237237047148570) (lf 12013723795)) (node (lf 132504104607919) (lf 1080983768879988780) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698569923) (lf 9150621005030519259220) (lf 14698569923) (lf 14698569923)) (node (lf 3227943) (lf 6125039683181291503624) (lf 3227943) (lf 3227943))) (node (node (lf 8043618172539877081226) (lf 1026932871938015256) (lf 7674728330355460833316) (lf 8043618172539877081226)) (node (lf 16711622837) (lf 8486529193584326639668) (lf 16711622837) (lf 16711622837)) (node (lf 139653010899102) (lf 16442884116) (lf 139653010899102) (lf 139653010899102)) (node (lf 3539297) (lf 6493929530858903093260) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1597603) (lf 11543085067) (lf 6272586620770541846548) (lf 1597603)) (node (lf 15369281699) (lf 8412580074508629049372) (lf 1071961172301643838) (lf 15369281699)) (node (lf 1026932878448541828) (lf 136354073100408) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1080995317645164718) (lf 96767761055776) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 647215) (lf 139651668074572) (lf 720658410730946582) (lf 647215)) (node (lf 1351104630041640972) (lf 819749695953223724) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130306155323533) (lf 15435874376) (lf 130306155323533) (lf 130306155323533)) (node (lf 3350935) (lf 5682227753418909384712) (lf 3350935) (lf 3350935))) (node (node (lf 117110136348821) (lf 1035922479140667416) (lf 7674611234566125731872) (lf 117110136348821)) (node (lf 12550856883) (lf 9150666019036560490540) (lf 12550856883) (lf 12550856883)) (node (lf 1098997070629994644) (lf 15435874390) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3326257) (lf 6494001586253917896712) (lf 3326257) (lf 3326257))) (node (node (lf 87971467575444) (lf 126450683002904) (lf 855775195645329446) (lf 87971467575444)) (node (lf 106115691405495) (lf 918836590779400246) (lf 106115691405495) (lf 106115691405495)) (node (lf 15504007363) (lf 1103478674856214536) (lf 15504007363) (lf 15504007363)) (node (lf 3252619) (lf 7969714092754625363980) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221601413) (lf 1116991672963498036) (lf 6493992585651732906004) (lf 13221601413)) (node (lf 10846928735012479320070) (lf 981901277468983324) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166964805) (lf 8855355995265201438784) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507124990160) (lf 134701181108260) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 7600842271574581133446) (lf 136348502523990) (lf 7305676347593705472022) (lf 7600842271574581133446)) (node (lf 3288719403) (lf 139650460385324) (lf 3288719403) (lf 3288719403)) (node (lf 1712335) (lf 1080983771027472460) (lf 1712335) (lf 1712335)) (node (lf 3162383) (lf 7305577260705321746440) (lf 3162383) (lf 3162383))) (node (node (lf 100065692762246) (lf 1116991671687872536) (lf 7305793446681575456800) (lf 100065692762246)) (node (lf 1098979476296319124) (lf 139650056912948) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526426882073) (lf 2080986) (lf 66526426882073) (lf 66526426882073)) (node (lf 3506497) (lf 936849886690279432) (lf 3506497) (lf 3506497))) (node (node (lf 12819095707) (lf 139653009899544) (lf 891806191687614506) (lf 12819095707)) (node (lf 7084410014100092207262) (lf 116560447045686) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9003074083391570215076) (lf 1103472078054785036) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 98965106622488) (lf 7674593209172499939340) (lf 98965106622488) (lf 98965106622488)))) (node (node (node (lf 9740205138888510980100) (lf 12483387478) (lf 792714905257377812) (lf 9740205138888510980100)) (node (lf 12416508041) (lf 1080983767806246940) (lf 12416508041) (lf 12416508041)) (node (lf 48933703852041) (lf 8855446067257749012544) (lf 48933703852041) (lf 48933703852041)) (node (lf 2040053) (lf 134701986414640) (lf 2040053) (lf 2040053))) (node (node (lf 10805715081) (lf 139653278367751) (lf 882787997316579350) (lf 10805715081)) (node (lf 12819226791) (lf 981901278542725164) (lf 12819226791) (lf 12819226791)) (node (lf 101553901350691461298454544) (lf 1026937269984608340) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3195163) (lf 7969669054559328321544) (lf 3195163) (lf 3195163))) (node (node (lf 10330573015638421438472) (lf 12885426200) (lf 7010528450110397169700) (lf 10330573015638421438472)) (node (lf 105015642742935) (lf 1144030865664933940) (lf 105015642742935) (lf 105015642742935)) (node (lf 16644776148) (lf 1144040764490956900) (lf 16644776148) (lf 16644776148)) (node (lf 3375445) (lf 936823496263729160) (lf 3375445) (lf 3375445))) (node (node (lf 87046201075363972785569808) (lf 837764099160244252) (lf 7969930285327948841008) (lf 87046201075363972785569808)) (node (lf 106115624272048) (lf 1144040761403949110) (lf 106115624272048) (lf 106115624272048)) (node (lf 1108012517094375590) (lf 87970862596116) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 123154362794008) (lf 882806691430170636) (lf 123154362794008) (lf 123154362794008))))) (node (node (node (node (lf 1204357) (lf 85771235803164) (lf 5903633724897170210836) (lf 1204357)) (node (lf 15235063971) (lf 1144013271868014620) (lf 130854232637544) (lf 15235063971)) (node (lf 55531042054213) (lf 14228602964) (lf 55531042054213) (lf 55531042054213)) (node (lf 1080994217999302828) (lf 1103490770423824406) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 112710479126669) (lf 9060401224) (lf 972858890352525332) (lf 112710479126669)) (node (lf 6862972516324592599178) (lf 17046929436) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 123151745466440) (lf 44535388872717) (lf 44535388872717)) (node (lf 1121531563521802424) (lf 1103512763877933126) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7748434236364146507923) (lf 1080949679992307736) (lf 7231862355198526914592) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 123156845821996) (lf 106114751766673) (lf 106114751766673)) (node (lf 186922882998340) (lf 9150666041026793046100) (lf 186922882998340) (lf 186922882998340)) (node (lf 3195179) (lf 7010483398720960593928) (lf 3195179) (lf 3195179))) (node (node (lf 15944730714125) (lf 139651667558424) (lf 891802893152731172) (lf 15944730714125)) (node (lf 105015911276699) (lf 1144039661758087220) (lf 105015911276699) (lf 105015911276699)) (node (lf 193520556769360) (lf 16443228222) (lf 193520556769360) (lf 193520556769360)) (node (lf 3506533) (lf 7969669056758351577100) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1409359877) (lf 102266662117428) (lf 693635713455046676) (lf 1409359877)) (node (lf 11611185285) (lf 9150449837458353291292) (lf 7969930296323065118788) (lf 11611185285)) (node (lf 1630279) (lf 139653279072356) (lf 1630279) (lf 1630279)) (node (lf 1974385) (lf 118757993938976) (lf 1974385) (lf 1974385))) (node (node (lf 1302673) (lf 1008922874092453972) (lf 828752501456273430) (lf 1302673)) (node (lf 95119232770189) (lf 8486322023603420708908) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027697804) (lf 16643981384) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3178761) (lf 6272523563778688778248) (lf 3178761) (lf 3178761))) (node (node (lf 954862087519248530) (lf 139649519812632) (lf 7674638256163890004000) (lf 954862087519248530)) (node (lf 12550824083) (lf 8264961099116549947444) (lf 12550824083) (lf 12550824083)) (node (lf 1540279456911376406) (lf 1117024657037197398) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3473717) (lf 8781397851398063046664) (lf 3473717) (lf 3473717))) (node (node (lf 1302559) (lf 123159932829720) (lf 936839988938145830) (lf 1302559)) (node (lf 106115691372719) (lf 12483739702) (lf 106115691372719) (lf 106115691372719)) (node (lf 57731139018789) (lf 1103490769484300296) (lf 57731139018789) (lf 57731139018789)) (node (lf 3449251) (lf 6493992581253686394892) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 100064618414134) (lf 738671709728833556) (lf 1105927)) (node (lf 12282290339) (lf 116558702215196) (lf 12282290339) (lf 12282290339)) (node (lf 57729796874311) (lf 9150539929242110165056) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506990543024) (lf 1103490771497566246) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 3288473613) (lf 1785867) (lf 7674638250666331865110) (lf 3288473613)) (node (lf 3154468903) (lf 105564659515436) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 1144037464345411660) (lf 16040714443) (lf 16040714443)) (node (lf 3326223) (lf 5682272789415183171592) (lf 3326223) (lf 3326223))) (node (node (lf 13745439023113) (lf 12214255640) (lf 7453376406470775062560) (lf 13745439023113)) (node (lf 34638307581975) (lf 112162266251316) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865737) (lf 125359358771296) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227975) (lf 7969849198544423469064) (lf 3227975) (lf 3227975))) (node (node (lf 1564831) (lf 1117018059967332376) (lf 972878686393663536) (lf 1564831)) (node (lf 9371810785588483047582) (lf 1008926175513018422) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 61029942616103) (lf 12349177868) (lf 61029942616103) (lf 61029942616103)) (node (lf 12483387416) (lf 7010528436916257636364) (lf 12483387416) (lf 12483387416)))) (node (node (node (lf 1138699) (lf 1523723) (lf 936849887495585812) (lf 1138699)) (node (lf 12416589961) (lf 8486511165991677591580) (lf 12416589961) (lf 12416589961)) (node (lf 99135754527527676485877768) (lf 1144039662563393600) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 17114800375) (lf 13960151120) (lf 17114800375) (lf 17114800375))) (node (node (lf 14027071633) (lf 139653412905062) (lf 8781541974282720559126) (lf 14027071633)) (node (lf 35737416622125) (lf 9150539918246993887276) (lf 35737416622125) (lf 35737416622125)) (node (lf 132506252353741) (lf 139652204511316) (lf 132506252353741) (lf 132506252353741)) (node (lf 3440925) (lf 6125012661583527231496) (lf 3440925) (lf 3440925))) (node (node (lf 1270031589404983306) (lf 112155286896664) (lf 828759099465662500) (lf 1270031589404983306)) (node (lf 9076653869361651925142) (lf 139650057027636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698569883) (lf 9150666049822886068324) (lf 14698569883) (lf 14698569883)) (node (lf 3539285) (lf 5903624713299868942348) (lf 3539285) (lf 3539285))) (node (node (lf 106113677893777) (lf 981879287236100124) (lf 972881985465417790) (lf 106113677893777)) (node (lf 106115221553312) (lf 9150666024534118629430) (lf 106115221553312) (lf 106115221553312)) (node (lf 66527500755045) (lf 134702523645972) (lf 66527500755045) (lf 66527500755045)) (node (lf 126453166161944) (lf 972878683977744396) (lf 126453166161944) (lf 126453166161944))))) (node (node (node (node (lf 1204359) (lf 1116978477548142603) (lf 7010438369321756573716) (lf 1204359)) (node (lf 12013887651) (lf 9150404801462079504412) (lf 882809987549134910) (lf 12013887651)) (node (lf 125907840311491) (lf 126456320278614) (lf 125907840311491) (lf 125907840311491)) (node (lf 132507192058063) (lf 10067181590) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 112711552966797) (lf 1105992) (lf 6125039690877872898070) (lf 112711552966797)) (node (lf 837765199679471754) (lf 981883686356418604) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1495239061920055308) (lf 131956025983048) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 17114783983) (lf 134704133898320) (lf 17114783983) (lf 17114783983))) (node (node (lf 46732801155093) (lf 864785690750451736) (lf 738678306798600224) (lf 46732801155093)) (node (lf 16174817457) (lf 8486529189186280128556) (lf 16174817457) (lf 16174817457)) (node (lf 119311307530437) (lf 1785942) (lf 119311307530437) (lf 119311307530437)) (node (lf 3440941) (lf 7969714090555602108424) (lf 3440941) (lf 3440941))) (node (node (lf 1279039888305635340) (lf 1026937269984591896) (lf 7969786164642314584102) (lf 1279039888305635340)) (node (lf 104466155454618) (lf 1144040761269731380) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101272273) (lf 1103463281693196296) (lf 15101272273) (lf 15101272273)) (node (lf 3309929) (lf 7305604284502109274124) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2483134469) (lf 954862086377865268) (lf 7231844334202947633172) (lf 2483134469)) (node (lf 15369281669) (lf 139648446300188) (lf 7969930297422576746566) (lf 15369281669)) (node (lf 56630687948871) (lf 16107651184) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454063665) (lf 1103475378200330276) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1433739) (lf 139652204945492) (lf 8781388851895389683734) (lf 1433739)) (node (lf 130304007577765) (lf 1144014372453400620) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465227) (lf 954875276960628812) (lf 5436465227) (lf 5436465227)) (node (lf 3293449) (lf 7674476113383164837896) (lf 3293449) (lf 3293449))) (node (node (lf 1237015) (lf 954862082686615576) (lf 891813892027105312) (lf 1237015)) (node (lf 20669964308) (lf 1026922981702271028) (lf 20669964308) (lf 20669964308)) (node (lf 48934106603593) (lf 1080987070501879904) (lf 48934106603593) (lf 48934106603593)) (node (lf 3424567) (lf 7969759126551875895304) (lf 3424567) (lf 3424567))) (node (node (lf 2080595991) (lf 131956025983000) (lf 7969786166841337839658) (lf 2080595991)) (node (lf 140200686117023) (lf 9150449851752004452406) (lf 140200686117023) (lf 140200686117023)) (node (lf 195719848296484) (lf 1103500665089097736) (lf 195719848296484) (lf 195719848296484)) (node (lf 3187075) (lf 7453223273088327909388) (lf 3187075) (lf 3187075)))) (node (node (node (lf 581639) (lf 1035927978913873974) (lf 8781397857995132813332) (lf 581639)) (node (lf 15503646887) (lf 119857237114908) (lf 15503646887) (lf 15503646887)) (node (lf 57729259986953) (lf 1008926176184107072) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007219) (lf 1103478677137915946) (lf 2007219) (lf 2007219))) (node (node (lf 5435957257) (lf 1026943867054456839) (lf 882806692101259286) (lf 5435957257)) (node (lf 7449600047) (lf 139649520042028) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 126457528238156) (lf 1712209) (lf 1712209)) (node (lf 3162391) (lf 6272568599774962565128) (lf 3162391) (lf 3162391))) (node (node (lf 48929945346057) (lf 125356808634392) (lf 8781541979780278698016) (lf 48929945346057)) (node (lf 170427993604118) (lf 954862082821095476) (lf 170427993604118) (lf 170427993604118)) (node (lf 53332287234073) (lf 131956428636256) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162443) (lf 882780300735184904) (lf 3162443) (lf 3162443))) (node (node (lf 35736342732825) (lf 1117019159478976536) (lf 7969849220534656024624) (lf 35736342732825)) (node (lf 175926223028272) (lf 1080983769551077430) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143526567) (lf 1103496267310956556) (lf 131407143526567) (lf 131407143526567)) (node (lf 9328721944) (lf 7010555458514021908492) (lf 9328721944) (lf 9328721944)))) (node (node (node (lf 614411) (lf 136351925231736) (lf 7969849205141493235732) (lf 614411)) (node (lf 101166211170440) (lf 1144037461124186140) (lf 101166211170440) (lf 101166211170440)) (node (lf 113813212455107) (lf 17047224384) (lf 113813212455107) (lf 113813212455107)) (node (lf 17114783927) (lf 1507432) (lf 17114783927) (lf 17114783927))) (node (node (lf 1543675923) (lf 2080779) (lf 972859989864153110) (lf 1543675923)) (node (lf 11216124826914795126800) (lf 1026915279752052780) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1080987069898670284) (lf 8412724220483030745172) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3211553) (lf 7010456377123196321800) (lf 3211553) (lf 3211553))) (node (node (lf 120407060603027) (lf 125351037042712) (lf 792723701350400036) (lf 120407060603027)) (node (lf 106115288719541) (lf 1080983769416859700) (lf 106115288719541) (lf 106115288719541)) (node (lf 17114603739) (lf 17047535718) (lf 17114603739) (lf 17114603739)) (node (lf 3490135) (lf 7305577262904345001996) (lf 3490135) (lf 3490135))) (node (node (lf 864779649745649808) (lf 94568469331996) (lf 909834889216999492) (lf 864779649745649808)) (node (lf 13624713411) (lf 112162668904520) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755017) (lf 1103490770289606676) (lf 66527500755017) (lf 66527500755017)) (node (lf 131950455947288) (lf 7674728317161321299980) (lf 131950455947288) (lf 131950455947288)))))) (node (node (node (node (node (lf 286731) (lf 17046790168) (lf 8781541968785162420236) (lf 286731)) (node (lf 1008911880453062800) (lf 7527082315773431414812) (lf 972886383511928902) (lf 1008911880453062800)) (node (lf 15235342531) (lf 954875283671515212) (lf 15235342531) (lf 15235342531)) (node (lf 13282196226605860044900) (lf 84672461881366) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1155085) (lf 1026926277217255488) (lf 7969885233938512265236) (lf 1155085)) (node (lf 10994466657705893576714) (lf 1144039660147474460) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 927853687049044106) (lf 1117004865827602504) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 25233924200) (lf 118760409858116) (lf 25233924200) (lf 25233924200))) (node (node (lf 12013707411) (lf 774704900767711256) (lf 972878684917268506) (lf 12013707411)) (node (lf 132503030849709) (lf 1026940573351444524) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698586323) (lf 125358553464916) (lf 14698586323) (lf 14698586323)) (node (lf 3227941) (lf 693629116385280008) (lf 3227941) (lf 3227941))) (node (node (lf 6862900449933387776138) (lf 954875276826345496) (lf 972878685588357156) (lf 6862900449933387776138)) (node (lf 16711622839) (lf 123157382692916) (lf 16711622839) (lf 16711622839)) (node (lf 17114554527) (lf 17047683192) (lf 17114554527) (lf 17114554527)) (node (lf 3473761) (lf 6051207673089068548108) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1597579) (lf 94567328825388) (lf 675621314945531924) (lf 1597579)) (node (lf 10773348923200854310916) (lf 1116994972639232028) (lf 8781541996272953114686) (lf 10773348923200854310916)) (node (lf 125908377182341) (lf 126458468450406) (lf 125908377182341) (lf 125908377182341)) (node (lf 140203773452463) (lf 1103472079396962336) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7527046286980775231620) (lf 17046790216) (lf 7305631311597431685142) (lf 7527046286980775231620)) (node (lf 26941055082509) (lf 1144013272941756460) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 15301640264) (lf 130305886871693) (lf 130305886871693)) (node (lf 3187075) (lf 134706147213416) (lf 3187075) (lf 3187075))) (node (node (lf 117110136283283) (lf 119858310512664) (lf 747685506053357600) (lf 117110136283283)) (node (lf 12550840499) (lf 1144040760732860460) (lf 12550840499) (lf 12550840499)) (node (lf 1098997070630109332) (lf 139653009899606) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3244337) (lf 7969732104954111623176) (lf 3244337) (lf 3244337))) (node (node (lf 86322065875085) (lf 139652204494872) (lf 101166210678822) (lf 86322065875085)) (node (lf 11732417495893667069982) (lf 1144046258827952180) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15504023779) (lf 1103472077786349576) (lf 15504023779) (lf 15504023779)) (node (lf 3482023) (lf 7305631306099873546252) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221568645) (lf 12080021515) (lf 720657311219318804) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 112160655638556) (lf 1071971067906293840) (lf 8412526040113556504708)) (node (lf 126457663250566) (lf 12885491776) (lf 126457663250566) (lf 126457663250566)) (node (lf 132507192107185) (lf 1103490771363348516) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1433759) (lf 126452897726550) (lf 8781397859094644441110) (lf 1433759)) (node (lf 1062944631225090188) (lf 12483657772) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449731143) (lf 139651667640396) (lf 7449731143) (lf 7449731143)) (node (lf 3260685) (lf 828743704423596040) (lf 3260685) (lf 3260685))) (node (node (lf 84023517546408279848181766) (lf 1035926877187244056) (lf 1071957877122252832) (lf 84023517546408279848181766)) (node (lf 99517816152213) (lf 1008905279020531764) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348761) (lf 15436824678) (lf 53332287348761) (lf 53332287348761)) (node (lf 3350935) (lf 792708308187611144) (lf 3350935) (lf 3350935))) (node (node (lf 12819112095) (lf 15033171992) (lf 1071957877793341482) (lf 12819112095)) (node (lf 140200551866527) (lf 112162400469046) (lf 140200551866527) (lf 140200551866527)) (node (lf 1099008066820260036) (lf 1103464381473275916) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 85770966892568) (lf 6494001588452941152268) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 1122313) (lf 1116992772475125814) (lf 7305703368091958116372) (lf 1122313)) (node (lf 11208532105) (lf 1026940572277702684) (lf 11208532105) (lf 11208532105)) (node (lf 48933166948361) (lf 8412724209487914467392) (lf 48933166948361) (lf 48933166948361)) (node (lf 1859763) (lf 12349472816) (lf 1859763) (lf 1859763))) (node (node (lf 10805715085) (lf 1117015861950873696) (lf 7969849206241004863510) (lf 10805715085)) (node (lf 11745452199) (lf 9150503889449974857772) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192777) (lf 1144046260438564940) (lf 62128917192777) (lf 62128917192777)) (node (lf 3490073) (lf 7305586267904576503816) (lf 3490073) (lf 3490073))) (node (node (lf 84628054144109948558278664) (lf 119859652853784) (lf 828753601907441700) (lf 84628054144109948558278664)) (node (lf 135802505339063) (lf 116560312827956) (lf 135802505339063) (lf 135802505339063)) (node (lf 136354476007636) (lf 126459138850916) (lf 136354476007636) (lf 136354476007636)) (node (lf 3490125) (lf 8781541966586139164680) (lf 3490125) (lf 3490125))) (node (node (lf 87046200935750735069642768) (lf 1117024657037197336) (lf 7674737344151785357360) (lf 87046200935750735069642768)) (node (lf 106115691389089) (lf 1144039661892304950) (lf 106115691389089) (lf 106115691389089)) (node (lf 1108016365720846534) (lf 82473304375316) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 9328836632) (lf 792710507210866700) (lf 9328836632) (lf 9328836632))))) (node (node (node (node (lf 77978150488493595035746308) (lf 102265051504668) (lf 972854492306014220) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 98966515908636) (lf 972891881070067792) (lf 11208532131)) (node (lf 1613893) (lf 1080976073238118476) (lf 1613893) (lf 1613893)) (node (lf 15906676941) (lf 134702523662358) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000834017446539126980612) (lf 1080969472745799744) (lf 7969930269934786052116) (lf 81000834017446539126980612)) (node (lf 102816082665643) (lf 1144040759659118620) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921925) (lf 14227767368) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905708437720) (lf 118760544075846) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14161207443) (lf 1026906483658555416) (lf 891797395594592282) (lf 14161207443)) (node (lf 12953460909) (lf 1117012565899018284) (lf 12953460909) (lf 12953460909)) (node (lf 14698569875) (lf 131955623329876) (lf 14698569875) (lf 14698569875)) (node (lf 3260711) (lf 6272613635771236352008) (lf 3260711) (lf 3260711))) (node (node (lf 1286173) (lf 13690830872) (lf 882795693897973796) (lf 1286173)) (node (lf 16711688377) (lf 125356405981236) (lf 16711688377) (lf 16711688377)) (node (lf 139653010800798) (lf 16443015204) (lf 139653010800798) (lf 139653010800798)) (node (lf 3391845) (lf 828744804203675660) (lf 3391845) (lf 3391845)))) (node (node (node (lf 7158066364012550996100) (lf 11543863340) (lf 7305604288900155785236) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 8486367050803601473564) (lf 7674737355146901635140) (lf 125905692565667)) (node (lf 1026937276495052932) (lf 15033909344) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1144046262788145326) (lf 1103489671583268896) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 81605370723245044590002182) (lf 116557561380948) (lf 8781370837496880168982) (lf 81605370723245044590002182)) (node (lf 1351106279510409228) (lf 981884785868062764) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130305886822541) (lf 1080990361923141704) (lf 130305886822541) (lf 130305886822541)) (node (lf 3449251) (lf 5903588682303826657288) (lf 3449251) (lf 3449251))) (node (node (lf 117110136283269) (lf 11543085080) (lf 765699904562872352) (lf 117110136283269)) (node (lf 12282388643) (lf 7527091336166825705524) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 16107044950) (lf 48934106488855) (lf 48934106488855)) (node (lf 3375413) (lf 7305658325498614562824) (lf 3375413) (lf 3375413))) (node (node (lf 87971467575436) (lf 704536) (lf 8781505954281794551846) (lf 87971467575436)) (node (lf 106115691405487) (lf 954865387798429750) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504007331) (lf 134702523547656) (lf 15504007331) (lf 15504007331)) (node (lf 3375481) (lf 720652913172807692) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11074183301) (lf 139650057461812) (lf 7305649324896429572116) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 8265096193911231774748) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259987013) (lf 9150503900445091135552) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507124990128) (lf 12349390886) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1187857) (lf 136347495612427) (lf 7969759134248457289750) (lf 1187857)) (node (lf 3288719399) (lf 8265006130714777223212) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 123158993305676) (lf 16040730831) (lf 16040730831)) (node (lf 3244303) (lf 7674512142180183867400) (lf 3244303) (lf 3244303))) (node (node (lf 100066162565254) (lf 139650056749080) (lf 7674728328156437577760) (lf 100066162565254)) (node (lf 1098977826827436180) (lf 918833285802065972) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287332425) (lf 1117024663613931632) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522881) (lf 972878683709308936) (lf 3522881) (lf 3522881))) (node (node (lf 1302683) (lf 1035953265466703896) (lf 972870984980430890) (lf 1302683)) (node (lf 9371810785588751548590) (lf 1144030865799151670) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1099008066820014244) (lf 1103473177566429196) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 98965375057944) (lf 747674510937079820) (lf 98965375057944) (lf 98965375057944)))) (node (node (node (lf 9740205143287027277830) (lf 14631256203) (lf 8781442893991406600212) (lf 9740205143287027277830)) (node (lf 12416589989) (lf 1117012564825276444) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874249) (lf 9150593972437638709312) (lf 57729796874249) (lf 57729796874249)) (node (lf 2007269) (lf 134703329247300) (lf 2007269) (lf 2007269))) (node (node (lf 11879456905) (lf 15435874315) (lf 7674737329858134196246) (lf 11879456905)) (node (lf 16040452263) (lf 8265096202707324796972) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573325) (lf 1035944469373567060) (lf 123709085573325) (lf 123709085573325)) (node (lf 3293467) (lf 675614717875765256) (lf 3293467) (lf 3293467))) (node (node (lf 1269787) (lf 1080969471201902616) (lf 7305676355290286866468) (lf 1269787)) (node (lf 135802505322663) (lf 119858847727668) (lf 135802505322663) (lf 135802505322663)) (node (lf 16644833497) (lf 131956697071716) (lf 16644833497) (lf 16644833497)) (node (lf 3391829) (lf 972852293282758664) (lf 3391829) (lf 3391829))) (node (node (lf 106113677910173) (lf 7084324429206577840156) (lf 936845486496284720) (lf 106113677910173)) (node (lf 106115624272032) (lf 131953610063926) (lf 106115624272032) (lf 106115624272032)) (node (lf 1108016365720617126) (lf 1103472078591655956) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 125353386082328) (lf 891813890684928012) (lf 125353386082328) (lf 125353386082328))))) (node (node (node (node (lf 1335429) (lf 119857237549084) (lf 6051207677487115059220) (lf 1335429)) (node (lf 11476983971) (lf 837769596718465052) (lf 7305793463174249873470) (lf 11476983971)) (node (lf 55530236715013) (lf 1080980471284629588) (lf 55530236715013) (lf 55530236715013)) (node (lf 1957999) (lf 114359276273686) (lf 1957999) (lf 1957999))) (node (node (lf 112711552868493) (lf 9328836680) (lf 5903651740395191353366) (lf 112711552868493)) (node (lf 783720904639398026) (lf 1144046257217339420) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1495239061920104516) (lf 704584) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 136905573990584) (lf 134703731245130) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1220629) (lf 1116978477548142616) (lf 7305649331493499338784) (lf 1220629)) (node (lf 132504104607917) (lf 8855446056262632734764) (lf 132504104607917) (lf 132504104607917)) (node (lf 186922882998292) (lf 1144046260975435860) (lf 186922882998292) (lf 186922882998292)) (node (lf 3244331) (lf 7231844327605877866504) (lf 3244331) (lf 3244331))) (node (node (lf 18143888187405) (lf 116554004594712) (lf 7969930278730879074340) (lf 18143888187405)) (node (lf 105015911211163) (lf 126455917625396) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556769312) (lf 16443375696) (lf 193520556769312) (lf 193520556769312)) (node (lf 3539301) (lf 675616916899020812) (lf 3539301) (lf 3539301)))) (node (node (node (lf 2483101701) (lf 864790088797028363) (lf 6125039689778361270292) (lf 2483101701)) (node (lf 15369347237) (lf 1144019868937879580) (lf 936856481612562500) (lf 15369347237)) (node (lf 47833655337027) (lf 15436562534) (lf 47833655337027) (lf 47833655337027)) (node (lf 62129856913489) (lf 134700912672800) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1433745) (lf 14227767307) (lf 7305649325995941199894) (lf 1433745)) (node (lf 130303739125925) (lf 100067101294636) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062962225558880396) (lf 2080840) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3211529) (lf 6493884492663606050824) (lf 3211529) (lf 3211529))) (node (node (lf 954862087049461892) (lf 819754091852234776) (lf 7969786161343779700768) (lf 954862087049461892)) (node (lf 6863008549520194945170) (lf 100067638165556) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1540279456911376406) (lf 1026943874973335648) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3506485) (lf 6494019600652427411464) (lf 3506485) (lf 3506485))) (node (node (lf 2214846491) (lf 125358956118040) (lf 8781587019075087368230) (lf 2214846491)) (node (lf 106115691372703) (lf 1080966177365033014) (lf 106115691372703) (lf 106115691372703)) (node (lf 195720049893444) (lf 108860778528776) (lf 195720049893444) (lf 195720049893444)) (node (lf 3473785) (lf 828752500785184780) (lf 3473785) (lf 3473785)))) (node (node (node (lf 73735) (lf 918834388870463542) (lf 8781388850795878055956) (lf 73735)) (node (lf 15503515811) (lf 8855392004271011168284) (lf 15503515811) (lf 15503515811)) (node (lf 44535120453641) (lf 119859653034048) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023669) (lf 1103496269055787046) (lf 2023669) (lf 2023669))) (node (node (lf 5435957261) (lf 1785995) (lf 7969786155846221561878) (lf 5435957261)) (node (lf 4228243499) (lf 9150449846254446313516) (lf 4228243499) (lf 4228243499)) (node (lf 1695943) (lf 8486529206778466173004) (lf 1695943) (lf 1695943)) (node (lf 3195157) (lf 5903633718300100444168) (lf 3195157) (lf 3195157))) (node (node (lf 48929945346069) (lf 112162668904472) (lf 7674737335355692335136) (lf 48929945346069)) (node (lf 1396149973036613654) (lf 8855355988668131672116) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 48933972287513) (lf 1144039664710877280) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293511) (lf 7305793433487435923464) (lf 3293511) (lf 3293511))) (node (node (lf 1318945) (lf 139653278367768) (lf 101166881767472) (lf 1318945)) (node (lf 9371806279240076607646) (lf 1026940574022533174) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 57731273252903) (lf 1103486371706159116) (lf 57731273252903) (lf 57731273252903)) (node (lf 105562176487448) (lf 7305676342096147333132) (lf 105562176487448) (lf 105562176487448)))) (node (node (node (lf 106507) (lf 1523851) (lf 972878684514615316) (lf 106507)) (node (lf 828759099600830600) (lf 123155772080156) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1663051) (lf 126456722931776) (lf 1663051) (lf 1663051)) (node (lf 16712130791) (lf 134704671424600) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027202705) (lf 16107044875) (lf 7969930271034297679894) (lf 14027202705)) (node (lf 35737416605713) (lf 1144030865128063020) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085556881) (lf 1026940576035799124) (lf 123709085556881) (lf 123709085556881)) (node (lf 3473693) (lf 6272586614173472079880) (lf 3473693) (lf 3473693))) (node (node (lf 102815008792731) (lf 116553870278680) (lf 7010555471708161441828) (lf 102815008792731)) (node (lf 9076626847213796245654) (lf 1026940573888315444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698504347) (lf 1144046262049177700) (lf 14698504347) (lf 14698504347)) (node (lf 3359063) (lf 6124985642184786214924) (lf 3359063) (lf 3359063))) (node (node (lf 123705863938193) (lf 8264916049926136627228) (lf 104465953521726) (lf 123705863938193)) (node (lf 1597507) (lf 119859653853248) (lf 1597507) (lf 1597507)) (node (lf 57731273498697) (lf 12349243412) (lf 57731273498697) (lf 57731273498697)) (node (lf 1105944) (lf 101164465848332) (lf 1105944) (lf 1105944))))) (node (node (node (node (lf 1335431) (lf 819749699509993516) (lf 7305586274501646270484) (lf 1335431)) (node (lf 15235113123) (lf 954865386053599260) (lf 7453376422963449479230) (lf 15235113123)) (node (lf 125908377182403) (lf 1523798) (lf 125908377182403) (lf 125908377182403)) (node (lf 132507192058031) (lf 93468823470106) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6346382602072256233604) (lf 589835) (lf 6493974572352735019030) (lf 6346382602072256233604)) (node (lf 1417261) (lf 8412526040109193527340) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 1026943867054456904) (lf 114912724082885) (lf 114912724082885)) (node (lf 140204310388927) (lf 13959495760) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 46732801187861) (lf 94562832187416) (lf 6272640670563140157472) (lf 46732801187861)) (node (lf 16174686353) (lf 125355869110316) (lf 16174686353) (lf 16174686353)) (node (lf 119311307530389) (lf 131956025983062) (lf 119311307530389) (lf 119311307530389)) (node (lf 3457325) (lf 720650714149552136) (lf 3457325) (lf 3457325))) (node (node (lf 1279038238836817932) (lf 1035944469373550616) (lf 792724800862027814) (lf 1279038238836817932)) (node (lf 104466155389082) (lf 131953475846196) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101272225) (lf 81372987424776) (lf 15101272225) (lf 15101272225)) (node (lf 3285391) (lf 6051252709085342334988) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 119858847449099) (lf 7305631310497920057364) (lf 2483200005)) (node (lf 99517413499013) (lf 7822338307344378200092) (lf 936857581124190278) (lf 99517413499013)) (node (lf 98531217785703672605851654) (lf 16644522104) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1657386792662138960) (lf 1103478676735262756) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1695883) (lf 14630436875) (lf 6494001593950499291158) (lf 1695883)) (node (lf 130304007577741) (lf 918836590108311596) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 981901280690208844) (lf 5436465223) (lf 5436465223)) (node (lf 3326217) (lf 7969624018563054534664) (lf 3326217) (lf 3326217))) (node (node (lf 47832447000599) (lf 98961818288152) (lf 909828290536620064) (lf 47832447000599)) (node (lf 169328347742228) (lf 12483723316) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526426882133) (lf 139653010899040) (lf 66526426882133) (lf 66526426882133)) (node (lf 3506487) (lf 7305703361494888349704) (lf 3506487) (lf 3506487))) (node (node (lf 4228112411) (lf 136354072559640) (lf 792726999885283370) (lf 4228112411)) (node (lf 105015911309487) (lf 1144019870682710070) (lf 105015911309487) (lf 105015911309487)) (node (lf 1603338648727093284) (lf 134699302060040) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3219847) (lf 7674584201973245181964) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122439) (lf 1035927979182309430) (lf 6494019607249497178132) (lf 1122439)) (node (lf 127005875298467) (lf 1008892084881113116) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852101) (lf 1026940574693621824) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023651) (lf 12349423658) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 1026943869403299936) (lf 891813891356016662) (lf 3288604689)) (node (lf 11879702699) (lf 918828887755554860) (lf 11879702699) (lf 11879702699)) (node (lf 62127843434569) (lf 131955086458956) (lf 62127843434569) (lf 62127843434569)) (node (lf 3277079) (lf 6493929528659879837704) (lf 3277079) (lf 3277079))) (node (node (lf 18143619751945) (lf 1523736) (lf 909815092638990368) (lf 18143619751945)) (node (lf 105015777091763) (lf 981901279079596084) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769369) (lf 136354475212896) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195211) (lf 7453376393276635529224) (lf 3195211) (lf 3195211))) (node (node (lf 53328528777241) (lf 139653412601880) (lf 7305793455477668479024) (lf 53328528777241)) (node (lf 175926223028256) (lf 123157516910646) (lf 175926223028256) (lf 175926223028256)) (node (lf 127008828350631) (lf 1103500665357533196) (lf 127008828350631) (lf 127008828350631)) (node (lf 112159514787864) (lf 7305703363693911605260) (lf 112159514787864) (lf 112159514787864)))) (node (node (node (lf 1155211) (lf 17047175307) (lf 7453367392674450538516) (lf 1155211)) (node (lf 101166882275464) (lf 8486529180390187106332) (lf 101166882275464) (lf 101166882275464)) (node (lf 120410416455883) (lf 9150666030031676768320) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577781943) (lf 134702925938750) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 2080907) (lf 6272613645666841002010) (lf 1812111379)) (node (lf 11216124835161333678096) (lf 11543429164) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1008921229322190992) (lf 123159530176596) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3244321) (lf 7305604282303086018568) (lf 3244321) (lf 3244321))) (node (node (lf 120409073885339) (lf 589848) (lf 855785095276511268) (lf 120409073885339)) (node (lf 12416639157) (lf 1117012566435889204) (lf 12416639157) (lf 12416639157)) (node (lf 15101288607) (lf 9150666050922397696102) (lf 15101288607) (lf 15101288607)) (node (lf 3227993) (lf 7453151215494289850380) (lf 3227993) (lf 3227993))) (node (node (lf 1008894837821505680) (lf 8855211860285916020764) (lf 936856486981271620) (lf 1008894837821505680)) (node (lf 14161584323) (lf 1523784) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642341) (lf 108861583835156) (lf 66528037642341) (lf 66528037642341)) (node (lf 131950724382744) (lf 882782499758440460) (lf 131950724382744) (lf 131950724382744)))))))
set_option maxRecDepth 524288 in
private def p33513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a6a9a1d34300d14e360e292f980c24be298dc103029b01840a6471f8f4e1c7a38ac0db2635053e030814e829301840e28148849f016c38b824f0e293ea67d4819303223dfa7d4cfa9032a41029c5c2d101be0f6c17d471380c207140a7428d8e260a3293ac5a124e94e262d18200a70f07242cf81fe8893019422453858b3e4e0e0e4858ea7034a1c2c7537f81ea14023a2c7810e891d863a387608dd71b043de86ea8e1b01dc06a82a7007a022a127c7ad0f7e1c1c3868725044e093c2f982fca6fb03f40a98142a6f700ac21853798102073c9b752638106498a935c04724d54b8e1758632815f02bc31d92e28be3135c2f85377854e4dd606a92e6a6e7016c12746d18da202ba9b8c0f7099603329b7c0f726db1334066536b861203329b4c30b01991b6e3cf86da8ea71d4c35a47ab8f561d443a783e2a6af015c9ab5367853e0bea9b2c3f908f54ba616a92e88ebf1efc3af536381060b7c0664489810a122218cc31901994d8607981fe86db0db41eb448b810a122a9afc06305c203329aec4cd0b2100061aa8000a6ab4d54245535b8066023a9acc6b90e2d4d5e17f928f25d14d5601080cca6a703a432a46cd815e1b343de86b500d94d4636680aea5c74b8c17f534f863a0fc2976d2ed049d49ee027927aa5ef015c97b534d8d721c9a037c15901b2015c03752f7806e01a2388c15901b20b3c00046e187b60bfa000c05700021e04388824d0016000c97b400180ae1af437080008e871e7c3a152ff81064bfa9a5c103268d4d260658502a68f01840e9814aa657040c9955345a67e0f8a9a1d32503c94d061b183f08e331ae4362428580f60a12364c7190f021b22989c07f01d20aec989533f8f661d2a353c6a70ed54cf699d894916ce046c507533ba676046408e8a54a677268408f8912a5fb4bf40f446b38d661dca946c5050b2d1ece3da87b28da71b4c057476f8f821dba389c713251a0bea99cc38307d94cde1318372a66b07e41f85333839a0f5a998c5f524bd4cbe1fa92df81ce4b7a36bc6d70f7e1ada996c4cf01991ab607286aca65701840e8836502914ca63de8712a64f1eb438653258dfe1ae63d686b8a637016c98d532381ea168c102532181920f5a98fc33b25ab4b5434353098e2a4c2417e531d8086081a98dc03500d11b0e3df86c2a5cb4b9417e53138096027a143c07b00b6083498982870e164c663df8714a62f07e41fa470980b64c4a36ac0d5054e0bf2356c07f0082027a355c9fb141a089453f46a7815e1ab436a40058e121c4435386ab0d6a1d5c00246cf8d9e02ba002c00500d91d563d68754a62b07440308365029d4c4e106824ea6230334011814aa61f040436f400180d200040a1530d81160bec985c6c326131efc3925307810a4c1626480cc8dbf02bc36886df02851cae355872a800b001421f52df80fe06a496f46dd8f7a1b72981c059006e03640ac92e180d202bc97086b4a6031ef438446ed8f7e1bb297fc21105391d4e3de8752a5fb02bc97086faa5f70f5c17183f4a5f3040c0a452f7828601a497ac6dd0f7a1ad2979c6fd25e31efc36b52eb81064baa93ec08524f94bbe3558710a5db1c4405786ab0da54bae1748298a5d3083412652e785f64b9605792e38e464b863de86cca5bf012404f47a58a4604da358c6b10f494b764928549123d0f4611d9294831b02040c643cf87a2031c1e752a38c361a9210dc55b09ce181495142198432086c33550f5a1ea43042ea90f2a5b719d4348c66d071e1a42359c6b30f714b660ef8596a5af17f434252d58f621cc63e08730a5a319cc96852d3887614c2968c32506994b3e065858ea59b19b434852cb842a00ba3e1c1e307bd1cee3e1873a8e6707841ef46af8e660f7c357874aa59304fc1ad47718dea1ed43b852c78cea1a92962c58125711b9e35986e68d1f19b434752c383f216923b6c76d0eef1f0c3bb52c1873a0e7c1998296a57f4adc33552bd8dea4aee3da8732a5730c8418680cca56f00a401585b0a56b02540fb81aea567087c1758296a56307d404a81aea55f151c956c13f0a654aae1748294a5530b9c14b52a78c1e108425852a58cbe19642b2868ea5471a14950c5950a0b1ecc3da878489fb13f405c8504a53f19bc292529d8a7a145294dc015005610aa109c21304220e8294cc39d0742020c10882e9052d4a5e1d9839ca52b19cc1c4834aa2c34a548ac845522c14a56235845922ad4a4e9498f6b08aa3d8a949d2851eda11647b0529185fa4a3e384928d8f7a1c8a945c0b5251302e42c55287817203240ff528588d6114c7b2444180ca110236fc79f0dbd4a0e193834aa50302fc062802e842b084c10a866aa4ff01942688440a4fb134c24545898cea162293dc349026149e6326865505ca49de26d80cca4eb1334939c1c90b151a5633b8694840f03b4039c05f00e5080610380b504011a5e3368696a4e319b433a8692a4df03cc191526d8ce608ec2e75269810a0ff4934458d8996110e03283fb088516262c680c90b1149ae02f80f100e549a624f84c90909499e1228231005d49962af8688a4c70bac14c5261842e0a5292fc68724bb16e492dc7b10f1f1f043c752598c261a6a92bc54d0d1149560898188a4a71424285802ea4a30be4321524f842e0b9c130524d8a861384924524b85f20aa2669c4e309ce334a924c43b08e5) (ReplayFast.packedGroup 6 0x527e0228072a93b180c2ff8cae995317e42fe85f51951526e2ff85bf24b61a1aa4cd24f04f5525ea4480cd01020e827bdc491091e3deaa4ac6b10f6d524e31d9308a9230b341678fc4a91f013c09b548d8bc6098231bc637195d4f460de93d0a8f700f4a3d548b85c60f3238cc7190115522604182e90199521e088818ca90b0834142548384160a9414254818b5a19fc335547f817202dc351862ea8fb0b3410582a1050951ee24882a7011e4c2c17e54798c760bfaa3bc1cb02160542a22c4d1288951d60e6839705d20f32a39c397255551c633c83810d25506ea0d85948def022424e86f7033d51be1d28283073551b61e98395278d51ae15f946981d2028aa33d2bb0e9551961d6832d0735518e04e81b2a8c30b8c1eb545f87ea4f042d2545d8a76145aa2dc78f0b71516618783f4a8af0e341a65455871e1a5aa29c2330695514633c92cc827704140c341358276005409a544f8cca171aa26c2e907a9512e2bd8486a893141c29254478aca50eaa22c403089110ce3048654885310a400c8432a88703ac05154418d1e197c2e4543f8e720ceaa1ec6670b9950ee2838526a8730c9c1d054378f1e16daa1ac5070a5550ce120834ea86305fc0d8542f8ec61e0aa16c31d0c9d50ae11d8350a85310842e65427a842145aa12c1f907dd508e2d5802ea8431dcca0fc7b90d11507618e83f4a8371e0c3b78516a833078c2cd5417825614aaa0ac5ab0b5200ba18cc5510a2e145408b840f036612e40eb84dd0b350c1e1838318a827188c0665411a67e0f7aa07c1f703e20332a06c12d069d502e17c82aaa81308ec1a55407874a0f7aa02c211052d4ffe03e807727fd500e18783eca8034bbc37a53ff89ca12629fec2f303ae0fc2999c6a10739067603c807703c20672977c7b30d111d5e26684fb01991d56174839726651bde3b286f6800f016c3ab875525de1b3c0039372a7f701f4262875ca7f301fc07380cca7ef013405053f58912122c1fe84b8a7e70fe422e8753887e1d4c03653f185a60b747ee53ef839203d49b653ed8076016406993ed0f421b7436053ed832e022a9f5c03901b611a403653e9808202829f3c613096d4f962ba9254a6130a841059308a7c7032c28053e1868a1c5a1b0c14d06c24eaa9efc1d102954f7601b806ca7b713342c7436b85c60c8a1b0c36106d6101e20384050cd54f6638b842aa7af132c22443a78e860e9a9eac32506954f4e2d08204a7a304040b853c7a78e0f4a9e7c03300d14f3606584fe8c97192c34d53cb83aa0f329e4c60b0d354f1e1ea832d07414f1630682c6a7870ec406653c185c607549b753bf83aa49da383c20b050a1c1c11353bd826604ec083834aa72307440309390a7771c5c21753b98066064c9a1527785e249da9dbc4d7088d1b1636c86c4a76b4c940f353b387f64ec626b8440a75f132c9d353ad892a02329d5c4cb08814ea619d87310e920f729d3c3fb08814e961fd842aa74700b421653a185f22e7a948c2cf0baa18e49489372a73f00a41235359a6b20a129cec59f0d1d4e6e0e8814ea7330854123539789b2110a9bec6730cda0e429bbc1d125f14c26166930905094dc635182f107a94d96014810d069a091a9adc6b900d14d5e07584ab01454d461fd842e851b0a8c166807b0f82000c146530d80f60a84105828c8e2f10041ff866a8e0f1c1c38b5303859e4bb606a803d054e1f02942c0f509fd0de6081814a86e30dc43318378851b0b3414647c180ee4c323dfc07726ed1ef602d92ec8f6b0b3c9ab400580ba00123d6c1b926051b8616886e08f4f01f49b247a183724df23cfc06526e11c460dc87108f3b01dc9ad428785aa0a1a3cdc46d250901b602b806c80d3015c034406b80ae01aa126c05b0499023e03b808e851701ec145417180f205c20bac07902e910fe02e843e811701dc045417380f205ca129c05b04a5094602d8250828b01640a2414780b2051a0a1c059028511e603e8478811b01dc046479989ca125a23dc07d08f50a2603d82888ef71ed43bd473d8f6a1cf2372c7b50dc91e463da87908ec71f043b1471b8f821c6a379c7c10de51e2e3d6879a8eff1eb43bf47078f5a1c1a36cc7ad0db11d763de93508ea31ef43ae474f8ea21d3a39cc7510e711be63a886f88dd31d4437447898f161e223bec78b0ef91dce3c587728ecf1e2c3b3475b8f161d6a3c9c7a70f311d963d387648eb31e9c3ac476b8f4e1e4a3a3c7470ed51e063c087a08e0b1e043ce47018f3e1c02007c7bf001d1aa63df8704801f1aa4007534381b2015c9a143a7837e0b5c1d352e980b64ba2959c08325654aa604192a8a557020c95546958cda1a52242c0850909029e03f80a6814701fc05145c98cde17221a7c673069d121e042848684c3018c130429d81060a7214ac08305290a5e04182968533020c14c52618106498214dc0830535149e338852682a301840a840a180fe028204fc07f013d029603f80a4829701840a545c78cde171a2e7c66f0b9d172e33785ca8b9b19bc2e6452d8ce214b2294c6710a51149633885248a5719c4295434d8ce60d321a8c67306a10d2e339834a8d2719b43495255810249520c4c0810311061e0408186831702040c5444580ca1112223c065088d4e5633b868ea50719cc941527f880649fa9c9c047040d493e031924ea7230bc4996538f8c1e)) (q (ReplayFast.packedGroup 6 0x11e244ac7b10e620cea444c8891d8a3aa40c98ec29113222475781951de522260cb81911d591fde11285be8d8b023436281208fe7019402f8f4b08aa3d423e9c06500be3b4c22a8ecc800b1fdc3f987d300091b5e1c39450800b22243f980c11e1a02cc10286d72aa2037406280c100ca018c03090ad214e42742c784bf0bae00143a9889526e51d4e00680030ea5225616d82d9215e1a8c85148899112018402f8da291131fcc3fb87d3912a1fcc44487d325991fce0608f0d01661fdc10286d711124b34aac95572a92556c09f83870fe5556e032806100be3bbc22a8ee6aab30194030846f08ae43cc0ac915aaaaf019402f8f1f08aa3c62aaac31707e92176030805f10b9550e22b846323f54d3633c83852599446e308869a9e1b22243484895827e2252463d43f0b71226e9a682fc8daf222436b488fa1763c9c0ac911a8fb71f6c44788c10aba2252447c5470a96226a3edc7ed0fb6150c3f24889818a030444446d78dae1a3a444c6750b1d221e7a7815b1dc11b5e06280c10dae163a42ec85910ba3b1c030805f110b054c770485d80c2216402f8f1290b321640ac815f2035216681d81552141215677581531d9d1f5e0aa90e08fa70e1c42a47d18d361f3606280b30a06182c27f46d78a72030405986752a720e3434882050fa21b5c3f687d70f9a07843e38595018a03043c18731067a045c3e9858b10a305fc0d646d78fa21b5ca9c83870cea1a443f9885103c619d406280b300ca018402f88c1113604fc7758ee70a0610ecaa388e090a319d4a9c8691070e1f443f986d710a22224032806100be2214440813f2a852146a9c86750d220e1c3e887f32a7a551c443888f018a02cc03088851102140c09f860121f11fce42c81e310a11f4636b80c1016619d4a9c8691040a0e1c062806500c6017c7868f1f1e363c642eb87d110ba551c28147d18cea54e41c380c101661a4410286d700be1f440328f191e3e018c78685d700c23b5c1aa813f1e2a1a8c2f788c68fa3017c0328f191e3e018c78685d700c23b5c3e887f306aa17bc3518f14aaa71cc419e555191361f6c0f188808daf1b5c2b4514b86aa452aaa7c15902be408aaa6c33d2a974aec3c246d7816619d4a9c8691070e19b406286d70a064f2427f55499182078c442554780ca018c30d85ee8daf0304059820500c2551c36b889b0fb6220442a889503c604fc854554780ca018c03091b5247e43e48b181590fa255041aa85ef0d4648aa36bc513018202cc102806500c2117423490ef22ae48bc06c81590a461fb43eb87d10fca42140f08141006a048436b8068aa8b54f4217554388763b9a404c3b307e11f8640487e0aa831fcc3ed843b0fc950f63088241287a0d2aa9fc6110b9d54f603280632a77169c2f655398cea4b323b6d5370eda4abaa9bc11d28b954d616787bcaa6700149b955318cca19a4110552f8222041c0d6552d853a54ae196839caa53082416d9372aa4f0104072807286db0bb41b65525817202dc3518632890b0ff4242552381fe06540b855218cfa1a92a8fc57503195476205866aaa3702cc05883fd00a200ba129c2d504a55046213804f0b992d8ea08868a94a306bc0d981050319251626a840b090d20ee0a5837a9023204441d890f023a294241dc119023e2672408c9451416046c5b147e18f8e1f8408f87cc901320ec404811d102120ee08d811910754c460309310aa3350dc3d841a181120682a8bc6750d1d5456284842caa2719e41c38692aa23104c30185b6aa1f071ca44550d882a50daa85c1af035a012405155098b4e171aa83c5f70b6e125ca82c7670f29540e1958127069d5406309809d058906860d087710a314dee00a937aa9ff0134053543fa87e1e5aa7ec731067d53ee03f80830c2209041634e6784660b0272fc23306a12086410807f0106375473382a31cbd53e68e28ff70546475aa7bd2cd0cea21faa7ac11b29b14a8e33d92a2a9e70e9435254f1892247faa77c1170a2d4ee60db93b8a9db19dc96654eb883216daa74c7730a29539e20c8514a9cb0c7432a54e38ab2538608e94dc904f04fc4134fa38c163e8aa6fc11f29bb0cf4a6dc73922ef1eec34448718bfe497a436c237058120f603f8083062e43fa3eac119067918661c7861910f91e0603f8081107918661c487d5106a18644078119067a1cdc3b9878110d6204c4374781a9b221b230cc8350faa01fc04094d303f221c493287b10e620cf408b81b0898b131430c87810da540b6112925e9fbb0a941508fdc9f733ee415191769f47021403f84f509693de6041902d1ef2064c0ca90389ef340b403f80831ef206447d1483d83f206ba409c0850102533a3f1c813107a1f3c08f87e2907b046c08c883c90271f24405811d102553662a08516a9af145ca6ac33d0e721dd2a69c07f29a302040d754cf8a0e15e2a66c13d06b5532e358863ea98f01fc04194c6a1ff1834162502d80fe020c0408f9b21fe065c81654c980664fce26193f2a98f0c3c16254c58ce61a6aa61c503096953063598516a4bb497434254bfa0ee441c0ca8ff4a97b013405154bb843a087c33554b98cd6087c1d054b781aa037c75754b5839a0e5c0c354b381e652c60e380cca95f128c34d54ad81e652ae0e480cca95341d42319070a94f136422354a585be0ac4a51c211052952867fb803b20f1) (q (ReplayFast.packedGroup 6 0x56ce34d9547818a02cc25695470a0155f622a957c9b83017c6e0471186aa1c429dac159276a01a2ad8c2a7011d56be2d187ccaad755ac91755ad8c125422ad5c065246556a6760845d204d569e22a8ed28d4f1a9c27555a584120932ad1c7db2b1155c6345957108e556860ac903eab3f3b1c839845720e956763598514ab37561cab355959ede113cac48f5aab2711642328f56aac3019402f958f2ac1559eab3923108e248caab3c4672acd5646ac68e8d08ce3a02ac6c45108ba116c91c558b9d16118c740558580ca017cac5879b2b1a56147b0558d88b2116c7b6558bab165634ac2558b80ca017c9498f6ea5ab114422d959508ba56422f7d2d52b1617bcac95599841a1ef2acbc2d52905564e228845b2b2a564cac755958fb63a12ac9c45b08ba1144ac8c69b2b0e48e2ac7c45b2b1b117422b9244ab1717bc96a80650fa617bc96a80652b163a3492184692b1248c2384c2d50e11562e96a847108ce01949198e912b131a6cac3c0c5016612a4a288500ab0b01943e955738382000296ac5ef00ca017c96a92931eca019402f9561a5263dbc032805f2526114c7b652d58bde0314059806500be4b5428095612ae611642328f5728a2017c0328db50d3555ceab095730fb602cc062850128a21a6aabdc01f052d55ce032805f2adb3d942268f5caac302cc062850100be36f40328f630d363dbca28844f1eb5551e00894432a57183434d52d58bde019402f92d52a56550e7b18f5b089e3dbaa95d2d500ca017ca958f5708ca3d927a9c3cd1ea554ae02f844d08b23d7296ac4a923a31f6c34d51018e560bea843c15b037207aa466d2d50679230615182a71e411f961528f368fb7008400886710cde10ba2f7c7db0b3a17bc3f288c1119a421c225805f22023d742919556a203017c6df869aa10f17bc3f288c1119a017c7b648e782fe54aa466c05f0042004422a844f210e3d62460c7e50bde019402f802100223d844608461210e3d5a460c7e500be01947b247e58a721f6c2f788cd00ca0184460846308d2114447385650b3a43bc2cf915702b2200488087e491cf1144231840f0b3a0194030801d00224744877859f026e04cc8ab8349031e03640ac81b911ce4642460c7db0bde1674032802100222304843954323fd23062f787db119a16742cf95471182558429180652ada48bc22e9236aadb019422b956b88de48caab0c0d900ca018400e8011026e04cc3398349031e1a6caab956b08ae43a4ab0918aaad7036403090eb231a55860dc88e6aaaf0084008842f0c1e10aaaa3c06500420044843914d08ae453a843c523085e10ac307957291cf4ed497b48c1804200444608523085e10ac470c66f271d230603280611182115c874859f2ac123062ce90eb0b3e05648a747dbaaa21f6a459cf51089e3d223edc8b3119a1f6c22b845d210e55b447047db919a0014473805f118223842fe87db1edd230600288e7018a0304059806500be23042a4858f1ede3c342819292a10f10ec46048dfa10e1a2a459c8cd000a239c032805f11be555c45985552a8e3d8c918956788d2490aaabd55111be031406095570a49237e466800511ce17bc03295672ad6237c26e800511ce019402f88b30aaa159cabd556b919a00144739585116615542b3800511ce0194921956b0bfa2382ac2c8cd0bde0014473956700ca237e291842111be180c92187db919a00143ed88e6ab07554c3d85567818a02cc032805f0042004427f842b0a46560cab387d31ec1560e06280b309fe0084008842b0a46019402f957b8fa63d8aab3c06500be1e6a3e9c7d308da11bc92147d3a47a11c491f45ef80ca017c3e98ecd0bde42142379088a10f1ec43b7851a8bdf1f4c46685ee8fb7152446045ef80be019476680c5018202cc8448471210e167400288e70a0617f42f788e08fa71f4c22b845108ba116cab39095212216743e847d380be1f4c00287db0ade3b423e9c05f00c23b04abd8ec52b021f4c768558182b655fe29787e4aaf7167c2d08ed108a63b3a3e9c59d0fa542be35986848fa71f4c76748cd8b260014466909d215e00142b7957aaafb113c7ac557b80be3dacabccdbd0fa155de2d385c8aaeb19c434d5573803a0044a628136aae31d6c3dc556f85b20002ab6c0c50166116c922956d0a0555ae06280c10166019491e85ef0a0542beab5909d00ca55bcab8847108d242bc74687d1247942be0028065215e3a043e8922eaae3019491f87cd1d221a6aab7c00508a2117422d956f0ade48e2ab7c45b08ba55ac84e8005215e491475187d0aad74274ab5845108ba559c3e89090aadb031406085eeaad701946ff45ef9e1a163a2f5c5ef0cbe17aaab4c0c101660812ab3c021002219c4337842f1bf55596ab2847108b6482286ed0dd02b244eaab2d20708ba484aaaed55d2ac711a42289208aabb47ec22e9202a3a3481422891fea383470415191d08d8b065c36251018d161ebc3bb85309f3b3e7488081951f4d3e760cb81911f394276aae846f08da427400280650ade490aab0c1592299557ea8c868a919b156c2a188ccaabb42746dbc05f00ca36daaacc613013a12e2aabc5070b155546002856eaa930824a9a5547800a159a84ec0052139514601080110c16182421650af8a4615c284ec05f08aa115c229856f1edd3c3633d95469de74a343454ea987f2) (ReplayFast.packedGroup 6 0x23f2359c6b324ad442e416861111d54276295811706813d1e96685e90bce135c9d382650b953b86770860f11553b864758ee1105a184c4554ee180f601dc11282ad0e3a4aec19d4ea9865a0dca718c11d29b1383e33b86909b8319843474db7877254826d1c6670bd935ae32194950d1532c6334837699530c9c1ce4ca581d6029242ec4d505d618b23a9c7532a65094e1068252900b18042fd86051ad5200622b8e148ffb1f4c94947f387420ac494c479b8fa63db43cd8f6e8fa7563c3e947ef99ba104c65647ed8be61f8630085ff19611f6e6558ca919491f5e089951e8fa3017c07292768f9b03949f447c793e227e420c89f28f8b073c09d47ad8cd61c5c3a8c5af005d1c562a8925c8c7f0e841eb462b842e4aa2314c20f04c117be31480cb0c5510e6026809e80cb15042a3854d1a05018600c8440803b17d4008d5190d0d003e22c8eee8003003c0008011003a117422880612b4643b200ec05f001e01846d1401180c2017c00780112ab63baa008c001001e018422b845d21f1003e000801108a2115c22e800f246e0074aa8859d0039004600e9551001e0074000805f0b3a56d2007c439003a17bc31f800f02aa0194008805f23a2561c78d859f0add01963ed95570d35003e00e8065001e00462b28004801f003c00e80650d1a000401080110e2918fe00e863f0b2615bc31f8593000918fe2f78153003a003c000802100221fb431f868d0aca1c56aa295408c7f17bc0a98065803a20042b687150872007429c800100ca018c21095410fde17ac30186170d0a1edc35888051e1a18fc3fe471580020084008842d2a8254f433d88048d6f1c2c9b94479818a008425184868873000422a84571b8110de2bb818887d7037c7a3424b8d821d4423c41458a2219aa00ed58500024b5400e40c183ae01563c4859a803b17bc00e81572afe000200ec01d00be01546de80012b2a017c7b587150b4a1fb202ac0012ac2017c2d09578803b017c6de800f000217bc06080b302a63c7400e8f5b08963dac9e981170fa214b43f0401d8002558402f8dbd2b11003e2f7805f001e007402a815502ae3d3a02ac01d0002018402f8ee108b6438a00ec5ef022e003c42e805f0002018400e8ee11c1e115c3e387d6803b017c00785ef02aa36bc08b885d0f8e0152007c05f001e007402ac7f31e990076007805f1b5e1f442d0805f00c2003c77080011e2656042ce8f4e801f000406280b300ca115c22e800f01a20364aae956524223fdc8a284ab0b4613fa007c5ef006a01a4000845d08ae031405980650d6a1d44aae95652422003c2d184ff091a127c90684c31d51003ead185ef00c21f1435a86dd0d6e000422b803500c601548a090e123461e840dc80fd028a10dc21c800f04961d72000c0651b6e0004aae8db700ca0004738920908de5624902400180021eb43ed8db70f9a1a6a000c7ad0fb617bc6db80010f8e0fac00e81551c620f9c2cf95689c63007403280631c6246cc91f91eb244a0b3c06e95729c630194031846f2362479c91082cf01b655ca00ec06500c200723d6c0011b6e01943d695670f8e385240cc2f907c51f860fc83890fc11f1ead7869a87d71f1c1f580650f9a56bc40c8e15aad6118c234923e9033030c05980210022514419186130c2210b23e6c0652b361f4a3e3c69b0f5b01943ed8e910efb11a474041e7838255ba000c00100ca38c200ed0ef08de43ca000c01d0e2a36dc23780010bde036401a877d03cd1c562c9909c83cf019403090f2814306e49a1401d8002079c6db85ef00c2019487781b901fa057c06c80352b0a01a49da86b70b264bc409085130ad100060f38db70bde057c06c80b300ca018c0308011031e065c0c880a1236243bc800910b0372027c14f800126260acc8c891cb25ee082416a935880030074030806521de018c8d891e710321c5400086b524424ca4a5a9485239502866db806500c211bc8798db708de019403191b30bde063c6db846f0f8e065c0329005018200740c481e71b6e17bc05980110142027c3e69313056611bc03291c923b6129470a9195239a01f43d651db88de118cad551c9897a15dc70ac06524751f360dc801d0182061c237815f01b2019440c91c91c2a1f3425e923aa39302cc00880a1013e184c03284a52b161a6a70ac07b00fa47241cb8001243d2066032801d059e0b6416a91db296a46ea3e6c1b902be036401a805525c11f1e0c88065221d1eb616a87ac8efb06e49da45318a621df4a0f46c5837203649da41e783ce06e403080651c2a36dc2f7815f022e1b1434d95b32a8e06cc3e346c580c201940af80d9006a031405984ff091a43cc23490e900d212ac35b8f910d8656f20f3cdb70bde057c06c8035018a02cc0f384ff0f9a1234ae0869b022e0194030866f0fb638547408ddb036603f40cb86c5082a2062ae0c0c501661f3427f806509561a6c338866d1d02119c2b38e8ca7f70b4c9fd41e79b6e17bc0af80d9006a079c9add35b0dfd079e2c98db70bde057c06c81e72b6701942f78db72b66065cae095871ff611a480255c180ca376c34d55b3831e01940598011014212acae08e812b65570603284672b66167474655bd832e56f2adfc07b041a003aadec0d3011956ee01d8195024156e6332852aab6f1084a27d44f0a5556d6abe8f5d08963db2459c8b31e95)))) (q (q (ReplayFast.packedGroup 6 0x572c29555dfabbe172ab05c5c72c16173ab48c52b0526494ab47c5ed0bd25a3626c8440ad17031c0ea92c0ad13045ca6e5585acde1994ac2483b8cf20cb438ec39b073a18ac0bb817b10750aae38e874b07ba0f8c1d281d7073606cc141808705550f8630784212a110abe17c871d0e96492c1578283010e0e6c0d983a503ae0f82b43c32d07860e72b42c32d07860e6ab41c11d13c95a0617c84e70c0a35aab3fc2f928cd59f630b8640acf7169c2e556798232278ab3bc02f06661eb2b3ac7310ef159ceb3985ff0c0a329ab39cd6f0c0632cab26c3a51a92318c5858d4305f208949d45585884214ac30795850cce16ac205964b0916041406484c92c9a0622b38c60f2ae959be210966d8c1e171ab35c6890f621cc4af88b0aacd307842cb56678faa24bab32c7d513a1598e11285f7118d598634487b10e620cf4b2fc1172cbb15bca1d565b8ade1492b2cc5450ab6325ab2bc2db0f792c261128b08acab04fc7c2565381d2027ab28c62b0735593e2d585c6ac9b0214a0b802f07fa12e40d3852aac970e841ce82e9052d592633893c8ac8f04fc11290b4a9b714e408b94daac8b0e941cf564388d6119422c922eac834a34344563f881e14aa3c3c1190f0e067a92dd25b0d0958f6283852528760ff4b1dc051085958e62d5822d0b911b262d5822f0b91023e364808eac6f103c08b852aac6b141cb19c053009e14aab18c54519e158be336832d0cf219aaa72c60b29c952ce30694b2ac5b0cb41d1562b85e657eab14d02d1615589e3059450a75b2e3c5c38b55172e4eb45a45625823a145ab11c54f082a1452b10c053085d50de20c9436abd30974af4561f805a0a5a55ecabd160604fc49a561d8236253ab0dc6570cb2179ab0cc6630cce179aaf1d5e30f29585e1969465075a19e41c2862b06e5501e0eb9406ac2b14e4a8b5613863e1952b08c5cf0b921094a11560f863a0fb23c5c78b0d9d58362a28b5cac17199c94c56098cfe0ddab03c0c703f9581608e890aac07089444ac8950d11580618f80ccabff525c18f8652ab1b0254ac655fd8dae361a718d4d51c6157ee0eb83e28eeb1dd43748168abf319a41d15369863e4da2afbc53f16e157d6112943f0b7957ce02580a6abe3089419d551d88125472af7c53f15fd57b626a80ccabd70cb41d6839cabd319fc75455e7822e509aa15d42b052d57962a89426abc71dcc28d55e1aaa61d22aefc223067557763e682c8a75b13849d655dbab3a1a2299dc6870f621cc499d833c8a330cf428c8736a9030cb4a4044d18806134424355d9846e0b0aaebc3a10cba1a6a3b8c11f033e1dc4a2e55d593c6152c65a55d383c207744e155d19a76151468e55cfa9ba352aae6c08524a6149429383fd2b97049401754dba9b60cfaae4c48b099212e245bc085005e04c445b5485a90a28b264fd5c7193e15844e155c78ab6157c4be55c583c2244aae0d5c12b8756bc650855f12fd570665a95bf9abe150c69855bd83c229aaaddc5ff0c0232d2a0bc423282d56d61c18370ab67041409855b189ce166aad7c55b0a923482ad5c5491a51229600088a4ab470004451559b997636042fb8d76ab2b045c19e431986321a1aac2c0212b094d169a28688ab1f0c4c164558d826e06c2ac5c02b2b13006409b5585818a122aac0c40b091555fe10281ae86331ec43dc876f0f120c62abec0f5035d55e63b98794a8570b7ca15551f843e547aab9c53f0aaa325aab7c5512ad714fc69055678c0a1a12ab2c0f50a051abe357833caac31354317555d8b4e556a28cc7730a315236187948c856309fc158827caab719dc2f347fda9fa1ec23cdc7fd0f35519e19e946707c54cfe99f8686aaaf04744af5551862a0b22aa3c0c7040955162cd85058a0a1a2aaa0c415253954f618782c8aa6713d432a551f84221722a83c11f1529537e2a7853b192d53662a894dea96f070c06654b3862e1942a4ec2370b9d52563d88684a91b08dc164548583be25a244ec001113951e632b869aa8a319b434d542b85d6193a173c21705ce0a72a0fc66f0d354ffe2a785510a7632629f4d4d50a354ed61898654a6cb17cc4634fdd82064d923e0c0d50f813ee67ee8fb8a75b104ca83537181c651e2146c0d505191ed606d87b4a6b3199c1ce480189ba20023e8c07f0fa14bc607f95baa5c300f4ad852d580b656fa95ec45d2af94aa6ac69566a52717d4a4e527781ae4eb2930c2e329650a1616b82848dc3037c37047a789861e9a21bc1cf086d48ee01d95bca43f07140a5436d83a20db2906c0db296d476e177948ca3a307549b851cb871250aa3d0c0590f411e76068879ca3930c9c1cd47d7839e1f5a8d1c1cf27c9427617392609dc3129c15c87218e421da40514e238096091a70fc489090e141c45bc3fd0a55211e13a86528ed3005c00c82970196121a3b3c5d90ea51c8605b80b9052e00b424346f98df2211c770807d00ee01ec47b87690c1223ac11282ad0e3a1c8495d8767093623542078419116e141c84e4dc989b60bac0664787a57a0cf23b4c8f70c1a20b237cc84723921d943b486f911aa474440d91a30f0e3b84246807900ee13942cc81d71c3e472c6e4950b01d6388a8e8c07900ee067c08c87f8a39b13942ca51c991aa472477051cb82fe21d270fc07900ee01ec46a887502fe387c15c8dc8a3934ffc8d1c8e30afa) (ReplayFast.packedGroup 6 0x5fcb4a8b51168a0014109962f289a19a419a857909a6121c00c83fd2c164ffab17c17f018202cc5a8832d2da658bab73c66325995b96a2680b5038e542aa26c3a1289a0e72b71c2f90c812d1e00b8029168d5b860598cff1a42271c718c11d1c615b7e33496d38a1e592c00b8b46ac17523c2e54b71878620ea109c60f2c16109459a8212818303045d080b311c25abc0608b7116ce15445aa9683173d237e20788dead872d14afdd50b2ad702e42c74b71970e03065b8817f018231446c38b71018257ecab5568389ca4a82afdc17f18a202cc689855102fe3144b4194dcaad72dc40bf80c11ac231461d996d28183030463d88e116e205fc05996af018231446888d8319c21394b5f8d31283714ec2ca941b2bf61e32680c3d5258131460608d5e8ecf134c24340c196e205fc47080b32d5e1d9c62885510ed2154463c8c4b09ca537434481170f7203040d64c51ac625b0a3b3c8e116e21d9cab5876918d51d9e5b8817f01665abc5778c511a0233ac17c87672da31a24a6e87bb2bf7045c3a795fb03594a76208929cad87314c3b4c17f29ba45dc08b874f27fe06b400b81d72c960f7c33483a50af21da41cf56c1816e542a5b8cb7b16e2352ab5ec2570bd92dc669d8b710aa2537408e89baab931824abb54c38c12173a950d2a10d11513e5a892992c96005c016842b0b954ffe0d681b101ce028a97cc60901894a9e00b802d08552e163b78b850a2943ee023827aa18708f42e74d038b5616a4b5d4b859996104464d4b71816633e2109cb510c1e171c2e4841d04265aea5a9c60f0032026c21295c896a3199c2d5964a969f0e741cf8b2f0666250a5a3c1372d552d1605d968a966b01fc04280b1017e530a597c08100365b5a3ccc01f04420a4c06645898b124ffcb2c89a500ca33ca2c4c7992ad616224a1d6df2d751e6667587679a06152464646e581020094b254589994614f46924499a1c646947a791d522861c448fa4167a8ee054406392c0816702cc213841f02ce0c9c0968765069e08c444e96ba82cf02cc953850702fe15e426996a6818b592ca8f83a08167513c47080b3018a513c47096af09fa5ad433a8589254e141c409817f0b0a161c292852b2d4615e4b5e92f90a72045c002847709a21c841e286a3019a5574067826112862e7c59784e50b2a1e0c3c287630dca1e6424c8087035e075c9308b371292059c09f8b7282cf059c87790fb21864354263845105a61d9a597cb4f168a24ec5978b5309ce04fcb60494389fa2dc45a88b89166a250c5a38b85027e138cb60c43b21dd5aa61d992c709b6162c05d96c0ab0b134c244544fa89e0c9c096956984760d3aa27d2a72513141cb2d40c5ad520312932c4d30b1d2d5e2f685e704b618ba5a5cb57174a252c9328b4a818b5b0c06292a701670c9c096834d0a561d941a7838b0a12142c1229267016655a494452a78b122dea062d6950c1e5614a2792a7096e04ac04a8503018a5b442e356df81860a5ab6dd6db128615345b856c3ad8616240968ba2adbb0fbc13783f0adb7157c2a2893eadb3592c0d681b1002e07d405156c38ade14b2b55d6c7073a071c0d655cf973e18145a455cb968e18145c45289814606ca2c4d6ab0b124a24283817f0b0a5a9c2bc52898b12109c20f84212d5619bc94486750d361704a8b96930cd6148cb5183352b964a0493952899a765b0c2c484212d5615bc63192892b9e59646a556d7873a0e7c041957eab9f045cae756d58102020c1cf52898766149c33086a525125b3626d9272ad871624213841f08425aac1ec96c30cea545cb4985232d461d94ae595692d755b0eb5595c12d6a0ce41ec83910ade39e2b5dd57f005e5ade0bd964aad6b5a1c0bd96872d6e05dc0a55289836606b4a5e81772511577e0eb9640ab971d940d981ad297a05ec059802eaaff0ccc19a802e8ecb020403f81b08b135aacb5796bb0b12141c409817f0b0a161c292852b0af214e408b847711c2121c016964b0cc65af439083a50eca0cf439b878918965a7c2ca4765867a1cd439887650e920f7c0eb81e3035e021c4c7969f09311c86960839f016e1c84abf4589abbe162400296b52d465b0c295812b024a02fc26984d72502572c20656b591c25aacaef86652d6a07541d9858b2a2e02e428f82050366028c02585caabbf577cb6656d3873e0e7404186632d795b4630785a92b9601fcae456cf83c626eab66c52b022e149429c95cead970ecc1f756c989ce4942aefcd4b2d765964aef56c7835a06c40738204ad7f360c17c8b28abbf1a243d887310cca577aae4d5c9096d5aeeb558d3b0a0e204c0bf85850a5615e408b88e1090e00b4b2586632d7a5a1cb57833d0e5e1cc439d874917be5aec1d296bf162a31acb62c2f907b95b0e939858b29a65b060e7968aad7f348c96489c8ad7b0eccb5dd2c1073e5ae617586a4ad6f0cb41e1867d2ca20deab5ac6690cc20e740e796b38b16136c35256b187364acc33556af8cde5ab6304869aad573534b54c507102605fc2bc84d32d16163a932d26509c24a82b53c4212d4b0ff424356a38cde0ccc2d5866aad430994966530f80b24c3a64ec4e509c23272b4fc4e509c232cab4ed42f0b295a6e0fa83f0ad33263c27289e0ad2f19fc12e85a70bd15a563049450ad27198428e868ea9971edc27186052995572e33285ab0b52)) (q (ReplayFast.packedGroup 6 0x1c7c08b874f0cd206b40d8857903ae026c240969d07bd2b560bf855115422dcc34491770f621d3c3b7945d0a2a045c20c81ad16aa075c6ac93a107c514ee0028d4b0e2a3254472800502fe2e845948d310552089429d8d590676338439b841929d10aa659496bf044a4ea4154833a8e2b318c64a8ea90aa2239438a8d5918961064aed471596862b541128c790bfe1c52754c00518f532564728005192a34426acd3c90cba1c7a64acb67192a58c444a4c95844a2bc238fc17f0b0a1b94b0b929907420e74b25862b078e005c10f958d0f310aa61d28735073e1c7c14182a891cb239464a8d3a9a0710646654c95992a239419380051a0605dc6ac91c91a96579408b834f04224bba6acc3a51a96154434487b10f761dbc3a78515082a318c1ef81e312f1340e00283272d56045caf28d4a992b33e4472c17f2d0e0c9c94c92832c96007c00b83a10c5632a41e283c70dca19cc472869b0c16161464a91d12912211c18f827a91cb19cc05988e5168f185434d48e582fe0c9c94c964b003e0e843158ca9078e1614a448095035e03b4079827a8e43188c95c8213ad360332002c0050166084c6aa4533867a59d42994213800a3aa439088e51a7619b4059817f18a21a6c109861491cb1c840028ea9170e2c54b138d5d044a4d947078d588e43001469d8005162a3aa45c3822511ca05fc6908d03168e2dc45ef833b0b0e1cbc39d93ad0a0e15e439089c7074a4b229d6d44f168d340e0028c6b1ac2001458a96271aba0be40bf8ea9170e08943368675275a340cb2293a89d530014a0d8d608f470cb4b288ea88f2f1e5c3c7874f0f460f74a048640ac2f00a4b5b5355810a4d523b6c11d0679084e0bf96a90cd2592c283962716a100160028d4d04265b0c00296a90a0e585c6998bf31a261db44f24213800a2e8cb61800504261e560bf8d4c8eb71d6c3ca47918f221e12b82d477029a00a419a964aae07013c9cf56ff8a76539ab7ec62b0bd15be61c68692adef1d3c40c56ebaa4e09eab6fc07304f55b0eb6180051a9952e6a5c964aad8700145a3d6a90cd2141c5a356a982fe15e45a29264968f05fc94c8b4725062d141c0944cad3b0e945a7568b890255fab3ec17f064e5786372968b2899562625381ae800b562400246af871e0fba24bd417083655fa002c4970cda1a6c30580b32bc200143578d491a862c2c1128c9b09ce1804928945b0f451abe19c866d0d3619d40bf93ad0cd2340c2bc839f094e0e940d781b103ae045c3574005800a318aaf0c0052bc22dea3d5c7ab0c855786af08327025a515aaf0c0052bc22deaafad67d258d578633a838d0ad21a4a681c3330726340a002c4970cea19b40bf96cf0a0e204c2bc94170b0e120400296c72afe04b49d647c3abc21f0aaa6c7310dc5535626d92c6a75b1614372964b07420e7400b801f00520ba4a5d83c7019a141cac64b47968e592a2a1c3c5258e0bac8e44497ab1202cca0d94d5092e2e3c66c8ca71a0e13846a1817f0a0e34a42bc85850a86387c2ca81172a99125ea6a941b01662dc4b5493ad2d86138420995f502fe513c283857908ee58f424b85392d3957d6afa8b0aad872f1cb61872f198a1ddc957898ea75b19b40598b7b16ce05fc283869b0af2161430a847709a2121c9d6840b0c36556ab61d5f115c95aa65e08ad91692089419d872f0eee325c957897ea99f05fca67542fa85e125ab4cc1e312555a560bf96aaac5f04b4296834f00a61c5c216558998a205fcb5454d5a836144ca2794d516f5513e0bf96df16a215e4b2585850b0e0cd424395892d8d506e1c69538a5f3592c1d08029005a1444a5d4d03a58e322e175829696a3005c01496ea84270c9c1c596f8818306b40d78049026d02ce0608b510166084c5b34997932e322c2a38976992b510c9f781ae818303041098b51170d084e681817f064e5bf4a278d02818b5bdc64a854112f50306681817f16a2031406088452d2a084c5a880c51542340c0609695173e05fcb178b5518a213945a18b7305f2506a062cd0302fe0c9cb25801f018a340cb4c94df25f15a66193817f25324a0c65495fb168a5b0cab58204a5f30c9c681817f25f25a62a27c17f01660c9ca27569982fe31441939299069e045c28b876f0f0616542cb96ff03c65a62b7fcc7909ca312ab17c17f168a5bfcb17944d0cd25c069328578adff03040bf8b450b1e02fc06580b909a64b04a85857907ce198496656fdac96007c06255fb82fe0ec41f395fa9a07238468156fb819213fa681d6af1a05582e1d991c925df4bbc14b4d0396a2340c5bd4f478b4e3d1a681cd3b064e0f4468152ef8196162a681cd030166352467c85511996318c27292ef0f0a582a681c3271a06352aa04c617074a4b1a450c0011141340e1c6940882f708ec2e540c5864e183c062817b2de61b9468185c70b92107493356f9a5320d2ab7bc53d0aae26a24cbc5430aba265ab7ac3270dca00bc4a180c307aa4722b79c129048a0d3ab78c38d259954de2b4869696a302cc19c8b5111c254dcb6cc17f2dda592cb6c96ef802e00a409b56ed82fe19a419a857909a6121c00c96eb826e4ffab70c38f28391ea63c487a896a3030405996cf16a15b7e0bf96deaa6f5b8405994d599f234744dd811d29aa54dab74d3ff2da701340d856cf8ad2545ab05d6cf0b352d4606080b31a9a) (q (ReplayFast.packedGroup 6 0xc36002878103f2515c1d9839b07e20c3414b801f25891e5e1c4941c855700140fc93ba81870aac193809101861e5c95840c381220aac19392b10cba030a3cbc65d27921e5a061cb47000a15f434180c285574bbc155939d29de35329cec67327924e746a654efa56a59129cec17f25320e74b05834aa5df0aac04880b325de4ac238ec67d07861c72977c0b30c6a19cc97780b319f132569518c95078a1d5a64ac61b2546160432983c52c010aae64a82ab1c834ac40484c95855602440598c948557024472082aaa5f33aa41a542ab99f2318c6a48b0b05f21a243d887b329de0aaa720c09102fe4be434487b10ede390297cc0b31a2549de20c92f88dd707e40bf80c0877f0ecc1f886470d4902461df80910dd5483e0bf95890af11bae9ce8d8681870cb419383350cba19a4002818f02fe15e42bf80850902054468080c32afe0e4406080310136167c2d08ff5295e483c8719107240249dc37593d0a73b0014357c57d1a95024604886af0f2e3532048c6af000a19a42be95850cc6514430a8b8508520c9c19a8667273a1e54060839502ee4a8c96394d5276e191c322840d113a0334abf809100e203e2af8c6630d1d4e76331939c8f2f0c9cb764795802604dc3b246af8d5e1e546a646af8cba00149e483270afa1e5c0fc83b30d5d1e5eaf88b7b18c62c2c6a48c9b044a0be420a86010f2e16faaf8cc531a1e323c5788b6705f218049d4c2252be24ea439a83a50d6257d23cac00528a2198c334817f0af2129c9ce81ae8a872cb41128ba4877f150c1df87951b0d59160bf8b5196a2592ab05c37f2dc91e5600294510c2a1e540fc96e08f2b1e54b0556318cf20e04966560ba5320e74b2596e516a20e041a543bf8a860efc6c34b4582ee2d12a77c76f29dd4ad6002817f256a007cb2552b582fe0e741d092b50af615fca4455fb8b2213bc2d243bf877e20ec6a655c78172164241dc17f073a0ebc1d895fa877f571c41d83bf07823534afdc6e5000a05fcb2592b5003e15ec06655c79a9a585c002817f2cfa51340f880c0a8af0f1c0bb839ca5f310546434b85878a188c3524779869a0d3c137869d0ca5150e2a180b30ef2352a5b8d40f0b491de65b880b319f22f6c5c28d1d13761de49564543816614ec2a152b38b0257ea2a1c0b3000a585c37292b30a8602cc6a580b3000a585c372866d2c4e4be4ae3964d0ed14ace0fc8c5107660fc40bb839b0d4a160431582df25660a5c00f802d04221e64a048511091602543b4869909694eee1d988d387120fba2a1c0b30a862dea3b4d6b10d49150e059853b11a600143729617016619cc3b495c71a9619cc335817701661b94002854328ae19cc09485812b024eeca2e55c782ee198428880210e2e1024a2e958d878a5ae41cd545da81212cc04a85810199502627b84ef01991da633992f90a7719d46a540b38afa00163b480b31aaa1da400280b31ae2571c3b480b30a76350c05980050ed235c4283817f0af2134cac6812d171e58c4a2e453b81661da429d8d729c834a64a77834e892f125c2954769800a1da41938e41170e357c58a822506761ce43dd86870c063282720c0051c8259644f1855d196939063b494092c163904b3596318cd205fc2bc84d32d125632720c0051b0e582c0028d4b000a2ca411294090ed20cb419383330cd202cc0bf857918a21614ac6812b0722091c720560b8ed20c9c5d18769064e0014196833516f62cdc0bf8c510b0e2dcc0a889490722384609f8e10a81314ec6a694090ed157ee18d80ccabcf1e3ca88558d8a5606c42528e1e8ed31da4ac6945d1a75579633285092d1d1d462d68750ab1b1da429d8d60a9d316bcb5e54e78a9a2732a60d2532843106c29553a18706583a958d66b16f51da63b494212562517458595d127415086a1080051a9651760bf839d0ce2141cb5486a129714ac69588768a89f08ac11c837f2de94ac6096834f253205fc372800511a64ac29d6c17f1a954ac611c822b24a615bc2934ea9845608e40174d81a532068c1a647698ed214eca10944f0aa23256a2e8b2a8ed314ec6a68673289e1da437294210a7605fc9d6839d2532592c9e492b1003e5aa43308c95277e17d42ff8ea91b01513e29d8d128ed314ec6a694210a7605fc94c8d130aa2513c595876928bb580c5d1544f82fe0e74a10853b289a071caf381aca84314ec0028d86a81314ec33496a8a75b0c9c0bf8ca9253257ec9414d598c1612e23b4c37f250514ee29d80b31aaa14ec059876918a205fc6a147698a7602cc58f9409016614ec6838551275a31cc6a1817f171e5b4417c8d6f1ab21da29d6c0b31a861544a10832702fe4a649d68d28a81314ec00280b31ae14eb61a7811728b94e86b018b7aa6cb186c32793c10c994bbe6a4868927921ec4665876f29cd3aa6193867329720e8433296fc992b154456ac327069e045c472d4c10d151c7e0948239069d1c56071863b05a64b9229dc53b18a205fc69d853b18a205dc0bf871511ca1c7c56a8551189731440bf966a95ab31440bf8b7a91cb14ec628817f000a352a38ac7150a751c7e1d983272392582c10892948e2b31440bf8cf88a7714ec67f87150e3e2c5469082250a7e225238fc8e50a762e1a38ac0051abd14ee38a8c9511ca14ec2a8871f2cd6239464a87150a762dec38fc55102fe2b543b4942722ee) (ReplayFast.packedGroup 6 0x1bac4128615258a1c741868d4c8e3b0c3400281f90a0e05fc38e87b3035a542c0d78b4506660cd4268951b022e13ec072814b12861da419e873519c632dc3b58603169d1da65748abd0ed22b724a1cb751672253c5a68b5b027e1da62098768904b0014048809b03f219c434d88250dd6030c5bd8c4b1a992096283920e8dd7026c00280910ce21a6c3758615061a07e441285a509f6542c0bf8942904b00142b2830d1b0d1da68758ee508ae43a2375c005092e1594ad186eb02ce352a375c005092e159441d8d4a892f0014338869b03f216942548b450a4a19a428395fb07661baa04dc0c3104a125c04d8683065a2dc224bc825065a026c06180910ce2125c9e492b1000a05fc409857d168a167cb608d00892f02443388b47013602444128d7f0d121ec439887692b2a125a6bfcd7f01862e8a0b3c669282e05fc0b34d7f8136030c002857d25612e665dd896d027e31625b8c3911cf12d3e20987f6904b026c0488b4f0ce24f2438e882496b317d42ff8b98969f02443388b47256a026c412c0c325611da600096031049026e06180910ed2026c334866306660cb4293812b0d1e091c1c89187165208945d047b382fe15e204dc09b012219c43d993c915cf1c746a64943800a16945a284f30b211c76002850702fe592c016871c803f007ca4448a383e2068ca2647b381361ecc6c348a182fe2d14a2647b38ed2026c0488671000a514430a87b30cd20ccc19a85270a4a505c20d94af09524a042d28b45034615e42c847b38ed2544c002809128a21da430a809b0f3357840bf81770b2213bc2d281a30a4e5a4c29647698136024400285651b0d1c76a2585788d4f0a5c17582df0ca5126605b80b507a9059e33488132d1615e204dc0c3012219c4002869b01361a9c3cc81670cd2198c1998527170a1a9414b86450ed20e7a0b3c0050ce21a6c3cc95170dca585c1ce839b0e3a059c31587b30cc2149c29281a307221694325926b09311ece1cd86e5000a2e1435282970b02191400f8b708f330f0c1e395170f660cd40a887988f670f0c1e3961702a2545c3ccc39121c62fc4698813f13c51a9e04d8005012219c434d86150d4e1bac33485270a4a505c20d84a9169e1da60d185a48dd7001437294570736131414982eb0d4a198429294170836250a262d57b09891a9e04886710d36185404d80c307860f1c353866906660cd4a0b824702a257c41c886ea8d4f0f1c1e280050dca1314350868f2b451316a0484898b4a1604a07409b800a0244338869b01861594b5a95a30722026c9e484c50cc60ccc2be8b85052e1a9c95186a5073e09849db85810b3e191c04084890ed206cca938e2304ed1da633386690256148c206957e8d4f131400283950d4e167c0d646a7898a0f1c002809b0cd215f433380910ce24f242b295a30256148c2c0859f0912534cabf840d192a111a262c0910ce2001404d93c901861594b5a83912b461a6c3d9839b098a167c0d995270ed214ac35382111c451da602694bd085a02dcb0f46a78cc21a943238280898b02cc338800527921b94a2b858109124a8c9db859d073618ac1ce86352d6a5c142b28593031e04ac28f85230346069c3b4865f0d3a1034b5d82110f32033c18f88a30d4e22842628ae7092653c2573cae7044a2d62262c07d1f1e3f247f78feb27e201640e085d9098922868ec914723523fe445091f88d4f01f485a916722ea3edc8bf9185230201640e082cf092612f435348a3a3063fc48e991f3234244fc450c3db26051ece04887b3013522061fd84448f6700142b296b52b46515c1e2871f0b024744aff471f89e613eca4b409b8186024400285652d6a0e44b8286710d36185404d86690666505c12386eb96522e845f88d312c8e278a24bc6690eca125a04dc005012219c434d86150aca030cb5a83912b461b94a2b86eb0736167c2c0859d0e3e06cc04d8095095e5a44066471f873618ac1ce80b30ce21a6c30a812b0a46069c259848b005a0a5c12382df04f11bae00286710d361854375859f0e3d1de613f949f04f11bae338869b0c2a0f1428f85230d421baa38fc3c528ae06cc04a8581292d1bae00286e528ae02cc335945d09a65602061c091064e04b41a6838901850abe2fb8d7e81870c9c048812d069a030c38f867127920c9c09686eb064e04b41a7822b047219c400296170dca2274157471f86fe19c4193812d069e4a640bf8177069a585c1c68265289e1424295871707f61a042f5861d0b211bae29386612c5d0abe75492530a561c5c2ce877881871bac0488327025a0d3c11196170dca19c434d86150e3e030c00088251142220434487b3055d1bae04880218dd619c434d8615064e04b41a7929902ee0d34b0b86e50e3e030c010944e8dd70c9c096834f069a585c37280050ce21a6c30a86eb0a4e14b428484a90b021104139838d1d521e6c45146eb864e04b41a796170dca00142b2871f2b46030e11594c11d51024606180911c8200145a883350dd502460618091000a0aae0fc87968123001406181f901220aac977934f0cd2197434d8615241e4ac29a7cb511a994bbe04882ab018631440bf92b0a56700140fc83b307e231440bb839b05be0a5c00f878125650aae0618327298a185441d82ab1a990c3600281f9061a197433183bf877e1a6a962c3ad269d2d460bf883b16a1))))) (q (q (q (ReplayFast.packedGroup 6 0x6b2085c10b039510fe0218136801b03b41024009829e053405a801500e5001e003843f001200343de496592ca078c0f0890c92cb25940ef8a2a939b2734638897303be28da4e6d71b14fa07744e6571b83c6078448c5719881615e42e5971787fa1d9a96ac60928591ade96a86b6ae2b549c13b57138c1a0b0ab88c11d2aa54d8e26291c926c60fb2b87c0db113601b2b86c053048d5c2e1c6823b2e135b9c1a555db881e576ab83c5ff24b9102e332857908161d9ab82c12d28755beeb7d89290aa2248ab7ecaf51632154c49956fb8abe156457756f981ea194ab7ad2530a495bb61db83f2adcb0c74ae486550c9e173c26786331a020bbcb68c27b2d87011c03956c186fa4b42b5fc37d27a95af618b83f0ad77014c8b856b98bb2175490456b7851e0012982c1c3010203d498256b58386061a366c0570d994db6078805f03aa4db2b55c0ff036e05c2b54c15921755a7606d806cad2305fc334839cad17198c0bf9332acfb15ac8d45675844609eab35c17f073959462af9550a037046480d41e581b20794992d32500d559362289236a5af156c94692d6ac8f05540a98f1eac5f199c32f8376ac2f183418b864eac1719c4335851f069d580630895b90b994dc61699370abff02749f3549d8c225272a14c60f28511f460ea87d0a5c3035497046c98c221b22127c2cf049d1b7e02c86de9e8f19dc7a34315862608cc1404305862a0c1406655fb80a24a6c09955f587660fc418a8c50abe3184ca2855ef846e55daaf0c3bd07e15756338856d1ced571e0218072ab4719ec31386a4ab131824ac2d365254510ae028842aab0303d4996557b8d4a0bacac6839f02220622ab9c1fb077955be2be8bdaaaa30464a6e54138c42504aaa3c3ed295b0b94a5643bd877a0eec0665543aade323ca8fc55b19fd546e0499550a9e347548c38ff526064692a77c07f010a12daa6fc081010a15e29e3d2a92a85430e185861f0ca51096304842521852cbe0408083017602f49e38b2ea99319fc12e968ea983039405145c78b52107c2e3545d840e06caa27c1f92839512e2e785c90b5210aaa0bc0d129914fd60af81531dbd4fc6333865f06e94f0e12a8220a7771fac44bc54d0ac2225a9d6c5e10cd54e760fc81b2a6bf19fc2f64b75884e2dd29abc0b72a8d4d560e1818ca69f06cc0d78105291d4bce0288136a5df0cc40c65147848a451a8dcc1b3035e048c8dc52c5a3123fdc15291c4910b216478988851d8d474e97981208973108425c51bd883e142429551b9810200ba8bdc08101060e828b6c6090b913f568e191d505463fd27dccfb923723f54153916ca2e302148e94fe583aa0e727eccfc1237a3f94152917a9f833f0415082a71fb13f067e082a322e14ad616f8298a5670b7c14a52b1816a5bea924d1871fea0a9c8ea41cb8396052a907c211053547e6193834ca3e707340c651d387fa00ba8d4d0ab208a3b440ac9024a3430c5c16450ab9e3a3bb40af90aa9e3b054c0aa8f1ca30b0ba414e51838a561984334850b24a6083c8c0c37727be0dca8bfc0b52b8d45d6287817d20fb1d9c2bc4cbb8caa32ec3274aeb95d641f28a3d2671b02451a8b3c67f190219aa8a3c123069944fe1bb8feb821e19aa7e4d1d5230e0a848e14fb788aa11bc7a54ee58b92199c2d485ab069e3906091802e9b030ca4195802e96eb107c5ba4c81865e32026bfc04d26ad340605b80b90c6532ee26784fe99030cc40174c4b899a13fa5bac12d16a1209641296c696e313842cd4b51aa060d3c194802e969f547c14e4b4da4a600bc092852695d72bac8734b4589c6492259cd1f523aa0f6c8a14aeb82aa3d524cbd4df132d042665d84e119cd041e08381090cd5294605c80c9040920ee1988372904b07240d644f789c213da3cfc093035d1cd6a0780cd012629422a7c4e7193a320227bc4110a9e48d2277c093058913161d793c2892f36041a5401f812214e400f800503f22d142d284ef09ee13d424b84c50e6a00143c081f907664acc1f886630cce4d7c35282e50c5a1e7c2f644c5800a07e45a285a509de1e04193883b0b220ecc1f891c905be131239ac59102fe2d440d7865d095a1a6a010d5d51a61007e0488539003e1cd40108d4c8e6b0cb495a46e58a9a268a0f8c8250e69008619686e5000a5a141e1952128ae0bac262401f812214e400280210c1613d49e485a50cba07c495a801f289a06944a1c4b527ea11f493e401f800a4f2432e92b503e207dc32b84f50c162e142c09355003e069425a402181221e6401048a3996e22862a48d328f331e6464b88718ac226ba3ccc5490a9a25fa250c0230f2911e6af78aeb0a9a248a154c22510e1030eab98c8f0a9233c2010c0210186361a0b3c4a10d35030ea288021012214e40618167055219a41998335282e149420d9281168a1642154c7990009059e28388a102ce1ecc23c85248187008404888251a25008601080c3174231ec9d682a8803f0e74b25801f074120962a089af0a7a25fa061d6150121008604880210a72001406184ef064e59f4af0876982ee16422a0c5570a82325a39accf113421c762a58c8e8043024429c80210cea5be2010c02101221bae68889e30aae32d2061c0050b4a0c9c00281f1114651341a7817f01860c36065859081870f5404dd4052391024600280910ce2030c04d81f90d36) (ReplayFast.packedGroup 6 0x3bac76a8491086e3ba20f2c5a51c0e1cb476a41718b260f64069806b0076003c0af935b03d901ae0698007001e01ac0f2852f276605c40db81b90f7e042c5e4902282e300cc9d980d307b2164c0f486fd0dda1d7c638810b268e05c43df475f87b24d0a297c0d3000e003c03581e5276632220f2c087273a28f42be8a3880d7034c0038087273a003c035852f00660f643af859d0e5a381c812901302ca06dc0f2475f837205640f2452f8b3a1cb47688ec102b6242a035c087273a14bc035417382b2409a0b8c0fb02e101ae1ec80d3001e164c003806b036e07a437e86ed02e51cb62ce81d30a4e142c0a5406ba75e3802007c18f0326065c396806b001e4ebc3af87a71c0e40cc22d902e8f4f1674396475f8e5a003c0698007031e064c0cb8ec30a5f1674703400f945e034c003818f032601ac39681d707b2164c3388523099a158c469869b075e0ecc1fa932b05120414a5a8437275e07ac780852f001e3b9a297c0d307b2421c0ad86fd0e061d7c39587a7136614bc37d8f388f4f3d043d38f3e9e03034c03b8eed1ec63da47a28f3d00b206e426182a3059a4b9a0f5d32b00a23c0401980d31e0a059422d908700d207ac86990cd0d7a02a415191009e0b00cc0698f0500d207ac35e80a903721cac86b90cf05460bea782c1590262435c8678349261a42ea780c0332656034c37f87030d721cac034816502b2433c86b86fb85460b3417d4289a656561c0ea80d30b263c146f48059037207ac37f86fd0df61ae498c93cf0952133477c82891dee020c3ab84c90c5e3c049fd8f0885130a8c166828891a7075c291818f0f8a19c4396806b01a6001c0c98a2f099a158c1ec859307ea4cac6f48f05037207ac37f86b9275e4f3c4698efe9e0b426476a8471213537a66f48f0502b24262703d1a30a4d3806761902f08ba40d26ffd35b03d528be0eb86710e5a247e266856307e123be216802b0261234e469845b08b23c1a469cf0508ba44422b1c69b0952158a035c1d700d6234c477806b024e1cb4aba852301a6001c33895870952075c028819307b2164c51793df1bfe1f7448f89852782184435083f527c210b2517c1d5031e021c040813b296a4f041d983f5145e0d241604de787161a5a035c1d711de064c0358de707e20fd49958e0711de01440c795b29bcf1cb43bfd5750952133433885638c9603dc280406b8e5a23bc2918051031e034c00383d90b26144cad981b9027a01440c980d31c02379c0f586ff0d721dfc03585630a5e4ebc77f4e018326063c09881031bff37a46f3406b806601aa6f4c16502b63b526f3c0d31e0a426401981b902b24c940f548ef81a6001c4bf8197032623ba6cfc64b09e613ecaf04caf816a0324280491f92ea022448f44c989925a92644cecd2b4e3b3a638c1592a9e2f2622b901e945f2b740448c888e5b075c2d285232766065c0c980d3000e23bc3964979802a5c72477cd9f1bd205640858de68e5b065c39647bfa05e40c422b8ec28e5b38046ff8d9f08ae26142be89788c6f073c0c342db83a6053a143d01302b23b0a057c053005e107cb86400783ae5b0c0778007001202ae1c183f4801701ec03c8f9a800f075cb6180f10b4a0394291939d276603bc1ec85930a26474c1368273050e211c2f58007001602ac05781b921b2435486990bf0bae115431b40af80ee02bc834904d20da416483384bf0412175cb2b40af832e405c0f490d921a642cc85f86ff0bae4c9ca9440aba1b6405c837400b81560b6c02d82cf00161cb4057908a8e5b065c80b9303217902be8499057097e1efa005c2cf00b601dc39685d9098e54d405787bf001642e463890528e5b0b3c02d872d032e405c98190b68e5b413c84284c10f7d0b6e16d872d20b6405c860472d85a601dc02e84c70f7e02bc8b442dba18e405c82e40af85a602ba055c5eb015606e451788ef26e218ec3968bc90e8e0b6c276845521892f262f5901f21ea065c54548ef837202a485c88ef204528be0dc80a9217a40a4477c19725d90b6e2ec863b151607644ed40078bd60b6c51782cf11de001c0dc8f931f323e5c31d84550bb232ba517cfcd1eee3e247e78fcb1fa218ec22a81531301001e00384bf098e4032477cf911efa4004802900702a618ec2ea89da800f001c7c1900b202218ec2ec89db02a63e5a003c5d711de001caa484551f7d0b6e7c68fdf1fc63fa47f38fc7037212fc22a85d305b6001a143c1d72d8603c42d291d304e60e0c13680e50a464e749d980ef07b219c4b8d83f10d461a6c8bf87550aee0b045e4828728fe18d468085d11f6228bc7c68fdf1fc63f847e98fc7037212fc03e820b05aa1ef2517d49105fe1c9c993930d145e3f127d8cf871f7a3ecc7df8fb51f6206e403e971e8d6f0b5435b4bc98c1651fa143c6a307b234042e89049050d2af655e80891792265409f8cc6a093065c54a501781fa31c2143c0772092414480b930d054a0a1c82c5051a0c612448305049a092412c82f82a715c9412603b9017054a2b9280bd0172092414c828904d03725c7e10684bd2a695c76015842cae37075cb6180f10b4a148c28e80ef017219c41f886a322fe15e4a578e1e94eb00b40158a74a3a7075cb6180ef07e931c60dc8153032e00ec8e981ea94eb0cdc38b4a37859a0bfa517c20926e528ae53a891103c628ba0e5d6c7038a)) (q (ReplayFast.packedGroup 6 0x209c40f47a5817602c4013802300261fd447d88c90fbe1fc43ff85f7071e0e341c381511dce1f743d28f19040a3e8c21647a58046004c0a9815b1d9a1e947b147ff90ae23223f8c8c90176008c3f888c90176008c2f9838702a21ffc4318ee7027e232a3efc07f1d7202147af8013004a3d5c24987df10ae16d4792838d27ce091a42bc0bb00461fc61c387f102a22314783885a8fbf02ec011838702a21f7c42b88a91e0f04fc77348c9aa724b3405f80bd004a19e4319826110bf3d9c2ea8f2e8feb23cc05d80230dae217c3fa81511dce04fc4644f058c1e5842781c02d00560cda780c60d28a13bfe21095b928513bf631b85789df700bc0c296d6845f16ac11794289c0f08cc1614b8d9b7e2e3474e4a398cda19c43398ba5147234524a9c0ed293d24de22b84631c0d242649b8953023e2422778c65d1dd345ec43b4ed98cda19c42b64ed58d321952703ce071d212e3622b8e9096b32d645c685f9172139a606e80db1cd13b0e0bf95ea860b52cc0024213860a084a74fc0e305f524fe2ac893e918f08944634e079d12014c6864e0188ce3a22252c4a5086137a625593f69b3f1a643274d0d8cde19c49a84c898cde19b43388d091a2a18046494c71939e2f262fc89d29427296408e8a1294ff342468a85f31a1928f6311864e935715644d54a39823a279a517c61f2b01247ea6f858a91a719fc1bd48c18712583a443c3b329aa221c96343998732468cb584887aa8e5b2a435c093059115ce085837a881310242b9848a8fcb0dcc1bb81d1227e052a3dfc3b928051e9e1d983ec8eff0f7430b94f28ebf005c9d1475581b64bda396c049014d1c0e111925e8e0313f474f46ff846e18442e446fd81da07fa376c4e30c851b6621085248d97136ca5646c7839e3f92360c05700b20174773463b87b60b44976452f8bfe29fa275d3c1258d010602094c089d3012ca2144c980a21492242c6112bdd0f9630785ce851b0dfc9ea428b81060bacac041eb85b209420f4c0d100d906d626d862c815f0bac14e40a98996111a045c38304ba09e2035c4130b6d00ee2b2868e800f001c7be400f90d6047c41a4007a07e064c817400187b2164c33880d3000e003c000852300d600ec14481b5025a1a6c04580af01520f940f581708153000429181d70ce2247c2d2408b83ae5b7414481d70b4a014406983d90b260f94132817105160a7c15b808b03d202a40dc828d00661f02146c28d1db907b6178862e81170adc14f817101a61bf436181ed01160b3416780331e550a2e2e284a927465c320f6c7030e5605c40699366836b034c00380010a4601ac01d8289001e0f642c9867103da0a7c34d8613036a0a2c057443783d21c0439441b581a600f404586c10d8e4ca438081e9036a02a40dd81b7037237a4082813b290610dc0b290cf072e439a21bcee3296a3b72144c88702ca056487141ed83da075c00085230efe16920f6c03b00d60004291800f01a6001c1ec859302e207b40eb83f5000201443388349026200a421b417182e205940ac90d682e305c476f4215893e13220f6c1eb015f02bc0b296a883d7034c38692ed0d8e02a438081e882e3056c7a240af9e4e056c76c403b807655d2046c029026100ee057848512fe05c41ec8593001e034c0f686fd0d861bb437f86b900d6075c00085230b4a133400386710952158c1fa83f1011a0ecc1d683af0516085438684e927a20a24082839703d600ea274d0d71dbe116c86942158dda148c06982150eaa0a249e890bb1db2116c85b428b80a20d242e288ee842b085436193190116000c019828b1e4112fe013842c811b148c33885a5099a158c1f881d507ea561c254852100a21f142bc808d0c1210b40138d9f0b210d9e019808a842b021c7ec84bf06cd0236ac384a9099a014428080b122fe0ee4350808d0056041c2e0842c811b014404687170cd6508c216408d80a2021c1a28a75066e10b410a94bb0c222c2c7ec84bf06ce023401d43679e52116c8ca40af83ae00042918125010e06bc33885a5099a158c34d933509d20fd425481710a4202bc3068501016e073c1c183d70f6645fa057c1d70002148c2d286710d36561c2548781024a04b402883670b8a4e8c057436783ae00042918125010e06bc33885a5099a073c2b1869b266a13a41fa95870f0214840b880d3000e0d9c3d9917f09890d9eac3867106ce0bb413d436789521d5c1eb861506ce0d7c2e0866a89d3073c2be83b3031912fe22c847111823cfa242c1d70002148c9d785a482e3075c00085230b4a49a400780870aee06bc2be891881f7041c098408d807a01a2035d34b000100ee01e870d0fca022a000c0d3000e075c03580fb02c200042d2872d2351000603580fb01a6001c00785130b260f6480b817100ee19c42ce93b30002042c16d852f1dfe3bec781805d097e0d941b48efd1dea06ec16c92fc8003034c04381d707b2164c7758ee7110a12fc01d81bb036e3b8c76a83e5010203e49fa808d1dd2124491d86cb0e8e13a427580010c764efc778408da95e134c2bb8484807700ec06981e90dfa1bb4361808d091a124477484d3090a15dca918ed48a5f06dc0f486fd0dda5aaa21bd70d03cb171434d40fb81a6001c0078087273a01ac01d85130b260f6480b817103ae07b437f86fd0db21b0c09092f1011a03ec0f2859d268e) (q (ReplayFast.packedGroup 6 0x1fec409861900fe02043ff81ab102d1ffe08b87fe8ff7203403a88b90ab21fea406c0750c320ce40098023026e01fc04081ab0fc65372403c42129dd1ffea6e80748c33186446b47bd8c2252323cac83d00091e2e03f808327891d4e00980250ea5186605d80b1010a008c009808110261e2c0fe81330af219a48bd87950c320d323cac0bb01621e2c0fe879507ce1ffa3cac0b10f1602ec0ff802310261f8c9c3857d002604cc03a880720ee15342ac88ae8f17008c40981510f29006e409801b00fe009c0118013004a04cc8dc81368ea70c4c1234357817e02ec2c7407586ae01d2378c46f08d2420236fc2d70dbd1b0615282a320990d5e05f8027088101d603a87f110fa0e34a7b41518fe221da03ac07502a223ea143c07f010643fa0a8c6f106ae1b5c3a980bb00460544058807f0026020409881fd0d82019c143815502be425a143c28720550d5e1ab8753a9a61bc405d80b1004e004c1028753165e31023b0c45d1c291d4e2cf951686af1bc405d80b103fa0d5a378c0bd0176020c040934d0d221fd433186750c7d0d5e0098023026202fc05e80bb01620d5c3f19311102601fc04086f10d831f2436087dc8de305540af8761214d0d5e00980230262021403f808106ae001c7d4845d0fba1e2c22e8883017a01fc01281dd1eea40ec0688033070e4fcc2e885d704c240da1abc013004604c4405880f0dae1f2405d8023010602040a8880d0de20cf4397873b06ae0e941d1866929be205a1abc067010a1ef441180d902b20d5c810901f2b520b5426187529047021403f903f1eea505c82047bd86b20d6c2eb95a08f1702ec011934d071e054442c476188ba2262378c0831ef240e480c81590f911b0622e800685ef02fc05d88130aca162a17ac60f166901d63b08074850b175c7b34075850a01d417a85a70dfe21dc36080bd01620c8c17b95c904c622a2360c5a7017e02f405d808301025b541d9863f0cc60c745ab42f7817a02c419192a310c50bd6142866f016202f417b807505ea5ab419142f5850a01d417a808301021fd443b88270de20e8217bc2850c2201d417a80bf017a02ec03f80830102523437f83130cce197c31683a1079a1a9443442f58106020417a86ff04ea199c32f83a10d810bd61388275017a02c417a83230c12172433286670cbe0bdc360d2cd10f90bde05e80bb010602041d183d52a72537c6a542f5810602043fa882710ee0e84b73890480eb1f2c03a40d7a3823fba003cf9d000d01d614287f510da21dc41187f1017a009413083a510ae09ec111807510ce213441888f30676222c39782f70e76533443c4075850a215c3fa886d10ee21cc1d98823017a009413080bb010a01d401180830102545c0a880d710f220ac44882f51e7e3d0479b8ef91e5a3b7c26182d5041a06f43de42f58d820a142d9808500ea020c04082f505460be44298ef71e763b7430381bd09861e2a448c08500fe01d404180811d6a3aec75c8ead1d6e3acc755820d098606f4a9a487980fe222c43c8eb90bae3aca445cf3f0bae3cb243cc6c1017e02f404280750106020442985d30bae3cac7988ef51db63cd415182cd098606f4316863525c9214e0418f39054620ba411c0bd004a21b413087f5074a0a1403f80830fe221cc1d988531072222c42b827b1046088c19d872f0e760d642eb8f391d720a8c79f487390da1fd405e80bb010602041ea863f0de31bc4331869111e521b63fa828510e622a442b887710f221b4431c8631b0d21b643b83b31122208ca9c826510d922a605e80bb01060204a9d87df0cf618fa43cc5a7017e020c040826704da57241d086632dce2d5c1d9889090e70a143fa80bd01760f641ea85a70cf647442f3486d80fe020c3d2c7a510da3ac41508eb690db0a8c1528f2290d31bc447a485f8c12193a378c0bd017e18cc01282610de2217a431c0bf017a5574317860910c51bc62eb86f090c7169c33b85ed2d4255da42dc2730b91215e03f808310d90a163e58284904f0ecc43b47df8cc6368a3e5c0b1002601ca3b0c6d7120a1d8423dc08301021f7a142c08301020a1423d87cb0fbf0f0cb1647cb850a1d8636b887c88f71f7c142c7cb08f60a12378c0bd017e18cc05e802504c23cd42e988f088f711ec2eb88f088f7008c05d80bd004a098423d81511db511ee05e802504c2021479883f90986020477a8101037a05d4378876108f51f7e36b89048f971f2c3ef87f5017a02ec0428083010215e433086650cd217b412e863e8f971f7c3e5481f8a4610ba3fad6d510ed1f7e3ef87f48fff020c040839f0c311fd6951808301020e7c43988790c0221a23efc7df2a7223ea3f8c083010250e23efc8fb0fbe0ecc30c47df8cda19ec05e80bb00fe020c0408387079a1f7c132826905821a8caad86650cce52e206bc0bb00fe035c75b920d01c64c8c75e40d781aa035c0698f4326463c423efc67b0bda199c05e80bb010602041c383a107991e9675a8f21054e3cda142c7a5050a23ea3e5c0bf01761642142c677259a19dc0418f3900fe383c1c68387050a09a413287df1e7e0b0479282a10f950a162e8808101063ce405e80bb0026009479785ed041a1c24333870b26321fc47928247053e0e841428f528fe3020c79c807f2b2e3ae23efc0bb00460e1c0a88ee701063ce403f826904ca3cfc1608f250542) (ReplayFast.packedGroup 6 0x50449294fe79f2e2cdc100894916862e1c50781e116ce04d408d90449fc73e5c2b4842129393efe7cb8b3704022e5c5cf8a0f171e2cdc5a18f97170e078471c860116912e5e5078b731746211430588492b0a2e5c7cb8b871f8a2cdc5a196690f0a1dec9698b48966f2e8c5b98f97170e21144248fe3174219b47e28b3f110e0e1459b89491f7e4abc5aa877b0f0a1a6c96c8e55141d3efe4a48f97170e3efc5cf84e51f8a16543c2877b1fc62e845b9934d255e2cda7f2c6690aea4a5a7f1cf97170e2dcc2a292a11f7e2e7c7f0cf97170e139c5a44fdb87063dda77ac13f1de93f4e09f90f69fa34abc4a44fcd863607d41fa4fbf9f7e3f167e28b729f7f2e8c7df8ba11f2e2e1c422884916f62cfc2c3858507664ae4aef83f09f7f3efc3484fcb800a2cfa7e3c6772aee0994a9d4fc59f2e2e1c2a389489f8707249c04fbf8cea2e8a7ded45f28493ed612c825d0c593ece1e2839e9f63184caba4fa984ba56d2550c81915413e86337911a9f3b133c7034f9b8dae2cda7ccd5790b6d1ace08d86b30f913e5e7cb8ba2886f037c21b41a18832046c0d04f978afa2dea75aceb524793e2e308830f2bb133ae7c1924f073532368e38ff90546476248dc4cf1235266e00c93aa932f33d42ac89b2818b265c0628c8d1336152c6754f698a463dd240fc051103d222e7b4888b1f153e4e1bf81349f2303cc1024f8d9e06101a7c4c13f19393e1e0bf964a9f070bb413043d5839a0f5235bc38d21c5083610686b69f03159434b4edd87723b727bfc3b31eed3de6112945a914b4ae41f845e184ba178450a8219066d10de21b86e087a722947bc83d3035e1a8c0ea82f122fe05fc1eb83831efb0c6c1fa45918b2205fc1eb48a58d4622921e9c2f103aa1a8c0d784db07a605fc2c84f7b82b2056c75f4f79a9a24efa050c15901413dde1f783ed0d971b2c352448b89a6122a7bac0512b1610ba7b4c087111642c415390c89ecf101c2204f63802e00a40994f5f85da4f2a7a9c0b72c0d3d0e014802d254e3c142174b658252048c3a849478692523a420c84116ca046c08f894696cb267c08c8b649e8303b4a874f3fa2263e84152911e9e7b06bc02481ac9e7702c405d820291ff23fcada4f398c1a55d279bd415048217325a8c24116a13cc608281889ad304140e18188993b04640b4954d067920161c092d08fb7273410091428a9f153c64e8ccc855f1f6c40282af0c0617f46b442af900a0abc6ba4d6b89c635aa796c4e1285e2dc2157c5b3100a0aba2dfc5bf0c06496a795c1d525453c96a0a85ca9e47183411a958e9e4304a46f64f138a12532251ec30b14793c2630683170ca93c1e2e58667069d3be6211852a9def5afc02796c096c707745b14ef58d1605a437387b89dbf08cc1464edd864a5afc1be933707d9122e1fe848a9db700ac00c813094af295c08d811d1421295e52b811916d133ce6798a4d02322d7a679c11b023a2822032c06519e615642af8cea80c7021403182ef2bd93af604284d329551fb63f68fe71f860a847ed4cf380ca3494032855319e53aee0e7818c9d730cb49774eb7862e0fb275ac8c308c63d8a759c077059a0a8c9724eb18c1a184c28048d7972e17e45cf489985aa235a144c2891131173630885cc9d5b1ecc36392648b7f180c2df4eab83aa163a74ac12f2c6a37b211fc23f025e0d3a72ac61300093856075809e9c0f0bc4a5847ed8fda46fc152917c8fdb0a9c15191728fb71f6c94987ed197137b6193834e8287050c97a92f69b4700e423188f099fb115c4784a0d81ee2832597c4cd0b3a162a126d69d0006093254dc3550499294e1ce829c8bbf177c2f2866a942b17749d64a0d85ca4cb24f5c01900e5246e3248502922352ec14e46cd81ba1b32482c5e309b2112247fc26b07e523d60868fea91e701ec16b86ce91e30374036485d8bae4dca26ac2eb09aa2174243802d2a560a5a204c4d30811235e03d959891974a3c12848c9a71610de1ed81bb086d23160669413099a19423d1c67d07861e8a461c8c31eb6115c91a48c3889611447b548b986964b440278132916b15642af8cfc915f18341898e06915318a41404899a2863c4c0ae90a0912305740b181652029222e44582a505423e32445cf87054642ca441d6fb2df921f641c89a690f321e443e89f3023a27aa43ec11902362a6a43cc923120e047c48d4873a1ba3d22436cf7b210121a6434908d09263e02434c495091e3dfa0a3c159028d1b7e03d86de90cf3a9c74885d91cb1218e0298430894b0134337867107fa12923a9c753058d21660e6811490af215c2ea85d71d29215e72d85d31ca9214e0268d0c909f2e3422a846f1b6921361d081cd073521064888a53023a283241cd5072c3a285241ad0ad2296449a415c111030d208e07895c6902f0464a33481588ae112c7ae480d88c248f2405c31d0501201e09687648fff097413f4287802600941238753050d1fee3fd853f0aa2230a3fdc8af0a8a22d23f5c4e50b351f3e30d88fe8f9314fc28b4619810a020c04083a30cd215e203ac60f100d006e30c807f010201d40d5801b11ad01d630c80750f92204c0a8880b0fc61f3c41c883500ea5b541d9884e8f9f006c3e781dd1bd91f260a8884100eb1fec40987eb0f92046403a87fb29ba204c9dd80748f93186403a87ff29a61f242a688148fff)))) (q (q (ReplayFast.packedGroup 6 0x382409f8bc107860e049f84e19866a0c9c0984533996614e464d811717fe05fc096968712fe325c23b8533178132ce44e8c9b0a0e19c45ff852500a238640bf94cf2b9a0ff41998cb29c33326c2be8385040225fc64b8ca1166e151c71a47d7993615f444e90311936204c283867117fe15bc292805107fa55fc3eb817f196657323ebc56f0fae0e141008e18a063326c283838517fe1ecc2be82010ade1f5c70cce35166f2cdc6504cb3913a5b5c1d086a1297532b6656941b196932b61c28c47193615f4650897f03c632ca443c89d25f10e161c2857d19350e161c28c9a8faf40c43eb4385995a161c5ff8ca1070a32d4b2c8ef303ae3864b654385913a2ffc1d996d5110e0e144bf8c971782053c86ac13f1c3932b644e858717fe32b433d8f7f1c33325c1c78383178215bc0a790311c3132b696d8cb5113a161c2c28bff07665b5465692b907e2075c659cca12cb25902656ccad0bf232ca70cc97f027e3862869c56f1d35433e09f8e088f53166c3d492508aa704742a990cda02a0cf2864d3550365431e20d85248287036c0a14e41913a04a472050c5a996559a47ac8f502953bd62a68ef48a33047428c509ba1360d3a860c12d2136503285cc12d2172503285fd0b9069d42f60ac81531b3942ee1eb83ec8a6704fc29950b98cd2149a85bc12d0a55427e788909f02ba44da859c7a51fb2057444550b1807615943308526a15f4c0435a969c8dd31ba48bb509b8cd214aa84cc6112ae9425e119940ca12748b48d785d7244d42362a681dd1de9422e096852ca10f027430982c8a103167c428506f825a41a629590678cd20d32831c60d29891e7e0fa879ea0c30144b69505d8a0e49527bfc3b32daa3dfa600c3bd1eed20064008f6d2c9a48fa40ac2e91fb9200640088151ec92ff682e8bfd09ca300282ec4e109ce303a82dc60f2b6d416608d87c8832b19c40838521171d06460c881950326410a0c8cdc503223eaa82bc2e70585414eb398d712b76360a828c081296d413e33885891d4541367fb819722892036227880ca09348e4921844b248941060719040a08b01e4987504181c244ca287d2530a551436335850f0a1a00ba81fc6e51a5d1b7e0e086dea07310ec0034dc98b3a13f2372c53f0dc9335e0c28cc18a1e0452415c0831b910e560e683951055320e6418cc1082a335a44dc0db11364faa81bc0b50192140a48aca57122a047c4a546c18d823712592cb25165a17cc5905035806a03640af8068a06703dc2815031ab86328c2a38982a05f0fb4ab983f486fb0ee41be8f76a05713d4814c655096a03a481050278cd214242858ea92819408e20c95e329d51f5eae189b11932157469247c58fae1f142935021896a10e4258501f9db6387a80ec5f700d540661e495a2a02f1b643329428a02b1cc42cb501389ca190a808d2e126161b52806c7892cd112fe00984be8b2f1e0c0f18596a00f180c85796229ff31814aa24ec99d92057480e4ec182b63b0252dc07f058121f63e682c0907320e443e8a5b02322db2679c02302612dae1579212942708a411a802e933308642ef825d066d25066798999023e25024a6c94d1426046c08c8b6a929b269448b811f12993fbe06c81e69fd7411cb2390ac830f20ac95f81869fd311dc512811f18293f9e136837a9fc725e42954c6b966e31ac53b81dd138d3f864e4896f03c224527eec6630cba19a44884fd18222062a7e2c6052ae1332627384e319913e76b6a92c0953703d47ce42d985b22a6a0a3c1b9028d209e41387f4902b115440a46fb81aa1bea7dfc1c927a53d0630496e4803f16cc00f40918b66024275aceb52545246e07b891a80bf017c7a04f9b8c2653123cac7810f291efe1c187be9f2f0c5cb8941e9806607a2796c60d234135a60d18d68801701dc0054de981d637a278ec3c52af51c5626087149e1b0354a3d4497864e125a75acf0d26c932c600a8fdc9743055c78e46eb81861baa5cfc3fb080a14aa5cbd27f275e12d2454c8a904fd2e3e02792ca970f04c409a805128910d9e151836696e7013c017948f048e107cb7a4b678aee49f25aac6611961230e5aa88c308b6114c2268f5896ab2d545b3846708be3d825b3d22f08da3d5a5aaceb524612d2609581250ea12d0e7af92a2966f2cdc0ef81e314612cdeae2896c929310642a8955e908b157c28292d888ef25247cb8b8708ee2e842af8b73108a4a3492b4845966e2d0c7cb8845170d283e31a84771742573c5b9847717423e5c5c3854508ee2e8434287b90f123e5c5c38b3716863f842cd884583c625223c2c2f309ba190a3bdc75b2499145eb7f85f32af253aa23bcf97170e21145aa847709c22d2223bc47716ce3e5c5c3884516aa3f1459b8b4312922dcc0f1859b0f061dbcb7f85150a2e2e3c207811b141e2cfca4e800488ef21145aa8fc51f2e2e1c59b8b430ef62e7c2728b4909fa2dec59f894903c638cc1008477000a55d43088b8e8ef72dcc7cd884516aa3f1459b8b431f2e2e1c5cb8a0f03c22d245b887850ef63f425cbcb7b16923e5c5c38b37168625240f1884516aa3f1423b8b8f15431824aba447788263cb459f8477299d21164228f970cda2cfc424d259000921167e28f97170e2cdc5a18a0f03c22e5c5cf8fbf1692139c2cd878d0e9e2a843078fc5108a21247f18fe708421b64117852d0cca) (q (ReplayFast.packedGroup 6 0x182c81550ffa1fe19329b7c12f26dd4f163328b490a4d0dd6196837507394f0627980cca77f182c98780e912854eee09387508993132429350fb8ca649ac13d4b5d80a643ea4d3d673275a24fe6b98603196d24f649f893d0a9a2d7249fc53f127d265e4cb853f0a9a269a9d6c25d0cfe4e8e30d8d278bd217ac2d693b08a8b1514693855f136515162a294e6a717042c9ac535b8a0e4d6a9c0c4cb1ecd4de6a7089e0a6e7538c4f4536f824e00ba9b5c1fb07060c6c1f95369865a0f0c1bd85830216052c1d180292a594d9e1d683eea6cb153429f899c91cf0f0c4734cc182fa3302109c4db04251896313862501994d8e092802ea6b719c4b1a939891a7042c4695355875a0e0caf4534baca227429a1c60507014cde2bd932d8fe20c9c94a83892532060c8df932b83f63df2994c327252a0e2411c929923f24c960828132a647077c3f55319864e0e24a295311863a50b4329860b25094c3e3059532a61b13d42d2530b900e409a981c12d100e4c0a983c09d035d4c1612d83d6a607409c2935149823e23327dec1f90f023ef2873d0e71eaa05648a4501fa03e1d9a97ed4bb05354be619681cf07394bde0858ca8a5eb07846e5c0891b9532760ee8c9ca5e325e42874399876619f46db839928c94a3e3388edd0a724a3a977cf39000941862b791429f1319c409690630d360014305856f20c1151e0ef85471f114b9e09f90e4a5a306d435252cba87651244bc8b86a4e740c4293525383ba206208ac1151df200ba905c0b727c50c461818311019947f605b82ef2dbd07f605c80c903f93fce1d981f903ea07bc7f981a3252e0e7c331882b0d493fce293866124a53fc60fa81ef24e620ac0bf839e857f0ecc15f82b9101206941cf4495a876149c28590c889270fa4365448f89261254248848f1fd912568fe84951fe1124e7f9920b092647fa1dec87707794b062c1818ca57f1e0404a85810b0603341de83092669432686481b0a0c350ec293852d0a1614242169061009a432295cd6cd0d494abe0c681aea55b16042c183bb0e694a8633a803aa527533c2c28e1ea51f04b485c852d0a4e014ca8a528d825a47e23c2c7852ab149e608b9268a4ef29d4216513782e244da830d061085949a6a31962b210d499e12b9530a4cb09f413c926181de01ca0e5d4770395496e7818f669e2719947894939927258127b1cf63069d0c161d996d507e25a6c18281ef2d1646e4352430587665b541f8969b03de46e42c584cd0609494e1d996b2a49b5b548e9c31b23a548f68d18189066a5ac291dc1fb019932562c18c94a45f03a4052489d844616e20cac89d0329143e44e850e905722744155051913a4142286c89d0a193dfe44e8f7e971f22745c75027913a409a365c89d0d95284e44e8a12969322745a44a9b913a2a6a7dec89d1f793dde44e8f7696e722745b9522d913a4da25a8c89d16a13c9644e8f249e6f227479b4ebd913a3af27a1c89d1e851d4644e875096cb22745b248a5913a2292913c89d260d483644e96ba941b22745064e07913a381a462c89d1189084e44e8212a2cf22748b34efb913a3bea8ecc89d2829474e44e936aa38f2274ac444eb913a13aa8e0c89d2de928be44e8a2e8517227414543bd913a0ef28dfc89d26c546e644e94129dcb22747725171913a45c28c1c89d2305451e44e9146898b22742624b4d913a2d3264ac89d1929360644e8d8096eb22745ba51af913a502238fc89d0e3d320644e8c808e6b227439a4721913a1c82754c89d1d51468644e957ea2fb2274b3b4f05913a3c1245bc89d116d1eb644e87aca2e72274a875169913a52228a5c89d292d44fe44e9260860f2274183511f913a4fe2889c89d281d1d5e44e8756a22322749f75101913a4efa87fc89d278143de44e9378a1eb22749b750db913a4ae286cc89d24f1420644e9266819b2274066402f913a00ba818c89d24a540be3068eb49fb719cc9e44eddaa56024249cc11f023624e274ac41912e90dd60858374891322742444e09a4b2007a659c89d013a518caac95ff260a06c2656c67d194132ae2ac8ad8994f15b42d24211a10e540410882e9853a02bc17486a4994322741dc8fda97ff0e24187823317fd324e33e8edc9803184c04e82c686fb227433e837c97ff397c1408b37a63a0fd256cd4372929201644e8c01063640ba1c0c381196d1f5eb4887b28ed7047c47245bdae0a04b48404533822e37b21c0ccad08ee0e046478c971c6225fa1c2cc9324ee32aa1c0cc9b07022ffc1c285bd196a19d429945bd870a25fc64d8381287614e434487af15b21ddc33e8bc1255a325a1c2c97f19360e04a1d8539070a2ffc65385bd08ee1dac6508119147605fc412476b99360e04a1d85390aca32d43eb86888b7b25fc64d8507070214ac207943b0a720e145ff83271bda088c2de876b0f6e1a2465a9447100a161cb4a8b37192e2f040a78201219d2b662998bfe8faf329c65a8c9b0a0e0e04295840f287614e43388bff0f621e3c2db85bd20a6088ca958ded15b2580c23b4533913a141c29588130ce2416c8de84272d4655fc017866b030a102a1c0cc9b0afa045c5ff8cb30a720e0474a8ca08703326c3eb857d0a6632cc29c8bff0b0e19d408b85070ce238643358381024e32861c28c4712fe3284866847687030e141008bff029604c44bf8c97166e) (ReplayFast.packedGroup 6 0xd7c24282490c0a2d0c12486051aba09243c3835f0792169cb378605145e00143448a9118f2337c3dc81e10f122dc23c3c2490c0a2d0c1af83c907a209241af83c90b4e59bc3028a2f000a2d2c58b8cd12b96272453c80891aca1e1c0b78c509697001433886831b0a19ec1d98c510d4a073c5a5966124790f4600d945b23960f445a7c41f06524dba5a1c5490ab6348a517c2490c0a30f21afc2490c0618146b7424984921214301824906be35ca3b0c761257a3d5c2308f60933f3edc7a6845d24091cce1c883cbaa4e0a021acc18506b109261e48aa1032a006c124899f0e6609240ca80050796269e33d861b1686349a399c249032a006c399899f879619ec30d92a30b06349c1768c9507991cce12483cb0c064a8c1d287330ab63552399d1770e9e31cc6aa873315010f2e3018d7286b3141c2bc857b203d0926124835905560d641e482490d063e221acc24900360d6418e8797071207cc0fd825f019a1874279865286b30f240ca801b063a1e5c4608389038e4a1c9888e0704be28bc30d80ed07ae0a0413f832727be4f42124c6032b5611dc1e5899f134e0c7498786890f5e1cec99a83a506b2092444a94dd0446045c13d80412739269e4cf80050c0630c24cfc60308ee2a04aa889d0933735549a58a808797180c0ca8be287930f2464783cb07921814687493fa54e37b41938f212c9605fc0bb93d9034619ec2b6935d0b490f261e483809273046c6e243c9927e0f2411d83c90aaa24e249fc38108ee155430283cb26f124e6aed967a91af04d46e246e5a58635fc9ce45c38c0a36121e5c0c30792572411d83c90036471cae482232871026e06383b101350f26b39893f07020f2433d81950d06006c75a861b25461a643058d2708520bb41e58b43192a159c3018d290a62113c74343cb876607540ca868300360c743298757222213349b685670f2e4f1c7b38f0327550f2630185490aaa33b21bdc99b00e50d7e00d902e85d70f5c12fc0b704b61de2116c1f9000906564d3866f2236269c17594830cfa006ca0a825f047a08b4818835f06f6149c292841f0b8606521bdc2eb134e0a3446b822d003608f429c941f0b8a5a24287435f934e520c175868304be08b400d823d20624f4c94f856f0afa5054146835f26862df21afc01b134e0bac12f822d047a40c49e9929f2912143a12fd4150792269c175825f29060dec1af43c9934e0baca0a825f290619f43378683003615bca2f8427083e32041e485c10cd652bc81883c325d64f0a1e4c9a705d61a0c2b7901728be109cae1801b2c72505c8188e9b28760414b8c43398cde170ca1142eb934e0a34a41833905d60dee1e1848885d7269ca4183391d6e160ca5b867d0d4a4b442be82eb04b20decb1694830672269c75b94b70792088c1e5437b82163ae41bd43cb879652c2244c57d18510f2e4cf85f90dca30821e4c9a729060ce475b94b70d061bac2b6835f29b60f242c1801b09124db487a949686bf19f435292d105ca09648fe801516ba4d1ca4843398672088c341858929610ce634185892906269c19c83a507720f241e1835f0c222d3c49c82c286bf50541af94cd296e0ce4341948307720f0c1e583a50b12536ca73949712730bcca4e435fa96e269ca0a88d719220ce4650836506be1a0ca4183c30b1230a4a758cc11272533aa75d4b7282a1a0c2c48117299d539e00680410365533ea6e88d6a7ef02e41914ca18d0616249fb4339a82a1a0c2c494b7290619f44d3801b299a533c307861125a21a9465080b7018e0964172820504f601040d98338a9c3577413d4339867211daa6dc33911ad534e27e94d18f360e02a67d415134e173ca5b94830cfa4b4435280b704b20b94b6854cd8d06045c2c494ca9d6f160c00d948d0b023adc06654cba9ba11daa60c41d2cd952de4d3828d134e520c33e825d0d0652b4375967b044652c2a5ac25d295a59eaa57c67d295d52ce025804f036552c644a8476a95f4b44a4780c711e952b62d3953b07f65a3aa55c201235152768bb874f07ba2fe219cc339267a5372a4bc28106c609eaa48c5cb0cce523e33e837b04b24b4275bd22d09f610ca74dc4fd1a76153c74d4c918c1e3ada49cc339108217f42fc8939192152361e486232a414f4e20f93d2a8b708eca2d54898446536aa41d4830c0a32daa41d4151b090a3611d828ca8ff0c3c98b547b847a08b40175467a91e4bcc2e5545f8b961994292545b8036172c78394478b5216ac9b75439912a2e8a12fc5a70cfe006cb3d8427083e097a9e9c5a7084e4f4a5a8d36f16a150be092852aa85b001462049c5945607740f089c4a847147433554178036173c2e4842723b15056b5789a6a8270a244e04eb78036173c20e8f049537585c7848a9b1d6d504632a940f89f213c40665365863a10ca12fc25f2d1d33be95b810693574d944d58cec935b0244620499f935a33bc2a6899e935b156429f89aca81b161c61449a7934e0e0430185fd1acd5026266864ca7f748b413d53f9938615444ce53f78ad639e29d0c3ad27414fd600a80a2a7e70ee462053f189a64f9a0bcc1ef02f2542a9f7c1ff07e14fae2648130a7cf141c77e81050af14f8e9e78376a7c302d4ab5425f84be4f4a9efd299000a41729eac6710a0e19aa9e9c6712062459a9e8c6531daa28529e7c32506ca052c081834ca057))) (q (ReplayFast.packedGroup 6 0x19a4a4c43bd87824be21b3c3b307790346068836691ff009447f493f902a3c12122c93f100e09123c3c8070f0d430627a8d589f7f03d47df505d805645d240ac5a929810e4e1c98814a04f1424a104eb381aa3aca45cc32511713d0e3f891be9e3b031c78e424f8412093a47fc0171e8523261c188fe849b0b3c12640df81be232249bc46f126d3bee30c8efa9e6f53ec79b4ea5a28e3a1a516c249205a28b2733c24917c640b455b4a2d81222b1a487ca2d121e078c5394e0789c649425e2c2490d161ec43988bc516e9378e1468cdf8d0632f61c89438978b40b4b328a8096eb599c4fe4a8bab061a12512d2032412112c9084497825a472c4038389092e0aac9ef417b8712169c11d817b239601449de47a9a6360534195834c86ef0e2472f812f26320c3c3d482e706ed261e1248cff179a26840f18ef4927f201c5ba43038c1e1722146c28d1f360c0a3a8d21b23c623248a8435f882a104c1af8bc486070c0c1e5435f930e04fc65e4303851a08cc1af8ded0fe204bc33983272a061d44933866b0cf61214545429d85920b1c181829c91f319a41a28a248f53514c11982772a4e01cc73380b71fb9121e9f393f1090d1c1e05785ea8c4f0144218442b882a104c4c3435f86be0f2e34182490dd615b4752435f851a2ffc620828d04660d7c86082490912508a1bbc2330796399a1afc28d090a103c1c084892b5e505a146c35f047655dc30785a702f619cc341842b1bda0144146929b026624fc002428d86be08ec1bb842b0b4e05ec6f69577051a183ca81812d029a53fc6f1442b98820ddea1c867b06be08ecabb860f0b4e05ec3398377064e37b433587170a4210aa1bbc67b06be08ec2d3817b0b6609243418627295a095c134826d06ee1bac2b691cf233647c47b782cd054200dc3834377aa06107c2138877005d0d7e1af832503a319fc1bf825d06e60ddc0e893ce892f409ca108e0686bf1ea447c838902a20c743cb960f038e0eec66f82eb064e125c94c932920ba0d7c81fc1ff01da03d49e8827e85d7583c18e82ea8777186c1dd91110ca5269e20a8413180d23e63d488f9134e1fc47ed8c951517228c1c082490d0a35cc3d895e719c5269e3d489a7188123e612488f90f522a2c6205007a56a09e2545c249134e23e600294228f531ea46c28a8b0f5223e41e4903f0d0615ac61e8005200d23e63d482490d0e1ec43c788f8a89708ac11c834924e523e633d86731a9230f46b788f90a0e0c9ca5b866aa52b055487e48a18d0614e429386ea8f531ea4a258c4107022284a348327299a0e2494a834d2532026c0968127266e0622a66c2490d0a1eec3a78b2b1ae6279463e88190122077454a544b8f521a0cae1856f1882001419394cd252a088ca2554cd939a080471a54699ae60244a3454b78b5a16bc2db936f2c7d52ce28184b28f531ea4545c38902a21a0c545856f070256bc73c54af847201441a847a98f5252bc33d838110e215f4124868518c61dfc58548718a9221c2a57d5c3000a5276341856f200f08046358e34944b5084a4c47a989121ea23bfc7bb0e9e1edc35882f90efe5b8a3d4c3810d0656bc2b78a252b5e092461497050f5128966188c15200e30ba3d4cac717f228944af8c2f03ba139c3d4549986524dbc77c8d80a9131624a4446278c560a6c14c85af0c4d52462b58ea4a91315ac909548385f224ba8a5c3c7078a452aa34cd1313ca2a543598d32a8bf33c409f89a0a8975c1c6b953bb8cf650bc1c48673252a0d343358239277550e61248e7ca85f0e24334850b0a12221a6f1c2491bc6387455e8a94a84708046358e38a83f2b1c6f18a2501123032a0bc2490d161ec43c785b7186150561d992d0a6f307e49ce8105035d2fce12b9378945f55bc5f94179816a05e2313c67b0c4d091609690c10a56091451753f9871239e29f5c3891f794f7e1c49317061e4f4e30a94c4a78752cc15d9468a76b04fc29a4a8b871217e2402c14d2636142c29345f98cf61604402452f951617e4297537985220882933d2672061189e31385e8a6971f34a4c5343a2ee1ce45b0ca910faa2782545ca8b0bea2a0a2a8c55126862d822a8c5512c194d0e2a895f6a65b077c2cd530580361984a749030a4cf0a4493352bd8c1a193a94fc04f0a593c8e30693b48133026479151c7862618348e388aea47b1f3413d51c7a49e08cca705081a0ae19a43635057830615e27dbc731067611da7c4d05704f53d8e6838d5529b22a027b0c665285e476275ccd0b0ab2275a75bc55f13ad335e19a8cd6916b22d49fc4eb5863a18a6140827f0c520bb41f64e9b872a073409d834c892b14b4a5e84949c0f3a1c11c822b1c0d3a1e1a5835102523602703ce411b020d326b2c0b7016a02e40fa83d71149348e3a885ec87ab0c9c9418d2307aa4a62691c327250650141cd4ced86523d8a66fc27925064c12668c60d115e08cc189924f2dd60b2249cc089127132862b0955099230c5c1824b4b8132512a124c3810bfa18141248b4b1af1320e2088c8296975abc2fe86030492359a5a1ca3d04c128be11890308f0f04b48de90b90a4e142c84045c3a7ce50ea1acc35927d650ea1afc3270f2e0e2494a835f23f235a494c435f864e0c743cb88c107124cb412f81f30e3e1874329424987021814124835f0b860f262be8d4881d303a41eb933486bf) (q (ReplayFast.packedGroup 6 0x2b1a121c117048108be77f8421045e090c28742c7810601fc1634513881e144a2e6c60d010601fc3a982c487271e2c183886b019902be33180af07261a9207fc0ff041909062079434847f53ec120823f286646f42138d808a27088c28945bd87820d322a6c50720f904362a6810d10e225fa2afc11711991536086855f0a9a3484699857d1a3916ee4c4854912e916e64868549121514de0ef8ace8a6b07745194533883e3602092c12b024a47620a0c485046e18440a045138f0a421a23ad4e312bd0f964af876d18290c6648a8a571345048641184511ea104360908cdf021a2f344aa8bd30d66286c18c823b049211d45da4319821a2f4c0908bcd12aa1acc50d92570f6209245f19437178e0c640488bb48633092404e86130632176a086c12104921a143d8876f021a0f946788c970a2623846624513882214521f2ccdf021a092434287b10ede04841f2851312fe4a74470898e8a270924341813f0ada071223ac7f11bda3c8408b812311be3c921f2c23b18a630546f68117130e0f76689857d19f104361248cdf051a1a143d8878f024204341ee83e512fe27644e8841500390f96341856d04920f9409f81c487cb0924694925d04462b5460f43dd8492341c4d08c5319e216e41118c15012237b452a81172119043666f82330242092434287b10ede0f940868c971a52105428d8533183d043609083e504921a143d8876f021a25fcaa089d0821b048466f828d07ca1a0c2b682490d0a1ebc3d8876f20b204fc08683dc87cb1a0c2b682491342517c0e2410d846609241f28c01021a43f21f2c76f04921f2408b8ded186250dc6064245a9f618442e48667048904360a6814f28ee4e6c0868029018e294a1a0cf53223d0b8617082608507024c06641c5a1fa053c98d8009038a42547b7815f22c90916b798ee484534c2c85b412182422f04289868302420f941c882831bc6092434287b70d621d645dd8bd308ee08a41228ab706825abc5f74341a4a2139c2ed424590c211d4b57840f08422fbc5a28bc68453218412486850f621cc43c786831cce2f8c80e8bc7048a02641899087044608a41a085bb206258da122c24516d5144e0908de317d111d630882370b9a5804b2785a902564d8a1f2c2830d064c2c0968527048b28bc2b741218702378c23a81210506378c12486850d0609141c88477112a53745168223022e144c1f296af13a234a409f843b0a690f963db86b107ca3bfc29b843b0a6a04fc497898f1c0e278229bcaff1a5e381c66243e58f5e1cec3db86b113a234a458f8d6f027e5b8c1f2835c8a2709246b396af1dfe2d446bc8d6b19b90916341930b025a14ac293840f0ade144c122801d186216f46a1424584760912289cc37012237b411d8d6682430e046f1812108eb0924668868487cb4394b5c931b173e1112090cf390241050616182c9249e5c52090c283031e378c12486850f761d3c3db86b10eb21ec4398851307ca11dc19d833d0446045c01f92690a6e173c21d8535027e0504090898f13c21b6c27186bb0c861d5423a45358f5e1ddc29a45cf9a6634749498c1e8a6f30dc6a392931af90f963db87591bc60924403930b025a425c119852b1cbe37b4122840f11f230dc00e8cd91a522d146b743e388420f92141c28307c6286c65e847687c70f8c2e7828304921a143d887310d060e4423b8b75178a2254a6e95510446045c77f86c9011237544dd94ff28690f8e6f182490d0a1ebc1eec73314750a0e141823b07c60f7429b8bbb04921a143dc8789178e25545e081dd16e2176e5178bde8a6f286c1eec2830b9e0f741c043e3a85201d44d743dd8476378c12486850f5e1ddc39983e307ba14dc62c43dd9bc6092434287af04761ccc1f187bb0e9e1ddc3db879315421fbc21d85db0a6a0d5409f83dd290627824d7d4471dfd1fbe57f89af24a634ba1f1c2491a5a276463b81dd22a230da141d49d145e173c6f182490d0a1ebc3bb83e30506319c623428384921a1453087b10e361e3caba860b050627644bf89d1203a263a141c24903ba2d8c1d287ef05062a241c04283a2ea2c7c6188cd904464724044828305592a26124801d26624074207822321aa33123f7c2491ace1fbc2db4a618f621e3c51d8a89150240747ed8a4687c7173c6f1838114c2092434287bb0e9e33441f189e50afa26ea668c7af0eee319e62c8c770a6f2e6421d853687c707741f18c67163e20646b74c6796a2092400e9331081e088c84d9147022e0be477a8afe96a335e417c8b2294c3092434287af0e671ddc4898a8914c210ec9da45cf9bc61a0c2e7860d0626319c11b82c919a21cca519ca3303c629e22e7c5cf18ce08dc6f182490d0a2d4423b4cbdaaa225525a8c24929ba045c78291bf1dfe580420786c926861edc3ac8b4507011b264c79551148d173e63382370b8d08fea818f370b9a199c11f45c7a9f618442e386c90b9e109c5a84c678d06319c65e51bf951204644ec4f0594c204644d74c678d0609247828a2f040215bc6359164921f243cae9948518cd3c161198f0522eb092454089d118e634a40ee8c3122a314cc77a4f058466378ca81814d070209247828684a28f09246bc89e1152234bc00e81dd081e435677a811721353c163d8878f1e0a276480e8f9b131d3c16782824921a93c163d8878f1a5a40747cd8cc48783) (ReplayFast.packedGroup 6 0x149a2fcd6af0a3e3f6c214451f8a3e008424b838b20de14a61558568892f00842b684970add147e28f8021071253143398fbd07021e1432584cb0c8a4c441fa451f80420e246f3906f11bd00861c480208a13591c777441b8a12014c200d64908590f466b48f31195e16921e0c13f11150dde4c0897509ca25ea1b9c5a30ec105ee87c846321d900860bd802111f20c6c07683f4864b071c1eb42ebabd60eb4146c10b06e10a162368457200508c64c889c909c6262a0a8c2852aa9026e96686970cc6148c1a64063ab82484a010c17b06ee018c1a5835102a20ca409794c510d6008420d8b4f10161852010c06304fa05ec031834b298a0d44097866706ee0084140831d0b9618fa010c17b0136018c1a586690a4a0ca4b5f83d90ce6168c1fa83ef0c9600847c1406382f6026c118806302a20c74a17827f0f2e07cc18e88c1045619cc7c182ed0bf20bac193871f1f0628543294063846205ec33996c11dee0c9403185212c925abc21688c1063a1004335836f04fd018eb60817b024e0c9477b867300c61494a3886610cca147a031c23101360ddcb60852921821e5c18e932b06e607cc2d1827f0ca6529c031876107a108c60bd828d00a60544118837702a205ec14680530d2a0f049e9437384ba0dca34ac523069a05446c08897298a107c30a428d82f60a342928151285d147e64987e5041e40c44b688a7278e1b6c401428d86ee05ec834812f0d2a0a3411d822b0a3e2454a62863f8fa6243228fc17b0456026c834812f0d2a0544435823b051a147c1a38377277618fc13f8309130e49fc48694c48c7f08ac443834704c6096c1fa83ed03e618fc1eb93371ad1221e14b829b016e031c0658f428fa749fc3a9428d8b3a026a010c28d00411a7e4f3860113a91a560bd906906ee14a434a823b0d3e49fc25993d28d3f324c3b08cb68d2b0ddc649817b013641a4294812707b219cc2d183f507de4d9c17183b71d36052c11d826306e602a44cf88b3114d14a6989932e813705ec339809b06964a0c1a8832910ee04bc43585292c921a7c29183fb07021e6c325869507e91a7e04d834b02f619a4292869f0add14a60bd809b06960ca41a8812f250621dc43585290a460fec20d94d28a53026c5a8817b069619a4292409b82f6026c3e9856f2c9208e4115879711824a1c0e3928503fe02c44358b6302f6026c3cb88c1038e07fc058942f0fa615bcb249287250a0c742948347207e111c46183808fa728c404d4695a50e4a1204dc17b0d2a2d4404d95c10476221c1578aff1ede0e0444087d28d2b2d4434a95c104761a545164b6387f65342118c231083e21aa1bbc37702f52d4604d856e95ff0e0457f8a1a90d73604435499189c2139c4c84affab8656fa294d0670a512bc6138895307e92b3e2b480c5278d0df61be838091bf1bac56a41f183e23cbc2e98f349167237c459956321b9237e45988df08d22b3a56ad3c707012b3e228915b221e4ee480244f799a6339468a84f71ac52a2698a92f68ea71d841c0417b82f61d4c544879707122a6e98e835095131d4c0bd8389101529868b28f6f02b243f252bd239246a11bc7ad469f87165c22340c69f0d01294e793919708ae464a51dc051085d1d4e0bd875304e622e64a9941c8ea70e243a98233147605ec460831d265209fc17688b90ca653442f194a69173071c07a81ff09e60d9c06683d7004622e251dc17b0ada0e2c518d4ed269a3ad2517c1fb23711d4e3cb817a850b20f454d41f18baa0a120bdc38903e21d4c2b69213049205ea516d0532425286e91c8f6f278e118c054924493fb00ac00c813293c34ef41a849d9816e031c0ff49af8ce61fc4193850c933f1a6c4c4d1af0c29261e2d685eb2ac210324bfc4cb20650dce192867f06e60edc192867f27c525b620392811ecd255601a80331b89245613f88019f060fb23b0c76110012346954956c9007200c2a588d0921b1854b2984b292170994b4747858f0a242c23784611e91242e7a88463240523e6a4f8073025e0d42438c99f10e1237e7f690dd22764ee488248978a4616f620d85bc910f13f41e080b1017e140a1e0d42f0a4a149c20d81270782221a44ac42109f921c67a8921108ae4822435d36f06990df61be920090c317ec4e747ef936234940ef8a628fcf138467247a9a06655941fa451b81964c8215bc2b72ae90df67a78451240d008628d837d004214e46f343d1891e32121bec51b01360e240bd837d242505ee65a8d8320a617ec1e8817b1af50df665a8d8311f615b43f390530f520df46c347a99a62278c5f887a925cd1f9e549823f16520f44a62860f19c2138c0449211194a3fda04dc38b01361a5a3eed2872ac9026e5ff838b259a198c1a58753069a148ca62970b024e197c330953929da310430a87f12532026c0c4888709021f269db840c8f27267c5124785a4223d3423491fe847f50f4291823e8ea71d4c1c595368ea70e2c34b838b2a7215945ff93291881146e63d851b0a720e349388c7c8d6f17cc811451b94621d4cb85896d188e31e463986010d6e314c20a811b1f32146a3aac6772de11ade2b294711732201435b47538ea65c2c6394753988e31e430094228e6748b421946db912e1f9c2a487dc8d9301d42108f608a9b141c2a683fd0af11aee12095188d670bbc35245db93fa047c57845cfa05a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2306b2588971e6122ce1d0884d1e61229e4b8834d1469225e063829710991b6e4b886db15ad224e17c8e2c8e0f0b9c383487d84ea21f22d7c5af17e5223e447816502b63b8a447cf1502ba428a443c57f0199145628a8d1690ff032c1304403813600841c6840290e3222c0aa87a4881b15b420648698ada0af226ec4dd13cd1b6e36d888f054e44da077c0ef122d142629386612bc905ce0b985091da513de27b84832469207e2b79302850b0a1475f480da94e02a43264803a93e09c4401480792ee3a544be44538906114c2fe8c82900713ec32a47f3808e49acb0980728fb704bc8e04533884e14ca1eaca29180a308c81c8c3a861b1f6c864409b98820c9c941822b01360084a29929907aa3e1c0bb830c8fb7028c05a818c8fa70104a2e46f794a24e122dfc5d50ba646aa2ddc5bf0b76485c23092208b7f48942df922a8d3f549c2b8879a8d2702dc05c86308b730b9419144538bfa180c682444d8b72590c226923708a648ca2dcd049101a48d422a9230889b117c226923e8ac711841c044838906158c68442e185020b8413e45638822105466d448388261054661441b99a6106a1bed0271dfa120c70f4351804204321a6c1df03ba31ba0b7c5f313cd03be4e581e112e1026e077816f01360d4407885a502de0d4405a802100e20df42b189e1047603c405c856d0eaa4b34331834d13fa207c2dc45bf889648722ddc455089e48622dcc4471005158e19391f9264a513218ac3150d3d13765fa813f1a690df601080ef0aca100a0b7c16f0d2e03bc0b78c41064e47e4941823928a615940998105253105be620832723f24a0c11c823b00421a4c0b7813313fa28ec082944d01921104375837c82df3104941822b064e514c01087db188247e409387f1250619cc115832701de1a4c11c90310a4a4dbc1fd90c7022e08ec111945300421fcc1c0816f03fa4dfc3cd416f8702103ca6884dd195e51343e9816f0af6158c28084990b7224cc4c986f7122d16e62dc85bf167225a22dcd2dd0b761bdc2dc47f398824a0c11c87f1045640c434991f926de431c19380210a4a0fec3e4828903fa4dfca6846938d2615b23edc3d5061609fc12f8cea8d270e0462091f90a4603bc2ce8784881b4eac1a34403821a361a18ac6050c06274a11fd2291eaa115c91140ef81de1fc443f40ef804221c4a29866301de1f6c2b480ef90e2514c1198669064e198c07783291cbe0084100936f047e21a486383150d261fca18ad63d27cd08fe4388e5f28a60ca49b782330cd20c9c33180ef062a148c20689631cbe08fc2919453064e0084195814d08063012206d453046619a4193866301de0c54333840d0501100e100879308064f9c40347db8d2616243ed4871804231041ea886d818e4b3a435c6152ae9200e4018c0490d319a45a7852490b304344f1480b81964fda206c4fd12fe1034819480788fa35443008c3481df19cc1a8952701de02dc2de4803987630d42fb8a248fe700ac0a6856f28251f9606380b506451f4e0c4944c8f9351dc9bb839c8f5327144b545179362272c4d289d513ba264c28b89e683432ca45498d711a2206846704787a69a361a34ac69519c111f67a8914502b24392206c47d08191ade3f68acc8d2b34446bd86b71ae10d46a4f807300860d422dec911058114a6876844b21e5123e042807f091e224a28fcb210c022cb2253c95903be287a24bc07f010a02c405f94b288db10a43a94285850a40220f3d1dd21ae467489b81e688d71334280441da12a4a547b7438b8a4657ea1c4d16308ae456a0b9cfeb02be05ca178c6550c9e13e427882f127222164066434b8f364e9415ec2bd0a3e11c4232846b1eb10d1e9e392a92b2623420bdc17b1ddd0bd6434886d20fd0af628f82bd08ce117c7b642bd9eba11b491b42ab805610ba04dc95315350086010838901362bc41a840218712026c0108129263a3df4039409b80420bd420e838b01360aac2b481f9262e509415e96c123f20d3424b81ac857b10749a6802105ea107404d838b055615a415e8347284a4c5c171834b034e1fcca9c81d507ad0d2e01082f5083a026c1c582ab0ad24c5ca1282e30f0207e40d781cd235e54e4a7693b710e232da15ec38b284a4c5c3c081f92d7e3a1c941834b0cd2199ca288497035e12bc2538e0f0f910aae403889720dd026e010841d0716026c15e970b05550af698b81f906a24f0c9ce42ab883a4d340108129083a026c1c59317055619cc294869b057a1852294c38b284a4c5c0fc928306965144a3581af092f0734a43857d28c1026e010841d07160bd42b4809b20dd107624b82f59bce0aac01085290d2a0e247de85bd083a0bd475245bd8a521ea402980210d2a0e243c38807025a16f23d4c0210d2a0aac1c48fbd06a2048c3d482f5127d1ea62948389295e008485c86950f0f10bc1c083fb0f3612a4a6246958a5200843d487870d2918fe27e863e8f534c0c21447979e8a47b422b91e88db73e547bd8fac8d2b1bac9fc463f8bf2260a2d4c5cb1e0e16ac2d48e408bf332645e1841b1fa514a601093eb0042422c37585290042422c37582ab07121ea42658ad48a530e0428fca570a3e11842318f6e8a3f3dac2349244883732e464384e519450aae28f802108360aac294838b01350aae01082ab0add106e28f80212d5e17e409690b90836) (ReplayFast.packedGroup 6 0xc9ca2992830f461f24af9835100420d2c122837311be0804ae09060869715f4114832700a24a0c1159453118247e21a2c6d7013508a6028822901361b5c0874343ae2e25e477e432b89060e12194c0512a710c3621483810b12159c27e84f6848b08042904229a836043a0e5c36b258d02be3f788a708762712028c37f08060e341a8867300a202bc08b8349068a04b409485330fe213741148245061a418c0e5430dad1605fc1d0840b052214320e5c5890395091626e8051000a14ca114c2450009072e34a8d4e83431bac76e410f86a230fa057c05106fe100c1c68351004202bc11982451bda0d3c195814d0342043c2c4856b0452145c62181cb1316161c87e9095083a00340a99164845318344578a3d1fb9072e1a8838d015e08cc11441a1815e08cc6f6837f08060e341a8857d185902be0288021015e06840e583272d29072e02880af00420dfc0d081cb08060e341a8830d047609cc1a18cc10b0e043c1e08a51040a03d4223846c861b0144057802106fe06840e5876508060e341a8834f0cc60ca42c3810f2d8e0c34a73834b0b0a049c9fd434b8a2e15ac2c491a91f2225b2186c38d034201441a7810f0ad616241bf8403015e161c333802103961d941a8916d0b52258427e85f911021a7c3cd800d036506860d080af80a202bc0028986845337b4616410f871a207a057c05106fe100c1c68765015e0c9c6f69457045608ec139826f021e08a418686a70ca60e6ca9291b8861b15b41c0842901520d1a114c0af1bda08ec9e9412faa9e2152087c051015e37b411d86730d360e341a88615251e35c2057c0510eca0e34057822b047608e413993ff061a00ac9788431070215b4206834a815f01443b2837f08060d3c19592c121924ffc0d696e9008200642d48229088a49d4236405186fe0e341a8810f07a202bc98d84dd025e0d1411986730c221bfc2e3926d0cbe01449ec453386a20e3461f44dd8342267a097c2af0ade570409784dd21f90dde1a88d4a825f0e0427e856f2b82334c92240af821e0f44119837f08060e341a880211bda0d3c333832906561bfc0a6812f0afa02bcb2e837687a30dfc8e3412f871a043c1198ded06a230b2057c0af10f9049e1308f830d65043e1bf8403024e043c1a48345025e1fc44cf83d119da33ac44b964b264a010c13d858524590f464cf812f021e0d441c683d1024e0dfc4c18021080615f4100852100420d441bf838d2636100c2c387f1068a0d242c2922d070215bc29986db0fb61a74468437384022b5c51a8bbd06e6313a299c56f0ebe512202fc8b303fa35a41ce913f00be09ea097c37f021e4c6c1a48351071a0f444c184030042261c29989fd0afa189c0974533a7ce121c1fe857d025f0804619812f0a43264c4b8412f982208040978ad7146a2ef41b9cc5b114e0224b2a412f944e237c56580891f5e3e942da8f9e821f0f44093837f00420e341a884030ce6043c1938ded151208ac139826f112e04bc1b98cd70afa08041e0c97513c50dce94c818924aa4adc33589bf06e616242b594aa86e70dcc2b686eb23510dce94c8f5303fa4144a0284fb07361a04329412f864e37b494c822b112e08e43f8812f03230dfc201838d2876062e2be856e825f4bc40c4410f86a20e341e8837f13060084087812f10b1043e1a8838d12c20dfc16d802106a20dfc1c6810f1306062c139965d04022fec46f8c110322289a0c5c38d0315064658780891b8a3abc0aa8f84831715bc85f410f87a20dfc0c5814d021e3f8a0c5c02106a20dfc1c683d1080615f45fd8983078208ac11c827307020dcc0b9801b0a1e4edc4bc818b03210dce1bf840307a200842be8351071a2fec1e08273070207f4223852106e614b2290c4bf0b3e512a1e0c3d1024e0dfc4c1838d06a20084339834f217e426c33486631fa24edc97e83810b3e0f040c8c52103ba001c22a845d111249ac0c89102878305cc13a826d0fda0f0487d8abb03ba474441a4521951a17dc54243d1ad5e049e093837f071a0d444c189e306a20e340108d4b034216242b5820112fe25aa0d0c37f0afa100a097c12f152607740d0412f95ae28d4627893918a9049e3398b4706a20e34299812f024e0dfc98d83450692260c01084030ce626c43f891d91e4a1484291866b11020f4410095c109fa25ac31f8993134a237c8b043d18afa0f424d8c351071a14cc1bf8983283e516c20f84871a95264e4998993122e4bd44e5496b840225aa4d2c8df1c710f461e893328a6719cc2998b46933f0d441c68d4a932337b466b8ea8931730cc2f98c38930f0d441c68c2c930757cc91786ad014a029c13d80b71303005c130453384763c1c6f6956910ee14ca36dc2010ade56fc36d897f91be38d21e0ca1d14020f04531497ba4c64bac3524977879a4b424bac14d0b1259f24b5c96b15ad25b62c4856b0a2e46a40d28205016e0a547ec8aca92d728d462788a71b950dde10085892cfa145a118c23106ed25a62438c2892c71b0482541458e2e05124acd22d261d24fe0ca9488851b0a341ce4915804e10bca7747db824e04bc339802f0e2e1f6a47cc1e311f124366158bf70efe2b021a8c351032a243473e4911881e0042486c02106fe04320cdc1dd033523e60ee89f691bf078c0ee8a7a869b0d3445381e314f523461398847104637b210fc8b3043e)) (q (ReplayFast.packedGroup 6 0x11ac9538b4b053911ae33e83c32d0a5adc96840c387261a0cae0812d08d60e4c00296af01861a0c074834f0cfa0924345846d25122432236c0050cfa30a420f84271026320482e91d927a911ae1c9812d00a2001459f84751829102e945882a869f3e841a74351865a15cc1ce434f98820d3c074812d065a2b9a1a7cc41025a03a40288fa1065a59146a64345899a1692096c34501861a0cb57839306a204b42b7834e86a30e4c1a896af068a030c074840b025b04b4665440b87860cb433e93d50816042ca474393ad5e0d44074866f0b0615f4614867d065a0f0ca47938b11e904b61c0820109fa31ac71984e302590d464518d331afa32dc21d853085d35674345421b826a06d699e8e02824b1994092852a818703a40da853901860ee417495c3266a5abc1a840c3836a14e410d80c32d5e570c1a8c3932585030e0da80c30a890d3e2e1943b28920ff424340c3818606d429c805106a10ba60da95c300a206d40618539069e0ba220ec527099256ca061c0c3036910368f98403a7ea0dfa1f2c1f92a1506d60da80e907a319fca5a439381ee11aa0dac21b01d206d410d824907260bcc34287b70d62338c1c086ed1b090f2609a91cf2336403c84a82a510f106d66db82e5063a06d21e0c67d25a10e4e18e821a86e70dcca1a428d865a0eb4a32862b05190e3641d934706e10dfe0fc9379255d086e074821b07064fcc1f6421b875a4ce20bcc1f3247505de1dc867d1eed04b6b4f8d5c81d33e8409680e904360014614412d843604b4074805104923f2c341965f119904b6124805101d2086c00286870f621cc41f28b3e81d319bc88d81770a725abc10d80e9021a05e41bf92c3099a1404075812c86ff160c96184cd03f20ecc926880882f33534074c1770a72086c028810d0afa05e41c2837f01d2030a1bfc2490abd05e60bf96d90a9a51220bbc66f22360e34124821b0d0a05e41bf87b10e625654086817718510e36028837f16f505de0fc81ad076620240bb858124990dfe2be81799a9a0dfc124868502f21ec21c2c05108ed05e610d810d03f21cc40288477070a5654074c50702f214ac074939c870b5654428437f9a9a014410d810d2db23102074d4bd016e03a21bbc1f3145d0dce76d84868437043410d86112a7a3e2c242830f26950dae54a955113c9086e10d834580a20924194d33b08ed086e086821b29861824ae48f41063a28f4b1c82610135086e028821b0a720924194836b068a57421b5c53906a335341a7c507287615eca2484c92d4e15349f3818502610ca610d83292ba214e40288249068b50ec2af96da8653086c2be82e99936152468e421b85d2086c6c242e984921a2c10d8d49068a1ebc3bb83811af24b4c697421b85d20ca41c0821b199d0d1628388130b4e19ecb3d971927aa107c2138111234218da194c2e90d0613f41c084e321a50ba61748d8507920ba612482e906521a143db86b11a9a141cb8c834519c50d2e23b8a470faa263a1a2c8132cf6109c20f94ff081e09241c090c509c6185c7e28643086a0bcc2f582570c5600bc3f68185158d0ca617482491a9a338c194840f286a045c02894ca86531a143db87591afa0e045a28d3285d301442be8a0f048b29aca6e823b823226ea11cca71170234fcb2889c08467248408c8a988457073c066422993be2a3c4228d5a84431a143d8876f15b2292466394f51329087e049957c83a3476428641a18cd60884818419181f246e20a2c60d072504b60fc93791d7606ba094d4bb05d1048e51f91cd149d043e6038c171826129c3f540b392b6302c5109323185502be373873e80a3014402f832703a2100ca0d8051080619ec02f83270fe219cc057810f16ca04a4091850d045616bc05941238ce6017c02884030cf60c9c05787f1021e2d943358123025a0d4401081450a2254740c88233090a57fc0d0902f06190686242829f28ae063c33d85930b020c44ac680cd2226033c04981af058251d42b686eb06561d420c8c05f000a19cc02f832700a219eca8e802d28ae1fc464a869b2b1a068411d81908343017c19380510cf65634339869b0fe23254a2b967b0323592c30a81a7235e12ca087c02106a2100c05783770afa4c6c0c840af80a2100c33d805f23f22a241bb805f1bda08e411587f100a226bc2d6899080bf01443aa810e80a3017cb18805080bf01441c69539080501461a8810f00a2361c1bf8edf0f4501460288673279201447cd810f00be06841a88051003e35c202fc05f0ce64964028405f80be0d440578021021e0c9c2b58589043e0912057c3510d5e100a02fc02106a2068402f810f064e01440578229043f1f240c8c20113c634c45f88c6b219d017e201810f064e017c11581910afa23020c8c10f23f206441bb405f8806043c2be8ded0806014419387f10042087c45988c1249e0a4c02f8329078e46bc2d286a12c150ca61938ca90d8e3cc2122c02104020d448fc8ded04e609bc54491a91266245c4b889e71396078444942298fe237b4813852b0a163aa20d0c8e100a102be44082af04020e042b795c1034202bc92140638ade018a090d2092406048451241a18ade57048b2409b8fe609ea028c05101360d14194809b86a20144114832728a64a0c11d809b251a19cc34d8d710342185204dc051048a026c1a895fc848b506c028822923f2) (q (ReplayFast.packedGroup 6 0x76028810f01d200744cd8476803b03a4087801d032a048c0bc88cd0232275c2be89b682f32e542be8b7682472a1c2be8a66821f0144087801d032a00442078477119a045ca1a823b14d5043e23b801d032a4cea00ec10d01d200740bc8221021e048c0288c9f047245dc39c836b0d121ee43c491cd19b1048e95183b31861043e07481790442007464f8051024608e40878b590a5e5544638410f84860ecc34487b70d6245dc39c836b08da0d0c087846a86872914aa8898c84872cf44ae95511445048e028831d04921a1461887b107661cc41f884770856075c779410fa7fa404a059c3b90cf60dda00ec01d02f2570a00ec24900a2007434587b10e620d2a00ec38504420074059850502460c3ca4a87310d0a090c3dc8789239a30f2059c0510d161ec4398834b02462524110801d06860e14187805102f21e3c39885b70d0a103c3dc87890486043c1b980b284870ecc1f88b6103ae11aa091c17908f2048c5219551138d048e110801d08ea141423c8179138e1a2c3d894370d161ee43c495512a32537453c812304862992282c83d205d11e623a801d044201440bc8843205e11e223ac17908ea53744e3811914ed0d0e1108343003911d600e817900a211d411083438f7e144200ec249003908ce112943f0fed00761108051070a007428285170686497411289f1046623321a1c94924ba08941a195512d0624c21a1d25d044a27cc46686890686045c35d4517863a186c951865307663294a0f401d870a141428b801d24ba538c11289208a2f252400ed25d044a145caa88923125a233400e8117081e50d4493451793e627ec466801d022e103ca1a89f48a0b0e140bc925d044a27dcaa8892888f3014423aca0f171111b634287b90f1211b449d92d9140d11b623692d9239a252a236d1cd142110ae4e187d514e508860bc80e90442355c5438eb701d201445ca955113ad08e64e18a732aa22e0a110c1790a8a09240bc842b0442014434594dd2a32045c2079435047111ae28287ea885701445d1440d97162db44a48b5a8443092411043c9931a2674208897c872b10ac403417982f20e0c0ca8e7c86ef0e0c12e8fa910764d1a1acc31d011505e61248178868727d4aa889268633253c5b68cab16b50916816847482f3091429c805101d205e418c8343141e1a1c3d8873113761f54535431982f2014499d8a0e82f3091429c805102f20ddc18c434386b20d0a1bbcd4906b230f218cc179048a014418c88cd16d215644a5436b93a62a0c3ea8b90848b05e402886850f621cc41b584770afa09121b5c37706d6283a1bbc9e9174e1f5454b42e786360c2441380cc859711e44d5902d127908860748051132e1a143d88731072a0884236421b80e65b0c021943482f3092418e821b0596183441e8f2d1e12585ca9384fb09e6187c066817907623e22165c21b0596186c17380e900a2228c34287b10e62103428b41798fea05e41f842cb863a01442478653059611ac62083b107910b2e18e848f0ca632941f881f30595086e18e821b1f2e3cb492796ea8437086c2e186a3063a1fd41bb83f08b8f0b3c78645c384360c74247c65309f613cc1b385a107e10e5e29384c911de1492173c249063a01441cb860d107a3e5c7968f390d36549c09a865b11423c2413d8ea309f613cc2d182e7098a5af21cbc57d072d11b641c833d16d90e5e07485c30b8e187418e805108d6141c243834306b24e142d683f10af20e5c247446b81d204d441c846d085241548418475044a11ac5ad45c7863a01440748653194a171c09a883908da41548368dc5054e11d22e3c3430b3a0d622e1c57d0435017e02f89988b5f136c7f84115a04e04522d6c4d3203d16a602885e087770eec951457b89f24efa2b9c2e523f9157e02893988a9b1884390454987b227121ccc3992bd514ce0de90448a6319b48274521831e2502288cf97249e0c7491e8f2c8437086c18e898309b64b8c247c7ed16551036206893514061f54553440d9ef22e02114c78f081a3de4114440d96b62e7480e83808437086c6a64229964e103456e421b843601440748683045214e496585888453086c02880e90d0a1ec43c78731070208a428b901d19aa29244ca81df25ad103680e8ae88437086c6a643c9890e0c7427d84f322d213143f68832872b1034685421b8a220754451851101d21a0c1ca81fb07ce0f2410d8813091d086e0fd805104350f2602883430ada39e21cac511063a0144341941d07920ebc1ca85a5108e15ec2b68813090e03e4262439589f61c7c9138669072a15e21e4c0e90d060d0c1eb92eb016e0294653859d0791145e4eb8a870faa2e52165c14f03f60c743fa83d909e6168c06682cb1146403c8cd90fd23e22af497645118a220c740e483f086b3141c1ac4511863a14449f7831d07e21684329421b8d064e1c375821a8a230c74b7c83f08a1b03aca2183e5002a47ca27bc813094113766b089491a25129e3c0857b110d123e2bd84c48687141c1a18372890740b42414487a9fe1cb4052943522fd120e58d8ae912922bda23ac93515d232ac57b446d9a16275c5438eb90d0a1ec43b790591a5511ae2098380881b2a1c3b58b9487a30f94262840c87273c0ca8e434fa1b613141f6412d8f26123a074c0e907a2030e0619099018654fc09680c30c2203a41c9834f2d5e) (ReplayFast.packedGroup 6 0x47541678251264e1c9c129952712a653c2129d1a523aa0b3c7a7827701b60bec14f94a31c463f52068c3b7076a063c1c183d9063a50747e691d5019a03447a7952712a63fd48c38f2d25da094c16691c281a312ec8ea8635075a39dc1ec80d1238654ac129c3ad25d5034606d8057031e0d4c03d87b5059a28dc8d287250e460db4361875d21c603440de8ff5034a441a0f5c38303d6583c5b54103a69a57042b7838307b20d4c08195271fea0ac41da83b7075a1bf48a180d3062e174433f825d05364694129829f061e475416782e684a70e0c1ec8353052a470c12993270e4e1bec8ea8271230e484c152819506fd0c5e2b795c10dfa50745b542b1870657042b781eb16d60c741584103a69a57042b7838302062dac18e8fc307e90ac67e183f282070e0c33f825d26aa0a6c0f5810323860ac4955410383d60edc1c1825d234a3d3c1ec835325d24c9c98087270d6a0c5c8a1903520ee040c1bc8b8728250c5e9b081ff01ce475437d8ff483d70e0c12e91a50cfe0a6c9aa85d107b20d4c8fa8fa9062e07ac085830f25661c3c88383a72385124e83a9071089641ca247c1c31f21120e50982c083db025406640b3816607b223cc5a7102a53220f6c5a72d2e09749af84d903da0c2431741ed84ba169cb4b935f09b207b41f64475854a46ea236c86112f911ae0ee8a5e8857503c6ac441ba2e212d208fca93023e344220bcdc50d820a9c82f440d86f206ca201cedb173d0f5e76d844487a33b6c813437f963224cc0ef8a0086ef32b46a98cad1d8631120c6d317284a3f3418483b7094e06321bac4130ef640721a5cf130cfe0a6c12e850906ea14940819181005e0fec3ef41038662040c1a54375802a1324334918086e72e942f98b9a86d710a43b0404b809638521b3d27f172e12da1afc41b1ac61f9c65c434b84ba5822027c04f048d0d0e33e83c306e9025627d860b012a250a197c1cf27b50ca621d8e92863307ccb76431784ba19fc1f98fa91076487a182d031072d0b9e46582fa8597004c48a429d8106296a14dc029065e09548c0428b813a518c14581ae850b043410dc0510133092404c421384d217a2060d2fb07dd026606080991f6208e406086710132382414d4211896606a429540c18472026410d80c10c264964a6394790cba08441d994572b1a084c35242118c2651e4a6382110926184c04e9463035e041414e40c185961a6c06082850d0615ac75142cb8472026406085b31caa0b2c194428b820a4bca10dc23901320304173821b03de184c04e830f2a7a5404111828b0d0e1ec43b7847729fa045c18296b71966103caa1949b0a290c1623b94fd2aae3052145cf090516585a10dc23901320b9c04e861304350a769a78137002e0a72173c0c1285a08e214dc5cf08ed0a163418883205a1542060c239013203041428239003e15f42c0858305ce0dfc99a809506cd030611c80990182027430981f904374d3ca9e40c181820e042aa8b6d205a2bda060c9ad0471026610d8099047214e4ae180c1050b0c3c0fc8781266a08fe2be8809255903060fc92c30afa16042c182e7266a2024286837e8133086c11c8099061e08fc0609575181a202415f81d7178e263c6628ef51996045ca1840c18472086c04c868b0f5e1cec23b823f050a0a6c1d980c119950a6e60394e312ad0a1618781f9266a20241d28957175a4b24604423f8d161ec43c7823e81331a2c3d884771ef208e404c82851ef2001455f428595561a2c3d7873b12422b7c96483a5266a0c6c18484a715c1026604c85b3043611dc435868b0f6250dc7bc87b90f122bcc14291cd15dd0a16a1b8f790afa2bb2122c4e3070108fea8883808437086c2a28ce30132086c34587b90f1236148e68d60818305fc3eb80c1073e1e7cb5b8ebc818305fc1ce83350181086e10d8c4104720c3c1c08245258614e434287b10f1e08fa122c239266a0ebc12283b126b909160bf879f094d08fe2db841319c508a6a868d12843702642d986152aea086a0c6c3e50806063210dc245063102662d983170472026418e821b060a21dc3418229185219c4283965b0ade1d7c2648b4d0d4229d2114c3811e720c7418283d9031e1a0c951969b07e2570c2b78229092a312c9db875f297a25e498e879716e60a6c1428fc1047e0b44529803d0f810ca634287b108ee3de456343178d0608e404c821b063a0c141c085890ae216cc21489a7247108a618e92a32c1e5a6c1f881ef0a9a312c9db88471185086e11c831d01324cd4351848e813308e404c821b25de310210dc0991e7208e418e93350f02086c04883b1075e14e43ab92c28437026411c831d266a1e046b2851b07ca07341e883d704360bb445186850f6259d47db4099813213746714099847216cc1148317266a10a44cb80991dba0ec41d7865d0e3e3c2204cc239062e4cd40fc8593013216cc2e6818f070235940398f092c2e4e44a958e1b1c6e3a246df84170d89090e3068cba8453090c2d9842904720c743c09335132e02441c08d650a360f94a3b81cd019a08a4861859d24720d7c87e424389061032114c229132e5252120d2250bb246b211dc223263d08e6124812380a208e4194867124b2048a11cc23908ee40b446681170022090458542398b6611dc81682cb0bb62a2a110c04f273e04c20bcc75f2e19048e124810f8e06)))) (q (q (ReplayFast.packedGroup 6 0x19dc2b640c580a204d4062856903690ac61588fe085af0b5c3d443d38a7a4b4a1dbc0f10a050ed61c19458875b2044142894c83b7148c97941d983b6076497643a7874e0eb429490f8875b113c22a90ea874f43cc877846121d10e361a9813f071a03744408445015200ac0a6817a871b43cc389931b0012456c844815f1ec90dce1b98b9287131474217437f90e20df620b8962811b005c04643798d06065410d839085f7476c0168904841b0bec106845d08aa3c6a106d15708de3c6207ec0fd007e08321bbc7d107a502665fa809917c90dc6196917b06df0144000436d914a07d4066414381fa050a1a5c1f9266a51cc0d743398b4e19dc4854331aa124ecc7e3431983ba205a18bc38f02a10c0e2d3830301d10c162c085832032033217dc3891e3d0bae16795a485cf06cc0d78105087d0b5e515854903be31a2158ca3303be14d4636428784920a1433f82850ce2097414385e90562244416b852b02560b9ca40861b18810b9e338916685af186c2838d4c85ab001414c42b1850a097414387cf0bd10a1e02885b30cca0ac4a6f82870f1624442928539012221ba158c665169214ac20793c50a72557a155cb490a550a3603f80850969056e0ad815d1e3d07ae0f5844f08d23c62144d27f01522204258427da4b6110213bc2490d0d096605b80b5079905868d4889104b22e840b08ed684b322447608ec484a7101c2224251911e439a11ec965135104ce0098023026508d626b8f6683f70af49c0834683e73d7c96341eba29a117478b41e58bee1fb20e9c64909d5058e528928482af2bac764816302ae3b8a0dfc1b3091e06c20dec015055506e681b8b2e831b2944ab2413b816e4f32090c2e3258d040e8218f1b02aa42a206ec447088a02e44f540db88061112068c98513be10ec4d940c3923613aa059c6d70ade570473c406395a25a64588400ba41e401a000c3830016034402d934d00c602cc000856d0dd639e2059c6091e820c74401827e80030e0c031805b01b6065400580d10166030c06e9527293e254c7fb80b901e245142238001144a32da06ec3830016036c0ca805b05d603440318fa10166030c8d3823d06a609fc7a894a5238a4ba498086b511c206342438ff703d203748c183d70241037633781e4818719bc9c780c280c7036c0ca8383269a018a06dc38300161e1c068c67d07720e32005c05b0016099c135825d269a0e0ca9387bd051a18ac068856d0dd6484c7e48195159503461c1934d01b60372005c0d1269a0e0c005856d026a32b47de893f0f0d002e02d934d0cde0e0c081819500c63e84146800b271e0632005c38300b64d3412e8103032a018c7d0828d213a05dc068825901b6098c0058aa104a1036e1f180c280173d4402b91c507b20d4c18c91d706f204ec06d82cd21ca44240de853300164b7c23e40dd82ee361a068d34d070603742b686eb20ee06e41c180d083734d341bb894c81bb097412a805b070603748de8103036e08f413190310a1e3204293833906de167c1f941b79dfe030a081c38302ee1e1a06ed34d070615bcae0943b195a354c068c1952425002e8eb800b29f24dd47fb40ab859a4bb202dc38302ee0e0c06e83b700b6097408180ab063601cc00a8019029658bca6440ab820603741c1805b075a0344055825d076e0ed49a681b72c122d540dc856d26da16920dcc383262e1de4198807122fe3204098837c836f0e0ca2c867f0536052c00a82470115040e06e838300b619fc12e83b70206474c0db962f09b617c20dbc38300b602aca2c825d01ba0edc0a5801519624992081c3830ffd02ae02d825d01ba03441c181fb07d21de202dc0dd075a0edc068934d07060d4c081945900b6549c055831d063609c41578073228a3fdc00b801500864aac0a59079258a4fb4872405b837e0eb41db838306a609fc18e91d3055e12ec8d3827d1ea2451402d94a501b2471403d92e905aa4c9c36781b9036e43940859108837f0e0c0df826b07e906fe1d6838306da164c05583d9063a098c15791451ea2439423e918901b200dc0dc8dfe82070374068838303f60fa43bc80dd07d203440fd81f9075a4d341c181032a4e254c98e8073008e0054b5a859f0a5a1bac5b59249240252fc8608f2d0f8d040e06880dd076e0ed40fd80cd07064d340fc83e904aa07ac08184f309b6194a081cb6b0dd60a0413b82351f620c1206ec0d1269a0e0c1a9940304a603749b383f3063a0c242d290f521ee074c7d4837111920a24157909d228a3d44884825123ee43948e280d902021b7a06ec0d1070607cc06e867f04ba3ea441d814a81bb03440f9936b07060374039801502960dc413583ec81bb03440f982530706500ca12934d26720c745b582af0dd639ec8fb81030d360a348e984bb06120c744c480dd0f8a06fc884429580520054123427796d61bac14082472e1a4a7a129c1eb07060fba128c4bb088e18c490484c7242907ae2cf80d082070dc413e8cb1029503767a880572422037484e8263238a462403d82d711e600dc35c8cfd0d9a4824440878481a34d341c1856f2b82040c0c781eb076e0eb40688b6b0ba219fc12e829b04a2094ca93840d2c120cc40d9834b087d094e1c1914304a646947a783f501b20c3c95991d3238612ec44c4253837206dc871810b220d09461c191a5075a0ed41ec835307d2) (ReplayFast.packedGroup 6 0x3ba055ca6102b60592045c26b0166194c13683ed04ce02acb5f83b90002022c02540b3828202ac0e381f904da02ca0e3c141038e09b41f641c78f9603b417681c72782138a0b5c13500361f8c83c414181564d041fa40aba8aa09b42fa80ab04d60fd407683ed05da071c0a082672b92054402082d50c5605ac06683bb09e64a1c116851a85ab194c30e87cb019905ae00d816a828309ac055860b028249ac32a414184da09ac05583f50c160fb40e382ed29de5042055c5f50a9209ac136805104ce5154055825b09b659ec29681411f7a0eb483b907120f211941c041418a5a59eca2a81410a5a515465982d52a4e16247ec835d0bc9136e02385f882830eb429740ab8bea1524135826d00a2099ca2a82570282010426d818f1f7a17c41f681b128e6184c1ec821b01d222d48ea91871fea02ac8e145f18eca17c2309c0410b1241dc924842a89b7099c2fa84db003a09ac13680510a92095c0a0804104ce17d4abb82570a9209b4028945507b209ac133862b0c4a0eb4309801b0be118966fa869a89b7099c135826d00a215242fa825702820fd407686152d8659ea0a0c62509b60a742f88fbd0c4a0504a2a82490619136e0a0829d28aa1f3400e83ed07ea0b042f880ed22e646141d687a720ca136c83d86391b1118960a0829d28aa41e431285f107591896a2a8fbd0be25222309c7ed1fee475c8e294a112662a9416681190f8117d62fa80170bf309ac136820707e917d6135826d1001179621585e48be314b402392728bcb220c83b454984d609b459b435d849252220b5c7ed0a9102be09f816b015e0d7220ed1a3083917860e486fc8bb702dc9a441659dde059485645cf8aba139c996411b9212046c50c811d14090af63cd8881057912a625484fc8b871114223802d10fd100e20184408b7344fc365440b8bee0e02172c67d2d0e0f0cb4281cf08161a9214dc24707060a6a0b7c16f13b61f844e7412185ca04822d7c1c9001914de29b8907123a0784494453791f214dc4f745aba14a3c5c0aa903c8b23014c2af457f8766505440486a5016e0c0c0ff45499052086c41841c3838606940fe44c785f24ea2200c1950d0d0ffe1c380b2871b51e401d43418b4e15220f5c1eb0801070e0e1834087130e343b3437587fe0e22178c5f706e908be07a84c680eb01d4117402380460bc202fc5e500bd15de33e9368860707e42d742eb806e42bc17541b78446045c18181b68ab31594a2a455189fa43e22a6c15521f1152633b94ad0b951516af9922f04f514f6b4d83f10392189229ac3c3065a5ac49f296868a67168c0c6417b82f60554278d09108c6420a24ec76d09031cdc3b9962488ff565493444338bf60e02212cdbf1d2211447444409832a0dcc20484251af510ae4998aa5023a2bd2212c11d02dd10260ca8a7e868306941a04407849235ea200d15b22a6114478f43a3a85203a21c8c48d00390e3600a927c86af4c7c23b430b94ea58ea183c4e1093a541480e42b58e264e6c1f842939e32054c773429188760e320f3c10d1a95003e007880e83a301441c840bd83ce3d1204bd4c3086649ac140404b817a02fc3194015802a182c04b81d1009508768f591b321e6456c91287111ec907460bf869b0cba4a62025c21d002a5abc04b860b298a13ec15a95750c16588402584b6812f005430580970cde45b4a6184250cca199c32f85ab2856537c0e881850af20e8c23f821503aa1cca04bc097002a182c10e8291052628f42c382b5281e0b16009881312290ad630590288527087400a860b012e0a44815835705260c7c1859021281e13c475582b48527005430580970522087481583570c9e195414982b5281e0bbc13d86ad013612da15ac1832bf2415a149c4f922010a460bf95d6843b025c30585772bad025e04b85770c16005404b942b0526087423f8083056a0a442bf8958856b182c2c3940f0c9a1a8c1ce4291802a025c3058409285608743639700812f182c34d80830c16196c32e865720ae025c14884b4812f196c82b86570cba020c04b829189ea503cac693da812f196c3d980150c164d4c81040158c16005484096af1f361734189829105920b0c04b828f1056503c3284291802a182c34d96af1f3617348408291051e0ad42034291862619742e6860b058a0e6c04b91010c9d0056305857708fe005434d865d06261b1c1ce83a122d2025c27c8290802b120423f8577010a182c0148015066a3bec36383a122d20c1c1478097059210ac00a96af080114be2c490768523182c16282c91ab20a4490645298c1a05fca9596870cba0c4c2c2966b2296474410f86508a2b0c7428a4517838e276437e88a88a2b0eec1fa4125acde108403a81248a23253446b450f88c23b2a08dc11b02322cc2256c1af1e7a03ac256450d83aa164206ad52705cd034e06980d522710fa647083e88a131a2c80687b8834f012408281a702611416029842c89f700b400c824686e72d641b9440188025882271c1c70df913768da92470bb248fa264d1b70bae4902263c5a1189512b62568eb1288512ee22a8380892b11741c0416f82de2f244ea416f8bea05ba247c0510002053a243c463070111f62378380887f19d49e586a4882f381434d440d8cda2122203d40f09690fce0ca902c87d308dc07441cb8b72072a102c1c904090f5e0e48f90836b)) (q (ReplayFast.packedGroup 6 0x1b5c14d856505ee08140e98761041a3da424581df0356182c81092ef184e17dc1778290835716cc4bc94bd057a4bbc75d81aa853719d40aa85b3062e0e04966868f04ea0ab42ce829b06d50b56a76826905a90c5e028847705da2c2c1c096630cea1a3c18b81551a8e186c5978652862f0bb40aa838100a23cac36b8583062e17dc5bc8bd91372309c68d8d39000a151c534431782aa3cac6a3838105da055479586d70522014417742fb827e2dba148c927155e0a4457c42ef918e11da0efc2ef03be077462e42ef92ce07844da42ed9e02055216ac67527450af652e8a6914ca0bc452042adad9e353214dc5811f464c3c2c1922c84f32834275427783ba29720dccd4d037226f40288b7d2a2e159468f8e3119f506e636b8bdd00a226f45be81551a8a0e0469e855d031a31942a9859719f61cc419e833b1a3e0b6c08b8223027e3bfc13b418da5b635320aac15519f20e141c084150a3226ea0aac38104f205540c6829b136a139c30095f10e0106361c28155070209e43008d4d124e06342638966831b353433a838f1efe256a0aac3851a9a54e41c7829b070e063413c83810c02353433a82bd1a32315c13381b9055a055495c83a50f850af61c0829b1a9a0e1c13c8601057a545c0dc813f17b506e61c084e705b606e487c42bd87020a6c15e838705b609e43008c5d17aa04fc64e8a6505aa103461742d59992154215ec54b0aba34620c6c387053609e41c08601071e06342d782db055a38e470e813f17aa078c5dc42ad8cda0e0468c8c5709ce078c3d5916305f213f492c8af8831b0e3c14d838104f2180416d8eef055a04fc68c818d18ad0ab65ea8bb9031b139c0f18f6d031a3c7a14dd2a11a9909e6133856507fe099c4de8d1f0aca2f7416d805116fa34f42a38a6d027e30ac206827789fa153c70b4267aa2e353212fc1c91011096e5be8b0d205a351212ac67d07860d44a9085811f6908b605b80b90e6908ae33186c70b15076e0748b530d920e8a0ecc2a3054e45ba0e8c1d1054a0a9c72e41d19c7a0a8c71f41c7928e19c45c7419f87e24df20ced68d00563b641b04199928e0d24b81417980a2016a0bbc94d032a0eb20b5c16b28b24d34a769403061e549c0bb8f83042e099c160417781da1de20b5d34d29da0c3c31441659e663d942ec8f7282a31334115412f865637ea096c57d291a160c2c0857b019903ee2be858881b3276488840d7857a0e02069c5c52ae901f67d88135013a4d3a03dc1eb070101e606c80d31f5d01de25781af036604140ed405d80f21ec43b1807b00ba22ac03e8077113e104c24d405d91fa0174471857d11a9017602e824901ae01ec0288477205a20b407d881b033a1e64a0040fb80ba092403d80d724be088c99f9279119901ee475866f00f21ec438d80d700ee01ec07d940b22161a6a07dd6af11ed035e02e8277111a017406b821b01f63e8447540fb80ba086c3d8871b00ee01ec475882d055a088c47080e881af035c44640f5826a19c407d40d786e221d203cc27700bb04b402e87d900a220dc06b80f5025a01743ec8051106e01dc06b811900f2067a096c7f9070a035c03c807703ba04640cc80f58dea4aec3ea40d79036035c46d80d710f6035c07a886511ce240a07ac0d710f6035c46d805d01ae0d4c03c817f03a23882057c11d19fd025e1cf83c50199017604b802100b9025e48180970afa236a04bc09700a222fc41f87e91c6202bc4584097812e035e028805d8cda0172057c6f92ae9025e481809725b621ec02883b3119e02bc40e817f2d16161c1cf86a510560c0cafa40af909601e403b86f92aea1dc445d4097a5b623a202ec6f90d35012e028847700960fcc10d404b821a0654816838480170c7400587a7283a583c1d8804b00ba4d940a88653000a07fc37e8d0104fe0a0412b85e32e1a022e3c9838080bb583c1d883af283a03d40ff879525de5abc1a7940f0ad210a426594550b1248049038381089e484a025c00b2c1e0ec41d7941d2d5e513c995804b0e3e13cc27a85a30cd20d3c1cb816a8097002c18e86532656583c1d883af27421de417d804b0f9601cc1a780170c3a0982025c31d0ca64c3c0a8932b2d5e583c1d893a11d6a0a0430e8179025a0d3a022c01319e5002e43b800b00ba022c0a8804b008a0d62045d36524d656b2022c0450cfe0a6a025c00b0a2a0c7412f804a80bb002c18e827f0ffe096c43b851500970fd419283ec8017054418e800b05023ad413f825500ba022c009804b25aa091a045c00b00023ad202ec151063a20840bb400b82a2002c02e831d2a4e035c45c952702a2002c02e831d07b2025c13c808b015e09246b885f7180502be8eb8ff7238a53e437d87250d8646240578b2125c21c345528adb091a063c08c841320f20e2c90140d79af60924a7c8ac4815f4624970870d031e0e4202ec31d0c6a1b5ca76869725b60c5c29c8eb50016019c06e9527001204bc06b813f21ca434486f90cb1f1e0b3402e81650bae10f472780af1d66099c0ec90b482cb0a8c59140d7983a03740058b032a4e53e406b85d30bae32347278d0105de2604039412f81ba2ecc5d8952700162f0455b843b01ad002e315800a81cb4e4c03980e50365040e097810282b707441009145016608e448741419aaa27444228a8081b303641f540ef8b361e442db40b3869a) (q (ReplayFast.packedGroup 6 0x6940f6822d036e06f41b38429070219b413a8e6f08ca11842b68e98837b0e0433786710d323a2c230846f1d0206f46da41b7870219bc32c86570cda19c412d81b71d0211a42328db51d1a09ac2b385ed055e4304229422d83da08b4748825b85be587c9d5422d83da021c1c0866f0cda19c434c8e9d1d220d9c2148e8908be08ae2b68ea283db0e040f6845d08a206dc74441ed83da07fe6df81f184ea39ea0f6c087070219bc3388699089e11540f68e831b7606f621481bd11fe011c20d41ed870211642278435010e19bc32c86570cda19c433980f7036e36cc7228e8504d6159cae385a30bda394c6fd81b31c5e175c0cb86aa836f0b7c33888ff052d069604383810cde196432b866d0ce21a640f68429037a0d9c0d281b708ba23fc0f8826b008e17b48b882af049212d46bd864910ad07c66d582a51b4d07b604383810d3207b40f88367034a113c0db41f18cde19b4338832b049206de72682a51cc9069672382a51cc5009e33786710ce600940418013004e01fc21781a5048e06dc0f881ed1bb107c6338866f0d320b2c1c0866d0656004445e8411115907b672282a51cc106de41781a5817e009c22086710cde1a64165801b01620e0418982c70a0209c45c6415f8cde19b461940fb82be11a407d415f8b5636cc0af8dfa82af3a746df8381171a4e5c2318e88828b11bc74141419b5236d42ec8dc281f7368485e8da481231e640484065a63e06dc46640598faa552c2e7401180b20194124801101d310541c0405980d62954007805918a633fc12487990a110196035805900a201947b1847680cb019420087b90f1201ac02c800f2d5e03a467f8c531a1e29540f08c8f2a8656c2074d6af00d603a4548805100d603a450794e3122503a61248051229211da04ec32508ed01ae032809d07d201aa04ec05900d6027407488e708021ee43c487b1032a0e040a0814501f635220a2c5552a3d03eea8680fb19fd0506035809d01d2239c6a140fb89ce1652074cc3101d210043db86b1032a0d3461e40e9832a30c40088c150832303204ec06b00b2003c04e940d00d601442e6860d291a03a40a280b906262312074c00f00d601442e68059013a523497f83130c1a13bc462409d8a520b92035c059000a01ac04acac7009630c2035c00f00b2100400287b70d620654b578c3d17f22b1c61796c907010166124838100ca03a402880590f323e84035857d04aa02540de842925e60274864409581d2016402884a10afa160c116830501d21a0c028800f0ada4edc50d844d1f7e035202cc06509120f0c19696870afa10043d8876f012a01640ca806b00a20e0412d8cfb1a3e4a744708ccc80b3016420087af0eee06542be800f0efe314c1c08c5707a608ec630409587022bb457c929d2a822b844708b0680d7019420087b10afa01ac04a847b10dd0256a468583032a1604b5780e90afa03343cc809505d2340c6a140958afa0252035d48d0b0606542c096af01d215f40358fa303d901ae3c78cf7070201ac65f40e987ba15f453580650f320654028857d0ed62dea02cc67d00ca01642be853a80b319f402c8065801e043202cc0590cea19f45f840598cea357c33a83850a76019402c80d914b25a2c60c40d98a8e278a032c67500b20e1471889e280b319d4698400180024b6c2be800f1a95000696d800100b203a41d983030d490166943800125b6014402c8fe50b5a097c2bc4059876608ac95c400187665b54028800125b6003c1d98059000a324418186a50cc64a5c0d287bd06190166389800f13c601942b583b32daa072402883d926c217840ff80d9026a253406780e702ae40948358ed1211e01640e082d112aa0ea43a087430d721ca418b88f109be0bfa074d68b0ade3fca069c54d1ed9016e1a884dc801f0144007805b01d2088c3cc94b080b72384007c05b08021edc3588db70c2e0ee40ca800f070632b4b0783ed05e6190446c405b8436350c007c1f10282014407d805b1026003a02dc05103e203ec08b80d30afa1a0c02d965d075903ee0f881410afa014415b801b10261fec07d42b783e20504069857d00a2016c10d8c9f0d121ec43dc87310f1230bc4af833d25b2282a0f8c14100a213dc656821b01a630c20a0c14118a215f400287990b0e092406983b30c3232b410d868300a216148e983f10d0a075c3d8873103e2097e2b7841c828309241d9830f07e2075c30c8cad043615f40698c9f00a21a143d8873102821a9433186572d160e6c92c81f1056e00720a0c3b3061e0fc430c8cad01a615f4028814104be086c64f86850f621cc40eb81f084bf097c2be8f390d3a15fa0a0c0d307661864656821b0afa0c3c29e814083e33bcc23b89c30eda33fa07dcc151fd22392069c24901a61a0c07d857d2921034e069818b87c603a2069c18b01a651220c5c683031505960f88164848309048494351899217542e991b082a305440e790d8869f193c87f86a480170e3c00542418b7e09021a6d25f0a2600421a4c26d06810bb631094088477097446941bb88f20e140ca823b01d103860dd84c101c20eac3a282ec8677183c25c4325832a4c7a02ec05d0e290c5e02e86d085db017436942bd80ba4b92156cbfd185d0a6e44289e282e305c484f429196122de20d5c38102aa063418b82d5276e19d402882ed0b661a3c9668275063e) (ReplayFast.packedGroup 6 0x9c6c840538056014c337866d00ae0abc74e4057804e038c029865d0d3219cc07f814100ae0a7c02e924f213a0d4c1c1949706d20e740a28e6d1c9a39fc70d82a7038237840d381c3082e05cc0a14145804e19bc33686710ce60924204816f028a38346f98159026a068c71541458cde19b433886730c7a35d463f85431c8637bc1ed81350346389a02ec05d1b1e009c124866d0cde19cc1b982251aea18f46c8405d804e39b472682a11cc9015e0a080ff004e00ac0718e6900a61a6402b83d90706493c16181451cda39347328037059a3a7c39386b900da368c5c688811d11015e0a080ff004e038c029866f0cda19c434c867302be493ca4b836900ae09240a2840902de0b240ab863d00ba31fc6f78e4307b63e4c0d48e2682af009c3388df31c1a3e4c0d481591c55017601b846f0c7a5c3c1688d9480af009c01580571cda39fc70d81c100ba055c753415f81fe009c01580e31cd2014c34c82c3028a39b47268e6502ae524c75341458cde19b41248b24828303fc013828081c7038c1328dae81c7014c6df82490cda19bc0138dad005636ec31e8d75120219cc1b980e30d320a046d381410a86089416482c3094a493c6dc949706d212f46d88da105a2070415e40539b32009c6c8802b028a014c31c863d1d42178c01584951d15014e0a2802b00a504be339837880a719bc338838104be11742378e8b1d064d442f1842910a6014c750848d1bba04bc7244145805619bc3388dbb0c7a0e0412f84551b6636d4214885326a2178c2468d9b00a6370c6d3812f85a64042015cd990cde19b4157802b004e09ec12b825d05020e0476c86710ce64df40a284fd08520d1c265850102be00740bb8135025d051601580271b3219b4337827b055e0974140937d07020c5476c86710d3219cc0ce84cf0bc60b1c7ba84ab028a0b2437582b5075a42ac3729564833b3664337866d055e0e0476c802b004e196432b86990bce0924644819d0aae0b246de885305c906761c08ed91b3200ac013866f0cda322428f85571c9636f473582a705ca12ac6ef415f804e19bc336869901d6546c1a581390492147a0a2cdfd08ba36720a0cda70b6a36ca09cc02703a2374c6e682a11ba1021e013827a8057021c6c982650cae19640298d0d0bda19b40a2802b1af605042f7865d099e18b4ac68138828b364c04382650cae19640298d0d0bda19b40158d7b0282133c31680b71d2236fc1c0850308b61674751414190ae219a015c08700a63434015866f0ce219cc1248e911d2e36fc26183f90852588424684ab09f6378414f824b0f3904e63368c430be6057a07fc2651b2503ee1bc89aa810f0e041658d930702021c6df82f305ca132c11186590cae099407d85e9088d03ee33686710ce6067470d85710b4638dc0ac835713c5021e07f84cb1b260e042348465010e36f40ce83811b2619bc33686710ce60c542b885a301f6251c0cc813500fa041410f850081ff364c1c0866f0cda19c46d98e8905e6021c742819d1c260c542b881590b4638ba043c66f0cb2195c33682af04ca17a2015c66f0ce20ff424f8430804f19b4338802702720e0407f8087005613649d3830d1b6504e601580872d1a00649304087810e03fc01580270cde196432b866d0bda0abc1898649027236d47458271036e06f209cc02b0cde19b407f82af0c92009c1c0845503da36ea043c027010d03fe01381fe8057009c015808784d609a46d7402b805619bc3368699010e09d407f880d055e39ea07fc02b028a0e04337866d01fe0abc42b83131af6180c58e40ff83e2021e0438027049236fa043c02b004e19b434c8d7b010e0a240a0402b8cb2195c2f4802b2c35021e013866f0cda19c4043402b8d32009c337866d0ce209ac1318dbf1b4e09240158367010f10a41958db280570924013866f0cda214c6d985b51ae1009e32c86570d3206941168289004e084c1c082b708ce08aa013c381056e11a40d2869924fe08b41b3885309624eac01580872bfe009c26583110cba0acc426863705760b7c33880190ce604e41fb82890ba2178c72c84171c4a03fc7324087834a1a6493f822d06ce214c258808706050ade0d28699045a0d9c429927f0962021c337866d1d120c0c1899052845b19bc338842905d108ae33695d4834b0e043368671034a3a4422d822a834b19c41c0866d08e211742b68e8c828b0e0433786590cae19c4339829f028a13ec138962104c65a3c22282ca828b0a7c0a281a5045a0adc9d783031b660e0433686711b7e0c3623283058ada36f2181c2b7275e0ba2179c4711c010ba61c0866d0ce21bac2b682e59d0a11a475142df807200dc72242b7845a0e0415b8d7f05971094163c2c70efa36d2163c44f08ba36ca15bcde11bb611746cd422d84d609d411686570cb217b4337866d1cf60abc3248857080d08b607b837a834b08b40d281ed84ea39ca0d2c22d028a06941c081ed1b76096e745845d1d3908b60a281a5053e0e040db884f03db0e04336867110a621a20dbc699008206dc93f8853096106de13a8e7104ea0e0422a8e7a834b0e0433786710d3237740d28dd908520d9c25a8ddb07fa115c21780471b3506961c084611bc105160d28087053e0e0433786710d3207b411681b7037a0d9c214825b04be05146d9425f88d211846dd425b8cde19c434c8087053e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d402e40338006015c0288b4124b22a7440c8b7d2d5e00ca03ec051006a015c5a081dd00b22dfc2b086890f721b9c0b487b10de6066c080805700a22d0434487bb0e9e0f7c0e0934505a205d4377874505f60eaa036c0591a9601860088d4c806b01640288a0914de158401a806d29b900d602c8a6f049200d4030805914de01442b086890f62282403e81bb14ce3de44fa8087144209546a64087800654aa030c05900a2018406d8a5d14de29a42fe832880fb0144504806500dd018602c8a6f00a21584504806d284e293202cc267006a018403e8565010e07745268e3100b1021e01a806100fa159402c80571c62314a03ec05704ee315a030c059006a15940368051026a14e402b806119d25c44371816902da04f403393e9081e11a4823938902f5018602b8051006a159409a805900da018429c838700fa1b8c0b4813f1c622f2a03ec06d2aa5018681d81fd271201f47639393040e0184249407d80ce52a49d3959e80b3014401a8a0900b201f42b28521026a0e1c6fb407daa2601660288b6f0a96015c5a08a0903ba00d4599813f00fa159440280592d5e4e545bb8b790bee43f203ecb5f0a421dd4a7a405980a22df40288b6f166604fc2a5868f038a19dc2fd8b78806b014402c807d2d5e021c01a8b76810f021c02c807d2d5e35340d5838114ce34dc4db855d202a1f52043c05700fa0164b57803518bd01f66a580592d5e30a402b805900663532037c057004e08e45eb405980b230ac02c805717ee01640288b3b00de016451081e11a9a0e04273807d185a58542cd87830e621f544dd406f985e016602b805114d601bc02c8c5d08ee34f40438d371a9a19d40ef89b50faa0c6439882f90e922c141ef8485074a3c74968408782aa01ba02cc05108ee29ac0378381037201644dd406f80ae01bc0f3407d89ce156c7fc406f80de1b5c6a5406f80ae352469d8c630f320e0420087b90f12139cade859a80972a740258b7680db046408e8a4c80bb08dc00e405780a606346a54053801e353201ac1ab1a9900ce0288011021a0f0ca90867d077a1884018801d0066162c001952b26b500cea46857704ca0d0a018c3c3077a11eca908621002a04b42c5402786a60432001c031004e000c33786590cae19b476c80331d460abc2f4826d1ced00ce019802780ba0e040298d930006009c337866d0ce21a6433982732a4e0354164894d006a14446f78df3054e09b402b84170136147a02ec0531b26000c013866d0ce21a6433980ed04e64c740399527002e011c16480570856322c09c40578d32009c164866f0cda105c6f78df31bf637142da82a71641014e6c9805303ae366433880110006019c337867306f2015c68589d7172a0474374816c80af19bc338867301f5014e33880110ce6015c08b8839035a042c02940579b260e0400180270ce21a64339952704e603541c880351be637146f7826d082e37c430282cf2021014e6c98003004e195c32e83771fce067a01bc5d7080d00ce0138d9e805731141428c348007000c337866d0ce200ac01983811db200dcac8842909ea1624746845d0a6100de76c8381006600dc17982e4806f4ebc01540358ce219cc09a40338cda19c418280318cda19c4375402b8006009c76a40038056000c02b8d990c7a365a001c02700a609fc001866d0ce611dc013802b1b1639a402e805700a619bc3388031059e00cc1ec838307e20bfc04c83a50e4e1ae49ee806d006a00e419f872f0e760d6c0378e271bd638bcac5813503320a2c431403380ae00ac029805d1b16000c01882cf0cda19cc23b867126fa0d4c1758037006631fc629896f080204743fe40378cde19c43398e271c6e065451c8deb2b16066414f807d1136218c71740338ce611dc338803300224dcc68b40338cda278c0f18d631a9e15f46c44031804e39a472b8e29006600c403686b50d7a1b7439586e11ca219b433984770ce24df41a983651c1605643d0814713c6268c29f94dc8067009c1ec83f11de200c403686bd0d7e1cac3a382ff26e202b472d84ed22021a8c2c993e0806319bc3388673006200d401c8033006e37c47298dcf1c7604dc09a81a703324c1c9bd4003804e00ac6c58e6900ba015c029866f0cda19cc07f808707b20e0c1f3809902820a7c0018e5105a20bfc39386b903d201b401a80e2800719bc33982cf05fe1c9c35c932727ba07a40368003006a04bc6f78df9052a0d540a48de48283009c73483010e4e1ae499381e900da000c01a80e3025e37e41aa87131bc904be3388673026a4e340d48dc705b2375a071c6710ce6373c0718df0810f009c029827b01fe014c3378671010e3964097829f26fa06640ca8a391be104be07f8053010e396401580271b1639a402e86710ce64df40ca8a391be204d40c781a91b9e00cc38c81e8810f03fc013802b1b1639a402e8057059e04bc17e87270d724c9c043824c825f03fc339866f0cae196c14f84fb052a050400d812f038e28e46c6412f8cde19c4008812f1aed0506339847704464c7c337866d1aea19cc17740ff804e014c13f408786a64df202ec053004e09ec337867100ba021c6d9802b1b7658841fd8db508aa36fa043c02b00ba36ec2308dbe80bb00ac02e80871d06097c74e40e3835204d2043c02b00ba096c337867100a6009c5ae935080bb24dc029808680af) (ReplayFast.packedGroup 6 0x11740b9892e80db44cc88b9309225501a61c085d10c6a1fb4234845d023e048c4aa837f00d211dc35e82250e0a01b20a3c4030ad1048e8b78fbb054645e208fd3951ed23b6c9d8819923bd027630d80ef0ca60384951806100a253b4117810d0ffe0a0413f8295041e013c0a6809c821b04ec9b640ef85aa00c2070d2a31e560384171831d004e00549d683cc81c3182c30d864e81b313841c040b382fa009a007c00f1ae10276007829a812f003c4f14093801e02ca044c00f1af501de007835e80db003c3034057801e306200fc00f003e23846b84031801e361c030800f006231ec028847700ae2a4c6af8077187e051c0364077801e014423b80571526357c0188c7b0f7e01b669880d917e100c6036809d065a0f0c1ce823b00ee0274018806d07860cb41cd828f078101de007803100ae2a4c0308d5f03c20f6402884771a9601dc08b811f0126025a018c00f00ae2a4c0308d5f00da02741e192a31af6021c59496af1ae200c467080890702104c183409d801e014423b8bf100ae2a4c0308d5f01b234c204bc00f1ae2360c54981e1287650d429c840f0702414c27380ee8127003c02b8a9303c2014423b83d92d5e59e403b406d801e30fa02bc00f187e009c007857d000a021c6c1800f0afa00146af817f00a211dc47d813700de161c67084e500da075c02b81b1022e0cf439b87890b31015e00788fb0afa00140378587026e01b40bf805703525b1a036c17f035e024c15c8585012d015e00082bf035d00760078d8680232ea4007c3cb02d2004400e9649001d004604e8122801f04340078011004e01b4639801100ae35ba036c01102f22c7a02bc3cb00ae0e04008806d01c223742be88ec813b088c028809c82f30f2c02c816902f200720b4c10d004e0f2c02b801102d2239c6184169821a05a20bcc0510446027402b410d80a2003c1e5810d0316088c04e4169802235ca007c00f07960dc402b400f801e3102091c057079503861a9819508021edc3dd86b10e9e5b8c92888192d8a0b7407040918a0e009a008c285070210043d8878f2a2202442d981b90bfe004410d84010f621e3c44e830f053a05e2008c01103750356155807c8023004406a810d037218d412a8ce280230044086832d0246009c4738168824706e42ff81228377035460641b981aa004404881b91e72303a0dcc2850372092406a925f004e088c473801c8373004406a80911e72339a0b4c5071d59035606a801180220e0414284010f62065411440d59f62024204ac17312bd024604885b301290246048823880bb51541c0855903f21e0402e9425262e075406a816905c646ba0dbd2db270906ae0c68537033d00ae7d0830f266a07e43c0823f0056032c05c84a7004d00ae0fc83b5061e4cd401580b70a1a1e7a015c30f266a1e04262947f071e07e41da802a834b0ecc1cf417190a2009a0b4c56500c21e143b080510d1a49fc9d884d7080a562c0b886d702d2055c41c83270f66562c3b481ac83435abc329861b15fa10ec58e418d83420634230844b200a465415391ea831b06340cc84551ffe0a9c8c741a18342069422791e1231a0a9c7fe41a5a3de4664153900a834340048f382a72321067e0cf915722c6113c8a7419f833e454c22a914c833f1184225915a833b2d7413d83750285066e26c81568333462c1538ffa831b479422a91de82e305c4378850f1d9d05c62788ed282bb19d402886d702ad00661c0801927621d8206fc25102e242cc06f9159214e057478c400380060e4a0c3c0030b2105ee0018cee82ef000c93b417580063e320b7c003061505b6001853482d3000c11a41678006059a0afc00304a5056600181fa82af000c13e4129800604a20aac0030341052600185bc828f000c1cc414580064bf20a1c0030abd050600183be827b000c76e405f8006017a09cc003030d04de0018848825f000c7b3412d800616a2087c0030bbd042e00184d4820f000c50a4101800629d207fc003020d03ee00194b881c7000c8be40db80061eb2056c0030431026e001864a8133000c38b407d800619aa03bc4771b062ca4b3f8c7a80eb50d401340658996100a02bc05108ee0924032805680df000c34d406d8ab65a02035c0032c66157a030c57d004d015e02b810c80bb000c34d81f900ed0166001925880af003c10d8d7280a74bbc27e404ba8f21a42019c41f084e3202013c385004e35340d58d4300663e8458540339852009c4dd8d4d2a2e0a7c01980050aca34747188cf8804f015cb578d431a9600cc02b8d4d00d63ce4b5780510096009c1c08d4b0bfa00cc02b8d4d00d63ce4b1440278066015c6a68d4b00d63ce4028838100b2009c02b8d4d2d5e2f5c6a092a307863092013cd4b00a6009a02cc603050e0a4498f8b7880af352c02b83e9070a014c6318d4b070200cc02b8053021a10043dd874f0f621cc41248d4324be088c23f95e71995015e6a4838500ae2c2c6a582a91a85015e6a480571a96014c08684010f761d3c3d8871b18c62c2c61496c524960cb4a3740579a9600cc11181db00c1014e0298d4a806b159421086d9202e14b4285808d16e500ce4dd838100b2352c01a8ca100a201645bf856100da00d402b8b4103ba01f408b805d16ee01bc0ca810f0d121eec3a78b3b0066353202ec05700a22d0434487bb0e9e5abc5be8819153a)) (q (ReplayFast.packedGroup 6 0x363d28495001902b601880ad0cee00ec05e84a92ae9037e04980e2819f243c04f82b0817b00c4056867700760004b498215065e009a003c889092a001a00ec061003902b601880cf2d5e000406f8353017a0144935813d01c2275c0008b95000234ac000813f015a31d464e8a8725de30d2070c40b1a5a00044ef8b9d1ab6151c61d92ef151d033e06780bd112a037c1a984fd206e006cacd86752a2e09e428e926b00c601640ce40df819e02f408680df112a03845f2410d8dae043209ec38f1d690436b57800117ce038620580cf01be2fac0008bec81bf02f41ff40cf819e18d405e8433013e13f421083ff17c1033e31a80bd00360d4c219809f206e13f421080cf0a3a49ac6b6867504f257c4031819c819f027c21995171ad902f62c680312162208c01d867926365a4c2b2806100a202f4b5784f5072e033c4eb840b13bd033eb5780cf01be02b40708be1027a30ea070c0a71d1d037e696840b17a1033e0678d2d081634aa05ec031216200ec33c931b10461594030858d017a34b45f689df019f02b409f90f1092a3bb205ec0310ab23e04858803b0cf2159403092a50866102c06785a10179033e2108d76817b0d1420584331046018428086931aee02f408685d3092a3dc205ec6ff1afe10cc98d882300c201442c9858d068a140405b80cf01ee1a4c24c80bd0b8a09ec1308217011a00340c780df126102f6219801b288258e41328b7302ca090408280e1221a456480180bd032610da0a3c123242105062b681b5259904e623983808267112c1c0412788a20e02091c4570701043622c838081fb113c1c040ef89ce0e02070c471070102b62a58380814f10ec1c0409f8c020e02013c579004d02760c1802681270614013408382fe009a038c00125a101b6b57875e80d301842d7402d80c20812012c0010395008e01583e48017014400540178c16008a00ac5b307290036091800d1fae0a847ef400d83b211d2000c001001a003e36b80308003000400a8f228003031c00a80010caa003c13a8012801f018400a800500020bb432a8017001e3cec2dc4013a59a00c2007c0150002018400b800500d2003c1c088810059003e00a875300d24eda000c015001e01a4036866900c60184002860b0002020c10080250a8a004c01b891f245900de2c28026805b31ac10640138026064432940258f96005401892cd108e1884139827500c20014356800f06661a9c041833502960004100860b0c1201a4036866900c646e4038802f1c320e041fb80ef004a067cb52802d006e3e9c7d584551f5d00de31a8037224e44748b191390b8e457a01bcae5006e455c2489154806f11540d090a922324494821912d0bee03f2016c7ed005a115488c8fab054a44b2016cfa703b244ca012c38100a213444408b9f021a0272000c60b0002050200bc0150caa2e141d98c5106425b540a8400f802a003c353806900c20014b57917b2c96225c1cd80e10b0a48b43518652801f003c3049638801f00b4012801700da018400a800500d200dc32a86530c1618840538093013e03b41c0875f0892202400792cd04e606aa007c00f0111027e07c80010401003e00780ed070220242fb815a81271b1c8dc403780da018400a800500d20c7c18e815f013e02b41358275259a024c0ad82011c9e00dc89e40ad8ebe1d4a04fc01700c20054002809f005a02661c4860b096901b603080050cfa0f0ca9083bd02d900560348061002a021c036867d291a5abc23d83c3065a54841ce8005077a1914070857502a202b403e80f1070216c436b80990ade0562036c087002a01a492780c7024e018c199806d00c200140348083074215d407040c78cea00c200ac0150163161c0134083878e031c0e78f9c802b018404180cb0b16005409d4083810e02c4041803103a65abc33a868f00a20184013827b26b615a2070c18924aa044407040b180c2020ca0780f11895020e04180511f421732041c0830102069400d80b100c201440028203006219d434782f70fc604cc63590468027004c012805104f65abc123411fab8e14ac2b4400d801a009a04ec879013904361be87ed108217dc40840ef921e0b5c0f2853681c34adc03e409d86fa0bd4572400d806219d434780310cea03842c280610b0e00349638877013a194c625869104b1027686d948a801b01a4018867501de141c03180e101d61a8c2c386230b0a204cb57857902720db40c780cd05b6027403593b700c20144916800c80c702b4093400d870209ec02080f1001a01c40bb818d074e16ec0cf8063021a0d5408f85f7125a2b4c0f18b12823f467c7e7863b22d504365588aad15560bc455a40ef80c215a2075c67500a2000c3b340e1ad5e182c16280e109f203ac2c391b881d7182c0188675069d038630586550c160a342c285872459027602c80310cea01a40288f23013a05d49eb409d9e46018479c96af0702312c21480f1159d01b603486092c722d0a034c03100d219ec34840698c3603bc42f92bd01de186c3298069017e02c4070806109fd01a630d867b1a4e186c077865301c2018462580eb019e4a8c086822f027602742668f2b00a218d41b182650c560f340028031272a0b6c0a380690f4a14dc7858f1126123c3a034c0e10c3603bc329939500c2312c07580cf045e0e04028863500d214dc0f5838b00da) (q (ReplayFast.packedGroup 6 0xc20b5c00918b105a60048c5282cb00246244161801231320afc0090645056e00483cc82b300241004155801225ca0a8c00918d9052e0048bbe82931594018414780122eaa09ed1b522c643e47f7922a825700241eb4109807a0a9c38593270d521c9c113809f0da90416004880a81d300c4139834881cb00c4134826f0681030e00486f6817b020c1cf40af9ae603a468940a181de0422012c009036606fc9ab8148804700240488083004e21b401184d32706009204dc0e5006101c6858803080bf0e1c0184011aa7200c2004c031001251540088568809702bc23b400980620e3c004402180be00c200dc0ad0fba05ca004c09b0012012c6f4952700350026018804b0ab20024a2c92db1f850026086803101365154004926b015a148c025855907b2008425487dd09fa40dc59a848f003e52847a8914521ca4134050402180621b5c095401b8062026ca76800b814622040a340098062041400486d70062383c04d800b1262000418e865302563404b61400b8062012c010855900162ae45808b171546151c4ff400980620414a2a809b1c1e2204291804b0042156431a815100e21a442108675018624d4902801f01464e4c004801a80e300c431a809b081e51542ac8539027a24b44958925125202f405380ef00e104f601894550136148c02580210ab2054c04f813d05b611dc57d8ab1029627da0a9cb11153e2acc4fc854715f905469a68030820b00c470794550136148c02580210ab2041400586910cea007c0a88477023229f4077921108662a3a0a8cba702322a5a0a5c13f203504f60779210820b0414a72803101360414210802108ee383c2078031027654e411989d6827704ec4e9840b13b504ee04f846c820b00c4a2a804b0ab2041494381b6825700c4707813c820b00c4a2a804b0136383c44085230ab204acb70810482574b6c01841058462246406890852002065c8ab40c3820a030c118410581b2091458b40c395562a645718adf0a8e27c2060c0c30061026e018838f01820fd418d809b01c3571c03a409b80ea00c418486910cc64d3404d8ee9071e383c02580211db60234170822128f65014b388105074225a2060c031071e012c2ac80312a723f0a04dc0311c1e0e3c9a6804b0ab20c3ca2c85172805012e018838f009501ce039847d0ac612ec7ab407380e63d740998f6480a704dc0294073890e048c919404b80624d3402585592a724b34a7686610a56026c070813700e604ac0608211288a022a095c03100964b34330852b00e6026ca7680c9088e022a070c03100964b34330852b025651e407081ef07de0fd40e6946b035d03860189539269a156407080c102d60012070c03100964b34330852b2a721564070409b806254e49a685590296589c04d92ef02764ac485d414b806254e42ac903727b505160418026809700c40258031071e05120a3c1071e9505160188559269a53b47e696c31d6a12a444081398272041e0518107241104e67a88f4b015a028a093c08307390436a768030820f11f490240f5ad5e13f2072d6af1b820e5a040c031010218441c640818062014401d80310aca19847d8839680bb020402e40e18122068c0fa802710da3af2069c637004d02a6053923e8147028c24a84bb1e99028e0a38f50812f02247a4812323f5022609984871e9502163b3802680ff43e47b4909101a6054c9c9916280ef2e8c4638b2a80e73f34ae3405d810a009a02bd6b71f6500ae03f8282804b0ae40d7402387420e7c0ea946c802300440184019810612b200ac015079100462ac8e0f071e014400880190d22197c00f813528ce3f3447081050045006600c838f00a20094015806f00ba1852020c127227a1b1486f40258ab2383c1c78051002204d400fd079003e41c44409073092a12ec763926b20e9007e2b180fd20ea02a483940198ab2383c1c7805100225abc18e944f0dae04d49878eb520f210a406e907101fa41ca008c051002200940308838802300443c0836e8023045c0fc81ad0032025ca3b802b273a00440208161004a15b2008c1170032025c028802b004a4e7495f801f0022047402b401980a200ac9ce838f28aa3f3402e859d2a4e028ca5e801880e316dc3ad813880b7016c8ab9163092a3c6a02dc05b024612ec78f405b9e3211f48ad4033820605cc23e84bb052500962ac8030803b5b0c05b8273017255dc316885b0cbe02d400e803b0d220e1c21f858e803b5b0c05c8273016e1084abb862d088609b4935808900b6007403b4007804a1bfcb6180b70f96109c13682730532055401980310dfe5b0c05b8299016a109c930952700761a441a0868f12ee148c07280070d6d0096b6180b9016a00c401d95390b1d006e87081532281001eb4984210dfe53fc02880e100be220420f8427003603d403e91a100de17140a28007022218da003c69100e20f3c12c8073004a001a038c691020e01c42b992c6820f08041ea40e1803600cca89851d00f9017e02f96930b4e19dc210841f084e1214a7f807d090a19dca56801b2342427412b802f0222169c07f8e0f29da0ce413682692762001e1008007001a27b202fc4852d26169c33b807d01c2107c213801b2342383c33b841f088252b4528952f00bd038633b8421083e109c00d955d2a7653a49828b4d005e148c08381112dd102f6498809f1255) (ReplayFast.packedGroup 6 0x3082017c0d902fe14e4017895f027e307a017c95f001e078ca0c878d2dee2aa2008c00f028e3104030800100060494008802d02d604fc4af4011802205941228150805b000c6208051001e426409280610146031c16d817f004a055c87790f901fa12548758eeb084e148c3e94025801e032c064815b0309000e028800308ed006e01680ad02e5000e0128c4100a2003c0638101012a011c2168003003e000403082db02fe549c02787cb24c25b0c03480730a3a148c0da94e9003604a40178115058202cc026800912be027c1be8f3f11163ee408c8355142d027e0a9809f15910256620800f004a000c00f82db02fe148c05780ad012902be620800f05b6000c034802502fe148c00f80b6804b000c620800f018e00940488075035604b42ee80fe804b31040308001004a000c028800f00d21d4c27e8497003e01ec063801b2bca03540d240699882135c0ae4025800631040008061018e019ca93804f00e65794094804d004a13341db404d85821fb456340259882031c0018051001e01ccaf281290f96006c06a804f2a4e019c00f85d10002018402680090ac644947d5913522320094896404d9882031c028800f000601cc00d87cb009e549c033801f0ba2000403080d5025200248909129222a44c47d280258e120b3410581088037199c781968e8007006c0208c410002018400184fd001e0b6c9db8051018e05bc08081830a0a10b40318b5d008e013409080250342057c01681b5027608c409e8f6c800731040078001018e000c02c8183084602bc0a1806304f604840d481b280373104007817f05b64edc000806100d2000c29180af0186006c4af40c382b202de016895e815f31040078001018e5b0c05b80b50365000e9db80af0ea6549c0014069988205fc0348523008101a6620800f00a2031c048807500c604044bc842d0ebe034c5ae8337024201f44a281b6808331049db80af0ea605fc007800100c2031c04880b10082047a001cc4100d2003c02880c70966000c5b3809100ea06bc046804302f622da057cc41001e000403084cd0bb618b40db40a3824a03d2019d05b01e900b6019802d020502860a485a4812f1fb40dd400b81d2002a045c0e50015007600e800a81130664005407fa4f6002a039c26d0015019e13a800a80bf09a4005404f84e6002a01cc265001500c698e801f0326035a016c02d097611f4766402d9da6048c844401f82fa007c2cf8158803f007c2cf817c803f05f40b6802d02c6007c0c580c300d21d4c0ae927f019e051200fc00b006205f401685690316070402f8051003e05b43af84bf2d4a25e49d3851d039204ac88f8027010601bc080870709061852018c18b006100b60c5802d006300049c1402d801605f409b805f0e2615a40c58051003e05b40df803100d200b402c897b02ba039c07980eb0ea65c342918039009e24bc006c00d0fd9013e00585690a46017c389837f1592002c0df805f0e260144077807f013e2b0a01cc9c706fe2c52018c18b2705007e005848500be05f400f806102b200140dc860f0062002c0cb806100be01442d3816d0ad2066c0488027025e0444096401f82fa167c005848500be01442d396af02da05640c5800502ae2d5a009c16b035a0644235400b801e0b6c005401181de03640b0400b821a00e400982372d5e002c008801f00e6019c2ed804e80e700e400982372d5e170c223810504fd019e0518e750112041c089401f802205e400585690072004c11b96af016e02e44548447002a39d409c8096802305e40058569002600e400896af293e549c078833b003d004e01c80670b92197c00940678072002cb5780110c1e007a027c015115100e60088038808302dc0d94039807235cc2058e7c8073004401c810d13bd00e601c810d001600445f68d2d1ac2078c0bc813f0186428201cc16b007200440aa40399c2200440a5401f89fa028473a401581ee057a005c14100a205e40a4800b026a018441c801e801705e403380150b3a002a00ac14102f2019c0c7814900a201cc9db80130116197c0578039002a2214b77804f05c100e6b3685cb09d24d3a00ac1790082022c0a4803909ea0052020d20323f612547a440398b26037409d8f5100720102057d3b71f4203740bc814900c202ba06ec06110e603448fd407380ce05e42d18e7502824edc039406782f2549c0a4805100ce4e4c173406782f2050406e95270292014417385a303ee39d40998066828305e40a48140826704cc2b1920880cf019c08984bb2405002e0bc81490282002a089d1fb2d863d2a088c113022201f2097c16d2a7501de03b89d6814302846b040eb82da53a2067c4d70cd204ba004c009019d00c6075803082bb05740184121824200c201ac0350061071600482d6838709e401841638012058a0e0c00926ad01a60048068837f002429941bd868200c20ddc0090a6d00b6004802c83730cc401841b7801210fc01841b5801209620d9c00912ed06b6004823c835700240f98030835300243f241a5801231aa0d1c009121d0686004926e833f002415841999f8e00c201dc03b0061065e7a38030832b00244e6419380123efa0c8c00912c906360048498831700245284189801220920c2d4d50061060eb49803082ff545c018417da72a00c20bcc697006105de347803082eb19e4018416d8cee)))) (q (q (ReplayFast.packedGroup 5 0x56cc021801b0ea6007c9ed801f000e002c0b681770a46001402880192b66010c00d807b0ea60244b1981a7008a00ec00081c309fa09ec02c862b001a06ea00fc005001601440b68177003256cc021852300361d4c0d38edb0076000c95890370c160e2425b401b80a2001476d93b08033000c048800b02da006419a80fb1f6201440028edb01090066005816d02ee0144002808d0a4600ec003807f0262010c024801908061d4c03d801b09fa176c819805903760a5c006401b800601bc005816d0122021c322961901f5006600280510262010c266800b02da05dc29184d70ea50016005816d00760012005c0070006002c0a480a1068a006c00c95748037002c0038149068a028400d80230a0203dc00f4023800e002c050814901221494935805100e20114040803b02ea4c6c05680ab00c200d403b401f800e002c01d817500e24c6c0a480a101221494056926b0156018400d93af00a202341a285012416063413080d10439006e00580510292001c986809a8017002c00f80670035007e048882324d614aa00dc005034a002c02795270036111c0038023004a446489a91571f5601cc00f40258016013ca93801b088e001c25d8fa7222e44cc820803d054e18f40399123049e0b3c104947d20223c34948912b091a4554085915c8047001c71c401fa24a0b3c104810910b9006e00580b900275b0c070400b800a001c00584d7099a00dc0ca805a80170014001800b012602742c78001001e05fc0a693b7003e4edc0038dc900b61d4c009819f038a148c00d80a7086608c491f401f8122031c0078063000a017400380592ce201ac13d80c10023069402d400b8122009ca22806f000a01442d6816709461d4a002c007000655d40028083004606bc02b80b1006e00aa003c003003e001c00580110292062c02984470ea6148c00ec0830311004604880108017024400580118062149a005c14902b1001e0768091263a5b0c29540039882018461780111882031c028800f004a000c0ab806102b2001c00581972a760f84242808b24c600e407a967b00b60084a7f8096800f3104030801102b2003c0638051004a000c0ab80012ce203d4016805b008200742e08006805b000c620806100220144b3880f5018e003c01281570002004c0cf802d038a03bc054402d988200040088061033e003c0638051004a000c0ab8433038a169ca9d80210072172a008c00318820004030812500220ab40164011988201846178011000631040078001213204940bf8539005e303c077804d12a22aac0f1881900aa1d32026c95f027e3022017c011000631040078001213200bc5db895f027e) (q (ReplayFast.packedGroup 4 0x46840718029001e053c06f81148003007c0488019003614ac005816d07c201640c38001002a001401d800700b6068c1c28009037608948cc919502463ca200fc0910032006c295800b02da0f8400180591df205dc028800507a200049d380bf017204148d096c3021e067200dc091003214ac9d98015000a002c0b6803b000e006ca9380108037024400c852b002a0014005816d0076001c00f8fa112f212fc00d8010803f008c010801f001618ac0de402381220064295800b02da01ac2e280888043024400c852b002a007c002800b02da00ec00381bd0042017c3f680730376016a00fc0010c2a01ba00dc00b02da024402380db001601cc3ef4001802a006c00f96af00320014005816d00a2001c048852b12f212fc00080230ca6187430f8403019a03e402380731a45008e005864700be4ecc2f54001801605b400a80010076193430e858e803f0014028800307a2026200dc01500320014048801b00b214ac30593530871006e002801b010e53fa00dc01900e9005600a800b02da00ec00093da802b0064005816d007600cc0028051000e024400184fd0bb6123402c83d11df214ac0328187002a385493580ad095201e459a80e300520a5c00681bb208e44e488e8faf225e00fc047947c80330014005816d02ee014401d85230032) (ReplayFast.packedGroup 3 0x12c0f18119022e003c16d800702b2433c52540078006000460a40058002001403080c4800b05fc29c8005022e0004028847729ae2682002c95f0007018400e4001803200040648003274e01d2001c0010016000c002805f0fbe1b1a002c00101760064002800b02da014404880030022001c1e88ef90a56038c8d0818100fa005c9ac40078022004c00596af0012000405a800502da00ec0038091256202943a9805b00da061c0dd86a70019004e00080b5001605b401d8fb1048500460048001000a002c0b6803b000e40dc0084009800202d4009400180021f2c00180910032006c77c800b02da014400283d10a56))) (q (ReplayFast.packedGroup 2 0x4b2460d83a500de001e09380bd010619a40d88ee1004d00161c280050a82001400180010e3a33d2002c003000a0004689400589020cf2001c17f0a7200140018385000e0004a6b8168800f000403090cd093a33fa001c385000200140288117001e0474003811b00062eba003c001000a04740b4806100a2) (q (ReplayFast.packedGroup 1 0x144007800108ee001400188390012001408e8003022e000439e8c1b00021d2c0b4806f02e2501c00340098002001423b811d00062f3c67a8839022e) (ReplayFast.packedGroup 0 0x313ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33513 : (runProg 6 (evenMask 217) (s33513,get4 s33513 0) p33513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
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
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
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
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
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
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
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
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6171 := (m.poolC false [10, 12] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h76 h84 h94 h100 h107 h110 h111 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u47 := (R u111 Z2401 111)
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
  have good : Claims4 f s33513 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4042 u76 76),Z7017,(R u1 Z5 1)⟩,⟨(R Z807 u76 76),Z4935,(R Z7744 u28 28),(R Z807 u76 76)⟩,⟨(R u65 Z1695 65),(R (R Z5529 u29 29) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2678,(R u61 Z6151 61),Z2678,Z2678⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4422 u100 100),Z7147,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5043 u53 53) u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1902,(R (R Z5655 u45 45) u100 100),Z1902,Z1902⟩,⟨(R Z3069 u107 107),Z6602,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u1 Z398 1),Z4721,Z7300,(R u1 Z398 1)⟩,⟨(R Z1208 u20 20),(R Z5282 u107 107),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2079 u100 100),Z5771,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3472,Z6773,Z3472,Z3472⟩⟩,⟨⟨Z637,(R (R Z4846 u76 76) u100 100),(R Z7523 u28 28),Z637⟩,⟨Z1424,(R (R Z5396 u45 45) u63 63),Z1424,Z1424⟩,⟨(R u111 Z2435 111),(R Z5867 u63 63),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3756,Z6896,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4200 u29 29),Z7047,(R u65 Z27 65)⟩,⟨Z859,(R (R Z4971 u29 29) u45 45),Z7777,Z859⟩,⟨Z1755,(R (R Z5556 u29 29) u107 107),Z1755,Z1755⟩,⟨Z2859,(R u61 (R Z6255 u28 28) 61),Z2859,Z2859⟩⟩,⟨⟨Z295,(R Z4502 u100 100),(R Z7192 u28 28),Z295⟩,⟨Z1077,(R (R Z5204 u53 53) u117 117),Z1077,Z1077⟩,⟨Z1953,(R (R (R Z5689 u53 53) u100 100) u117 117),Z1953,Z1953⟩,⟨(R u111 Z3256 111),Z6686,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z462,(R Z4773 u76 76),Z7415,Z462⟩,⟨Z1228,Z5301,Z1228,Z1228⟩,⟨Z2171,(R (R (R Z5798 u53 53) u107 107) u117 117),Z2171,Z2171⟩,⟨Z3533,Z6794,Z3533,Z3533⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4864 u53 53) u76 76) u117 117),(R Z7591 u28 28),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5413 u53 53) u117 117),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u111 Z2489 111),Z5962,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3824,Z6933,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4284 u45 45),Z7076,(R u65 Z62 65)⟩,⟨Z908,(R Z5004 u45 45),Z7826,Z908⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R (R (R Z5583 u29 29) u53 53) u63 63) u117 117),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R Z2900 u54 54) u64 64),(R u61 (R Z6363 u28 28) 61),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4594 u107 107),Z7220,(R u71 Z327 71)⟩,⟨(R Z1123 u94 94),(R (R Z5227 u29 29) u45 45),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1987 7),Z5712,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3372,Z6731,Z3372,Z3372⟩⟩,⟨⟨Z509,(R (R Z4791 u45 45) u76 76),(R Z7448 u28 28),Z509⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5344 u45 45),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2246,(R Z5823 u45 45),Z2246,Z2246⟩,⟨Z3609,Z6833,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4882 u45 45) u63 63) u76 76),(R Z7645 u28 28),(R u7 Z722 7)⟩,⟨Z1591,(R (R (R Z5450 u53 53) u100 100) u117 117),Z1591,Z1591⟩,⟨Z2592,(R (R u61 Z6023 61) u116 116),Z2592,Z2592⟩,⟨Z3875,Z6955,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4356 u53 53) u117 117),Z7112,(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,(R (R (R Z5025 u53 53) u107 107) u117 117),Z969,Z969⟩,⟨Z1830,(R Z5627 u45 45),Z1830,Z1830⟩,⟨(R u121 Z2956 121),Z6462,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4654,(R Z7252 u28 28),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),(R Z5260 u45 45),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2041,(R (R Z5748 u53 53) u117 117),Z2041,Z2041⟩,⟨Z3428,(R Z6754 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z559,(R (R Z4824 u29 29) u76 76),Z7479,Z559⟩,⟨Z1370,Z5375,Z1370,Z1370⟩,⟨Z2262,(R (R (R Z5849 u53 53) u63 63) u117 117),Z2262,Z2262⟩,⟨Z3670,Z6864,Z3670,Z3670⟩⟩,⟨⟨Z774,(R (R (R Z4898 u53 53) u76 76) u117 117),Z7707,Z774⟩,⟨(R (R Z1630 u30 30) u64 64),Z5494,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2657,(R Z6094 u116 116),Z2657,Z2657⟩,⟨(R Z4010 u76 76),Z6986,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4058,Z7027,(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R Z4944 u45 45),(R (R Z7752 u28 28) u116 116),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R (R Z5533 u29 29) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2809 126),(R u61 Z6175 61),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z267,Z4450,(R Z7156 u116 116),Z267⟩,⟨(R (R Z1047 u29 29) u53 53),(R (R Z5047 u53 53) u117 117),(R (R Z1047 u29 29) u53 53),(R (R Z1047 u29 29) u53 53)⟩,⟨(R Z1921 u117 117),(R (R Z5662 u63 63) u100 100),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z6622 u116 116),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4736 u76 76),(R (R Z7360 u28 28) u116 116),(R u65 Z422 65)⟩,⟨(R u84 Z1213 84),(R Z5287 u45 45),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2117 121),Z5777,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3498,Z6778,Z3498,Z3498⟩⟩,⟨⟨Z647,(R (R Z4850 u76 76) u107 107),(R (R Z7529 u28 28) u116 116),Z647⟩,⟨(R u84 Z1431 84),Z5400,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u111 (R Z2448 u107 107) 111),(R Z5872 u63 63),(R u111 (R Z2448 u107 107) 111),(R u111 (R Z2448 u107 107) 111)⟩,⟨Z3762,Z6904,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4232,Z7052,(R u65 Z31 65)⟩,⟨(R u84 Z891 84),(R (R Z4978 u29 29) u63 63),Z7787,(R u84 Z891 84)⟩,⟨(R Z1759 u100 100),(R (R (R (R Z5562 u29 29) u45 45) u53 53) u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2872 u117 117),Z6298,(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4520 u107 107),Z7197,(R u7 Z314 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5208 u29 29),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1962,(R Z5695 u100 100),Z1962,Z1962⟩,⟨Z3319,Z6713,Z3319,Z3319⟩⟩,⟨⟨Z483,(R Z4777 u76 76),Z7426,Z483⟩,⟨(R u121 Z1270 121),(R (R Z5308 u53 53) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2186,(R (R (R Z5803 u53 53) u107 107) u117 117),Z2186,Z2186⟩,⟨Z3548,(R Z6804 u116 116),Z3548,Z3548⟩⟩,⟨⟨Z689,(R (R Z4869 u76 76) u107 107),(R Z7596 u28 28),Z689⟩,⟨(R (R Z1577 u29 29) u63 63),(R Z5417 u63 63),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨(R u121 Z2541 121),Z5978,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3831,Z6940,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4300 u53 53) u117 117),Z7082,(R u65 Z66 65)⟩,⟨Z917,(R Z5011 u63 63),Z917,Z917⟩,⟨(R Z1817 u107 107),Z5601,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2914,Z6382,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z331 71),(R Z4604 u107 107),Z7227,(R u71 Z331 71)⟩,⟨(R Z1128 u94 94),(R Z5232 u29 29),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2007 71),(R Z5725 u45 45),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3378,Z6739,Z3378,Z3378⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4795 u53 53) u76 76) u117 117),Z7457,(R Z540 u76 76)⟩,⟨Z1328,(R (R (R Z5359 u53 53) u100 100) u117 117),Z1328,Z1328⟩,⟨Z2250,(R (R (R Z5832 u45 45) u53 53) u117 117),Z2250,Z2250⟩,⟨Z3615,(R Z6840 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z4886 u76 76),Z7667,(R u111 (R u71 Z740 71) 111)⟩,⟨Z1597,(R Z5463 u63 63),Z1597,Z1597⟩,⟨(R Z2608 u116 116),(R u61 Z6039 61),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨(R Z3976 u76 76),(R Z6961 u28 28),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4376 u29 29) u100 100),Z7123,(R Z162 u20 20)⟩,⟨(R u84 Z1001 84),(R Z5031 u45 45),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1834,Z5633,Z1834,Z1834⟩,⟨(R u121 Z2963 121),Z6514,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4667,Z7265,(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),(R Z5267 u63 63),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2052,(R (R Z5753 u45 45) u107 107),Z2052,Z2052⟩,⟨Z3439,Z6758,Z3439,Z3439⟩⟩,⟨⟨(R Z569 u28 28),(R Z4832 u76 76),Z7496,(R Z569 u28 28)⟩,⟨Z1375,Z5379,Z1375,Z1375⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z5854,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3679,Z6870,Z3679,Z3679⟩⟩,⟨⟨Z782,(R (R Z4902 u63 63) u76 76),Z7714,Z782⟩,⟨Z1640,(R (R Z5499 u53 53) u117 117),Z1640,Z1640⟩,⟨(R Z2661 u116 116),(R u61 Z6107 61),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R (R Z4019 u45 45) u76 76),Z6991,(R (R Z4019 u45 45) u76 76),(R (R Z4019 u45 45) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4082,(R Z7036 u116 116),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),Z4949,(R (R Z7761 u28 28) u116 116),(R u65 Z843 65)⟩,⟨Z1723,(R Z5540 u29 29),Z1723,Z1723⟩,⟨(R u126 Z2816 126),(R u61 (R Z6195 u28 28) 61),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z284,Z4464,(R Z7165 u116 116),Z284⟩,⟨Z1054,(R (R Z5051 u53 53) u117 117),Z1054,Z1054⟩,⟨Z1928,(R Z5669 u100 100),Z1928,Z1928⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6646 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4746 u76 76),(R Z7393 u116 116),(R u65 Z430 65)⟩,⟨(R u84 Z1220 84),Z5292,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2131 u107 107),(R (R Z5784 u53 53) u117 117),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3505,Z6782,Z3505,Z3505⟩⟩,⟨⟨Z653,(R Z4856 u76 76),Z7547,Z653⟩,⟨(R Z1443 u76 76),Z5405,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u111 (R Z2453 u107 107) 111),(R u61 Z5911 61),(R u111 (R Z2453 u107 107) 111),(R u111 (R Z2453 u107 107) 111)⟩,⟨Z3778,Z6910,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z35,Z4248,Z7063,Z35⟩,⟨Z899,(R (R Z4987 u53 53) u117 117),Z7799,Z899⟩,⟨Z1763,(R (R (R Z5573 u29 29) u53 53) u117 117),Z1763,Z1763⟩,⟨Z2876,(R u61 Z6323 61),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z318 71),(R Z4559 u45 45),Z7203,(R u71 Z318 71)⟩,⟨Z1103,Z5215,Z1103,Z1103⟩,⟨(R Z1971 u110 110),(R Z5700 u100 100),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3335,Z6717,Z3335,Z3335⟩⟩,⟨⟨(R Z487 u76 76),(R Z4781 u76 76),Z7436,(R Z487 u76 76)⟩,⟨(R u121 Z1277 121),Z5317,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2210 u41 41) u47 47) u59 59),(R (R (R Z5812 u53 53) u107 107) u117 117),(R (R (R Z2210 u41 41) u47 47) u59 59),(R (R (R Z2210 u41 41) u47 47) u59 59)⟩,⟨Z3564,Z6812,Z3564,Z3564⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4874 u76 76) u107 107),Z7613,(R (R Z703 u94 94) u110 110)⟩,⟨Z1582,(R (R Z5422 u29 29) u107 107),Z1582,Z1582⟩,⟨(R Z2556 u117 117),Z5994,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3859,Z6946,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4318,Z7089,(R u65 Z70 65)⟩,⟨(R Z942 u20 20),Z5015,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1822,Z5610,Z1822,Z1822⟩,⟨(R Z2928 u128 128),Z6414,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4616 u107 107),(R Z7238 u28 28),(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),Z5241,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),Z5735,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3386,Z6744,Z3386,Z3386⟩⟩,⟨⟨(R Z545 u107 107),(R Z4802 u76 76),Z7464,(R Z545 u107 107)⟩,⟨(R Z1340 u94 94),Z5366,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2254,(R (R Z5836 u45 45) u63 63),Z2254,Z2254⟩,⟨Z3620,(R (R Z6846 u28 28) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4890 u53 53) u76 76) u117 117),(R Z7690 u28 28),(R u71 Z748 71)⟩,⟨Z1602,(R Z5475 u107 107),Z1602,Z1602⟩,⟨Z2613,Z6054,Z2613,Z2613⟩,⟨(R Z3990 u76 76),Z6970,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4396 u29 29),(R Z7129 u28 28),(R u84 Z179 84)⟩,⟨(R u84 Z1008 84),(R (R Z5035 u45 45) u63 63),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1838,(R Z5637 u63 63),Z1838,Z1838⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6542 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4696 u53 53) u117 117),Z7274,(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),(R (R Z5273 u53 53) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2059,(R (R (R Z5757 u53 53) u107 107) u117 117),Z2059,Z2059⟩,⟨Z3449,Z6763,Z3449,Z3449⟩⟩,⟨⟨(R Z621 u45 45),(R Z4836 u76 76),Z7508,(R Z621 u45 45)⟩,⟨Z1388,(R Z5383 u107 107),Z1388,Z1388⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z5858 u53 53) u117 117),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3710,Z6880,Z3710,Z3710⟩⟩,⟨⟨Z788,Z4926,(R Z7728 u116 116),Z788⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5504 u53 53) u117 117),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2665,Z6118,Z2665,Z2665⟩,⟨(R Z4028 u76 76),(R Z6995 u28 28),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4098,Z7041,(R u65 Z23 65)⟩,⟨(R u65 Z851 65),Z4956,Z7771,(R u65 Z851 65)⟩,⟨Z1729,(R Z5549 u29 29),Z1729,Z1729⟩,⟨(R Z2850 u63 63),(R u61 Z6219 61),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z290,(R (R Z4484 u45 45) u100 100),Z7184,Z290⟩,⟨(R Z1073 u117 117),Z5197,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5678 u100 100) u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z3204 126),Z6674,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z452,(R (R Z4750 u63 63) u76 76),Z7406,Z452⟩,⟨Z1224,Z5296,Z1224,Z1224⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R Z5789 u45 45) u107 107),(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3524,Z6786,Z3524,Z3524⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4860 u45 45) u76 76),(R Z7559 u116 116),(R Z673 u30 30)⟩,⟨Z1490,Z5409,Z1490,Z1490⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R u61 Z5947 61) u116 116),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3789,Z6916,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4264,Z7070,(R u1 Z39 1)⟩,⟨(R u84 Z904 84),(R (R Z4994 u45 45) u100 100),(R Z7813 u116 116),(R u84 Z904 84)⟩,⟨Z1770,(R Z5579 u29 29),Z1770,Z1770⟩,⟨Z2885,(R (R u61 Z6343 61) u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4576 u53 53) u117 117),Z7210,(R u71 Z322 71)⟩,⟨Z1112,Z5219,Z1112,Z1112⟩,⟨(R Z1976 u110 110),(R Z5705 u100 100),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3353,Z6724,Z3353,Z3353⟩⟩,⟨⟨Z491,(R (R Z4787 u76 76) u100 100),(R Z7442 u116 116),Z491⟩,⟨Z1288,(R Z5326 u63 63),Z1288,Z1288⟩,⟨Z2242,(R Z5818 u45 45),Z2242,Z2242⟩,⟨Z3570,Z6822,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4878 u45 45) u76 76),Z7634,(R u7 Z710 7)⟩,⟨Z1586,(R Z5435 u45 45),Z1586,Z1586⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),Z6006,(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩,⟨Z3863,Z6950,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4342,Z7096,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z948 84),Z5019,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1826,(R (R (R Z5621 u53 53) u107 107) u117 117),Z1826,Z1826⟩,⟨(R u121 Z2951 121),(R Z6442 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4640 u45 45),(R Z7246 u116 116),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5254 u53 53) u100 100) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),(R (R Z5739 u53 53) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3415,Z6750,Z3415,Z3415⟩⟩,⟨⟨Z551,(R (R Z4816 u29 29) u76 76),Z7470,Z551⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z5371,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2258,(R (R Z5843 u53 53) u117 117),Z2258,Z2258⟩,⟨Z3656,Z6858,Z3656,Z3656⟩⟩,⟨⟨Z759,(R (R (R Z4894 u53 53) u76 76) u117 117),(R Z7696 u28 28),Z759⟩,⟨Z1606,(R Z5483 u45 45),Z1606,Z1606⟩,⟨Z2632,Z6070,Z2632,Z2632⟩,⟨(R Z3999 u76 76),Z6978,(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4412 u29 29),(R (R Z7135 u28 28) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5039,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1893 u45 45),(R (R Z5647 u53 53) u117 117),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z3048 121),(R u61 (R Z6555 u28 28) 61),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z386,(R (R Z4712 u53 53) u117 117),(R Z7285 u116 116),Z386⟩,⟨Z1197,(R (R Z5277 u45 45) u107 107),Z1197,Z1197⟩,⟨Z2072,(R (R (R Z5764 u45 45) u53 53) u117 117),Z2072,Z2072⟩,⟨Z3458,Z6768,Z3458,Z3458⟩⟩,⟨⟨Z629,(R (R (R Z4841 u45 45) u76 76) u100 100),Z7515,Z629⟩,⟨Z1392,(R Z5392 u45 45),Z1392,Z1392⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5863 u53 53) u117 117),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3718,Z6889,Z3718,Z3718⟩⟩,⟨⟨Z800,Z4931,(R Z7740 u28 28),Z800⟩,⟨(R u1 Z1672 1),(R (R (R Z5517 u29 29) u53 53) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2671,Z6134,Z2671,Z2671⟩,⟨(R (R (R Z4035 u53 53) u76 76) u117 117),(R Z7000 u28 28),(R (R (R Z4035 u53 53) u76 76) u117 117),(R (R (R Z4035 u53 53) u76 76) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4044 u76 76),Z7018,(R u1 Z6 1)⟩,⟨Z808,(R Z4936 u63 63),(R (R Z7746 u28 28) u116 116),Z808⟩,⟨(R u65 Z1698 65),(R (R Z5530 u29 29) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2680,(R u61 Z6155 61),Z2680,Z2680⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4424 u100 100),(R Z7150 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,Z5044,Z1023,Z1023⟩,⟨Z1908,(R Z5658 u100 100),Z1908,Z1908⟩,⟨Z3071,Z6610,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z415 65),(R Z4731 u63 63),Z7302,(R u65 Z415 65)⟩,⟨(R u84 Z1209 84),(R (R Z5284 u63 63) u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2081 u100 100),Z5772,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3473,Z6774,Z3473,Z3473⟩⟩,⟨⟨Z641,(R (R Z4847 u76 76) u100 100),(R Z7525 u28 28),Z641⟩,⟨(R u84 Z1425 84),Z5397,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u111 Z2437 111),(R (R Z5869 u53 53) u117 117),(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3759,(R Z6899 u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4204,Z7048,(R u65 Z28 65)⟩,⟨Z864,(R Z4973 u29 29),Z7778,Z864⟩,⟨Z1756,(R (R (R Z5558 u29 29) u63 63) u107 107),Z1756,Z1756⟩,⟨Z2860,(R u61 Z6275 61),Z2860,Z2860⟩⟩,⟨⟨Z296,(R Z4506 u100 100),Z7193,Z296⟩,⟨Z1079,Z5205,Z1079,Z1079⟩,⟨Z1956,(R Z5691 u100 100),Z1956,Z1956⟩,⟨(R u111 Z3257 111),(R Z6694 u116 116),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z472,(R Z4774 u76 76),Z7416,Z472⟩,⟨Z1232,(R (R Z5303 u53 53) u117 117),Z1232,Z1232⟩,⟨Z2177,(R Z5799 u107 107),Z2177,Z2177⟩,⟨Z3545,Z6795,Z3545,Z3545⟩⟩,⟨⟨Z679,(R Z4865 u76 76),(R Z7592 u28 28),Z679⟩,⟨(R Z1499 u125 125),(R (R (R Z5414 u53 53) u63 63) u117 117),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2498,(R u61 Z5963 61),Z2498,Z2498⟩,⟨Z3827,Z6934,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4288,Z7077,(R u65 Z63 65)⟩,⟨Z909,Z5005,(R Z7828 u116 116),Z909⟩,⟨(R Z1814 u100 100),(R Z5584 u29 29),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6366,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4596 u107 107),Z7222,(R u71 Z328 71)⟩,⟨(R Z1124 u94 94),(R Z5229 u29 29),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1990 7),Z5715,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3373,Z6732,Z3373,Z3373⟩⟩,⟨⟨Z514,(R Z4792 u76 76),(R Z7449 u28 28),Z514⟩,⟨Z1316,(R (R Z5348 u53 53) u117 117),Z1316,Z1316⟩,⟨Z2247,(R (R (R Z5824 u45 45) u53 53) u117 117),Z2247,Z2247⟩,⟨Z3610,Z6834,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z733 71),(R Z4883 u76 76),(R Z7648 u28 28),(R u71 Z733 71)⟩,⟨Z1592,(R Z5452 u100 100),Z1592,Z1592⟩,⟨Z2596,Z6026,Z2596,Z2596⟩,⟨Z3881,(R Z6957 u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4360,Z7113,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z997 84),(R Z5027 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1831,(R (R (R Z5628 u45 45) u53 53) u117 117),Z1831,Z1831⟩,⟨(R u121 Z2957 121),Z6466,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4659 u53 53) u117 117),(R Z7253 u28 28),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),Z5261,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2042,(R (R (R Z5749 u53 53) u63 63) u117 117),Z2042,Z2042⟩,⟨Z3433,Z6755,Z3433,Z3433⟩⟩,⟨⟨Z561,(R (R (R Z4825 u29 29) u63 63) u76 76),(R Z7481 u116 116),Z561⟩,⟨Z1372,Z5376,Z1372,Z1372⟩,⟨Z2264,Z5850,Z2264,Z2264⟩,⟨Z3672,Z6865,Z3672,Z3672⟩⟩,⟨⟨Z777,(R (R (R Z4899 u53 53) u76 76) u117 117),Z7708,Z777⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5495 u53 53) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2658,(R (R u61 Z6095 61) u116 116),Z2658,Z2658⟩,⟨(R Z4012 u76 76),Z6987,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4060,(R Z7029 u116 116),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),Z4946,(R Z7754 u28 28),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),(R (R Z5534 u29 29) u45 45),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2812 126),Z6182,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z268,Z4452,Z7157,Z268⟩,⟨(R (R Z1048 u29 29) u53 53),Z5048,(R (R Z1048 u29 29) u53 53),(R (R Z1048 u29 29) u53 53)⟩,⟨(R Z1923 u117 117),(R (R Z5663 u100 100) u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6634,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4739 u76 76) u100 100),Z7378,(R u65 Z424 65)⟩,⟨(R u84 Z1215 84),(R (R (R Z5288 u45 45) u53 53) u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2119 121),(R Z5778 u63 63),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3500,Z6779,Z3500,Z3500⟩⟩,⟨⟨Z650,(R Z4852 u76 76),Z7539,Z650⟩,⟨Z1433,(R Z5402 u63 63),Z1433,Z1433⟩,⟨(R u111 (R Z2449 u107 107) 111),(R u61 Z5875 61),(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩,⟨Z3763,Z6905,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4236,Z7053,(R u65 Z32 65)⟩,⟨(R u84 Z892 84),(R Z4982 u107 107),(R Z7789 u116 116),(R u84 Z892 84)⟩,⟨(R Z1760 u100 100),(R (R Z5563 u29 29) u45 45),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2873 u117 117),Z6306,(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4539 u53 53) u117 117),Z7198,(R u7 Z315 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5211,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1963,(R Z5696 u100 100),Z1963,Z1963⟩,⟨Z3326,Z6714,Z3326,Z3326⟩⟩,⟨⟨Z484,(R Z4778 u76 76),Z7427,Z484⟩,⟨(R u121 Z1271 121),(R (R (R Z5309 u53 53) u63 63) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2187 u110 110),(R (R Z5806 u63 63) u107 107),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3550,Z6806,Z3550,Z3550⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4870 u76 76) u107 107),Z7598,(R Z700 u110 110)⟩,⟨(R (R Z1579 u29 29) u63 63),(R Z5418 u29 29),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R u121 Z2542 121),Z5982,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3832,Z6941,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4307,Z7083,(R u65 Z67 65)⟩,⟨Z928,(R Z5012 u107 107),Z928,Z928⟩,⟨Z1819,(R (R Z5604 u53 53) u117 117),Z1819,Z1819⟩,⟨Z2920,Z6386,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z332 71),(R Z4612 u107 107),(R Z7228 u28 28),(R u71 Z332 71)⟩,⟨Z1129,(R Z5233 u29 29),Z1129,Z1129⟩,⟨(R u71 Z2010 71),(R (R (R Z5728 u45 45) u53 53) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3380,Z6740,Z3380,Z3380⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4796 u76 76),(R Z7459 u116 116),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1336 u94 94),(R Z5360 u100 100),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2251,(R (R (R Z5833 u45 45) u53 53) u117 117),Z2251,Z2251⟩,⟨Z3616,(R Z6841 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z742 71),(R Z4887 u76 76),Z7668,(R u71 Z742 71)⟩,⟨Z1598,(R Z5465 u45 45),Z1598,Z1598⟩,⟨(R Z2610 u116 116),(R u61 Z6043 61),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨(R Z3984 u76 76),Z6964,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨Z163,(R Z4384 u29 29),Z7124,Z163⟩,⟨(R u84 Z1002 84),(R (R (R Z5032 u45 45) u53 53) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1835,(R (R Z5634 u53 53) u117 117),Z1835,Z1835⟩,⟨(R (R u121 Z2964 121) u125 125),Z6518,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4679 u53 53) u117 117),Z7267,(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),(R Z5268 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2054,(R Z5754 u107 107),Z2054,Z2054⟩,⟨Z3441,Z6759,Z3441,Z3441⟩⟩,⟨⟨(R Z571 u28 28),(R Z4833 u76 76),(R Z7499 u116 116),(R Z571 u28 28)⟩,⟨Z1377,Z5380,Z1377,Z1377⟩,⟨(R (R Z2291 u76 76) u107 107),Z5855,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3696,Z6874,Z3696,Z3696⟩⟩,⟨⟨Z783,Z4921,(R Z7716 u116 116),Z783⟩,⟨Z1649,Z5500,Z1649,Z1649⟩,⟨(R Z2662 u116 116),Z6110,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R (R Z4020 u45 45) u76 76),(R Z6992 u28 28),(R (R Z4020 u45 45) u76 76),(R (R Z4020 u45 45) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4084,Z7037,(R u65 Z20 65)⟩,⟨(R u65 Z845 65),Z4950,(R (R Z7764 u28 28) u116 116),(R u65 Z845 65)⟩,⟨Z1724,(R Z5544 u29 29),Z1724,Z1724⟩,⟨(R u126 Z2818 126),Z6202,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z287,(R Z4472 u100 100),Z7166,Z287⟩,⟨Z1060,(R (R Z5052 u53 53) u117 117),Z1060,Z1060⟩,⟨Z1931,(R Z5670 u100 100),Z1931,Z1931⟩,⟨(R Z3120 u128 128),(R (R u61 Z6647 61) u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4747 u53 53) u76 76) u117 117),Z7398,(R u65 Z431 65)⟩,⟨(R u84 Z1221 84),Z5293,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2136,(R (R (R Z5785 u53 53) u63 63) u117 117),Z2136,Z2136⟩,⟨Z3517,(R Z6783 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z654,(R Z4857 u76 76),Z7548,Z654⟩,⟨Z1484,Z5406,Z1484,Z1484⟩,⟨Z2454,(R u61 (R Z5915 u28 28) 61),Z2454,Z2454⟩,⟨Z3780,Z6912,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4252 u63 63),Z7064,(R u1 Z36 1)⟩,⟨(R u84 Z901 84),Z4988,(R Z7801 u116 116),(R u84 Z901 84)⟩,⟨(R Z1764 u100 100),(R Z5575 u29 29),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2877 u117 117),(R u61 Z6331 61),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z319 71),Z4562,Z7204,(R u71 Z319 71)⟩,⟨Z1105,Z5216,Z1105,Z1105⟩,⟨(R Z1972 u110 110),(R (R (R Z5702 u53 53) u100 100) u117 117),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3337,Z6718,Z3337,Z3337⟩⟩,⟨⟨(R Z488 u76 76),(R Z4782 u76 76),Z7437,(R Z488 u76 76)⟩,⟨(R u121 Z1279 121),(R Z5319 u45 45),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2212 u41 41) u47 47) u59 59),(R (R (R (R Z5813 u53 53) u63 63) u107 107) u117 117),(R (R (R Z2212 u41 41) u47 47) u59 59),(R (R (R Z2212 u41 41) u47 47) u59 59)⟩,⟨Z3566,(R Z6816 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z4875 u63 63) u76 76) u107 107),(R Z7616 u116 116),(R (R Z704 u94 94) u110 110)⟩,⟨Z1583,(R Z5426 u29 29),Z1583,Z1583⟩,⟨Z2560,Z5998,Z2560,Z2560⟩,⟨Z3860,Z6947,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4320,Z7090,(R u65 Z71 65)⟩,⟨Z943,Z5016,Z943,Z943⟩,⟨Z1823,(R (R Z5613 u53 53) u117 117),Z1823,Z1823⟩,⟨(R (R Z2929 u116 116) u128 128),Z6418,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4634 u45 45) u53 53) u117 117),Z7241,(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),Z5242,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z5736,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨Z3388,(R Z6746 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z547,(R Z4803 u76 76),(R Z7466 u116 116),Z547⟩,⟨Z1341,Z5368,Z1341,Z1341⟩,⟨Z2255,(R (R Z5837 u45 45) u63 63),Z2255,Z2255⟩,⟨Z3642,Z6849,Z3642,Z3642⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z4891 u76 76),(R Z7691 u28 28),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1603,(R (R (R Z5477 u53 53) u107 107) u117 117),Z1603,Z1603⟩,⟨Z2619,Z6058,Z2619,Z2619⟩,⟨(R (R Z3994 u29 29) u76 76),Z6971,(R (R Z3994 u29 29) u76 76),(R (R Z3994 u29 29) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4400 u29 29),(R Z7130 u28 28),(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z1010 84),Z5036,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1839,(R (R Z5639 u53 53) u117 117),Z1839,Z1839⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6550 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4704,(R Z7276 u116 116),(R u71 Z368 71)⟩,⟨Z1182,Z5274,Z1182,Z1182⟩,⟨Z2064,(R Z5759 u107 107),Z2064,Z2064⟩,⟨Z3452,Z6764,Z3452,Z3452⟩⟩,⟨⟨(R (R Z623 u29 29) u45 45),(R (R Z4837 u63 63) u76 76),(R Z7510 u116 116),(R (R Z623 u29 29) u45 45)⟩,⟨Z1389,(R (R (R Z5386 u53 53) u107 107) u117 117),Z1389,Z1389⟩,⟨(R u111 Z2332 111),(R (R (R Z5859 u53 53) u63 63) u117 117),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3713,(R Z6883 u116 116),Z3713,Z3713⟩⟩,⟨⟨Z794,Z4927,(R Z7735 u28 28),Z794⟩,⟨(R Z1657 u128 128),(R (R (R Z5505 u53 53) u63 63) u117 117),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2667,Z6126,Z2667,Z2667⟩,⟨(R Z4030 u76 76),(R Z6996 u28 28),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4107 u53 53) u117 117),(R Z7043 u28 28),(R u65 Z24 65)⟩,⟨(R u65 Z853 65),(R (R Z4962 u53 53) u117 117),Z7772,(R u65 Z853 65)⟩,⟨Z1743,(R (R Z5550 u29 29) u63 63),Z1743,Z1743⟩,⟨Z2856,(R Z6226 u116 116),Z2856,Z2856⟩⟩,⟨⟨Z291,(R Z4486 u100 100),(R Z7186 u116 116),Z291⟩,⟨(R Z1074 u117 117),Z5198,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R (R Z5683 u45 45) u53 53) u100 100) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R u61 Z6675 61),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z453,(R Z4768 u76 76),Z7407,Z453⟩,⟨(R u84 Z1225 84),(R Z5297 u63 63),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5791 u45 45) u107 107),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3528,Z6788,Z3528,Z3528⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4861 u76 76),(R Z7562 u116 116),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5410,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5954,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3795,Z6920,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4274,(R Z7072 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z905 84),(R (R (R Z4998 u53 53) u100 100) u117 117),(R Z7821 u116 116),(R u84 Z905 84)⟩,⟨Z1773,(R (R Z5580 u29 29) u63 63),Z1773,Z1773⟩,⟨Z2888,Z6350,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z324 71),Z4583,Z7211,(R u71 Z324 71)⟩,⟨Z1114,Z5220,Z1114,Z1114⟩,⟨Z1977,(R (R Z5706 u63 63) u100 100),Z1977,Z1977⟩,⟨Z3355,Z6725,Z3355,Z3355⟩⟩,⟨⟨(R Z492 u76 76),(R Z4788 u76 76),(R Z7445 u28 28),(R Z492 u76 76)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R Z5332 u29 29) u45 45),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2243,(R (R (R Z5819 u45 45) u53 53) u117 117),Z2243,Z2243⟩,⟨Z3572,Z6823,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z4879 u45 45) u53 53) u76 76) u117 117),Z7636,(R u7 Z713 7)⟩,⟨Z1588,(R (R Z5439 u53 53) u117 117),Z1588,Z1588⟩,⟨(R (R Z2584 u49 49) u58 58),Z6010,(R (R Z2584 u49 49) u58 58),(R (R Z2584 u49 49) u58 58)⟩,⟨Z3864,Z6952,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4348,Z7100,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z950 84),(R Z5020 u63 63),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1827,(R Z5623 u107 107),Z1827,Z1827⟩,⟨(R u121 Z2952 121),Z6446,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4643 u45 45),Z7247,(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R Z5256 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z5741,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨Z3417,Z6751,Z3417,Z3417⟩⟩,⟨⟨Z553,(R (R (R Z4818 u29 29) u45 45) u76 76),(R Z7472 u116 116),Z553⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z5372 u63 63),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2259,(R Z5846 u63 63),Z2259,Z2259⟩,⟨Z3658,Z6859,Z3658,Z3658⟩⟩,⟨⟨Z764,(R Z4895 u76 76),Z7698,Z764⟩,⟨Z1614,(R (R (R Z5484 u45 45) u53 53) u117 117),Z1614,Z1614⟩,⟨(R (R Z2637 u49 49) u59 59),Z6074,(R (R Z2637 u49 49) u59 59),(R (R Z2637 u49 49) u59 59)⟩,⟨(R (R Z4002 u76 76) u100 100),(R Z6980 u116 116),(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4415 u29 29),(R Z7136 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5040,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1897 u45 45) u53 53),(R (R Z5648 u53 53) u117 117),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨(R u121 Z3055 121),(R (R Z6562 u28 28) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z387,(R (R Z4716 u53 53) u117 117),Z7286,Z387⟩,⟨(R Z1203 u20 20),(R Z5278 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2076,(R Z5765 u45 45),Z2076,Z2076⟩,⟨Z3469,(R Z6769 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z631,(R (R Z4842 u76 76) u100 100),Z7518,Z631⟩,⟨Z1393,(R (R (R Z5393 u45 45) u53 53) u117 117),Z1393,Z1393⟩,⟨(R u111 Z2429 111),(R (R Z5864 u53 53) u117 117),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3719,Z6893,Z3719,Z3719⟩⟩,⟨⟨Z804,Z4932,(R Z7741 u28 28),Z804⟩,⟨(R u65 Z1689 65),(R Z5519 u29 29),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2672,Z6138,Z2672,Z2672⟩,⟨(R (R (R Z4036 u53 53) u76 76) u117 117),Z7009,(R (R (R Z4036 u53 53) u76 76) u117 117),(R (R (R Z4036 u53 53) u76 76) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4046 u63 63) u76 76),(R Z7020 u116 116),(R u1 Z7 1)⟩,⟨(R Z809 u76 76),Z4937,(R Z7749 u28 28),(R Z809 u76 76)⟩,⟨(R u65 Z1700 65),(R (R (R Z5531 u29 29) u63 63) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2683,(R Z6162 u116 116),Z2683,Z2683⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4434 u107 107),Z7153,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1044 u29 29),Z5045,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1919,(R (R (R Z5659 u53 53) u100 100) u117 117),Z1919,Z1919⟩,⟨(R (R (R Z3092 u58 58) u59 59) u64 64),Z6614,(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4732 u63 63),(R Z7354 u28 28),(R u65 Z418 65)⟩,⟨Z1210,(R Z5285 u45 45),Z1210,Z1210⟩,⟨(R Z2082 u100 100),Z5774,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3489,Z6775,Z3489,Z3489⟩⟩,⟨⟨Z644,(R (R (R Z4848 u63 63) u76 76) u100 100),(R Z7526 u28 28),Z644⟩,⟨Z1427,Z5398,Z1427,Z1427⟩,⟨(R u111 Z2441 111),(R (R (R Z5870 u53 53) u63 63) u117 117),(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3760,Z6902,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4206 u100 100),Z7049,(R u65 Z29 65)⟩,⟨Z882,(R (R (R Z4975 u29 29) u53 53) u117 117),(R Z7780 u116 116),Z882⟩,⟨Z1757,(R (R Z5560 u29 29) u45 45),Z1757,Z1757⟩,⟨Z2868,(R Z6286 u116 116),Z2868,Z2868⟩⟩,⟨⟨Z297,(R (R Z4510 u63 63) u100 100),Z7194,Z297⟩,⟨Z1082,Z5206,Z1082,Z1082⟩,⟨Z1957,(R Z5693 u100 100),Z1957,Z1957⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R u61 Z6695 61) u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z473,(R (R Z4775 u76 76) u107 107),Z7418,Z473⟩,⟨(R u121 Z1265 121),Z5305,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2183 u110 110),(R Z5800 u107 107),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3546,Z6799,Z3546,Z3546⟩⟩,⟨⟨Z680,(R Z4866 u76 76),(R Z7593 u28 28),Z680⟩,⟨Z1553,Z5415,Z1553,Z1553⟩,⟨(R (R Z2506 u110 110) u128 128),Z5970,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3829,Z6938,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4298 u53 53) u117 117),Z7078,(R u65 Z64 65)⟩,⟨Z910,Z5006,(R Z7844 u116 116),Z910⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5586 u29 29) u63 63),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2907,Z6370,Z2907,Z2907⟩⟩,⟨⟨(R u71 Z329 71),(R Z4600 u107 107),(R Z7225 u116 116),(R u71 Z329 71)⟩,⟨(R Z1126 u94 94),(R Z5230 u29 29),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1993 7),(R (R (R Z5721 u53 53) u107 107) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3375,Z6733,Z3375,Z3375⟩⟩,⟨⟨Z515,(R Z4793 u76 76),(R (R Z7451 u28 28) u116 116),Z515⟩,⟨Z1317,(R Z5352 u100 100),Z1317,Z1317⟩,⟨Z2248,(R Z5825 u45 45),Z2248,Z2248⟩,⟨Z3611,Z6835,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z736 71),(R Z4884 u76 76),(R (R Z7650 u28 28) u116 116),(R u71 Z736 71)⟩,⟨Z1594,Z5454,Z1594,Z1594⟩,⟨Z2605,(R u61 Z6031 61),Z2605,Z2605⟩,⟨(R Z3895 u76 76),Z6959,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4363,(R Z7118 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z998 84),(R Z5029 u45 45),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1832,(R Z5629 u45 45),Z1832,Z1832⟩,⟨(R u121 Z2961 121),(R Z6486 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4660 u53 53) u117 117),(R (R Z7255 u28 28) u116 116),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),(R (R Z5264 u53 53) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2044,Z5750,Z2044,Z2044⟩,⟨Z3434,Z6756,Z3434,Z3434⟩⟩,⟨⟨Z564,(R (R Z4829 u76 76) u107 107),(R Z7484 u116 116),Z564⟩,⟨Z1373,Z5377,Z1373,Z1373⟩,⟨Z2280,(R Z5851 u63 63),Z2280,Z2280⟩,⟨Z3675,(R Z6867 u116 116),Z3675,Z3675⟩⟩,⟨⟨Z779,(R (R (R (R Z4900 u53 53) u63 63) u76 76) u117 117),(R Z7710 u116 116),Z779⟩,⟨Z1637,Z5496,Z1637,Z1637⟩,⟨Z2659,Z6102,Z2659,Z2659⟩,⟨(R (R Z4014 u76 76) u107 107),Z6988,(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4064,Z7030,(R u1 Z17 1)⟩,⟨(R u1 Z823 1),Z4947,(R (R Z7757 u28 28) u116 116),(R u1 Z823 1)⟩,⟨Z1706,(R (R (R Z5538 u29 29) u53 53) u117 117),Z1706,Z1706⟩,⟨(R u126 Z2813 126),Z6190,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z269,(R (R Z4455 u53 53) u117 117),Z7158,Z269⟩,⟨(R (R Z1049 u29 29) u53 53),Z5049,(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1924,(R Z5665 u100 100),Z1924,Z1924⟩,⟨Z3107,Z6638,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4742 u76 76) u107 107),Z7379,(R u65 Z427 65)⟩,⟨Z1217,(R Z5289 u45 45),Z1217,Z1217⟩,⟨(R u121 Z2126 121),Z5781,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3501,Z6780,Z3501,Z3501⟩⟩,⟨⟨Z651,(R Z4853 u76 76),Z7541,Z651⟩,⟨(R u84 Z1435 84),Z5403,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u111 (R Z2450 u107 107) 111),(R u61 Z5883 61),(R u111 (R Z2450 u107 107) 111),(R u111 (R Z2450 u107 107) 111)⟩,⟨Z3764,Z6906,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4239 u53 53) u117 117),Z7056,(R u65 Z33 65)⟩,⟨(R u84 Z894 84),Z4985,(R Z7796 u116 116),(R u84 Z894 84)⟩,⟨(R Z1761 u100 100),(R (R Z5564 u29 29) u45 45),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2874 u117 117),(R u61 Z6307 61),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4552 u63 63),(R Z7200 u116 116),(R u7 Z316 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5213 u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1966,(R (R (R Z5698 u53 53) u100 100) u117 117),Z1966,Z1966⟩,⟨Z3328,Z6715,Z3328,Z3328⟩⟩,⟨⟨Z485,(R Z4779 u76 76),Z7429,Z485⟩,⟨(R u121 Z1274 121),Z5310,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2188 u110 110),(R (R (R Z5807 u53 53) u107 107) u117 117),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3551,Z6807,Z3551,Z3551⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4871 u76 76) u107 107),(R Z7603 u116 116),(R (R Z701 u94 94) u110 110)⟩,⟨Z1580,(R Z5420 u29 29),Z1580,Z1580⟩,⟨(R u121 Z2547 121),Z5986,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3854,Z6942,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4308,Z7084,(R u65 Z68 65)⟩,⟨(R Z938 u20 20),(R Z5013 u45 45),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1820,Z5605,Z1820,Z1820⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z6394 u116 116),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4614 u107 107),Z7231,(R u71 Z333 71)⟩,⟨(R u7 Z1132 7),(R (R Z5234 u29 29) u63 63),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z5729 u45 45),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨Z3382,Z6741,Z3382,Z3382⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4797 u76 76),Z7461,(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1337 u94 94),(R (R Z5362 u63 63) u100 100),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2252,(R (R (R (R Z5834 u45 45) u53 53) u63 63) u117 117),Z2252,Z2252⟩,⟨Z3618,(R Z6843 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4888 u63 63) u76 76),(R Z7671 u116 116),(R u71 Z745 71)⟩,⟨Z1600,(R (R Z5469 u53 53) u117 117),Z1600,Z1600⟩,⟨Z2611,Z6046,Z2611,Z2611⟩,⟨(R Z3986 u76 76),Z6966,(R Z3986 u76 76),(R Z3986 u76 76)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4388 u29 29) u107 107),(R Z7126 u116 116),(R Z164 u20 20)⟩,⟨(R u84 Z1004 84),(R Z5033 u45 45),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1836,Z5635,Z1836,Z1836⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6526 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4689 u63 63),(R Z7270 u116 116),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),(R Z5269 u45 45),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2055,(R Z5755 u107 107),Z2055,Z2055⟩,⟨Z3443,Z6760,Z3443,Z3443⟩⟩,⟨⟨(R Z572 u28 28),(R (R (R Z4834 u53 53) u76 76) u117 117),Z7503,(R Z572 u28 28)⟩,⟨Z1384,(R Z5381 u63 63),Z1384,Z1384⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z5856 u63 63),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3707,(R Z6876 u116 116),Z3707,Z3707⟩⟩,⟨⟨Z784,(R Z4923 u29 29),Z7723,Z784⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5502 u63 63),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2663 u116 116),(R u61 Z6111 61),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R Z4022 u76 76),(R Z6993 u28 28),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4088 u107 107),Z7038,(R u65 Z21 65)⟩,⟨(R u65 Z847 65),(R Z4951 u63 63),(R (R Z7768 u28 28) u116 116),(R u65 Z847 65)⟩,⟨Z1726,(R (R (R Z5547 u29 29) u53 53) u117 117),Z1726,Z1726⟩,⟨(R Z2821 u117 117),Z6206,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z288,(R (R Z4478 u100 100) u107 107),(R Z7168 u116 116),Z288⟩,⟨Z1070,(R (R (R Z5053 u53 53) u63 63) u117 117),Z1070,Z1070⟩,⟨Z1937,(R (R Z5673 u100 100) u107 107),Z1937,Z1937⟩,⟨(R Z3121 u116 116),Z6650,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z436,(R Z4748 u76 76),Z7403,Z436⟩,⟨Z1222,(R (R Z5294 u53 53) u117 117),Z1222,Z1222⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),Z5786,(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,⟨Z3519,Z6784,Z3519,Z3519⟩⟩,⟨⟨Z657,(R (R Z4858 u63 63) u76 76),(R Z7550 u116 116),Z657⟩,⟨Z1485,(R Z5407 u63 63),Z1485,Z1485⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R u61 Z5919 61),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3782,Z6913,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4260 u29 29),(R Z7066 u116 116),(R u1 Z37 1)⟩,⟨(R u84 Z902 84),Z4989,Z7808,(R u84 Z902 84)⟩,⟨Z1765,(R (R Z5576 u29 29) u63 63),Z1765,Z1765⟩,⟨Z2878,(R u61 Z6335 61),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z320 71),Z4564,(R Z7205 u28 28),(R u71 Z320 71)⟩,⟨Z1108,Z5217,Z1108,Z1108⟩,⟨(R Z1974 u110 110),(R (R (R Z5703 u53 53) u100 100) u117 117),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3351,Z6719,Z3351,Z3351⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4783 u63 63) u76 76),Z7439,(R Z489 u76 76)⟩,⟨(R u121 Z1280 121),Z5320,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2213 u41 41) u59 59),(R Z5814 u107 107),(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,⟨Z3568,Z6817,Z3568,Z3568⟩⟩,⟨⟨Z705,(R (R Z4876 u45 45) u76 76),(R Z7625 u116 116),Z705⟩,⟨Z1584,(R (R (R Z5427 u29 29) u53 53) u117 117),Z1584,Z1584⟩,⟨Z2576,Z6002,Z2576,Z2576⟩,⟨Z3861,Z6948,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z88,(R Z4322 u100 100),(R Z7093 u116 116),Z88⟩,⟨(R u84 Z945 84),(R (R Z5017 u53 53) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1824,Z5615,Z1824,Z1824⟩,⟨(R (R Z2930 u116 116) u128 128),Z6422,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4635 u45 45) u53 53) u117 117),Z7243,(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),(R (R Z5243 u53 53) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),(R Z5737 u63 63),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3390,Z6748,Z3390,Z3390⟩⟩,⟨⟨Z548,(R (R (R Z4809 u53 53) u76 76) u117 117),Z7468,Z548⟩,⟨Z1358,(R (R Z5369 u53 53) u117 117),Z1358,Z1358⟩,⟨Z2256,(R (R Z5839 u53 53) u117 117),Z2256,Z2256⟩,⟨Z3645,Z6852,Z3645,Z3645⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z4892 u76 76),(R Z7693 u28 28),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1604,(R Z5481 u45 45),Z1604,Z1604⟩,⟨Z2620,(R u61 (R Z6063 u28 28) 61),Z2620,Z2620⟩,⟨(R (R Z3996 u29 29) u76 76),Z6973,(R (R Z3996 u29 29) u76 76),(R (R Z3996 u29 29) u76 76)⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4407 u29 29) u53 53) u117 117),(R Z7132 u28 28),Z194⟩,⟨(R u84 Z1013 84),Z5037,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1843,(R Z5642 u63 63),Z1843,Z1843⟩,⟨(R u121 Z3045 121),(R u61 (R Z6551 u28 28) 61),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4708 u63 63),Z7277,(R u71 Z369 71)⟩,⟨Z1184,Z5275,Z1184,Z1184⟩,⟨Z2070,(R (R Z5760 u63 63) u107 107),Z2070,Z2070⟩,⟨Z3454,Z6766,Z3454,Z3454⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z4838 u76 76) u100 100),(R Z7512 u28 28),(R (R Z625 u29 29) u45 45)⟩,⟨Z1390,(R (R Z5389 u63 63) u107 107),Z1390,Z1390⟩,⟨(R u111 Z2334 111),Z5860,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3715,Z6886,Z3715,Z3715⟩⟩,⟨⟨Z798,(R Z4929 u45 45),(R Z7737 u28 28),Z798⟩,⟨(R (R Z1658 u94 94) u128 128),Z5506,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2668,(R Z6130 u28 28),Z2668,Z2668⟩,⟨(R Z4032 u76 76),(R Z6997 u28 28),(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4115,Z7044,(R u65 Z25 65)⟩,⟨(R u65 Z854 65),Z4964,(R Z7774 u116 116),(R u65 Z854 65)⟩,⟨Z1744,(R (R Z5554 u29 29) u107 107),Z1744,Z1744⟩,⟨Z2857,(R (R u61 Z6227 61) u116 116),Z2857,Z2857⟩⟩,⟨⟨Z293,(R (R (R Z4498 u53 53) u100 100) u117 117),Z7189,Z293⟩,⟨(R Z1075 u117 117),(R Z5200 u45 45),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5684 u45 45) u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u111 Z3254 111),(R Z6682 u116 116),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z456,(R Z4771 u76 76),(R Z7409 u116 116),Z456⟩,⟨(R u84 Z1226 84),Z5298,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2164,(R (R (R (R Z5792 u45 45) u53 53) u107 107) u117 117),Z2164,Z2164⟩,⟨Z3530,Z6789,Z3530,Z3530⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4862 u76 76),Z7584,(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5411 u63 63),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u111 Z2485 111),Z5958,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3799,Z6925,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4276,Z7074,(R u1 Z41 1)⟩,⟨(R u84 Z906 84),(R (R Z5001 u63 63) u100 100),Z7823,(R u84 Z906 84)⟩,⟨Z1782,(R (R (R Z5581 u29 29) u53 53) u117 117),Z1782,Z1782⟩,⟨Z2897,Z6354,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z325 71),(R Z4588 u63 63),Z7214,(R u71 Z325 71)⟩,⟨Z1115,(R Z5221 u63 63),Z1115,Z1115⟩,⟨(R u7 Z1981 7),(R Z5708 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3357,Z6726,Z3357,Z3357⟩⟩,⟨⟨Z493,(R Z4789 u76 76),(R Z7446 u28 28),Z493⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R Z5334 u29 29),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2244,(R Z5820 u45 45),Z2244,Z2244⟩,⟨Z3575,Z6825,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4880 u45 45) u76 76),Z7639,(R u7 Z716 7)⟩,⟨Z1589,Z5441,Z1589,Z1589⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z6014,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,⟨Z3866,Z6953,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4350,Z7106,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z952 84),(R (R Z5021 u45 45) u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1828,(R Z5625 u45 45),Z1828,Z1828⟩,⟨(R u121 Z2953 121),Z6450,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4649,(R Z7249 u28 28),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),(R (R Z5257 u63 63) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,(R (R Z5743 u53 53) u117 117),Z2030,Z2030⟩,⟨Z3422,Z6752,Z3422,Z3422⟩⟩,⟨⟨Z555,(R (R Z4820 u29 29) u76 76),Z7473,Z555⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z5373 u107 107),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2260,(R (R Z5847 u53 53) u117 117),Z2260,Z2260⟩,⟨Z3661,(R Z6861 u116 116),Z3661,Z3661⟩⟩,⟨⟨Z770,(R Z4896 u76 76),Z7701,Z770⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5485 u45 45),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2652,Z6082,Z2652,Z2652⟩,⟨(R (R Z4004 u76 76) u100 100),Z6983,(R (R Z4004 u76 76) u100 100),(R (R Z4004 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4416 u29 29),Z7141,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5041 u63 63),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1898,(R (R (R Z5649 u53 53) u63 63) u117 117),Z1898,Z1898⟩,⟨(R u121 Z3057 121),(R (R u61 (R Z6563 u28 28) 61) u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4719 u53 53) u63 63) u117 117),(R Z7288 u116 116),(R u1 Z389 1)⟩,⟨(R Z1205 u20 20),(R Z5279 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2077 u100 100),Z5768,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3470,Z6770,Z3470,Z3470⟩⟩,⟨⟨Z632,(R (R Z4843 u76 76) u100 100),(R Z7520 u116 116),Z632⟩,⟨Z1421,(R Z5394 u45 45),Z1421,Z1421⟩,⟨(R u111 Z2430 111),(R (R (R Z5865 u53 53) u63 63) u117 117),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3722,Z6894,Z3722,Z3722⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4933 u53 53) u117 117),(R Z7742 u28 28),(R Z805 u76 76)⟩,⟨(R u65 Z1692 65),(R (R Z5521 u29 29) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2674,Z6142,Z2674,Z2674⟩,⟨(R Z4038 u76 76),Z7011,(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4048 u63 63) u76 76),Z7021,(R u1 Z13 1)⟩,⟨(R Z810 u76 76),Z4941,(R Z7750 u28 28),(R Z810 u76 76)⟩,⟨(R u65 Z1701 65),(R Z5532 u29 29),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2688 u20 20),(R u61 Z6171 61),(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨Z247,Z4446,Z7154,Z247⟩,⟨(R Z1046 u53 53),(R Z5046 u63 63),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1920 u117 117),(R Z5661 u100 100),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R u61 Z6615 61),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4734 u76 76),(R Z7358 u28 28),(R u65 Z421 65)⟩,⟨Z1212,(R Z5286 u45 45),Z1212,Z1212⟩,⟨(R u121 Z2115 121),(R (R Z5775 u53 53) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3491,(R Z6777 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z646,(R Z4849 u76 76),(R Z7527 u28 28),Z646⟩,⟨(R u84 Z1429 84),(R (R Z5399 u53 53) u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u111 Z2443 111),(R (R (R Z5871 u53 53) u63 63) u117 117),(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3761,Z6903,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4220 u107 107),(R Z7051 u116 116),(R u65 Z30 65)⟩,⟨(R Z887 u20 20),(R Z4977 u29 29),Z7781,(R Z887 u20 20)⟩,⟨Z1758,(R (R Z5561 u29 29) u45 45),Z1758,Z1758⟩,⟨Z2869,Z6294,Z2869,Z2869⟩⟩,⟨⟨Z298,(R (R Z4512 u63 63) u100 100),Z7195,Z298⟩,⟨Z1088,(R Z5207 u63 63),Z1088,Z1088⟩,⟨Z1960,(R (R (R Z5694 u53 53) u100 100) u117 117),Z1960,Z1960⟩,⟨Z3318,(R Z6710 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z476,(R (R Z4776 u45 45) u76 76),(R Z7421 u116 116),Z476⟩,⟨(R u121 Z1268 121),(R Z5306 u63 63),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2185 u110 110),(R (R Z5801 u63 63) u107 107),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3547,Z6802,Z3547,Z3547⟩⟩,⟨⟨Z683,(R (R Z4867 u63 63) u76 76),(R (R Z7595 u28 28) u116 116),Z683⟩,⟨(R Z1574 u29 29),(R Z5416 u63 63),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2535 121),Z5974,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3830,Z6939,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4299 u53 53) u117 117),(R Z7080 u116 116),(R u65 Z65 65)⟩,⟨Z915,(R (R Z5008 u53 53) u117 117),(R Z7848 u116 116),Z915⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R (R Z5594 u53 53) u100 100) u117 117),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2908,Z6374,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z330 71),(R Z4602 u107 107),Z7226,(R u71 Z330 71)⟩,⟨(R Z1127 u94 94),(R (R (R Z5231 u29 29) u53 53) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1996 7),(R (R Z5724 u63 63) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3376,(R Z6738 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z518,(R Z4794 u76 76),(R Z7452 u28 28),Z518⟩,⟨Z1322,(R Z5356 u100 100),Z1322,Z1322⟩,⟨Z2249,(R (R (R Z5828 u45 45) u53 53) u117 117),Z2249,Z2249⟩,⟨Z3613,(R Z6837 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4885 u53 53) u76 76) u117 117),(R Z7651 u28 28),(R u71 Z739 71)⟩,⟨Z1595,(R (R Z5460 u53 53) u117 117),Z1595,Z1595⟩,⟨(R Z2607 u116 116),Z6034,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨(R Z3974 u76 76),Z6960,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨Z141,Z4364,Z7121,Z141⟩,⟨(R u84 Z999 84),(R Z5030 u45 45),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1833,Z5632,Z1833,Z1833⟩,⟨(R u121 Z2962 121),(R u61 (R Z6495 u28 28) 61),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4666,Z7261,(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),Z5266,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2047,(R Z5751 u63 63),Z2047,Z2047⟩,⟨Z3437,Z6757,Z3437,Z3437⟩⟩,⟨⟨Z568,(R (R Z4830 u45 45) u76 76),(R Z7491 u28 28),Z568⟩,⟨Z1374,(R (R Z5378 u53 53) u117 117),Z1374,Z1374⟩,⟨(R (R Z2289 u100 100) u107 107),(R (R Z5853 u53 53) u117 117),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3677,Z6868,Z3677,Z3677⟩⟩,⟨⟨Z780,(R Z4901 u76 76),Z7713,Z780⟩,⟨Z1638,(R Z5498 u63 63),Z1638,Z1638⟩,⟨(R Z2660 u116 116),(R u61 Z6103 61),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R (R Z4016 u76 76) u107 107),(R Z6990 u116 116),(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4068 u29 29),(R Z7032 u116 116),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R (R Z4948 u53 53) u117 117),(R Z7759 u28 28),(R u65 Z840 65)⟩,⟨Z1712,(R Z5539 u29 29),Z1712,Z1712⟩,⟨(R u126 Z2815 126),(R Z6194 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z270,Z4458,Z7163,Z270⟩,⟨Z1051,(R Z5050 u63 63),Z1051,Z1051⟩,⟨Z1925,(R (R (R Z5668 u53 53) u100 100) u117 117),Z1925,Z1925⟩,⟨(R (R Z3118 u116 116) u128 128),(R u61 Z6639 61),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4745 u76 76),(R Z7381 u116 116),(R u65 Z428 65)⟩,⟨(R u84 Z1219 84),(R Z5290 u45 45),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2128 121),(R (R Z5783 u53 53) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3503,Z6781,Z3503,Z3503⟩⟩,⟨⟨Z652,(R (R (R Z4855 u53 53) u76 76) u117 117),(R Z7544 u116 116),Z652⟩,⟨(R u84 Z1438 84),(R (R Z5404 u53 53) u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u111 (R Z2452 u107 107) 111),(R u61 Z5899 61),(R u111 (R Z2452 u107 107) 111),(R u111 (R Z2452 u107 107) 111)⟩,⟨Z3776,(R Z6907 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4240 u53 53) u117 117),Z7061,(R u65 Z34 65)⟩,⟨Z897,Z4986,Z7798,Z897⟩,⟨(R Z1762 u100 100),(R (R (R Z5568 u29 29) u53 53) u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2875 u117 117),Z6318,(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4556 u107 107),Z7201,(R u7 Z317 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5214 u45 45),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1969,(R Z5699 u100 100),Z1969,Z1969⟩,⟨Z3333,Z6716,Z3333,Z3333⟩⟩,⟨⟨Z486,(R (R (R Z4780 u53 53) u76 76) u117 117),(R Z7432 u116 116),Z486⟩,⟨(R u121 Z1276 121),Z5316,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,(R (R (R Z5811 u53 53) u107 107) u117 117),Z2198,Z2198⟩,⟨Z3563,Z6811,Z3563,Z3563⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R (R Z4872 u53 53) u76 76) u107 107) u117 117),Z7604,(R (R Z702 u94 94) u110 110)⟩,⟨Z1581,(R Z5421 u29 29),Z1581,Z1581⟩,⟨(R u121 Z2548 121),(R Z5990 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3858,(R Z6944 u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4312 u63 63),Z7088,(R u65 Z69 65)⟩,⟨(R Z940 u20 20),Z5014,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1821,Z5606,Z1821,Z1821⟩,⟨(R (R Z2926 u116 116) u128 128),(R u61 (R Z6411 u28 28) 61),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z334,(R Z4615 u107 107),Z7234,Z334⟩,⟨(R u7 Z1135 7),Z5240,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),(R (R Z5734 u53 53) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3385,Z6743,Z3385,Z3385⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4798 u63 63) u76 76),Z7463,(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1339 u94 94),(R Z5364 u107 107),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2253,(R Z5835 u45 45),Z2253,Z2253⟩,⟨Z3619,(R Z6844 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z4889 u76 76),(R Z7683 u116 116),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1601,(R Z5472 u63 63),Z1601,Z1601⟩,⟨(R Z2612 u116 116),Z6050,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨(R Z3988 u76 76),(R Z6969 u116 116),(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4392 u29 29) u45 45),Z7127,(R Z166 u20 20)⟩,⟨(R u84 Z1007 84),(R Z5034 u45 45),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1837,Z5636,Z1837,Z1837⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6538 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4695 u53 53) u117 117),Z7273,(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),Z5270,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2058,(R Z5756 u107 107),Z2058,Z2058⟩,⟨Z3447,(R Z6762 u116 116),Z3447,Z3447⟩⟩,⟨⟨Z599,(R Z4835 u76 76),Z7505,Z599⟩,⟨Z1385,(R (R Z5382 u45 45) u107 107),Z1385,Z1385⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R Z5857 u53 53) u117 117),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3708,(R Z6879 u116 116),Z3708,Z3708⟩⟩,⟨⟨Z787,Z4924,(R Z7725 u116 116),Z787⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5503 u53 53) u117 117),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2664 u116 116),Z6114,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R Z4026 u76 76),(R Z6994 u28 28),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4092 u45 45),Z7039,(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R Z4952 u29 29),Z7769,(R u65 Z849 65)⟩,⟨Z1728,(R Z5548 u29 29),Z1728,Z1728⟩,⟨Z2825,(R u61 Z6215 61),Z2825,Z2825⟩⟩,⟨⟨Z289,(R (R Z4480 u100 100) u107 107),Z7173,Z289⟩,⟨(R Z1072 u117 117),(R Z5055 u63 63),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R (R (R Z5676 u53 53) u100 100) u107 107) u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6666 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z440,(R Z4749 u76 76),Z7404,Z440⟩,⟨Z1223,Z5295,Z1223,Z1223⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),(R Z5787 u63 63),(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3521,Z6785,Z3521,Z3521⟩⟩,⟨⟨Z663,(R (R Z4859 u76 76) u107 107),Z7557,Z663⟩,⟨Z1487,(R (R Z5408 u53 53) u117 117),Z1487,Z1487⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R u61 Z5935 61),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3783,(R Z6915 u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4263,Z7069,(R u1 Z38 1)⟩,⟨(R u84 Z903 84),(R Z4990 u63 63),(R Z7810 u116 116),(R u84 Z903 84)⟩,⟨Z1767,(R (R (R Z5577 u29 29) u53 53) u117 117),Z1767,Z1767⟩,⟨Z2884,(R Z6342 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4575 u53 53) u117 117),Z7208,(R u71 Z321 71)⟩,⟨Z1109,(R (R Z5218 u53 53) u117 117),Z1109,Z1109⟩,⟨(R Z1975 u110 110),(R (R (R (R Z5704 u53 53) u63 63) u100 100) u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3352,Z6720,Z3352,Z3352⟩⟩,⟨⟨(R Z490 u76 76),(R Z4784 u76 76),Z7440,(R Z490 u76 76)⟩,⟨Z1282,(R (R Z5323 u53 53) u117 117),Z1282,Z1282⟩,⟨(R (R Z2214 u47 47) u59 59),(R Z5817 u45 45),(R (R Z2214 u47 47) u59 59),(R (R Z2214 u47 47) u59 59)⟩,⟨Z3569,Z6818,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4877 u45 45) u76 76),Z7626,(R u7 Z707 7)⟩,⟨Z1585,(R Z5428 u29 29),Z1585,Z1585⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),(R u61 Z6003 61),(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩,⟨Z3862,(R Z6949 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4328,Z7094,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z947 84),Z5018,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1825,(R (R Z5617 u45 45) u107 107),Z1825,Z1825⟩,⟨(R u121 Z2949 121),Z6430,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4636 u45 45) u53 53) u117 117),Z7244,(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),Z5245,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z5738,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨Z3413,Z6749,Z3413,Z3413⟩⟩,⟨⟨Z550,(R (R Z4815 u29 29) u76 76),Z7469,Z550⟩,⟨(R (R Z1362 u25 25) u28 28),Z5370,(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨Z2257,(R Z5842 u63 63),Z2257,Z2257⟩,⟨Z3649,Z6856,Z3649,Z3649⟩⟩,⟨⟨Z758,(R (R Z4893 u63 63) u76 76),(R (R Z7695 u28 28) u116 116),Z758⟩,⟨Z1605,(R Z5482 u45 45),Z1605,Z1605⟩,⟨Z2623,Z6066,Z2623,Z2623⟩,⟨(R Z3998 u76 76),Z6975,(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4408 u29 29) u53 53) u117 117),(R Z7133 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1017 84),(R (R Z5038 u53 53) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1871,(R (R Z5643 u53 53) u117 117),Z1871,Z1871⟩,⟨(R u121 Z3046 121),(R Z6554 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4711 u53 53) u117 117),Z7283,(R u71 Z370 71)⟩,⟨Z1196,(R Z5276 u63 63),Z1196,Z1196⟩,⟨Z2071,(R Z5762 u45 45),Z2071,Z2071⟩,⟨Z3455,Z6767,Z3455,Z3455⟩⟩,⟨⟨Z628,(R (R Z4839 u76 76) u100 100),Z7513,Z628⟩,⟨Z1391,(R Z5391 u45 45),Z1391,Z1391⟩,⟨(R u111 Z2336 111),(R Z5861 u63 63),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3716,Z6888,Z3716,Z3716⟩⟩,⟨⟨Z799,Z4930,(R (R Z7739 u28 28) u116 116),Z799⟩,⟨Z1659,(R (R Z5513 u29 29) u45 45),Z1659,Z1659⟩,⟨Z2669,(R u61 (R Z6131 u28 28) 61),Z2669,Z2669⟩,⟨(R (R (R Z4034 u53 53) u76 76) u117 117),(R (R Z6999 u28 28) u116 116),(R (R (R Z4034 u53 53) u76 76) u117 117),(R (R (R Z4034 u53 53) u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4196,Z7046,(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R Z4969 u29 29),Z7776,(R u65 Z856 65)⟩,⟨Z1746,(R (R (R (R Z5555 u29 29) u53 53) u107 107) u117 117),Z1746,Z1746⟩,⟨Z2858,(R u61 Z6247 61),Z2858,Z2858⟩⟩,⟨⟨Z294,(R (R (R Z4499 u53 53) u100 100) u117 117),Z7191,Z294⟩,⟨Z1076,Z5202,Z1076,Z1076⟩,⟨Z1951,(R Z5687 u100 100),Z1951,Z1951⟩,⟨Z3255,(R (R u61 Z6683 61) u116 116),Z3255,Z3255⟩⟩,⟨⟨Z459,(R (R Z4772 u76 76) u100 100),Z7411,Z459⟩,⟨(R u84 Z1227 84),(R (R Z5299 u53 53) u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2166,(R (R Z5793 u45 45) u107 107),Z2166,Z2166⟩,⟨Z3531,(R Z6791 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4863 u76 76),(R Z7586 u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5412 u53 53) u117 117),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u111 Z2487 111),(R u61 Z5959 61),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3823,Z6932,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4283 u45 45),Z7075,(R u1 Z43 1)⟩,⟨Z907,Z5002,(R Z7825 u116 116),Z907⟩,⟨Z1788,(R (R (R Z5582 u29 29) u53 53) u117 117),Z1788,Z1788⟩,⟨(R (R Z2899 u54 54) u64 64),Z6358,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4591 u45 45) u107 107),Z7216,(R u71 Z326 71)⟩,⟨Z1118,(R Z5224 u29 29),Z1118,Z1118⟩,⟨(R u7 Z1984 7),(R Z5709 u45 45),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3359,Z6727,Z3359,Z3359⟩⟩,⟨⟨Z503,(R (R Z4790 u76 76) u107 107),(R Z7447 u28 28),Z503⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z5336 u29 29) u53 53) u117 117),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2245,(R (R Z5822 u45 45) u63 63),Z2245,Z2245⟩,⟨Z3578,Z6832,Z3578,Z3578⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4881 u45 45) u76 76),(R Z7641 u116 116),(R u7 Z719 7)⟩,⟨Z1590,(R Z5442 u63 63),Z1590,Z1590⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6022 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3868,Z6954,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4352,Z7107,(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,(R Z5022 u107 107),Z958,Z958⟩,⟨Z1829,(R Z5626 u45 45),Z1829,Z1829⟩,⟨(R u121 Z2955 121),(R u61 (R Z6455 u28 28) 61),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4650,(R Z7250 u28 28),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),(R Z5259 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2036,(R (R Z5747 u53 53) u117 117),Z2036,Z2036⟩,⟨Z3427,Z6753,Z3427,Z3427⟩⟩,⟨⟨Z557,(R (R (R (R Z4822 u29 29) u53 53) u76 76) u117 117),(R Z7477 u116 116),Z557⟩,⟨Z1368,(R Z5374 u45 45),Z1368,Z1368⟩,⟨Z2261,(R (R Z5848 u53 53) u117 117),Z2261,Z2261⟩,⟨Z3663,Z6863,Z3663,Z3663⟩⟩,⟨⟨Z771,(R (R Z4897 u63 63) u76 76),Z7705,Z771⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5490 u53 53) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2655,Z6086,Z2655,Z2655⟩,⟨(R Z4008 u76 76),Z6985,(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4420 u29 29) u63 63),Z7146,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5042,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1899,Z5650,Z1899,Z1899⟩,⟨(R u121 Z3059 121),(R Z6594 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4720 u53 53) u63 63) u117 117),Z7295,(R u1 Z392 1)⟩,⟨(R Z1207 u20 20),(R (R (R Z5281 u53 53) u107 107) u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2078 u100 100),(R (R Z5770 u53 53) u117 117),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3471,Z6772,Z3471,Z3471⟩⟩,⟨⟨Z635,(R (R (R (R Z4845 u53 53) u76 76) u100 100) u117 117),(R Z7522 u28 28),Z635⟩,⟨(R u84 Z1422 84),(R Z5395 u45 45),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u111 Z2431 111),Z5866,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3727,Z6895,Z3727,Z3727⟩⟩,⟨⟨(R Z806 u76 76),Z4934,(R Z7743 u28 28),(R Z806 u76 76)⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5528 u29 29) u53 53) u100 100) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2677,(R u61 Z6143 61),Z2677,Z2677⟩,⟨(R Z4040 u76 76),(R Z7014 u116 116),(R Z4040 u76 76),(R Z4040 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33513 ok33513)
