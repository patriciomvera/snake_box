import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s24422 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150666008041444212760) (lf 155653) (lf 155653)) (node (lf 16040452263) (lf 1035927976699068470) (lf 16040452263) (lf 16040452263)) (node (lf 1126021967331803290) (lf 1117015861346893920) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3260711) (lf 7453250294686092181516) (lf 3260711) (lf 3260711))) (node (node (lf 663601) (lf 5637767196) (lf 663601) (lf 663601)) (node (lf 103916399648923) (lf 8634058113476532584506) (lf 103916399648923) (lf 103916399648923)) (node (lf 9003074083391570215076) (lf 1130488178797658132) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457387) (lf 792718202718519322) (lf 3457387) (lf 3457387))) (node (node (lf 10268876937) (lf 9150449846254446313516) (lf 10268876937) (lf 10268876937)) (node (lf 125357547602052) (lf 1035937872303718472) (lf 125357547602052) (lf 125357547602052)) (node (lf 1657386792662138960) (lf 1130534359360454692) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 102263910547514) (lf 1071953475720118320) (lf 102263910547514) (lf 102263910547514))) (node (node (lf 161635054829607) (lf 9150485879449511854132) (lf 161635054829607) (lf 161635054829607)) (node (lf 131956429430984) (lf 1080992560946430028) (lf 131956429430984) (lf 131956429430984)) (node (lf 2056379) (lf 138003608305758) (lf 2056379) (lf 2056379)) (lf 8486322012608304431128))) (node (node (node (lf 1409359877) (lf 98961147199516) (lf 1409359877) (lf 1409359877)) (node (lf 3691421747) (lf 8634058111277509328950) (lf 3691421747) (lf 3691421747)) (node (lf 69825364451415) (lf 1080992561886003306) (lf 69825364451415) (lf 69825364451415)) (node (lf 3359031) (lf 7453160227091591118868) (lf 3359031) (lf 3359031))) (node (node (lf 1220629) (lf 131948912214044) (lf 1220629) (lf 1220629)) (node (lf 69823350956087) (lf 1053944575842664506) (lf 69823350956087) (lf 69823350956087)) (node (lf 57731273498697) (lf 1130500273559961622) (lf 57731273498697) (lf 57731273498697)) (node (lf 3506553) (lf 855771896036704288) (lf 3506553) (lf 3506553))) (node (node (lf 2214830107) (lf 9150548925446248644652) (lf 2214830107) (lf 2214830107)) (node (lf 48933703852101) (lf 8855401035659521736776) (lf 48933703852101) (lf 48933703852101)) (node (lf 811059) (lf 1130514568553513002) (lf 811059) (lf 811059)) (node (lf 1053962168901124186) (lf 1071964470836396100) (lf 1053962168901124186) (lf 1053962168901124186))) (node (node (lf 1450121) (lf 1080962874132299828) (lf 1450121) (lf 1450121)) (node (lf 5704933397) (lf 1080983764853276756) (lf 5704933397) (lf 5704933397)) (node (lf 17249018097) (lf 738665111585325064) (lf 17249018097) (lf 17249018097)) (lf 8412580072309605793816))) (node (node (node (lf 13221798021) (lf 1053942375476805660) (lf 13221798021) (lf 13221798021)) (node (lf 169328347856916) (lf 1053942376819408950) (lf 169328347856916) (lf 169328347856916)) (node (lf 6510288929) (lf 1130500272620437512) (lf 6510288929) (lf 6510288929)) (node (lf 3440961) (lf 7674755343157132083220) (lf 3440961) (lf 3440961))) (node (node (lf 1252047977019793426) (lf 1035953265466703900) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 175926222913568) (lf 1008911876090396736) (lf 175926222913568) (lf 175926222913568)) (node (lf 9224444023324234498250) (lf 1130514567479771162) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 100064886702108) (lf 909817290588504100) (lf 100064886702108) (lf 100064886702108))) (node (node (lf 15033704600) (lf 9150666019036560490540) (lf 15033704600) (lf 15033704600)) (node (lf 58829979623499) (lf 117653516222540) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859763) (lf 138000521297968) (lf 1859763) (lf 1859763)) (lf 1053925882802176024)) (node (node (lf 8633913990596238000266) (lf 1035926878798266420) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 48934106603593) (lf 1080992560946430036) (lf 48934106603593) (lf 48934106603593)) (node (lf 3482023) (lf 936823496263729160) (lf 3482023) (lf 3482023)) (lf 963853888913047576))) (node (node (node (lf 9463480452) (lf 963875879145439260) (lf 9463480452) (lf 9463480452)) (node (lf 1581239) (lf 981886979388571706) (lf 1581239) (lf 1581239)) (node (lf 15369789603) (lf 1130488178260787212) (lf 15369789603) (lf 15369789603)) (node (lf 3490135) (lf 7453340372176197894166) (lf 3490135) (lf 3490135))) (node (node (lf 48930482233367) (lf 7084369473998944649260) (lf 48930482233367) (lf 48930482233367)) (node (lf 1728707) (lf 9150611986836148224064) (lf 1728707) (lf 1728707)) (node (lf 132507192090855) (lf 1130517866417356832) (lf 132507192090855) (lf 132507192090855)) (node (lf 98965375320116) (lf 7453340383171314171946) (lf 98965375320116) (lf 98965375320116))) (node (node (lf 55528894275589) (lf 8855274923874838855732) (lf 55528894275589) (lf 55528894275589)) (node (lf 1695947) (lf 1035947767908483148) (lf 1695947) (lf 1695947)) (node (lf 7986667575) (lf 1103496271069052996) (lf 7986667575) (lf 7986667575)) (lf 7379508360984463310872)) (node (node (lf 103915460010125) (lf 9150422830154240180278) (lf 103915460010125) (lf 103915460010125)) (node (lf 53332287234073) (lf 1117010363788755030) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326231) (lf 8191020978444014092300) (lf 3326231) (lf 3326231)) (lf 963853891597418520)))) (node (node (node (node (lf 1138821) (lf 837764092583575580) (lf 1138821) (lf 1138821)) (node (lf 62126769446957) (lf 100064014467126) (lf 62126769446957) (lf 62126769446957)) (node (lf 745549) (lf 8855491123045232099428) (lf 745549) (lf 745549)) (node (lf 3195179) (lf 792710506137124876) (lf 3195179) (lf 3195179))) (node (node (lf 5570207763) (lf 125351037075484) (lf 5570207763) (lf 5570207763)) (node (lf 9224227824150619963546) (lf 1008908579568877626) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 61029808365607) (lf 1103478675661520916) (lf 61029808365607) (lf 61029808365607)) (node (lf 3457393) (lf 7674755346455666966554) (lf 3457393) (lf 3457393))) (node (node (lf 50031738724379) (lf 94563637755948) (lf 50031738724379) (lf 50031738724379)) (node (lf 15503794371) (lf 963880277192114248) (lf 15503794371) (lf 15503794371)) (node (lf 132507192107217) (lf 1103489671985922086) (lf 132507192107217) (lf 132507192107217)) (node (lf 109960491532360) (lf 7674755366246876266558) (lf 109960491532360) (lf 109960491532360))) (node (node (lf 15503581351) (lf 1008905279020564532) (lf 15503581351) (lf 15503581351)) (node (lf 6107619411) (lf 136347898544204) (lf 6107619411) (lf 6107619411)) (node (lf 2105589) (lf 7453115184498247565320) (lf 2105589) (lf 2105589)) (lf 819738703521300504))) (node (node (node (lf 2483200005) (lf 1008905279020367900) (lf 2483200005) (lf 2483200005)) (node (lf 12550840499) (lf 8486511180285328752694) (lf 12550840499) (lf 12550840499)) (node (lf 123710025195735) (lf 1103463281693196296) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522871) (lf 693635712381304852) (lf 3522871) (lf 3522871))) (node (node (lf 46732801155093) (lf 1008923970718318620) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115691372719) (lf 8043681241621995257920) (lf 106115691372719) (lf 106115691372719)) (node (lf 66528037642341) (lf 1130525562327777302) (lf 66528037642341) (lf 66528037642341)) (node (lf 3416479) (lf 999887084515426336) (lf 3416479) (lf 3416479))) (node (node (lf 18143888187405) (lf 9150593961442522431532) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933166948361) (lf 9150593976835685220424) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056437) (lf 1130534359763107882) (lf 2056437) (lf 2056437)) (node (lf 810731499300290584) (lf 114356189331536) (lf 810731499300290584) (lf 810731499300290584))) (node (node (lf 1342104577746755618) (lf 8855401024664405458996) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 5704818709) (lf 1035951066443415636) (lf 5704818709) (lf 5704818709)) (node (lf 17248821441) (lf 7453277314084833198088) (lf 17248821441) (lf 17248821441)) (lf 900803493458673688))) (node (node (node (lf 10268778629) (lf 864793387331960860) (lf 10268778629) (lf 10268778629)) (node (lf 12148056213) (lf 864793388674187322) (lf 12148056213) (lf 12148056213)) (node (lf 140752589668560) (lf 1130511267736879112) (lf 140752589668560) (lf 140752589668560)) (node (lf 3227973) (lf 1071938082557460500) (lf 3227973) (lf 3227973))) (node (node (lf 118209782161559) (lf 125352782102556) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953559201) (lf 1116998268757901376) (lf 12953559201) (lf 12953559201)) (node (lf 9224444022773874507946) (lf 137999044902938) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 9328754716) (lf 765703202024013862) (lf 9328754716) (lf 9328754716))) (node (node (lf 1335331) (lf 7084369478396991160372) (lf 1335331) (lf 1335331)) (node (lf 129207314768067) (lf 126450682986572) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007269) (lf 1130511271360757822) (lf 2007269) (lf 2007269)) (lf 6641602569237720039448)) (node (node (lf 26941055131661) (lf 9150666023434607001652) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526963769431) (lf 131949851967572) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178761) (lf 5534689831825006821388) (lf 3178761) (lf 3178761)) (lf 1035911484024717336))) (node (node (node (lf 1695883) (lf 1035933474257109020) (lf 1695883) (lf 1695883)) (node (lf 1482905) (lf 963872580610719802) (lf 1482905) (lf 1482905)) (node (lf 15772442819) (lf 1130493675819008012) (lf 15772442819) (lf 15772442819)) (node (lf 3244383) (lf 909809594007109654) (lf 3244383) (lf 3244383))) (node (node (lf 48929945329673) (lf 9150404810258172526636) (lf 48929945329673) (lf 48929945329673)) (node (lf 55530236715075) (lf 9150620994035402981440) (lf 55530236715075) (lf 55530236715075)) (node (lf 132507192058031) (lf 137999447556128) (lf 132507192058031) (lf 132507192058031)) (node (lf 837769595577647158) (lf 909820589123387434) (lf 837769595577647158) (lf 837769595577647158))) (node (node (lf 15369281699) (lf 8265006135112823734324) (lf 15369281699) (lf 15369281699)) (node (lf 1958095) (lf 1026943867054456908) (lf 1958095) (lf 1958095)) (node (lf 16577781943) (lf 1130517869235929162) (lf 16577781943) (lf 16577781943)) (lf 8486313005409049673752)) (node (node (lf 8707655931444491223180) (lf 7896071254737473241142) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1794139) (lf 1035947769519194202) (lf 1794139) (lf 1794139)) (node (lf 3195163) (lf 675616915825278988) (lf 3195163) (lf 3195163)) (lf 8486511163792654336024)))) (node (node (node (node (lf 1204363) (lf 981879282806915100) (lf 1204363) (lf 1204363)) (node (lf 12953460911) (lf 1026920777310175286) (lf 12953460911) (lf 12953460911)) (node (lf 794653) (lf 1117018060370149476) (lf 794653) (lf 794653)) (node (lf 3391789) (lf 855760901994168332) (lf 3391789) (lf 3391789))) (node (node (lf 10403094675) (lf 136347495530524) (lf 10403094675) (lf 10403094675)) (node (lf 12685107381) (lf 9150611983537613340730) (lf 12685107381) (lf 12685107381)) (node (lf 16040911075) (lf 134700107235348) (lf 16040911075) (lf 16040911075)) (node (lf 3391859) (lf 738678305724858400) (lf 3391859) (lf 3391859))) (node (node (lf 1270064576834265106) (lf 963864884029325356) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 15503909059) (lf 1035937872303784008) (lf 15503909059) (lf 15503909059)) (node (lf 1153054011731837136) (lf 134701315194918) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 117657073008716) (lf 936853183077679166) (lf 117657073008716) (lf 117657073008716))) (node (node (lf 1368229) (lf 1080962874132234292) (lf 1368229) (lf 1368229)) (node (lf 102157552558725185994768402) (lf 1035945568885194836) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007229) (lf 666607517547266056) (lf 2007229) (lf 2007229)) (lf 7896044216647034552344))) (node (node (node (lf 10000343173) (lf 1116991671687872540) (lf 10000343173) (lf 10000343173)) (node (lf 12282388643) (lf 8855464076158700388406) (lf 12282388643) (lf 12282388643)) (node (lf 123160269373646) (lf 1103469878763061256) (lf 123160269373646) (lf 123160269373646)) (node (lf 3473723) (lf 738671708655091732) (lf 3473723) (lf 3473723))) (node (node (lf 83572884127876) (lf 1053962166686400540) (lf 83572884127876) (lf 83572884127876)) (node (lf 105565935583406) (lf 105558754033728) (lf 105565935583406) (lf 105565935583406)) (node (lf 13282160193960349040712) (lf 1103469879971020826) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3441023) (lf 7453250307880231714852) (lf 3441023) (lf 3441023))) (node (node (lf 35736342732825) (lf 1026915281496997932) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729796874249) (lf 9150611991234194735176) (lf 57729796874249) (lf 57729796874249)) (node (lf 2056439) (lf 1130511270421233712) (lf 2056439) (lf 2056439)) (lf 900803493189877784)) (node (node (lf 129204361732267) (lf 8412724202890844700724) (lf 129204361732267) (lf 129204361732267)) (node (lf 52232641470487) (lf 1035953265466703956) (lf 52232641470487) (lf 52232641470487)) (node (lf 3227907) (lf 855758701897170952) (lf 3227907) (lf 3227907)) (lf 8412616101106624823320))) (node (node (node (lf 1155211) (lf 1008908577555300380) (lf 1155211) (lf 1155211)) (node (lf 11437512784544503578662) (lf 8486367067296275890234) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140752589553824) (lf 1130517864806744072) (lf 140752589553824) (lf 140752589553824)) (node (lf 3277139) (lf 720658409657204758) (lf 3277139) (lf 3277139))) (node (node (lf 963870386017198226) (lf 1117021358502264860) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1597507) (lf 963875881829974080) (lf 1597507) (lf 1597507)) (node (lf 16175177957) (lf 1130494776672829472) (lf 16175177957) (lf 16175177957)) (node (lf 123154631229468) (lf 855775194571587622) (lf 123154631229468) (lf 123154631229468))) (node (node (lf 11476967587) (lf 8486322028001467220020) (lf 11476967587) (lf 11476967587)) (node (lf 8634058124478159274122) (lf 8456405068) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147495) (lf 138001460691006) (lf 8121147495) (lf 8121147495)) (lf 7895981166252251250712)) (node (node (lf 103915728511147) (lf 837769591886659638) (lf 103915728511147) (lf 103915728511147)) (node (lf 66526426882073) (lf 9150593984532266614870) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178773) (lf 6124985642184786214924) (lf 3178773) (lf 3178773)) (lf 83571340115992))) (node (node (node (lf 270349) (lf 109956263641116) (lf 270349) (lf 270349)) (node (lf 16711688345) (lf 1080966172667183162) (lf 16711688345) (lf 16711688345)) (node (lf 1603338648727339076) (lf 1130500272888872972) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3514795) (lf 7453205266386399789082) (lf 3514795) (lf 3514795))) (node (node (lf 10330573015638421438472) (lf 8043618180232095678508) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 55531042086981) (lf 1053947874377547840) (lf 55531042086981) (lf 55531042086981)) (node (lf 1080995317913796782) (lf 1103478676735262756) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 1053942377691824182) (lf 855780692129726512) (lf 1053942377691824182) (lf 1053942377691824182))) (node (node (lf 12148056197) (lf 9150449850652492824628) (lf 12148056197) (lf 12148056197)) (node (lf 123709085573321) (lf 123153758814284) (lf 123709085573321) (lf 123709085573321)) (node (lf 66528440295513) (lf 1130534361910591562) (lf 66528440295513) (lf 66528440295513)) (lf 6863008534118911098904)) (node (node (lf 11879702699) (lf 8633941017687197483062) (lf 11879702699) (lf 11879702699)) (node (lf 6107586635) (lf 1117012562812010586) (lf 6107586635) (lf 6107586635)) (node (lf 3178785) (lf 7010483400919983849484) (lf 3178785) (lf 3178785)) (lf 8855464059666025971736)))) (node (node (node (node (lf 1597587) (lf 819754091852234780) (lf 1597587) (lf 1597587)) (node (lf 16174686381) (lf 1116992771199762486) (lf 16174686381) (lf 16174686381)) (node (lf 12839366270349736509468) (lf 9150666050922397696102) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3424565) (lf 909804097522712588) (lf 3424565) (lf 3424565))) (node (node (lf 12013723795) (lf 123151745450012) (lf 12013723795) (lf 12013723795)) (node (lf 864795044787683500) (lf 9150620990736868098106) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 16577781927) (lf 1130488178931875862) (lf 16577781927) (lf 16577781927)) (node (lf 3408249) (lf 765699903489130528) (lf 3408249) (lf 3408249))) (node (node (lf 119859250946186) (lf 94566456393772) (lf 119859250946186) (lf 119859250946186)) (node (lf 126458200129730) (lf 109959619182664) (lf 126458200129730) (lf 126458200129730)) (node (lf 1153054011731607728) (lf 1130534359494672422) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 125353654517844) (lf 936856480538820676) (lf 125353654517844) (lf 125353654517844))) (node (node (lf 1368201) (lf 1008905279020630068) (lf 1368201) (lf 1368201)) (node (lf 14698569923) (lf 117656200593492) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563640414) (lf 7453178234893030866952) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 837753102030815256))) (node (node (node (lf 11074117765) (lf 100060658843676) (lf 11074117765) (lf 11074117765)) (node (lf 6863008549520194945170) (lf 9150620988537844842550) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6510338081) (lf 1103473177297993736) (lf 6510338081) (lf 6510338081)) (node (lf 3277119) (lf 792714904183635988) (lf 3277119) (lf 3277119))) (node (node (lf 98966248267908) (lf 1035951066443415580) (lf 98966248267908) (lf 98966248267908)) (node (lf 35738356162593) (lf 1053947873035124800) (lf 35738356162593) (lf 35738356162593)) (node (lf 1630363545429098538) (lf 1130496975293464602) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 810731505138958360) (lf 7231979450987862016036) (lf 810731505138958360) (lf 810731505138958360))) (node (node (lf 53330676293657) (lf 1035922480751755308) (lf 53330676293657) (lf 53330676293657)) (node (lf 14027399305) (lf 1053952272424058952) (lf 14027399305) (lf 14027399305)) (node (lf 2056419) (lf 134701986283568) (lf 2056419) (lf 2056419)) (lf 981868287690506264)) (node (node (lf 129205167022243) (lf 9150611980239078457396) (lf 129205167022243) (lf 129205167022243)) (node (lf 14967038163) (lf 1053968763756265556) (lf 14967038163) (lf 14967038163)) (node (lf 3318163) (lf 7674755336560062316552) (lf 3318163) (lf 3318163)) (lf 83568521478168))) (node (node (node (lf 1155085) (lf 1116994970222805020) (lf 1155085) (lf 1155085)) (node (lf 12819292311) (lf 864793391492759610) (lf 12819292311) (lf 12819292311)) (node (lf 7181492323) (lf 134699302060040) (lf 7181492323) (lf 7181492323)) (node (lf 3539285) (lf 7453250300183650320406) (lf 3539285) (lf 3539285))) (node (node (lf 18143619768341) (lf 6862999537914772619308) (lf 18143619768341) (lf 18143619768341)) (node (lf 13624713411) (lf 9150593972437638709312) (lf 13624713411) (lf 13624713411)) (node (lf 62129856929895) (lf 1130507970812559392) (lf 62129856929895) (lf 62129856929895)) (node (lf 136348770959388) (lf 91266445148198) (lf 136348770959388) (lf 136348770959388))) (node (node (lf 1351717) (lf 7379535397975390371892) (lf 1351717) (lf 1351717)) (node (lf 14027448523) (lf 1035945568885194828) (lf 14027448523) (lf 14027448523)) (node (lf 8523800663) (lf 1103512763341062206) (lf 8523800663) (lf 8523800663)) (lf 8855211858086892765208)) (node (node (lf 103915728511141) (lf 8412553067204515938358) (lf 103915728511141) (lf 103915728511141)) (node (lf 66526426865737) (lf 1035945570495938646) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211543) (lf 7231790286609372577804) (lf 3211543) (lf 3211543)) (lf 8486466127796380549144))) (node (node (node (lf 401417) (lf 1035937872303685660) (lf 401417) (lf 401417)) (node (lf 34638576050203) (lf 9150548933142830039098) (lf 34638576050203) (lf 34638576050203)) (node (lf 1603338648727093284) (lf 1130517865075179532) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3539301) (lf 747682206444732442) (lf 3539301) (lf 3539301))) (node (node (lf 10805780631) (lf 864785692092792876) (lf 10805780631) (lf 10805780631)) (node (lf 125357748953282) (lf 109956800544840) (lf 125357748953282) (lf 125357748953282)) (node (lf 62129856913489) (lf 134701180977188) (lf 62129856913489) (lf 62129856913489)) (node (lf 102263910203450) (lf 8781560002974881234992) (lf 102263910203450) (lf 102263910203450))) (node (node (lf 1368103) (lf 8043681235024925491252) (lf 1368103) (lf 1368103)) (node (lf 123159329751240) (lf 1053968763756265548) (lf 123159329751240) (lf 123159329751240)) (node (lf 206716307046488) (lf 138002668781648) (lf 206716307046488) (lf 206716307046488)) (lf 819738700702728216)) (node (node (lf 11745452199) (lf 8265042165009354391606) (lf 11745452199) (lf 11745452199)) (node (lf 52232909840411) (lf 1026943868799320160) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227941) (lf 7453223273088327909388) (lf 3227941) (lf 3227941)) (lf 9150620972045170425880))))) (node (node (node (node (node (lf 548883) (lf 1080947481909264408) (lf 548883) (lf 548883)) (node (lf 16040583343) (lf 1053942375476985910) (lf 16040583343) (lf 16040583343)) (node (lf 1126020317460381850) (lf 8855473108646722584676) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3309863) (lf 765688908372852748) (lf 3309863) (lf 3309863))) (node (node (lf 1204243) (lf 117653516156956) (lf 1204243) (lf 1204243)) (node (lf 105015911211163) (lf 8855419042361449857082) (lf 105015911211163) (lf 105015911211163)) (node (lf 1099008066820014244) (lf 1103469879568367636) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3285391) (lf 7231979445490303877146) (lf 3285391) (lf 3285391))) (node (node (lf 10805780617) (lf 864785694911365164) (lf 10805780617) (lf 10805780617)) (node (lf 125357748953220) (lf 1080973869248512072) (lf 125357748953220) (lf 125357748953220)) (node (lf 1657386792662138928) (lf 1130496976098770982) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 981890281211904064) (lf 7453367415764194721854) (lf 981890281211904064) (lf 981890281211904064))) (node (node (lf 1324114369164140578) (lf 900818889976905780) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 1728595) (lf 128651317035084) (lf 1728595) (lf 1728595)) (node (lf 2105595) (lf 1130534363252768862) (lf 2105595) (lf 2105595)) (lf 8633895965198249279512))) (node (node (node (lf 2483101701) (lf 98961684070428) (lf 2483101701) (lf 2483101701)) (node (lf 3959857203) (lf 9150566945342316298294) (lf 3959857203) (lf 3959857203)) (node (lf 1576312652513886294) (lf 1117021358905032810) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3408183) (lf 675621313871790100) (lf 3408183) (lf 3408183))) (node (node (lf 29139004465171) (lf 136347495596060) (lf 29139004465171) (lf 29139004465171)) (node (lf 69823216705591) (lf 1116994970625966138) (lf 69823216705591) (lf 69823216705591)) (node (lf 66528037642343) (lf 1103489670912180246) (lf 66528037642343) (lf 66528037642343)) (node (lf 3539321) (lf 882793493800976416) (lf 3539321) (lf 3539321))) (node (node (lf 15944730714125) (lf 8412697176895033917484) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729796874309) (lf 9150548940839411433544) (lf 57729796874309) (lf 57729796874309)) (node (lf 679987) (lf 1130517867088445482) (lf 679987) (lf 679987)) (node (lf 119856096591962) (lf 936859779073704010) (lf 119856096591962) (lf 119856096591962))) (node (node (lf 96768164659336) (lf 1116991671688134708) (lf 96768164659336) (lf 96768164659336)) (node (lf 5973385285) (lf 1117012562409111636) (lf 5973385285) (lf 5973385285)) (node (lf 17249018081) (lf 7453232278088559411208) (lf 17249018081) (lf 17249018081)) (lf 8855301930079440338968))) (node (node (node (lf 7231862348606289805445) (lf 1080963973643681820) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 169328347742228) (lf 1080963974583681078) (lf 169328347742228) (lf 169328347742228)) (node (lf 141302345490641) (lf 1103486371437723656) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473729) (lf 909808494495481876) (lf 3473729) (lf 3473729))) (node (node (lf 1252047979033067543) (lf 1053967664244621340) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12953575601) (lf 1026926274868314176) (lf 12953575601) (lf 12953575601)) (node (lf 9224444023324234498218) (lf 1130517866014703642) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 102263909990428) (lf 999889283538681892) (lf 102263909990428) (lf 102263909990428))) (node (node (lf 123158188531864) (lf 1080958477025542188) (lf 123158188531864) (lf 123158188531864)) (node (lf 58829979607107) (lf 119852807913548) (lf 58829979607107) (lf 58829979607107)) (node (lf 1728691) (lf 1103512762401538096) (lf 1728691) (lf 1728691)) (lf 1080947480969052184)) (node (node (lf 8633913991695749628042) (lf 8855491096656953032756) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 66526426882133) (lf 1117021358502264916) (lf 66526426882133) (lf 66526426882133)) (node (lf 3514795) (lf 999873890375893000) (lf 3514795) (lf 3514795)) (lf 981868287690965016))) (node (node (node (lf 94567463469188) (lf 981890277923356700) (lf 94567463469188) (lf 94567463469188)) (node (lf 1499289) (lf 1008908577555447866) (lf 1499289) (lf 1499289)) (node (lf 15772475619) (lf 1103469879031496716) (lf 15772475619) (lf 15772475619)) (node (lf 3277145) (lf 855766398478565398) (lf 3277145) (lf 3277145))) (node (node (lf 48929945346057) (lf 819749695819005996) (lf 48929945346057) (lf 48929945346057)) (node (lf 1859779) (lf 1026926276613275712) (lf 1859779) (lf 1859779)) (node (lf 132507192090831) (lf 134700912541728) (lf 132507192090831) (lf 132507192090831)) (node (lf 1026919680415924276) (lf 855777393594843178) (lf 1026919680415924276) (lf 1026919680415924276))) (node (node (lf 10773132750418740527108) (lf 837768495193604148) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14966972619) (lf 1080983764853276748) (lf 14966972619) (lf 14966972619)) (node (lf 16712130791) (lf 134703328460868) (lf 16712130791) (lf 16712130791)) (lf 810731501447970840)) (node (node (lf 130303739076749) (lf 837769594705231926) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526963769369) (lf 8634085152666482901082) (lf 66526963769369) (lf 66526963769369)) (node (lf 3408153) (lf 666609717644263436) (lf 3408153) (lf 3408153)) (lf 8634058094784834912280)))) (node (node (node (node (lf 1204357) (lf 900814488306286620) (lf 1204357) (lf 1204357)) (node (lf 7583703085) (lf 963870381587464246) (lf 7583703085) (lf 7583703085)) (node (lf 745501) (lf 1053967665586847844) (lf 745501) (lf 745501)) (node (lf 3244331) (lf 7231979437793722482700) (lf 3244331) (lf 3244331))) (node (node (lf 1812127763) (lf 126450682920988) (lf 1812127763) (lf 1812127763)) (node (lf 9224218816401005428890) (lf 8486529196882861523002) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 13208400242012188368994) (lf 1130500273425743892) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3482023) (lf 909811793030365210) (lf 3482023) (lf 3482023))) (node (node (lf 1270046982634954770) (lf 963864884029259820) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 14430101705) (lf 981894675970031688) (lf 14430101705) (lf 14430101705)) (node (lf 132507191877809) (lf 1130514568285077542) (lf 132507191877809) (lf 132507191877809)) (node (lf 109960491597896) (lf 909831584239665214) (lf 109960491597896) (lf 109960491597896))) (node (node (lf 15503646887) (lf 1026919677798481972) (lf 15503646887) (lf 15503646887)) (node (lf 5839151171) (lf 981902372551442516) (lf 5839151171) (lf 5839151171)) (node (lf 2105581) (lf 630578720528236552) (lf 2105581) (lf 2105581)) (lf 7084387477402337886232))) (node (node (node (lf 4630683653) (lf 1026919677798285340) (lf 4630683653) (lf 4630683653)) (node (lf 12148170915) (lf 9150593966940080570422) (lf 12148170915) (lf 12148170915)) (node (lf 123710025195727) (lf 1103464381204840456) (lf 123710025195727) (lf 123710025195727)) (node (lf 3359035) (lf 7010483405318030360596) (lf 3359035) (lf 3359035))) (node (node (lf 29139004465157) (lf 1026938369496236060) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015911309487) (lf 8265042170506912530496) (lf 105015911309487) (lf 105015911309487)) (node (lf 62129454227529) (lf 134700241584150) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359103) (lf 87967910264864) (lf 3359103) (lf 3359103))) (node (node (lf 2214830101) (lf 8634103141776224976940) (lf 2214830101) (lf 2214830101)) (node (lf 57729259970569) (lf 1008916276150272072) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007267) (lf 1103486374122078256) (lf 2007267) (lf 2007267)) (node (lf 819738698689249304) (lf 1071971067906162768) (lf 819738698689249304) (lf 819738698689249304))) (node (node (lf 1342130966025822242) (lf 9150548929844295155764) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 12544182333624451366932) (lf 1080987063388209236) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3162371) (lf 792708307113869320) (lf 3162371) (lf 3162371)) (lf 900803493995544600))) (node (node (node (lf 13490004101) (lf 102259682131996) (lf 13490004101) (lf 13490004101)) (node (lf 9002857884217955877012) (lf 7896071256936496496698) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709957996704) (lf 1103492968507588616) (lf 123709957996704) (lf 123709957996704)) (node (lf 3342661) (lf 7453178242589612261398) (lf 3342661) (lf 3342661))) (node (node (lf 118209782145171) (lf 1080990361923141660) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115557105825) (lf 105561572671552) (lf 106115557105825) (lf 106115557105825)) (node (lf 16175177963) (lf 1130534358689366042) (lf 16175177963) (lf 16175177963)) (node (lf 9328820252) (lf 7453277330577507614758) (lf 9328820252) (lf 9328820252))) (node (node (lf 2617548835) (lf 819754093328646196) (lf 2617548835) (lf 2617548835)) (node (lf 981897982089117834) (lf 128649974677580) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007221) (lf 1130514569895690302) (lf 2007221) (lf 2007221)) (lf 6862963498122637312024)) (node (node (lf 24741897609229) (lf 1116991672091082804) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287348761) (lf 136347898544212) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211529) (lf 5682263784414951669772) (lf 3211529) (lf 3211529)) (lf 1053925882802634776))) (node (node (node (lf 1695919) (lf 1080969471201902620) (lf 1695919) (lf 1695919)) (node (lf 2039989) (lf 981886979388637242) (lf 2039989) (lf 2039989)) (node (lf 15772442787) (lf 1103475376589717516) (lf 15772442787) (lf 15772442787)) (node (lf 3277151) (lf 82470352125974) (lf 3277151) (lf 3277151))) (node (node (lf 48930482233353) (lf 819749698637578284) (lf 48930482233353) (lf 48930482233353)) (node (lf 46734412161093) (lf 1035933475868033088) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407411994831) (lf 1130534359092019232) (lf 131407411994831) (lf 131407411994831)) (node (lf 100064886882358) (lf 999892582073565226) (lf 100064886882358) (lf 100064886882358))) (node (node (lf 125905692565667) (lf 8412580087702768582708) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040845519) (lf 1035951066443415628) (lf 16040845519) (lf 16040845519)) (node (lf 16577650871) (lf 1130525565817438282) (lf 16577650871) (lf 16577650871)) (lf 8855247886883911794712)) (node (node (lf 8707709976289488486540) (lf 8043645207327418089526) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6376087635) (lf 8855491117547673960538) (lf 6376087635) (lf 6376087635)) (node (lf 3244315) (lf 7010456379322219577356) (lf 3244315) (lf 3244315)) (lf 9150593950447406153752)))) (node (node (node (node (lf 1335435) (lf 1035922479140667420) (lf 1335435) (lf 1335435)) (node (lf 16174686383) (lf 1035927976699134006) (lf 16174686383) (lf 16174686383)) (node (lf 696397) (lf 8855491124144743727206) (lf 696397) (lf 696397)) (node (lf 3440941) (lf 7453367388276404027404) (lf 3440941) (lf 3440941))) (node (node (lf 12013707411) (lf 8456339484) (lf 12013707411) (lf 12013707411)) (node (lf 12685107373) (lf 1026922978078392378) (lf 12685107373) (lf 12685107373)) (node (lf 15504007335) (lf 134700107366420) (lf 15504007335) (lf 15504007335)) (node (lf 3424627) (lf 7453232291282698944544) (lf 3424627) (lf 3424627))) (node (node (lf 120409073868947) (lf 1008900880974118956) (lf 120409073868947) (lf 120409073868947)) (node (lf 15503909071) (lf 1053952271081701448) (lf 15503909071) (lf 15503909071)) (node (lf 1153054011731837104) (lf 1130525563401519142) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 119856096297036) (lf 999903577189843006) (lf 119856096297036) (lf 119856096297036))) (node (node (lf 11208532105) (lf 98964502839348) (lf 11208532105) (lf 11208532105)) (node (lf 14698602707) (lf 1053959967663112276) (lf 14698602707) (lf 14698602707)) (node (lf 1941693) (lf 5903633718300100444168) (lf 1941693) (lf 1941693)) (lf 8043618169236979400728))) (node (node (node (lf 11074084997) (lf 98964502642716) (lf 11074084997) (lf 11074084997)) (node (lf 12282388627) (lf 1026920779055136822) (lf 12282388627) (lf 12282388627)) (node (lf 123160269340878) (lf 1130491476527284232) (lf 123160269340878) (lf 123160269340878)) (node (lf 3522875) (lf 7453232284685629177876) (lf 3522875) (lf 3522875))) (node (node (lf 98966248267922) (lf 1117012562409111580) (lf 98966248267922) (lf 98966248267922)) (node (lf 105565935550638) (lf 981890277923455040) (lf 105565935550638) (lf 105565935550638)) (node (lf 1925227) (lf 1130491477735243802) (lf 1925227) (lf 1925227)) (node (lf 3506559) (lf 765702102512386084) (lf 3506559) (lf 3506559))) (node (node (lf 53328528777241) (lf 8634112148975479734316) (lf 53328528777241) (lf 53328528777241)) (node (lf 57730333745161) (lf 1026930674659786824) (lf 57730333745161) (lf 57730333745161)) (node (lf 2023651) (lf 1130514568956166192) (lf 2023651) (lf 2023651)) (lf 83567984214040)) (node (node (lf 129204227498147) (lf 8486511179185817124916) (lf 129204227498147) (lf 129204227498147)) (node (lf 103367511432038939215151126) (lf 1080989262411497556) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260675) (lf 7674728314962298044424) (lf 3260675) (lf 3260675)) (lf 8633977029991542095896))) (node (node (node (lf 1269899) (lf 1026922976333217820) (lf 1269899) (lf 1269899)) (node (lf 11437512784544503578646) (lf 8633941019886220738618) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1859683) (lf 134699301928968) (lf 1859683) (lf 1859683)) (node (lf 3342675) (lf 738672808166719510) (lf 3342675) (lf 3342675))) (node (node (lf 117659959230615) (lf 1117024657037197340) (lf 117659959230615) (lf 117659959230615)) (node (lf 5033730115) (lf 8412697187890150195264) (lf 5033730115) (lf 5033730115)) (node (lf 16175177901) (lf 1130496975696117792) (lf 16175177901) (lf 16175177901)) (node (lf 125353654517788) (lf 7674755353052736733222) (lf 125353654517788) (lf 125353654517788))) (node (node (lf 11476983971) (lf 8633895980591412068404) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921925) (lf 981902372551442508) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147479) (lf 1130525565012131902) (lf 8121147479) (lf 8121147479)) (lf 8043555118842196099096)) (node (node (lf 97318390292621) (lf 7896044233139708969014) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332287332425) (lf 8855464093750886432854) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195157) (lf 6272559594774731063308) (lf 3195157) (lf 3195157)) (lf 8043744270026546003992))) (node (node (node (lf 401421) (lf 109956800512028) (lf 401421) (lf 401421)) (node (lf 2039961) (lf 1116994970223018042) (lf 2039961) (lf 2039961)) (node (lf 1603338648727339044) (lf 1130507969470382092) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3375461) (lf 720660608680460314) (lf 3375461) (lf 3375461))) (node (node (lf 88520954929301) (lf 8633913990591875072044) (lf 88520954929301) (lf 88520954929301)) (node (lf 97926090784102505085681668) (lf 9150666030031676768320) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1080995317913600174) (lf 1130500274499485732) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 864793392365174842) (lf 855780693203468336) (lf 864793392365174842) (lf 864793392365174842))) (node (node (lf 15369412773) (lf 900818886621462580) (lf 15369412773) (lf 15369412773)) (node (lf 132505178595529) (lf 1035953265466703948) (lf 132505178595529) (lf 132505178595529)) (node (lf 1693419988264484952) (lf 134704133767248) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 7084369463003828371480)) (node (node (lf 11879702695) (lf 9150449851752004452406) (lf 11879702695) (lf 11879702695)) (node (lf 6107586587) (lf 8486529217773582450784) (lf 6107586587) (lf 6107586587)) (node (lf 3211553) (lf 7453205258689818394636) (lf 3211553) (lf 3211553)) (lf 9150611964845915668504)))) (node (node (node (node (lf 1597603) (lf 837768490630152220) (lf 1597603) (lf 1597603)) (node (lf 16174817457) (lf 100064014532662) (lf 16174817457) (lf 16174817457)) (node (lf 1826911) (lf 1080990362862747750) (lf 1826911) (lf 1826911)) (node (lf 3473717) (lf 999876089399148556) (lf 3473717) (lf 3473717))) (node (node (lf 14161207443) (lf 125351037141020) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 1035930177333149754) (lf 1564735) (lf 1564735)) (node (lf 1108016365720846502) (lf 1130491477466808342) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424633) (lf 7453277327278972731424) (lf 3424633) (lf 3424633))) (node (node (lf 981886983751221386) (lf 8412679162496524402732) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 126458200178888) (lf 8265105225299742343240) (lf 126458200178888) (lf 126458200178888)) (node (lf 1153054011597390000) (lf 1103478677137915946) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 126453166162004) (lf 936856481612562500) (lf 126453166162004) (lf 126453166162004))) (node (node (lf 1450149) (lf 1026919677798547508) (lf 1450149) (lf 1450149)) (node (lf 14698569875) (lf 1008926169741606996) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563640382) (lf 693629115311538184) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 7379562404179991855128))) (node (node (node (lf 13221601413) (lf 100061195714588) (lf 13221601413) (lf 13221601413)) (node (lf 1482805) (lf 1035927978309894198) (lf 1482805) (lf 1482805)) (node (lf 53332690018337) (lf 1130494775062216712) (lf 53332690018337) (lf 53332690018337)) (node (lf 3350935) (lf 7231979442191768993812) (lf 3350935) (lf 3350935))) (node (node (lf 1237015) (lf 1080987063388209180) (lf 1237015) (lf 1237015)) (node (lf 175926223028272) (lf 105561572606016) (lf 175926223028272) (lf 175926223028272)) (node (lf 1630361895557480490) (lf 1130500273828397082) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 83572212531224) (lf 7453340379872779288612) (lf 83572212531224) (lf 83572212531224))) (node (node (lf 10625756967207516209176) (lf 8855491092258906521644) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 114912455598217) (lf 9150666034429723279432) (lf 114912455598217) (lf 114912455598217)) (node (lf 2056403) (lf 138000521166896) (lf 2056403) (lf 2056403)) (lf 1008889885857382424)) (node (node (lf 6862972516324592599178) (lf 1026919679543509044) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14967038103) (lf 1080990361923141716) (lf 14967038103) (lf 14967038103)) (node (lf 3326211) (lf 909801897425715208) (lf 3326211) (lf 3326211)) (lf 963853888912982040))) (node (node (node (lf 3020005381) (lf 102263037575196) (lf 3020005381) (lf 3020005381)) (node (lf 16577388695) (lf 900822185693216826) (lf 16577388695) (lf 16577388695)) (node (lf 15504023779) (lf 1103512759717183496) (lf 15504023779) (lf 15504023779)) (node (lf 3359063) (lf 765694405930991638) (lf 3359063) (lf 3359063))) (node (node (lf 13745439023113) (lf 810742496564248620) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161584323) (lf 1008911878103760960) (lf 14161584323) (lf 14161584323)) (node (lf 69826572574827) (lf 1103489671583268896) (lf 69826572574827) (lf 69826572574827)) (node (lf 9329164316) (lf 7453277332776530870314) (lf 9329164316) (lf 9329164316))) (node (node (lf 55528894275619) (lf 837768492375031860) (lf 55528894275619) (lf 55528894275619)) (node (lf 1712335) (lf 1080981565829988428) (lf 1712335) (lf 1712335)) (node (lf 8523800631) (lf 1130534361105285182) (lf 8523800631) (lf 8523800631)) (lf 9150359763266782461976)) (node (node (lf 97318390243469) (lf 8486340043499488362550) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972287513) (lf 8855491115348650704982) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227927) (lf 7453151215494289850380) (lf 3227927) (lf 3227927)) (lf 8634040080386325397528))) (node (node (node (lf 663561) (lf 1080973869248479260) (lf 663561) (lf 663561)) (node (lf 1414164371814629418) (lf 963872583295090746) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1099008066820260036) (lf 1130525561656688652) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3457383) (lf 7453250302382673575962) (lf 3457383) (lf 3457383))) (node (node (lf 10268893321) (lf 8412580083304722071596) (lf 10268893321) (lf 10268893321)) (node (lf 109964384813188) (lf 981894675969966152) (lf 109964384813188) (lf 109964384813188)) (node (lf 62129856913457) (lf 134701181108260) (lf 62129856913457) (lf 62129856913457)) (node (lf 981886982677020730) (lf 936845485422542896) (lf 981886982677020730) (lf 981886982677020730))) (node (node (lf 56628540137507) (lf 8412616116499787612212) (lf 56628540137507) (lf 56628540137507)) (node (lf 131955422773448) (lf 1080990361923141708) (lf 131955422773448) (lf 131955422773448)) (node (lf 140754200477940) (lf 1130534362313244752) (lf 140754200477940) (lf 140754200477940)) (lf 7896026202248525037592)) (node (node (lf 12819226795) (lf 9150485880549023481910) (lf 12819226795) (lf 12819226795)) (node (lf 122610245001371) (lf 8634112177562782056544) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162407) (lf 738667310608580620) (lf 3162407) (lf 3162407)) (lf 1035911485635477528))))) (node (node (node (node (node (lf 548899) (lf 810742494416699420) (lf 548899) (lf 548899)) (node (lf 1450033) (lf 1080963973643862070) (lf 1450033) (lf 1450033)) (node (lf 794715) (lf 9150621013826612281444) (lf 794715) (lf 794715)) (node (lf 3326247) (lf 7010555458514021908492) (lf 3326247) (lf 3326247))) (node (node (lf 1543675923) (lf 119852807847964) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150620029098) (lf 981886981804605498) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892455) (lf 1103472078591655956) (lf 1892455) (lf 1892455)) (node (lf 3375473) (lf 7453340374375221149722) (lf 3375473) (lf 3375473))) (node (node (lf 720660063086346376) (lf 900814489111822380) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13893181635) (lf 1117002666804346952) (lf 13893181635) (lf 13893181635)) (node (lf 1657386792661942320) (lf 1130500274633703462) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 1026926277485690944) (lf 882809986475393086) (lf 1026926277485690944) (lf 1026926277485690944))) (node (node (lf 15503515811) (lf 98961684267060) (lf 15503515811) (lf 15503515811)) (node (lf 5839167571) (lf 1117024657037197388) (lf 5839167571) (lf 5839167571)) (node (lf 2056429) (lf 134706147213416) (lf 2056429) (lf 2056429)) (lf 8855256894083166552088))) (node (node (node (lf 4630585349) (lf 963869282075574300) (lf 4630585349) (lf 4630585349)) (node (lf 3557187603) (lf 981884782781349942) (lf 3557187603) (lf 3557187603)) (node (lf 1576329145255452758) (lf 1117024657439916144) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3424567) (lf 7010456383720266088468) (lf 3424567) (lf 3424567))) (node (node (lf 29139004497941) (lf 8456405020) (lf 29139004497941) (lf 29139004497941)) (node (lf 1432179870104240182) (lf 900825484228100160) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 62129454243913) (lf 1130514567211335702) (lf 62129454243913) (lf 62129454243913)) (node (lf 3187075) (lf 7674755349754201849888) (lf 3187075) (lf 3187075))) (node (node (lf 1946378261) (lf 9150566939844758159404) (lf 1946378261) (lf 1946378261)) (node (lf 44535120437257) (lf 963880279876485192) (lf 44535120437257) (lf 44535120437257)) (node (lf 1666396739890462770) (lf 1130525563669954602) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 128652189614186) (lf 999910174259609674) (lf 128652189614186) (lf 128652189614186))) (node (node (lf 1400875) (lf 98964502904884) (lf 1400875) (lf 1400875)) (node (lf 5973385237) (lf 119855223881812) (lf 5973385237) (lf 5973385237)) (node (lf 17248952545) (lf 7453250292487068925960) (lf 17248952545) (lf 17248952545)) (lf 9150449835259330035736))) (node (node (node (lf 1122313) (lf 1116992771199516700) (lf 1122313) (lf 1122313)) (node (lf 12148170901) (lf 1116992771602710582) (lf 12148170901) (lf 12148170901)) (node (lf 123710025113761) (lf 1130507969201946632) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522881) (lf 936830092259754004) (lf 3522881) (lf 3522881))) (node (node (lf 1252047979033059346) (lf 1080989262411497500) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 12953575585) (lf 1053947873035190336) (lf 12953575585) (lf 12953575585)) (node (lf 9224444023324234301610) (lf 1130525562596212762) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 105562444922908) (lf 90166933520420) (lf 105562444922908) (lf 105562444922908))) (node (node (lf 15033958561) (lf 1116987274044571692) (lf 15033958561) (lf 15033958561)) (node (lf 1486237360156401730) (lf 123151745450060) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 9224480056518695862450) (lf 1130534360165761072) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1116976278524887064)) (node (node (lf 1417261) (lf 9150639001836842729524) (lf 1417261) (lf 1417261)) (node (lf 48934106603545) (lf 128651317035092) (lf 48934106603545) (lf 48934106603545)) (node (lf 3547567) (lf 74773770731528) (lf 3547567) (lf 3547567)) (lf 1008889885857841176))) (node (node (node (lf 11543879818) (lf 1008911876090232860) (lf 11543879818) (lf 11543879818)) (node (lf 2039991) (lf 1080966172667117626) (lf 2039991) (lf 2039991)) (node (lf 15504007363) (lf 1130491476795719692) (lf 15504007363) (lf 15504007363)) (node (lf 3178845) (lf 882787996242837526) (lf 3178845) (lf 3178845))) (node (node (lf 18143619751945) (lf 8633895976193365557292) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235375299) (lf 8634112159970596012096) (lf 15235375299) (lf 15235375299)) (node (lf 132507192090799) (lf 1130525562998865952) (lf 132507192090799) (lf 132507192090799)) (node (lf 1035926879670681652) (lf 8781505956480817807402) (lf 1035926879670681652) (lf 1035926879670681652))) (node (node (lf 10773348923200854310916) (lf 7379562419573154644020) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16040714443) (lf 1117012562409111628) (lf 16040714443) (lf 16040714443)) (node (lf 16712130775) (lf 134703328591940) (lf 16712130775) (lf 16712130775)) (lf 7896017195049270280216)) (node (node (lf 6936768500368374268044) (lf 864791189114060854) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526426767385) (lf 8634112174264247173210) (lf 66526426767385) (lf 66526426767385)) (node (lf 3490073) (lf 8781316788803793485836) (lf 3490073) (lf 3490073)) (lf 981868290106933272)))) (node (node (node (node (lf 1335429) (lf 94563100622876) (lf 1335429) (lf 1335429)) (node (lf 7583834161) (lf 981884780365381686) (lf 7583834161) (lf 7583834161)) (node (lf 794709) (lf 9150666049822886068324) (lf 794709) (lf 794709)) (node (lf 3260715) (lf 7453340366678639755276) (lf 3260715) (lf 3260715))) (node (node (lf 5570224147) (lf 128649974611996) (lf 5570224147) (lf 5570224147)) (node (lf 9224227823600260169882) (lf 8634103149472806371386) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108203214782563847118798886) (lf 1103489670777962516) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539313) (lf 84669375381530) (lf 3539313) (lf 3539313))) (node (node (lf 1270064574820999186) (lf 981879282807177260) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 15503843529) (lf 1008916274136907848) (lf 15503843529) (lf 15503843529)) (node (lf 132507057660081) (lf 1103496269055787046) (lf 132507057660081) (lf 132507057660081)) (node (lf 981894679258415176) (lf 909831585313407038) (lf 981894679258415176) (lf 981894679258415176))) (node (node (lf 1035927981531652258) (lf 1035926877187440692) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5839151123) (lf 1008923970718318676) (lf 5839151123) (lf 5839151123)) (node (lf 2105533) (lf 5903624711100845686792) (lf 2105533) (lf 2105533)) (lf 837753098675372056))) (node (node (node (lf 4630814725) (lf 1035926877187244060) (lf 4630814725) (lf 4630814725)) (node (lf 12148170899) (lf 8486529194683838267446) (lf 12148170899) (lf 12148170899)) (node (lf 123710025162959) (lf 1130485978969063432) (lf 123710025162959) (lf 123710025162959)) (node (lf 3391803) (lf 7453205263087864905748) (lf 3391803) (lf 3391803))) (node (node (lf 46732801187861) (lf 1080981565829988380) (lf 46732801187861) (lf 46732801187861)) (node (lf 864796144299327662) (lf 9150485886046581620800) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 66527500738633) (lf 137998776467478) (lf 66527500738633) (lf 66527500738633)) (node (lf 3383707) (lf 1071944679627096096) (lf 3383707) (lf 3383707))) (node (node (lf 1946329101) (lf 8855464070661142249516) (lf 1946329101) (lf 1946329101)) (node (lf 57730333810761) (lf 8486529204579442917448) (lf 57730333810761) (lf 57730333810761)) (node (lf 2007251) (lf 1130507971886301232) (lf 2007251) (lf 2007251)) (node (lf 837753097467166744) (lf 130849266532440) (lf 837753097467166744) (lf 837753097467166744))) (node (node (lf 1342130966965354539) (lf 9150566944242804670516) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1761367) (lf 1117015860944044116) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 7231979435594699227144) (lf 3195139) (lf 3195139)) (lf 7896107267041817853976))) (node (node (node (lf 13490135177) (lf 102260219002908) (lf 13490135177) (lf 13490135177)) (node (lf 1499191) (lf 8043645209526441345082) (lf 1499191) (lf 1499191)) (node (lf 140752589668512) (lf 1130514566271811592) (lf 140752589668512) (lf 140752589668512)) (node (lf 3195211) (lf 693636811892932630) (lf 3195211) (lf 3195211))) (node (node (lf 100065759912082) (lf 1117019159478976540) (lf 100065759912082) (lf 100065759912082)) (node (lf 12953460897) (lf 8412679173491640680512) (lf 12953460897) (lf 12953460897)) (node (lf 15906726117) (lf 1103472079396962336) (lf 15906726117) (lf 15906726117)) (node (lf 117657073008668) (lf 7231979452087373643814) (lf 117657073008668) (lf 117657073008668))) (node (node (lf 2885984291) (lf 819754093865517108) (lf 2885984291) (lf 2885984291)) (node (lf 1053955576127045770) (lf 131948912214092) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2023543) (lf 1130517868430622782) (lf 2023543) (lf 2023543)) (lf 774702703892070424)) (node (node (lf 26941055082509) (lf 7084387493895012302902) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426882121) (lf 8412724221582542372950) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227913) (lf 5903624713299868942348) (lf 3227913) (lf 3227913)) (lf 1080947480969510936))) (node (node (node (lf 13825851530) (lf 1116998268757737500) (lf 13825851530) (lf 13825851530)) (node (lf 1581209) (lf 1026922976333430842) (lf 1581209) (lf 1581209)) (node (lf 1876069) (lf 1130496974353940492) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 1071939182068957206) (lf 3318163) (lf 3318163))) (node (node (lf 10330573015638421454868) (lf 7084387488397454164012) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 55530505183301) (lf 8855491103254022799424) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407411994799) (lf 1103475378200330276) (lf 131407411994799) (lf 131407411994799)) (node (lf 100064886947894) (lf 93465468403754) (lf 100064886947894) (lf 100064886947894))) (node (node (lf 12148121765) (lf 8633941016587685855284) (lf 12148121765) (lf 12148121765)) (node (lf 1712209) (lf 1080987063388209228) (lf 1712209) (lf 1712209)) (node (lf 1117028512710705334) (lf 134703731245130) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 9150395792063801491480)) (node (node (lf 8707709974640019669132) (lf 8412580088802280210486) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6376087627) (lf 1053962168028708954) (lf 6376087627) (lf 6376087627)) (node (lf 3277083) (lf 7453178237092054122508) (lf 3277083) (lf 3277083)) (lf 1008889887871205400)))) (node (node (node (node (lf 1597579) (lf 1116987273641295900) (lf 1597579) (lf 1597579)) (node (lf 132504104607919) (lf 1053942375477051446) (lf 132504104607919) (lf 132504104607919)) (node (lf 696349) (lf 9150639029324633423974) (lf 696349) (lf 696349)) (node (lf 3375413) (lf 7674755338759085572108) (lf 3375413) (lf 3375413))) (node (node (lf 14161191059) (lf 117653516222492) (lf 14161191059) (lf 14161191059)) (node (lf 12953559213) (lf 8634112156672061128762) (lf 12953559213) (lf 12953559213)) (node (lf 16577847527) (lf 137998642249748) (lf 16577847527) (lf 16577847527)) (node (lf 3252619) (lf 747685504979615776) (lf 3252619) (lf 3252619))) (node (node (lf 102264984453258) (lf 1026915279752036396) (lf 102264984453258) (lf 102264984453258)) (node (lf 117661570236610) (lf 1080973869248577608) (lf 117661570236610) (lf 117661570236610)) (node (lf 1085498367919390896) (lf 134701315325990) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 117657073008724) (lf 104460584681534) (lf 117657073008724) (lf 117657073008724))) (node (node (lf 1450151) (lf 963869282075836468) (lf 1450151) (lf 1450151)) (node (lf 14430134467) (lf 1080981565829988436) (lf 14430134467) (lf 14430134467)) (node (lf 1153058959936815292) (lf 7453160220494521352200) (lf 1153058959936815292) (lf 1153058959936815292)) (lf 8633913979596758794264))) (node (node (node (lf 13221568645) (lf 837769590141796380) (lf 13221568645) (lf 13221568645)) (node (lf 12550824099) (lf 8634112154473037873206) (lf 12550824099) (lf 12550824099)) (node (lf 122610177982670) (lf 1103472077786349576) (lf 122610177982670) (lf 122610177982670)) (node (lf 3211583) (lf 765693306419363860) (lf 3211583) (lf 3211583))) (node (node (lf 810731505810817156) (lf 119855223881756) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015844192430) (lf 1008911876090331200) (lf 105015844192430) (lf 105015844192430)) (node (lf 61030076604459) (lf 1130493676758532122) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539327) (lf 7010555471708161441828) (lf 3539327) (lf 3539327))) (node (node (lf 53330676293661) (lf 8855473077860397006892) (lf 53330676293661) (lf 53330676293661)) (node (lf 14027399365) (lf 8855473093253559795784) (lf 14027399365) (lf 14027399365)) (node (lf 2023635) (lf 1103496269726875696) (lf 2023635) (lf 2023635)) (lf 83568521084952)) (node (node (lf 129205167038635) (lf 8486529193584326639668) (lf 129205167038635) (lf 129205167038635)) (node (lf 12618104419557713788950) (lf 1117018059967332436) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3285391) (lf 882780299661443080) (lf 3285391) (lf 3285391)) (lf 9150485864056349065240))) (node (node (node (lf 1400971) (lf 1035930175722176540) (lf 1400971) (lf 1400971)) (node (lf 12282388631) (lf 8855301948771138011194) (lf 12282388631) (lf 12282388631)) (node (lf 6913040483) (lf 1103503963624030216) (lf 6913040483) (lf 6913040483)) (node (lf 3391829) (lf 7453232285785140805654) (lf 3391829) (lf 3391829))) (node (node (lf 117659959222418) (lf 131949851967516) (lf 117659959222418) (lf 117659959222418)) (node (lf 5570601027) (lf 981890280339488832) (lf 5570601027) (lf 5570601027)) (node (lf 15906676909) (lf 1103478676466827296) (lf 15906676909) (lf 15906676909)) (node (lf 126453166161948) (lf 909818390100131878) (lf 126453166161948) (lf 126453166161948))) (node (node (lf 12013887651) (lf 9150404814656219037748) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921869) (lf 1008923970718318668) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147447) (lf 134702925938750) (lf 8121147447) (lf 8121147447)) (lf 8264916047727113371672)) (node (node (lf 95119232770189) (lf 8043618185729653817398) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769429) (lf 9150611998930776129622) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277077) (lf 6493920523659648335884) (lf 3277077) (lf 3277077)) (lf 8265105198911463276568))) (node (node (node (lf 663565) (lf 963880277192015900) (lf 663565) (lf 663565)) (node (lf 1116998272919437464) (lf 102263037788218) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 13134550210374361710628) (lf 1103489670241091596) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3391845) (lf 7453223280784909303834) (lf 3391845) (lf 3391845))) (node (node (lf 10268893333) (lf 837764097147093036) (lf 10268893333) (lf 10268893333)) (node (lf 125907571876035) (lf 1080969472141819968) (lf 125907571876035) (lf 125907571876035)) (node (lf 1080995317645164718) (lf 1130507971080994852) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 900822189384204346) (lf 909823887658270768) (lf 900822189384204346) (lf 900822189384204346))) (node (node (lf 15369281669) (lf 900818887158333492) (lf 15369281669) (lf 15369281669)) (node (lf 132506252353743) (lf 1080989262411497548) (lf 132506252353743) (lf 132506252353743)) (node (lf 206716307161192) (lf 1130525566220091472) (lf 206716307161192) (lf 206716307161192)) (lf 7379517368183718068248)) (node (node (lf 12819243183) (lf 864791192469504054) (lf 12819243183) (lf 12819243183)) (node (lf 6107521051) (lf 8855464099248444571744) (lf 6107521051) (lf 6107521051)) (node (lf 3244321) (lf 720652912099065868) (lf 3244321) (lf 3244321)) (lf 1026904286380720152)))) (node (node (node (node (lf 873787397950750852) (lf 864790088797028380) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1080969475564880044) (lf 9150548930943806783542) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 69825498701915) (lf 1117019159881777254) (lf 69825498701915) (lf 69825498701915)) (node (lf 3506485) (lf 76972793987084) (lf 3506485) (lf 3506485))) (node (node (lf 14161240211) (lf 126450682986524) (lf 14161240211) (lf 14161240211)) (node (lf 35738356244535) (lf 8855491099955487916090) (lf 35738356244535) (lf 35738356244535)) (node (lf 62129454243941) (lf 1130496975025029142) (lf 62129454243941) (lf 62129454243941)) (node (lf 3449251) (lf 792721501253402656) (lf 3449251) (lf 3449251))) (node (node (lf 18143888236565) (lf 8486466138791496826924) (lf 18143888236565) (lf 18143888236565)) (node (lf 126458200178882) (lf 8412679177889687191624) (lf 126458200178882) (lf 126458200178882)) (node (lf 974947) (lf 1130500274902138922) (lf 974947) (lf 974947)) (node (lf 136348770959444) (lf 999906875724726340) (lf 136348770959444) (lf 136348770959444))) (node (node (lf 11879620745) (lf 1035926877187506228) (lf 11879620745) (lf 11879620745)) (node (lf 48933972369429) (lf 1026940568519524436) (lf 48933972369429) (lf 48933972369429)) (node (lf 1720444884563509310) (lf 7453205256490795139080) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 864774696976515096))) (node (node (node (lf 11074183301) (lf 1008906378532012060) (lf 11074183301) (lf 11074183301)) (node (lf 29140480991253) (lf 8855491097756464660534) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332689952801) (lf 1130496974085505032) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375425) (lf 7453340371076686266388) (lf 3375425) (lf 3375425))) (node (node (lf 47832447000599) (lf 1117015860944044060) (lf 47832447000599) (lf 47832447000599)) (node (lf 175926223028256) (lf 963875879145603136) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407411962059) (lf 1130507970409906202) (lf 131407411962059) (lf 131407411962059)) (node (lf 94567328481308) (lf 855774095059959844) (lf 94567328481308) (lf 94567328481308))) (node (node (lf 123708011454617) (lf 9150638997438796218412) (lf 123708011454617) (lf 123708011454617)) (node (lf 114362699776136) (lf 1080973870188331080) (lf 114362699776136) (lf 114362699776136)) (node (lf 2056371) (lf 1130525564072607792) (lf 2056371) (lf 2056371)) (lf 1026904284635299864)) (node (node (lf 8633859947400709554314) (lf 8855473082258443518004) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1108007568553951382) (lf 1117019159478976596) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3416479) (lf 8191264170624869285896) (lf 3416479) (lf 3416479)) (lf 1035911484024651800))) (node (node (node (lf 42334217805837) (lf 105558217064476) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653868811560468630) (lf 102260219150394) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15772459235) (lf 1130534357481406472) (lf 15772459235) (lf 15772459235)) (node (lf 3408215) (lf 7453277321781414592534) (lf 3408215) (lf 3408215))) (node (node (lf 48929945346069) (lf 9150395803058917769260) (lf 48929945346069) (lf 48929945346069)) (node (lf 15235326147) (lf 8634103152771341254720) (lf 15235326147) (lf 15235326147)) (node (lf 69826572574823) (lf 1130511269347491872) (lf 69826572574823) (lf 69826572574823)) (node (lf 1053936880133685292) (lf 792726998811541546) (lf 1053936880133685292) (lf 1053936880133685292))) (node (node (lf 29140078338053) (lf 8412553066105004310580) (lf 29140078338053) (lf 29140078338053)) (node (lf 14966989007) (lf 117656200593484) (lf 14966989007) (lf 14966989007)) (node (lf 7986798679) (lf 1103492972534120516) (lf 7986798679) (lf 7986798679)) (lf 6715425574329711493144)) (node (node (lf 103915728511117) (lf 8633913996089433210934) (lf 103915728511117) (lf 103915728511117)) (node (lf 66526426865689) (lf 9150666042126304673878) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277079) (lf 7674512144379207122956) (lf 3277079) (lf 3277079)) (lf 8855401009271242670104))) (node (node (node (lf 401441) (lf 1117002666804314140) (lf 401441) (lf 401441)) (node (lf 1414164371814629402) (lf 8265123232001670463546) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1099008066820260004) (lf 134699570495500) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3342697) (lf 765696604954247194) (lf 3342697) (lf 3342697))) (node (node (lf 88520954912905) (lf 8633941012189639344172) (lf 88520954912905) (lf 88520954912905)) (node (lf 1026930679425286276) (lf 1008916274136842312) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129856716849) (lf 137999715991588) (lf 62129856716849) (lf 62129856716849)) (node (lf 1053944576715079738) (lf 999895880608448560) (lf 1053944576715079738) (lf 1053944576715079738))) (node (node (lf 161631833481250) (lf 8486403092794760036404) (lf 161631833481250) (lf 161631833481250)) (node (lf 131956429430990) (lf 1117019159478976588) (lf 131956429430990) (lf 131956429430990)) (node (lf 2056427) (lf 16442523736) (lf 2056427) (lf 2056427)) (lf 8264961083723387158552)) (node (node (lf 16040452267) (lf 900819989488533558) (lf 16040452267) (lf 16040452267)) (node (lf 1126021967331868874) (lf 1035951068054077536) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3211559) (lf 7453232280287582666764) (lf 3211559) (lf 3211559)) (lf 8855491081263790243864))))) (node (node (node (node (node (lf 1161964990027153412) (lf 819749693805658140) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 4362477613) (lf 1116992771199696950) (lf 4362477613) (lf 4362477613)) (node (lf 745557) (lf 1035953267077333092) (lf 745557) (lf 745557)) (node (lf 3162411) (lf 7453277316283856453644) (lf 3162411) (lf 3162411))) (node (node (lf 1812111379) (lf 123151745384476) (lf 1812111379) (lf 1812111379)) (node (lf 9224227824150620029082) (lf 8412724206189379584058) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 61029942616103) (lf 1103473178103300116) (lf 61029942616103) (lf 61029942616103)) (node (lf 3441009) (lf 855768597501820954) (lf 3441009) (lf 3441009))) (node (node (lf 1269787) (lf 900814491930394668) (lf 1269787) (lf 1269787)) (node (lf 14430052547) (lf 109959619117128) (lf 14430052547) (lf 14430052547)) (node (lf 1657386792259289136) (lf 1103486373450989606) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 1080969473014235200) (lf 882809987549134910) (lf 1080969473014235200) (lf 1080969473014235200))) (node (node (lf 12282355879) (lf 981883680853688372) (lf 12282355879) (lf 12282355879)) (node (lf 5704933443) (lf 131949851967564) (lf 5704933443) (lf 5704933443)) (node (lf 2056381) (lf 5460866824533992112136) (lf 2056381) (lf 2056381)) (lf 9150404799263056248856))) (node (node (node (lf 1409392645) (lf 981883680853491740) (lf 1409392645) (lf 1409392645)) (node (lf 3959873587) (lf 8412724203990356328502) (lf 3959873587) (lf 3959873587)) (node (lf 1576329145188302934) (lf 1130480481410842632) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 3473719) (lf 7453178241490100633620) (lf 3473719) (lf 3473719))) (node (node (lf 46731190542357) (lf 981902372551442460) (lf 46731190542357) (lf 46731190542357)) (node (lf 1432213954964701238) (lf 7896107289032050409536) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 66527500755017) (lf 1130517865746268182) (lf 66527500755017) (lf 66527500755017)) (node (lf 3219847) (lf 909815091565248544) (lf 3219847) (lf 3219847))) (node (node (lf 1946378253) (lf 981879285223211052) (lf 1946378253) (lf 1946378253)) (node (lf 57730333745221) (lf 981894678385999944) (lf 57730333745221) (lf 57730333745221)) (node (lf 2023669) (lf 134701583761450) (lf 2023669) (lf 2023669)) (node (lf 774702701744455704) (lf 1071967769371279434) (lf 774702701744455704) (lf 774702701744455704))) (node (node (lf 58827831877675) (lf 8412679166894570913844) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933972254741) (lf 1026943867054456916) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248952513) (lf 765686709349597192) (lf 17248952513) (lf 17248952513)) (lf 864774699795087384))) (node (node (node (lf 1188989885655097348) (lf 100064014286876) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 12685058197) (lf 864793388137316410) (lf 12685058197) (lf 12685058197)) (node (lf 141302345375905) (lf 1103489669972656136) (lf 141302345375905) (lf 141302345375905)) (node (lf 3547567) (lf 1071938082557329428) (lf 3547567) (lf 3547567))) (node (node (lf 118207768879251) (lf 1117018059967332380) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115691323553) (lf 1080969471202066496) (lf 106115691323553) (lf 106115691323553)) (node (lf 9224435015574619766954) (lf 134700510019610) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 109960491499548) (lf 7453250308979743342630) (lf 109960491499548) (lf 109960491499548))) (node (node (lf 123158188531864) (lf 6863008549512073887796) (lf 123158188531864) (lf 123158188531864)) (node (lf 129207314800843) (lf 125351037141068) (lf 129207314800843) (lf 129207314800843)) (node (lf 2040053) (lf 1103489673596534846) (lf 2040053) (lf 2040053)) (lf 83571339657240)) (node (node (lf 26941055131685) (lf 1053941277307781172) (lf 26941055131685) (lf 26941055131685)) (node (lf 53332287348809) (lf 1117024657037197396) (lf 53332287348809) (lf 53332287348809)) (node (lf 3383707) (lf 1071931485487562760) (lf 3383707) (lf 3383707)) (lf 1026904284635758616))) (node (node (node (lf 1433739) (lf 1026926274868150300) (lf 1433739) (lf 1433739)) (node (lf 1581237) (lf 102263037722682) (lf 1581237) (lf 1581237)) (node (lf 15504007331) (lf 1103472078054785036) (lf 15504007331) (lf 15504007331)) (node (lf 3211615) (lf 7674755344256643710998) (lf 3211615) (lf 3211615))) (node (node (lf 48930482233365) (lf 8855256905078282829868) (lf 48930482233365) (lf 48930482233365)) (node (lf 1613893) (lf 8855473088855513284672) (lf 1613893) (lf 1613893)) (node (lf 132507192058063) (lf 134700912672800) (lf 132507192058063) (lf 132507192058063)) (node (lf 1116991672963498036) (lf 7674755355251759988778) (lf 1116991672963498036) (lf 1116991672963498036))) (node (node (lf 12148056227) (lf 864790089602433076) (lf 12148056227) (lf 12148056227)) (node (lf 1827023) (lf 119855223881804) (lf 1827023) (lf 1827023)) (node (lf 16577781975) (lf 1103512763743715396) (lf 16577781975) (lf 16577781975)) (lf 8412526029114077249560)) (node (node (lf 8707709976289488486564) (lf 864791189650931766) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 103971162662587912732344344) (lf 8855473103149164445786) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3162395) (lf 7453160222693544607756) (lf 3162395) (lf 3162395)) (lf 8412724187497681911832)))) (node (node (node (node (lf 1597573) (lf 94563637493788) (lf 1597573) (lf 1597573)) (node (lf 11879702701) (lf 1008906378532257846) (lf 11879702701) (lf 11879702701)) (node (lf 794701) (lf 1080989263351119972) (lf 794701) (lf 794701)) (node (lf 3309867) (lf 855760900920426508) (lf 3309867) (lf 3309867))) (node (node (lf 10134659219) (lf 131948912148508) (lf 10134659219) (lf 10134659219)) (node (lf 12953559227) (lf 8855464078357723643962) (lf 12953559227) (lf 12953559227)) (node (lf 13208400238713586335782) (lf 1103496267847827476) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3359091) (lf 7453223284083444187168) (lf 3359091) (lf 3359091))) (node (node (lf 1270064576834273307) (lf 94566456328236) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 15503909065) (lf 1026930672914825288) (lf 15503909065) (lf 15503909065)) (node (lf 141303419117745) (lf 1130517866820010022) (lf 141303419117745) (lf 141303419117745)) (node (lf 9328820300) (lf 936853182003937342) (lf 9328820300) (lf 9328820300))) (node (node (lf 11879637157) (lf 1053941275965358132) (lf 11879637157) (lf 11879637157)) (node (lf 6107586627) (lf 1026938369496236116) (lf 6107586627) (lf 6107586627)) (node (lf 2007277) (lf 7453151213295266594824) (lf 2007277) (lf 2007277)) (lf 837753099212242968))) (node (node (node (lf 9463472261) (lf 1080962874132037660) (lf 9463472261) (lf 9463472261)) (node (lf 12550856883) (lf 8634103147273783115830) (lf 12550856883) (lf 12550856883)) (node (lf 1008928926708973774) (lf 1130488177992351752) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3440955) (lf 720657310145576980) (lf 3440955) (lf 3440955))) (node (node (lf 83418980732527781374738436) (lf 1117010363385823260) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105565935583414) (lf 900825487046672448) (lf 105565935583414) (lf 105565935583414)) (node (lf 66528037642313) (lf 1130534358420930582) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408255) (lf 7453232293481722200100) (lf 3408255) (lf 3408255))) (node (node (lf 1318945) (lf 9150611975841031946284) (lf 1318945) (lf 1318945)) (node (lf 48933703852041) (lf 8855464086054305038408) (lf 48933703852041) (lf 48933703852041)) (node (lf 2007219) (lf 1103489672657010736) (lf 2007219) (lf 2007219)) (lf 864774695634042904)) (node (node (lf 1342130966965346338) (lf 981883683269722164) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 52232775720983) (lf 123153758814292) (lf 52232775720983) (lf 52232775720983)) (node (lf 3219847) (lf 7453340364479616499720) (lf 3219847) (lf 3219847)) (lf 8265042148516679974936))) (node (node (node (lf 109961364447364) (lf 981886979388424220) (lf 109961364447364) (lf 109961364447364)) (node (lf 34638307581975) (lf 8412580091001303466042) (lf 34638307581975) (lf 34638307581975)) (node (lf 1153045214564843680) (lf 1103496267042521096) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3244363) (lf 7453205264187376533526) (lf 3244363) (lf 3244363))) (node (node (lf 117657945956498) (lf 126452293746716) (lf 117657945956498) (lf 117657945956498)) (node (lf 9445602264933595480224) (lf 9150548936441364922432) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15906726061) (lf 1130493677161185312) (lf 15906726061) (lf 15906726061)) (node (lf 119856096296988) (lf 7453340380972290916390) (lf 119856096296988) (lf 119856096296988))) (node (node (lf 2886000675) (lf 8043600170231632674868) (lf 2886000675) (lf 2886000675)) (node (lf 1053962173398212746) (lf 136347495596108) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 8523817079) (lf 134702925807678) (lf 8523817079) (lf 8523817079)) (lf 774702704428941336)) (node (node (lf 1351106279510458404) (lf 837769591349788726) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48934106505241) (lf 8855446079352376918102) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260681) (lf 6051198665889813790732) (lf 3260681) (lf 3260681)) (lf 1116976278525345816))) (node (node (node (lf 106505) (lf 105561572507676) (lf 106505) (lf 106505)) (node (lf 2040001) (lf 1035930175722389562) (lf 2040001) (lf 2040001)) (node (lf 57731139018789) (lf 1103478675124649996) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342687) (lf 7010483408616565243930) (lf 3342687) (lf 3342687))) (node (node (lf 10330573015638421454856) (lf 837764093791649836) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 55531042054213) (lf 9150639008433912496192) (lf 55531042054213) (lf 55531042054213)) (node (lf 1080995317913796814) (lf 1130496975964553252) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 981884783653765174) (lf 7453340386469849055280) (lf 981884783653765174) (lf 981884783653765174))) (node (node (lf 15369347237) (lf 8855301945472603127860) (lf 15369347237) (lf 15369347237)) (node (lf 62127843418185) (lf 1117015860944044108) (lf 62127843418185) (lf 62127843418185)) (node (lf 2039929) (lf 138002266128458) (lf 2039929) (lf 2039929)) (lf 810731504266543128)) (node (node (lf 8707709976289488437388) (lf 8486367065097252634678) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6376087579) (lf 1080983765792981082) (lf 6376087579) (lf 6376087579)) (node (lf 3293467) (lf 693631314334793740) (lf 3293467) (lf 3293467)) (lf 8486529178191163850776)))) (node (node (node (node (lf 1335443) (lf 94566456066076) (lf 1335443) (lf 1335443)) (node (lf 12953460909) (lf 1080963973643927606) (lf 12953460909) (lf 12953460909)) (node (lf 630813) (lf 1053968765098475622) (lf 630813) (lf 630813)) (node (lf 3391797) (lf 909804096448970764) (lf 3391797) (lf 3391797))) (node (node (lf 10403111059) (lf 119852807913500) (lf 10403111059) (lf 10403111059)) (node (lf 12685058221) (lf 8855473085556978401338) (lf 12685058221) (lf 12685058221)) (node (lf 16040911015) (lf 1103512760522489876) (lf 16040911015) (lf 16040911015)) (node (lf 3375481) (lf 7453250305681208459296) (lf 3375481) (lf 3375481))) (node (node (lf 119857170497674) (lf 1116987273641623596) (lf 119857170497674) (lf 119857170497674)) (node (lf 126457663258818) (lf 1117002666804412488) (lf 126457663258818) (lf 126457663258818)) (node (lf 9445818464107209818288) (lf 137999850209318) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 119856096297044) (lf 1071961172301512766) (lf 119856096297044) (lf 119856096297044))) (node (node (lf 11879637129) (lf 981883680853753908) (lf 11879637129) (lf 11879637129)) (node (lf 14430134419) (lf 1117010363385823316) (lf 14430134419) (lf 14430134419)) (node (lf 69826438225983) (lf 675614716802023432) (lf 69826438225983) (lf 69826438225983)) (lf 9150422813661565763608))) (node (node (node (lf 10000375941) (lf 864791188308672540) (lf 10000375941) (lf 10000375941)) (node (lf 12550824083) (lf 8855473083357955145782) (lf 12550824083) (lf 12550824083)) (node (lf 1843297) (lf 1130493675550572552) (lf 1843297) (lf 1843297)) (node (lf 3244351) (lf 7453277320681902964756) (lf 3244351) (lf 3244351))) (node (node (lf 98966046916740) (lf 1026943867054456860) (lf 98966046916740) (lf 98966046916740)) (node (lf 1581121) (lf 1035933474257207360) (lf 1581121) (lf 1581121)) (node (lf 1630363545429098570) (lf 1130494776270176282) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 83572212072472) (lf 792723700276658212) (lf 83572212072472) (lf 83572212072472))) (node (node (lf 4362346521) (lf 9150620983040286703660) (lf 4362346521) (lf 4362346521)) (node (lf 13490495625) (lf 9150620998433449492552) (lf 13490495625) (lf 13490495625)) (node (lf 2023603) (lf 1130517867491098672) (lf 2023603) (lf 2023603)) (lf 963853888912588824)) (node (node (lf 129205167055019) (lf 8855464075059188760628) (lf 129205167055019) (lf 129205167055019)) (node (lf 12618104422856315822102) (lf 125352782102612) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 3293443) (lf 882780300735184904) (lf 3293443) (lf 3293443)) (lf 900803496814116888))) (node (node (node (lf 1663115) (lf 1080966172666970140) (lf 1663115) (lf 1663115)) (node (lf 12819292327) (lf 9150449853951027707962) (lf 12819292327) (lf 12819292327)) (node (lf 7181475939) (lf 1130525561388253192) (lf 7181475939) (lf 7181475939)) (node (lf 3490133) (lf 747680007421476886) (lf 3490133) (lf 3490133))) (node (node (lf 1253401) (lf 136347898544156) (lf 1253401) (lf 1253401)) (node (lf 1614019) (lf 8412724209487914467392) (lf 1614019) (lf 1614019)) (node (lf 1957999) (lf 1130500274231050272) (lf 1957999) (lf 1957999)) (node (lf 131950724382748) (lf 909818391173873702) (lf 131950724382748) (lf 131950724382748))) (node (node (lf 15235113123) (lf 7084387492795500675124) (lf 15235113123) (lf 15235113123)) (node (lf 5436448837) (lf 1026938369496236108) (lf 5436448837) (lf 5436448837)) (node (lf 8523800679) (lf 138001460822078) (lf 8523800679) (lf 8523800679)) (lf 8412490000317058220056)) (node (node (lf 103915460059277) (lf 8264979114614571089974) (lf 103915460059277) (lf 103915460059277)) (node (lf 53332287332377) (lf 1026938371241181270) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162391) (lf 7010429357724455305228) (lf 3162391) (lf 3162391)) (lf 8412679151501408124952))) (node (node (node (lf 270345) (lf 1026930672914726940) (lf 270345) (lf 270345)) (node (lf 1531963) (lf 8855401027962940342330) (lf 1531963) (lf 1531963)) (node (lf 1603336999258325028) (lf 1130514566540247052) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457381) (lf 7453232287984164061210) (lf 3457381) (lf 3457381))) (node (node (lf 88520954929289) (lf 864785691555921964) (lf 88520954929289) (lf 88520954929289)) (node (lf 125907571875973) (lf 1116998269160849472) (lf 125907571875973) (lf 125907571875973)) (node (lf 1076488969238724782) (lf 1103496268921569316) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 102263910137914) (lf 909823888732012592) (lf 102263910137914) (lf 102263910137914))) (node (node (lf 8412526040113556504708) (lf 7896107282434980642868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 132506252353737) (lf 1117018059967332428) (lf 132506252353737) (lf 132506252353737)) (node (lf 206716307161176) (lf 134704133898320) (lf 206716307161176) (lf 206716307161176)) (lf 819738700165857304)) (node (node (lf 16040468655) (lf 900819986669961270) (lf 16040468655) (lf 16040468655)) (node (lf 52232909905947) (lf 9150612004428334268512) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195173) (lf 7010501415318493364236) (lf 3195173) (lf 3195173)) (lf 8855473066865280729112)))) (node (node (node (node (lf 1089541) (lf 900818886352863260) (lf 1089541) (lf 1089541)) (node (lf 1466419) (lf 963870384271835190) (lf 1466419) (lf 1466419)) (node (lf 69825498701911) (lf 9150666053121420951658) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522869) (lf 5903633724897170210836) (lf 3522869) (lf 3522869))) (node (node (lf 7748434236364146507923) (lf 128649974677532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956091) (lf 9150639005135377612858) (lf 69823350956091) (lf 69823350956091)) (node (lf 66527500755045) (lf 1103478675795738646) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473785) (lf 7453340377673756033056) (lf 3473785) (lf 3473785))) (node (node (lf 18143888236557) (lf 8855401020266358947884) (lf 18143888236557) (lf 18143888236557)) (node (lf 1646665) (lf 8634040106774604464200) (lf 1646665) (lf 1646665)) (node (lf 974899) (lf 1130507971483648042) (lf 974899) (lf 974899)) (node (lf 1008926172627337306) (lf 107759119564868) (lf 1008926172627337306) (lf 1008926172627337306))) (node (node (lf 1351817) (lf 1053941275965423668) (lf 1351817) (lf 1351817)) (node (lf 5704933445) (lf 1035947767908483156) (lf 5704933445) (lf 5704933445)) (node (lf 1720444884026638398) (lf 720650713075810312) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 7896071238244798824472))) (node (node (node (lf 13221666949) (lf 1026920777309929500) (lf 13221666949) (lf 13221666949)) (node (lf 169328347856932) (lf 9150639002936354357302) (lf 169328347856932) (lf 169328347856932)) (node (lf 6510288977) (lf 1103478674856214536) (lf 6510288977) (lf 6510288977)) (node (lf 3408193) (lf 855765298966937620) (lf 3408193) (lf 3408193))) (node (node (lf 1252030384833749010) (lf 123153758814236) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 1441187619047604256) (lf 981890277923520576) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 131407411765419) (lf 1103489671180615706) (lf 131407411765419) (lf 131407411765419)) (node (lf 98965375057948) (lf 7674755351953225105444) (lf 98965375057948) (lf 98965375057948))) (node (node (lf 12886220952) (lf 1053936879261270060) (lf 12886220952) (lf 12886220952)) (node (lf 1663051) (lf 1117002667207360584) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 134701986414640) (lf 1859795) (lf 1859795)) (lf 1035911484024258584)) (node (node (lf 8633913991695816810634) (lf 9150620987438333214772) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 53332287348821) (lf 126452293746772) (lf 53332287348821) (lf 53332287348821)) (node (lf 3449251) (lf 936823495189987336) (lf 3449251) (lf 3449251)) (lf 83571340050456))) (node (node (node (lf 94567463469188) (lf 105558753935388) (lf 94567463469188) (lf 94567463469188)) (node (lf 1499317) (lf 963872580610654266) (lf 1499317) (lf 1499317)) (node (lf 15369789635) (lf 1103466580496564236) (lf 15369789635) (lf 15369789635)) (node (lf 3424599) (lf 792716003695263766) (lf 3424599) (lf 3424599))) (node (node (lf 18143619768329) (lf 6863008545114027376684) (lf 18143619768329) (lf 18143619768329)) (node (lf 1663171) (lf 8855464081656258527296) (lf 1663171) (lf 1663171)) (node (lf 69826438324327) (lf 1130514567882424352) (lf 69826438324327) (lf 69826438324327)) (node (lf 837768496066019380) (lf 7231979454286396899370) (lf 837768496066019380) (lf 837768496066019380))) (node (node (lf 55528894341157) (lf 8633913994989921583156) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040730831) (lf 1008926169741606988) (lf 16040730831) (lf 16040730831)) (node (lf 7986798647) (lf 1130514570298343492) (lf 7986798647) (lf 7986798647)) (lf 6862999526919656341528)) (node (node (lf 130304007577741) (lf 8855274924974350483510) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526963769417) (lf 1080981566769725526) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293463) (lf 666609716570521612) (lf 3293463) (lf 3293463)) (lf 9150548914451132366872))) (node (node (node (lf 663585) (lf 109959619084316) (lf 663585) (lf 663585)) (node (lf 1414162721943142426) (lf 8412697184591615311930) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1099004218327990436) (lf 1130534357749841932) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391851) (lf 7453277323980437848090) (lf 3391851) (lf 3391851))) (node (node (lf 10805780629) (lf 8855301941074556616748) (lf 10805780629) (lf 10805780629)) (node (lf 1026930679425286276) (lf 1026930672914759752) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454063665) (lf 1103512761596231716) (lf 62129454063665) (lf 62129454063665)) (node (lf 1116994971498381370) (lf 96764003287088) (lf 1116994971498381370) (lf 1116994971498381370))) (node (node (lf 161635054706722) (lf 8855337974269622157364) (lf 161635054706722) (lf 161635054706722)) (node (lf 1080987069898670280) (lf 126452293746764) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2056411) (lf 134706147213400) (lf 2056411) (lf 2056411)) (lf 8412535036313332006936)) (node (node (lf 12819226791) (lf 100061195894838) (lf 12819226791) (lf 12819226791)) (node (lf 1126021967331868826) (lf 9150666047623862812768) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3227943) (lf 7010528436916257636364) (lf 3227943) (lf 3227943)) (lf 1053925884144992280))))))
set_option maxRecDepth 524288 in
private def p24422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28d60e38c6881fb00c407e49c38afa290451e84dd146916f63a982570552403468184b50b020a6c8078cd1058a0abc132825f0b79185e7d185748b7b16142c185810afa14e429885290a26126c68b84fb18262a7460f89c315ce127c11182bd181218fc23e85bd02b2185c11f500f80fa0aa2806c1fb1a0201f4668500b8afa15fc7ba5009849a3efa803c57f00fa02046688f4f1a1d171e2e386ab0b393f1e7e78d748ce714947e38672a00b01e40398c3d1fa231b2801c14f1fee40060d585fd1fff1a9c3044be589362f927fec02f1fa93fbe2c0857d1fde304a49cc07918990d3e02b834e926715f4499893909b624d27fdc5810afa2a6c26d8a949ff3015c1ac834e8b6b0d642da4ff7829e05fa154c2570ea60aa408d8f4d197634747e78d3d1a0a14ec2bf857d0a7214c47ba8d33093612d41fc8be4923b071403145b580a215fc2be834e8553095c6828ca11e9a34740a782a9188201dc66b8fc1123a32ec0be808b0c0216d42ee80bf1feb035c7f9c2c5027d0aa61548f4d1fe300bc02885870b0a3f0e0cf8fc29fdf069c54b4fc383ce018a6bcc5811af13d362c081fb1af124762c0824d1f8514ee2438d4085530aa42c082af18e201c41628cd68553095c3a985390a62126c7f78d371a0a3f647e28d1d18e215fc29d853100e201bc66b8c411e9e0aa469e8ca1033e33cc6a081cb090e34ec1de83af12390aa6638806f18820d6c7b582a900da00547a64fef80ea31c208dc05302353f3e1b3857f077610d26bccfcf0561250e27e84fb1af124d62be89351276137c4a14fed80ae3fae1ac806c95eb1a542ed4ae78afa2bd457684df15cd3fa6040807918a1095e0ff858104ae0ad27dbc0511f6d175e35285d69fcf1a0c2f64fe58b0215f40a981c29fb70cd417e47538ea63f6c6a281f50b02085c1584fdb9fb61d4c2c38585040a079c0fd807d1a0233aa7edcfdb1fc700e47f0c05100c117ee35285fa9fbf07d42c082c305613f7635385e89fb71d4c7ec81f50b020ac43a982c31fb3161c2c285810afa07ac0f7805503f605440e14fc98b0207d416382b08ea73f246808ceb0ea635140d0807718b934062c082c505611d4e7e28d290ea6071c68081c918fe3f5e01c805f80a2017a7e4c7531f8a34a403381f51a8a071c0e48d0118fe3ee601c805e9f63023c066492782fa24962ee86830c01174e35385d28ea716047e482af04b215fc7dc89271f9216041578fc51a520a6c6578fb104ca098c2ac89250ea6166c79d8bce9fab0ce40274fc98b023f247e74fd386b601b27e4c1f51a8a01f41628cea9f8f1ab43474fc58b0215f402a8fc49f733f1c2bf8fb91b063f4c7ea82c719d63f24036835d00fe35ea7e4cceb00a2014c63f8ccb023e1af27dccfc71f723f247ea82c719d601c403f8c7f1af6014408d806d19960d641fc8d709fab3514039807918fe31747e8c0511f9b00bc0314fc98afe15f4033806b02363f227e3cfc71f7316042bf8caf1f72360c7e882b100d607ec21a8d29075a3ec67e6808301163ec27e8cfb91b0615fc7e88fd383ea351403e808119d63d3c6bd4fd18b023f3a7dccfb907f23f046654fcf84c20ad27e6c581055e0ac412681ff018a34647e5c5df029e05f42dcc5b90c053ee62c0857f1ae2015c1f78fb89f93332c1fc834f1ae119fe354867e9f8f160412c82ae823716042bf811a9f8b07ec0df4fc3858a0aba7e0c5810afe046602981189f7f053c0be4fbd8b023eee2bf81188237025c08d4fb98232332a7dbc03700bd1a267ba8d708b8317043444fb58a9e166c79d85729f6714e4298818b09353ec66658faf8b0215fc7d6c05302353cfe2a78f3e9f570d9c22446298b02080c15845c58b8a18a27c4cf890c553ea67ca8f9d9f3a1aaa7d3c54f0b393e167c2862a9f4b15dc7d1c2411f431a647cfc6a90c2d16fe34d85bf0c820aea7cec5c70d2e15da7cdc5470b4215ea7ccc54f0aed3e5e2e3863c9f2b156c2ce4f938b8e18f415e4f91857a094c7c7c63d0c431ab43104f8d826a0af230cc619057a16fc3204f8b8d563e2635686149f0f08841204693817a094a2f2c6930a49170e2e185e49f0b1ab434b4f838a8e15ea7c0c5bf0c4a094a32dc6ad0cb508d62c08287051208d40de4f7f8d3a186210ac21500d93df6106813705813dee2cc85010d561ab43424f798ab60a841284f7787760ee404f4f5985be3d627bac05706c20b7c1a84b7396e62e165c2849d09522df25c2cb85093e2dea5b9cb7716ea128c5b9428b8b020a4c1454f738b020a2a7b8c2950b2903f607e804e9edf1a0c2ee46f980aa0a2c37c4f6d86c20c527b5c0f7027d3da6288851b1ecf07dc7b2c36b00d93d8e299853f077910be1ae842e9ec303dc0a04f5f87d23d3c7ab4f5d92020a4c52b4aa18afa16045504f5b83ee13d27acc05706c20d2a223c4470b29110e22185949eaf31341fc8c569eab0ef42b38f529e97015c16c8f4a9ea70d6c19a8f5185ae0c5a7a7c44506ba10c27a6c35b06720c5a19dc33b009d3d2e1ac834a9e930d6c19c83149e8f054c0dd4f458aea11cc7a1c6990ceb1aa433a4f4186e201b279fc5751e7b166c79dc6971e731ab43554bcf8aa60f442bb4bab9e722eac1e18bce9e730f241ea8b949e6f15542bb4f358aee147c11f4f338412141a798c227053a09ea797c15303f206320e7c209039d) (q (ReplayFast.packedGroup 6 0x15f40fc81fd196e332c49f89c70ffe29041278c99019a023c5468c80927f15fc610492b8afa1604510427f91fa046c65d8953197a1c9429e85310afa09340c38cb704ba098412f8263127e06940fe8ccb04fe32cc15c8af10b2e24aa13fcccb197615fc2be8c1304fe2bc4610c597198a3d3c0408cc29827332c65d857f0b0616142be85811542165c6628f4f1986145c572c4fd153909fe2be829f138e1ffc111827f0c561ab430a8241151b02a45e2493f9972053c49ed0011f7d23f64a9811b0e4a23f449e8cb691fb32f436e857d0b023f945728a8d11e624fc14f826111f92a362c3858515192b9665e85870b0a257c546c19103cd288651e8a5292bf15f42c08ae511e524f6392811b0dba254c2c38583127a0b3c130826f04da257a36ec5870b0a15f402a805103d61b724afc11b1976254c65e857f0afa257c5208a21010201b46618d5f1e9e332c2cb8cc492bf257c08d8953197a1c942c385850afa1604151824f127e308c64c80cd002e070c65c81e7200605bc664849f1815257e08d8953197a1c942c385850afa160447989dd153e093c64c80cd002e070c65c81e7200605bc664849f151924f64a98cbd0afa160449e8cb318262a8452982a112be2772609c93d1966254c65e8a3d12bf098c09f493d823601f465d492b9f9e331208dc72502360b0c392811b1fde304a08dc95f0afa046c65e893d0432085c51e892b053e308429485390b0a15f40cd8265199211f461184a9181524ae08d892b199124f608d8cbd12be15f449f829f054623f413088e48237257c29e85310afa046c0ca825d127a28f410b8ae5927e0a8c4724a3d8afa28f414e82a315e128f62be8a41053e27c249ec5390a52066c2c2847d023614f4298819504ba160c2be8d57125624f44728a2f043228f42548f83147d24f64af8205044e24ec13e492b8afa14e4294819b0b0a11f449581950a6223f456e8219041e2bb424e8cb515c924ee15d8f970c5524ae10b826f043624ec49584a91279257e2be858111e6086410b820f153a294c609895f023616042be8a9d154214a429e85390a6216140ca819b04ba11f44ee8a8d0542355c24e8a95196b126c1b484f292bf2a8429485390b0a15f42c08cbd054227740cd8265199211f454f84a915191c964a98faf0e4a2a8429485390b0a15f42c08fbb197a066c65a847d151a057c4af826704be294c805c2a113b93ebe7e08fae9f7715f42c086fd1f7540167d0823e9f5f32ec392857d0b021bf40e28faf196a071c0e68cb918c2070400680629f5f32ec6bcc19f00f230ba4b6c559083e1672392c72512a73fbc6bc472592a61c94806862b0d5a18f44b68d2d033633d415d901a92db254c3928cbd038a25b468f900d0c561ab430a81c7200a305e111823e92a73f044a9496d80a615f42c0896c92a709343928581197a3fbc15a4725838a15f42c0900b12a60934151829d0e4a2bc47e08cb90382005c0a98cb7049e09b40668c9892db070400b8fae92a7403431586ad0c2a405c4b6829f12a525b6805829b182e046c80a49538a5214e42c2857d12a6098412f896d047e056423e901892a714a429c85850afa27c44a9823f02b2404a80bd00b0536405a806d00d0536402c13f8227202f088c80a811b182e0a7c2be89530afa25b412f89f0a02b07142be8581197201540e081bf001a05440f88cb5197607340318c60a0173f0480b9015053e4074805819b185e407e03c8cbaa03b32d480dc5290a7216142be847d203227c4517815f12a54066130825f12da057c56e50158a5214e42c2857d1482406465a825f202940662be8725038a406280bcfc1038a15f4151829d0e4a2bc480b9019833632ec0e48fb918c1405e29485390b0a15f465a8267202b271c0af847d1815404e0af847d145d40461ee8a14982f14a429e85390a6216142be8a4104ba099412f81910316308c4e3847d182e1544605815f08aa403e24f8f44a01b09f411382232009402e0d0819f1976071c65a5005a00a3f0465e50058b023fbc158857d12a7098413389529fdf080c0fa82569fb3089c151827c8d571ab43558fa69f8b088c13e862b0d5a1a5c2ba4f57997212d46604f4d9eae30ba6afc36506be0dac0408d751ad20fe46614d178a3613ca680c35f00d933f612c80cc946b040c7f94939844633f2303c6a50c0d16be2d78a3518d924ce2bf857d1eea34822e6c6950bfd16be0e681c919dd0aa634a85cc84af095c2bf857d0b5e0aa47ba8d0a855316bc1548933033e402c49c4cfd847e3e2413e49358d5a18aa499c5af0552095c3a985870b0a160c29c85310a26126c49a8cfd1e9a13ec24381e719de3fbc49949358a7214a42c2847d034634042bf857d1eea35bc68b84fb090e24d46018fd908de00bc6af8fa3866e013a68bc1c5038e3f146904c138b020ac2604c1fb056116f62bf857d069d16be15482570ea616f460984b500fa16bc1628c088b5f16f4609814f0ea612d415485850b0616042be82af049a3efc2fe85af0c1206ac103820b0a262bb2680c58104da098c1574c098b0a160c2be85390a62144c24d8c0919d131a67d0857498270aa46098fc52009304e15485870b0a304c0f3819f00f230f2609c5bd0ea60aa412b85850b0615fc2be85390a6207ec680807d0a26126c67484fb090e2f9c609834116f5302627d84871825) (ReplayFast.packedGroup 6 0x12d403687931162047c63946899f9e332c3448a891f7a3f92544c2790afe15f42c08d788d1309e47e7857f0b0233ac34486fb00da1e4c427811f18fd2a0e1668f6a94fb00641804211842201b249fc21300d910f62f487ff0b06193421e836706b611247b0443d8ffe17a47e7835b087a352c6b58d7104f2165c544443d8b06113c21e8d5307ea3eea21ec57f0afa0fe4691893f19b21d4c21e84b517c524fe2bf858104f22a1453e843d19d51936087857f0afa16046228c4d18ba09e425a8a811f9e3d322f4c7ff021e07dc1b4806d1f9e0684617810f0afe16047a68ffb1889000e32686090bd20fe4087800318891ffe08781a118791e4e1078fd08d1b0dac68b45d58d061752160c68d195d043e1608fc1021d16d61bb851a821f043c80f42c18afe15f47ba85b505823f04813810f19950b061ad82c08d1b12d464e45bd8afe014c028805718c23ebc66045b584ae0b06087807b1f82330a12bc35f0ffd043e03c807b021e0b0480b8d3700a2095c282c2031a010b067ef810f80f601e403b8c9b0f26043c1609025205e34f2160cc9b00f201bc03d87930b7a14140f982c106b640b2282c10f193601e4037807b0f2616f42bf85390a6215f41608c730ea601442da8d4b096a2fb41ad806d04262fac26e8be48583043c0d28c9b00f201bc03d87930b7a01dc2bf857d0b0209e45408f7505822a1425a8fbb1e9e337a160c57f0b02326c08782790df601dc03d879300f201bc2de835b00da084c1088a83149a141434686470c8a0b02087cc9b00f201ec3c980770afe043c80b90251a5a351468e80511a7a24fc2cb8d05191614ec5f44c8b80f2043c3c9901700a2347449f9036821f326c03c806f00f61e4c2de8077204633840878c8103e634941ad902a821f01bc03b807b20461e4c80e8c9b0afe14e4298857d1916043c2cb8bed0e4601b410990349917326c03c806f00f61e4c1ad85bd8afe15f42c08d371a9a35ec8108279150a2a046ba84b51ad20d8c2de479380f2326c2bf858120860d7c3ff9013202e34b4028827900da0804682904713d6275467e826d0f2603340478d3b01d2322a823d04306be1ffc03c901700a201b4100807719ae14f4298825d04c2411607c813ea08701ec03780791a6e31e40fb805120830da4036503f8572293281ec9eb1f9e097281dc13f0899357e0e488f093d7357c4f55039857227aa7f2c57f0afa3f92809cd1d03fa404a5f7c4fb17dd40de29c8531093540d65f784d92067126c5f4503184f2093c4ea4d178b0616142be8d1697cf15fc2be8bef17d6137c5f3502f9a5a2a146a245bd8b7a35a2816cd4d0ea63fb4816806ca05715fc6948d1f0b2e1c8c0364d2386ce0da4691902f20563eec542c57f0b0209e42cb8a84a05f0da41ad8d7a9a470d6c691502d8e42352a7ddc57f0afa16046928d831eea09e47dd8d6a9f5f0d5438947218afe15f402a8faf0e411ffe2be81f70ffd40ae1ad8d4c821f409c692400384f2000c08784170689409e02a81f100d93fee13c86fa884f165c2134d5b859a04fa670cc73037e347a64dcd5b193601dc03c806f00f6343c812902703ea3f240288ce11f8f0d740364d0f8afe35347a78cd8994f15fc2be835180ae0d4254bc5811ff62a5a64dcd5b0afe14f4298857d0b020a6c03b807900de01ec812902304f2409c0288367205216f46538f4f19be33447e78f6704ba326c675824f096a2772653c29b083614f4298857d0b0235a47e38ca71a1e09741278f6713ba12d46bd502983e601b2813c57f18f23d3c63250258afe335c7a78d36a04715fc8108f4f19a606fc632502198f206fc691501d9a5206fc63f4d178402345a653cfc7194d018e0318c7ea0370d9c036501986ba10d2002c2010009356e2bf857d1eea406254ec4df153906fe0f881be8ea71d4c6ad4a899ad2160c2c0844f19be10f4544501987de0fd46b5501780f201bc638501598ee07ac7f7c1c91fdd404e02a806ca01b34946368d2307f216d4690492b8046053449581ae995332a41fc8ca48d13360c1fc857f0afa1a22805c57f0afa354c7ba83f91a9524ce49983f91a493d5e2cb82a69997046c7ab8cca9af312d480040058afa35e2001c279000600140888343035d40061fa8a809fdf0ae413c88ec9fcb3dd46b54fbd8afe16042cb827907de2a127ddc4b515013ebe25a8d1e8d231aa434885249abf15fc2c08d5f053a0a8454249eb8afe16044f58ad5054629327cbc27905493e4e16b83149af3125c27b4d5f8afe1604512829f13a918e6341863899fb34b41278ca08bd72bd42f54cc98cda183a662c1f709ed192634a86489973023c67e41bf80a215f42c081d3037d32d60fb85109903015449f4c2192a60b02609ca370546306a578c08b017d2a8613c81a8951b07d41584a3d853e0aea49fc57d0b0224fa510c6af0c5b1aa431649c78d0618320edc05103b63ee24afc13d08a1254e34d8640927f054c0fc81c29257183c00388fd8cda16da3ffc50b09e51c962a785748d672bd4305462b9f2618aa34dc69d0d35198633086710d65195635486548dbb0364120427f8446090208dc725023609fc36e8fbc84ff254c2be8581197a09fc3ff82b7147a402c55047ff8e4a254c65e827f12be046c65d85870b0a1ffc6bc81e68fff160c2c3811b12a632f413f892b059e09b413388fd1976))) (q (ReplayFast.packedGroup 6 0x2046b4400380b6000c02c814903aa043c1a183f518750d0e02d800300b215fc0a48f4f0b06161428b81d508620d0c29d83f50afe3d3c087853d0a62160462884fd1f9e0974616824f13be0a7c521453b8a7214c424d894315cd10c60878c5d07eb040c09f41d58b0616142bf8f4f0a2e14e429881d506863fa424d8943200e14e4294819f0b0a11f4137826107ea30946078c1b1486127c1278fcf19590fd62be858107ea0a8c54e8a9687eb28dc26f89c28687160c2c2857f1e9e145c09785390a62409424d8d4109f20fd45f342c1821e15f42c08c3d18a209e425a8ae483ab15fc7a78d45010235ea0a4c00300b605246b88d6b0b2e35c46998d0b0a7214c42c18585068505260ea80590006016c21881490582344c29c85310b061614289849b1b0213ec2438ae7152e0a7c60d42c18a7214c42c18585058110f60878c3d1e9a2a1462b4431821e14f42988c5d1b060fe44f58f6b04b90756001805b0a7214c42c1858503aa342c6998d711ad6165c1a1c513093635bc27d8487183507562c1805b00b2000c29c85310b0a07541a18d130583144c24d82c0868707540a485390a62160c2c282610a26126c1608d8109f6121c6098a96858315fc2be83f90b2e2f9c5f684d917d107560a4810f18ba040c0398c7f005e043c62e804f01020ce46bd41499a8a34f41fc85971a8a34142bf85390a6214ec819411b838e23c202cc05b0236160c2c3805b059e000c02c814903aa14f42988fcf04ba0fd44f541d580b6000c03e85830afe16146758ce507f2165c2898bef19d105262c18587059e043c2bf8c411a0a335c6a282c11a7a0d0c1b38435075a05247e78ca119fa022c49380c4829301542be85810292052c0e081d519e50d0e0388c70858315fc29e853107f2165c4f58ad504ba03ec09b87e48007000c0f5c055033b07f4820400380b6043c2c38585000631341608d3300e631da08dcd3300fa337a031cd211a66161c2c285812029000e02d85870afe161403180591e9e06741a1811b00a217742bf8f4f021e30ec3448f4d18ae053c00180f90d4e17f431a81eb201227aa0f5c05104f20adc7cb824d019a002c04181110bda1a0c306891d0351046e13c805b0b0e16140f5843100e6046a218c10f0afe16047a68d5f184d0d0e13c857f1e9e043c2c385850b02310469e83f90df6067c0f38cf311e2072c7e68c70833b043c2c38585187a3474160819c80b3016c2c3857f0b0615f42c082cf00b2340c6828cd1037f09e421e40598b06161c02d82cf00c616142c080590b7a09e40a781bf0bd210c42d782070352182c34a85ff02fa0a841a188f48bd3043c2bf857d0b0230cc21ec2b914a610f452641bf80b6160c2c382cf037e01440878585188217760178fc28b5f15f42c085ae8b7b347403e8cd2886314f4298903c837f161c2c281eb037e10c42de807318c916f613c85bd0afa160415c85af94a610f61a08a46886309e408785811882335c638811f1012072c0cf8cf280b3160c2c3805b059e10c421e805904f217742d783f900fa33922d7c02f0b06161c16785290afe14f429c85310b0a16044f58a4d04ba0ae407d833b033e120466e8ccf0b5e33a22eec02f0a5215fc29e85390a6216142c08d3d07f227ac12e80fb0676067c698848119e635042d7c46f14fd016601780590b06161c167836d0a7a14c468e8cd3201a40e412e80fb1fa910f62c385850b0207ac21e82790b5e16f41fc8ce51fde31ea2dec57f0b02293447882b9039231922d7c57f0b02335c6388d3d023e0fe4427443d8afe34746368cd31a4a047c15c83f910c510c6087857f0b0230f46208c331e9a09e481f42c186863f42031c05b00c63fc41604343833e079a160c57f0b0e16142be858103d606fc13c82c11a6e31e40e488f311e20d0447742c180ea020463841bf9a3a06760398c6c8237161c2c281eb0afe16046388c7b07f223c40cf85ae80c7043c62880811881016e02d805503e206fc7e981a1021e314403a8c2680b7043c21e811b19960674218853d0a6209742bf857d0b0209e402d8d0b194a35c40a7808b049e278c4ee859709be35ac0c18367086a180c1d6866d0bbe031202dc2790a7a14c412e857f0afa160402d83f515020b0425a824f1a31016e13c857f0afa160437489d513ba0fe416084b50686022c68c8d8306ce053c21a83ad018a177434185b30c1a001c0d4801f00b6071403144318342311212bc835054221220cec11b199614f4298843d04ba043c2bf8c3d1a3e340c64e8d290116093c12b8367086a0eb406285dd0d0618040ce8cef06ab052c0be42578afe349449985971449046e29e8531087a09740fb825706aa046c65e8cc1196e3264661824f06d201b42f485bc86ab095c0fb853d0a6210f412e857f0b0615f4326836909ee1bac80d8431086a01441878451025e1bc46a58d0f1aae31cc6a88355065a1c22378c58104f21ba438082a1059a1bca375c25703ee14f4298825d0afe01b402886eb1a96402c6a68faf18e51bae2bf857d0b0209e437486fb0dfa1bdc6548341049e342a344c53d0a620974087857f0b0230ec6168c451e9a40c2326c1f70a7a14c412e857f0afa347c6908d03193a093c1b4806d0de21bbc2f4c3410dd510f63ff85e91996193454187ff0bd2332c21e8fcf0c9a15fc2be86891a96336480587530e42) (q (ReplayFast.packedGroup 6 0x14f629e85e68cef191415e42dd85ba0b6c2a241e38072078c02f466f84a2188430a443d8732100a0cbc003032e19bc21e8e7f1db63bbc0a7867184f210c612684308b07048c2f4443d8b0610f42ff45ed849200f405a45838cde053c21e8003032e09342f6814f0ce206bc0d582790392383221ec66f0006065c126843d06860a9c3378003032e053c12686771f7e17f47ff8583035519de126814f1f7e17f47ff81af035609e40e281c71fae39d22f4c0870bd110f67778e7f087a3b6a338c60b0b9a05f2337cecb0bce3b2c29ec3430a7919b62aa8fc48cbf014c37c457b8a8e15ea2f2c69d0bc9191e34e865e8c4b1a7431246118d5218422d8c6950b6117e634a85f88b571a942d546458c8e1912319c6470c65187e323861e8caf19c432b466b8d161a02332c68b0cf518ee34586768a4b1ab429243918c760e42331c63b0cf9194e31d866e8c9718ec32545bb8d0616ea328c6830cd518de34186628b5b1a9c2d645f78d4e17da292c68f0a49106633284188723194c1c845bb8ca20e42003c5bb000d16de2db80068b6716cc00345b18b62001a2d6c5ad000d16ae2d580068697015c1a5447d8a9211f2125c54b04950d3602b834c898715f426141c380aa070a0ddc055037506f602a81bc8c6b01547a341c180aa0702143c581050d0ffe2bf83fe898f15f426344018afe1002201c57f08050ff62bf83fc80cb0144032447b8a9211ea241c549090511fe2a4847e8903152424044c58afa1312264c57d099113062be84c0851b160414642898b020a22142c5810509045e0298116822b014c08a460f81ea32e2304c5631f35180e16f8f6c8bdf043c62641ad821e31220cbc197035a3bbc3048eef00c2180a2edc0e91e1506b60cb85db0c6e06b473f8ecb1db6381c13c814f035e183c33685ef0c6a22c474d87e51c6e1bde07a80cc835b06b437d853d054e053c38486f7019906b6153879301e609e40d68809116303e40664809829e020c2f480790fff363c0918d88835b37f471981c9010e048c0d681bf021503ce0798fb08c6f065c31b8e7f1d963b6c13c814f035e183c33685ef00c23a6c3f28e3701ea1f947d88e368fcb021c08e810a8c6f176c31b82a68e9711a400e472181d63ba231bc5db032e18dc3a5853d0f261c2639080f50e111d2e29e874b0f2701e46cc4753806e3f823a5c7211f621c22390c14f010e17a408e80791b391c2603c8d8e8dfb03ac76a4637832e018607c80608bb7065c2ed8e7f1d963b6c13c814f035e183c33685ef0686381c31a86370de301c474d463781ee033231ac083011e042c0918e368bb7065c2ed86370c6a1bae03e8e968c6b18d42ff457b8aca15ea31bc6370dd61bc237dc07d1ce11bde041808f0bd21bdc08f811d1bb51bde6f981231c591bc603e80731be51bae01780fb009e020403e868d86723a9231bc0f7019a020c04c808f051a18d431b868980e637b231bc0f7029e09e42f48f6b033e0b2413381e50c6e19360e481c71bf118de3a588d900e602946ed463581ee0186066800b002201822f4c27905830b0408545db8bb601f474945db81ee0334008800b00c2179a0cbc1970bb63bbc2f4860980fa3a7a2f4c5e90c0701cc70645e9805e040c027808106723c222edc5e91cfe3b2c76d8e5d04f2022c0a7824f035e182c304860f0d2a1a9c33685db0c6a17bc2ee8f970216035c15b8131027e3a6a2f4c3430bce17a42ffc0731c0117a62f480731bcd17a6127814f0bd217b66f681c9127917a6127843c8bcf01cc6fe45dd849e2bc2217c445085d0d0e0178fe0832f065c1a145bd80a224722c1c051038a071c7dc8eba832f065c2c145af80a206bc0d6814d038a3ee47574197832e16bc6cc80791cfd16be21e82a71db5160e765853d80f2368a29dc0e31da910f613c814f086306bc1fac60b0d2a17fc7df43439dde01e46d742c1837e06ba153c0791b4907560718ee8837f271c2f64197849e397403c8d94832709e47df82a7023717fc34a863680c71a942f34059800e23f43014005810a036405f40039f82043c0018005033230ba002c003021e01640018199032609e40318005000632040cb81bf0322043c62085870afe16142c08c3703ce046a0dfc10f1e9a3d7c3464197821e3104626857f0b06161462e843d1e9e145c16041938006320408781991879018e0ca800280b7006c1804005800a000c087805983323112002c5830b0e001416780031902043c02c8c4d19be018c0178c810b0e161402f819303cd01662c38003000a160c16781991902043c2bf857d0b0230f462081bf18650016001810f00b6000c0878059000a000c0cb8c81021e15fc2be858118ba30f425a827920010016002800280b7065c6224059832e3132002c3690009000e02c800300b6075465d810f185e040c0398ffd18c10756661808119750166001805b197601f4659400380b6000c6a58d2d00b204bc1fa81d5025e34b41a183f58102343a1a1cd5307f2043c62285290a7216142be85810206067c1a1833b1a9212041fa805503fa070c19c800d009d0fd667a8d2d0b0e15fc2c28d1f03ce071c491846f1aad0cee01a833a868734b40408d4c80b3000c02d805883ab354c1fc87531a5a14e429885830b0a144c24d8d5709f62f9a0a4c1fd09ed016666c807d1a59000e02d857f00b205247a780031a66) (ReplayFast.packedGroup 6 0x77e34d857683b7115c25d41d580763f820cbc4630981043e04b811481e7093c05f409d872610a41fe4061899a065a01cc115023202741fe40238072008c03081a11b4a03cc3908e9681e70b1c0d081d51b490186011803903b60b8403b807b00de0184738814f01ae03cc2f78e4f0c1e023c74f8279035e182c2e688fc81e710f471640618a1e043c0308ded03be176c7134061821e053c03081df0c9a379c30780f30ce238320efc14f1f6e07140ef81dd03560fd41544061885e19ec16280610b05143e70a850f1cce038c791450f9d120b140308f0885c300e428782e103b6008c01c853b029e035c0d08d9d026e17a46ca860f011e36bc13c81af0c1a18e44798f968bd30684352453b829e068429d446b88d61d2a2eec0190126025418e8491892212542a245db81d23a2a2c1c5db1c7914ee6ce8d8f11b2036438485e8886307d410e42e18072008c16680d7027d076e01186891b46076c37e8e92854f0b8c170854483b700e401186891b461ffc29d8e54804700e401181db0d12369403b807b00de3a5c7738e011cf60a9c0cd8eb0854f0144218814b1dc20a9c163c7ff1cb10a9e12789270bb9076e0118039054e01dc03d806f03b639c47448ded058e1d4c71342c780a20b1c218c1f51fa50b1e74282c10ffe392a160c24f010a3efc49280be83b70a9c0378077004600e40ed8df305820b1c37c8e0c858f053c13c81af0c162bd42e685dd11e2379a160cddb0582383416381f50042181c2e480470bf23862160c14f04f206bc3058af50bba1ffc2c141db8ea6076a154c2cd01fe050c0f1844683b70a9c0118039055201ec03b81db1d4a07d40288fd283b701ec16381f50c0e172402882c1010e00840238fd303b50b4616e82fa83b70c7c16282c703ea053c0ed8e670d0209341568277035e24ac30582d115ea17340608ff7075a121418c42c183ea3f4c72042a9854e01ec03b8023029e0b0474f8e2d1d4a09e4043802105510b06153802300721ffc1604061829e09e42188060858301ec160868f010e008437d8e611e1a3f84007803b1e060cac02385c90bae17ec0608ff7075a121434a46fb829e09e4154c1af0c160aa42e685b1008e3fdc168831f090a1ace1ad83168d1f38f44048e208583053c7848279035e182c57a85dd0ffe399a153c039054e143a002c24f00090a9e01180390d660a9c16081a11b1201c46ce860f0d1e3652160c753054f06846c786fb11b21bec6ce8087029e0b0413b81f505861f946ca82a700091bee1628d95024a1bea458cf6908911ace01c86b3116206846c480711b3923f67df88f3849a0332359c0390d66008a478cfbf049a03ca1fac24d07e922c63a98023029e00e445881a10bd336bc2f48d8e8d671ffc0d0814f1b5e365413c85dd0d6606ba458c8b1034223666c7811d1b3922c63ff81a11b5e3654404c24f0d01076e0ed8ebe8b07379c2c18e208fff0b3482247099b2a183c3848d8f04ee021c16047e58586183c3848d8f04ee06bc3068fe70fca41146ce468f85861bec34787fe8f27117423d470983ea0b0c12c82ac8df70b1c0fa814f01160b0413b82ad049a1a02287c1a11b3100167e580048a1b143c28685948df30b1c34740238d12368c011806f1bf916be13c810a804700e473b8ec70d12008c76781f51b46014403d8fd31da5008e6d181db1d5e008c13c85af0c160aa40238ed706663b52378c1f51f8d1bae23184c689c7138c0364689834200e22ffc04105f507a61018f64832f11742634181924a060201cc19703d200e470386f11c0e28d40378da8807301f401c453d844609ea153c24d055900e60f4868903d200e42ff41e9832e14f41538ecb1b5207a403b8e9a8d5b0d6c18a46a9847e3e7c31f82ba83d33b6c16287531cba38dc06d802103d116f60608f6f0b6507a677b80510b7a011c2e485fb03d23fda2dec3331de90a9e29e85bd054d0b1616290448d3b0b5c17d45bd80fa14f401c87928a7b065c2de81970a7a28d4375453d8d5a00bc29e814f0d3a3f5406b810101f6389c3548e4b010a06ac3058cc915ea03041d68f49033e0b4473a80290b6d1ab60cb86ad0b7b3b2c0178ef71db601440f485bd200507a624381e91df11ab635680811dcd1ab634e80811d111aa60e3819f1ce91a9e1d380ae8d4b03846dd469d80fa00e2346c0c10bd60432345c0af0bab17542d9468385ae0c7201cc079007119ee6ed80e91c2d181e0a785fb0c0e05f40d7824d04ee0ab2326c0e31c2d17e61998e168bdf038c753443d81d23a9a217c42f01b603a4734442f9c42038c721435d86d23d420f1c54b0a8e09d201cc53d0072078c06b808100e6362470a833b1c26053c0cf864d1bf206ac016860b0bf205942378e1883c700e406b81e31b3a00bc02780810d19078e01c8ff5032d00e60cb8073007237cc51a8d888073020429e80391b3a3a94345814f038e06ac3058af51ffa040407d8e2d1c9e021c01480c10b620eb41688f48807319ec0d180390b7a065c29e867b034602046dc814f200606ac242860b15ea312c2f782c50ea6363c04381e301f236546dd80c1075a0ebc6de835d085e10f418e41e38d06078c22381468d2b0d6c18e41e9840641020f2c1e90b260792347c0ff027d1a2e0cf8e8e8d0700e40f0805e8d033efc4928af08cfb080c036467b946a065a2f3c2d705fd)))) (q (q (ReplayFast.packedGroup 6 0x18647c34bb9978213745dc4d0389b6137c5dd4cfd815a02a43a34cf587920f7c5844c4d989a1a62679c01d046e33be1cb854499d716942274ce985de3c1a672c4d9177d3386355857699bf0a7c5484cdd8d361c9266cc8d3015a2f1a66bc4dd14991cee05480ad0e75334e0b7848290f721f4254887a99a3153c7a24ccf82de11f2665c1330f4107e60fe851282a7054c0fc81c2998704d45794cc187a60f541df8b22997b0f243e04c7783fa13ca37cc55b0df12d9624f8b648d73155c63b464985a6192235bc6b90d6d17761b485dc993b133c64e4027810e009a4e3c49f138d32ee0fa806c8217022c08545b58b4a16d2347c49d0d1d0636100818c99730a847ca453b899a14ea31ac1f90c6932de0d0851499670dac0fe806c995f1174266847c995b08a414882869953053c0c1403d807a02da442c40711092a2e25484a31515221620a841311093296056876107b21db2645c7350e620f643a24a7f991629fc739455d8aba154c2ac8c1c966f1f0c2058734894b12ac25284af18092cb624e84ab09522cda4e1cb3113862cb2650c9250185119e233801c8d5b0b5c35644f185a60d4c1a244ef89de01ac2784c9d836a079a64dc5f70bf90f2e1e283cb07a22eb20a0c14115ce04fa5b2c55108aa2d942ba4c5d88aa127c62e857499333e742cc43fb87f6045a645c129023a37ba013c027024602ba63fc4230ca6178263dc655075531e60d38f3098ef13742454c7389ba0a845264c718aa615da636c5a90b2a0b242264c658d561c92630cc691f0d3176292869698af116c23e4c518b4e2cd2626cf9f0485312e06f8e229893153c2cc4c45853e3e9a620cf9f047d30f622a847088f3057c23c4c3b8c3209fa61bc4d108f51aa611086a898670a6c12e4c2f85423e54616c2bb184f191435a4c139f3e09025f7c21903792fb6149828697d7052c0bf402f805e013a324c353068a0bcc324864e97cf0da418b44c988c6132228cc2d90695145628a858b0a311a36045811d01b21a325f2c2e10af12996538841314c92f8e7a08448897b0d9425e82e506991d9e3b38be30e7a02a444d4be3814a02b43e347678ece20ac053899a96cb1a6433a8470966b16041478594965f15442b94af18ad61512573c5a91ee11a5634a833c95cb0bbc54ec45708e12a5e2b583bc95130e4c33883fc950b0bb425684709503153c2b94a7d88b611ea326c47d08f60104326472389b2116425b471785ea0bdc00e470f801629f2381c2a105791c0601d805e8dd7015c02a86ea8dcf0814281467988ae11cc307c60f0cf11b6637380ad0db11bfe02b805308011b2636486ff082e1c3a37fc4150d911bde79c859a8d931b2c20986c88de7086c28d46ef89ae166a370c4e10a251b6e1ee80a91f491b3e20b840b0e251b0623986bf8c76186a35dc2a31e7d1ae60e581c71c091ade6fb81c91d69196622b8472856b0ad432c86b9015a1aea32cc0a7014a1b8215ac6b70d7e02a436542718ac21a4a0abc61f0cb1035636080670d9e035415a8011019a09c40ab86d88d8303543678011019a019c156815704e61b620abc0f901ea1bda06ac15701aa1bbc20586c08cd7170428046318cd618c2360c6db0d81035600886f301a91bbe39182a30ddd1bde02880530dbf2a0438b46cf80220354379815700ce1bdc37f86cf0e060ad436f46e98aaa1c0236fc01101aa1bcc37780cd0dd201445428a81027a1b7c71f81231c1d2a065408e2b024637c2542c05100a63a1c7128deb0dbe04a409e8e6e8e07055c36786ef0aaa089c05d806700a20ab4381829d0d86094c5408a8384fa18b4311471f9f021ac238bca851cdd17162e282528e03094c2bb85c58b8a1a8a36dc2a30db51bfe20584070d951bde00886f68de7015c029839308051ba615187228dbf1c5c1ea871e8d871554113829d1f21055e36181570e021bfa0abca890dbe1ba41108011019a02ec033805100a6155413682ad0de6055c12986230c4a3e7c3208241057a04745414a89802209a40664a859c4a2a0e0948dea9503047408f8dd694ff048c6fa41578de6055c3744701802209cc066415785421c020aac15502ae15122d5c14b0b5529362ab859a946b0da418d49eb86b60dea0a8c1510375278e15e863f0c823e7c34d8f34806700cc02749c7895a12a459a49c38946129c24f8b2e8d571aac34b49439e8615d249ec06b056524ce183801c88ef115c23b492b88262d92493c5031247170434f491d85c23cda47ec45508b228ba479cddf01c63722478c34b0991063624b818c8d4f00ac35348d980aa07ec03645eb83ea0aca085c10b0bd60302404c04100391ffe2b287e58b463e0a3a5c5690a891c8604b80d48ce30d843384283850607ec156470989720a6c0d282848dfb3dfc32046fb834e136c77246f985463ea2352c36b1eb51a3e22a847281730e4c1ff40b38172002c059468989b6166a340c1fb056519ee26585948ce30b7c18b430389a2146a17cc2f9001e0c0a326c2d905f5183e30f823e8c0f04bc22645f984523dca2f7c5a70436144a2f4c5a90891176e2d2837708a1173611082a104a5160e29f847d08f6010416d82fa851706d4145453b88ba1302287c04d067912ee34c8576885f10bc120443d88c2117c00e442f8a3e15da1fac2930b290b864a982bc858f06d426142c5836a0a12154c1510379) (q (ReplayFast.packedGroup 6 0x3b6a593ccdd18911e7e5938ba48f373ebc3cd83db07821e7a7d7cabd154a0f3c3ce47a58f4a2b22589cb1307862c4c1ee879e8fa7106c22447c38f860f0c1ee87d28f371e6c1e28aa69ef7136c7bd4e71825e11425c5c15f1ce12c8e1e887cc96272af41e8879c8f871f0c1e88b8a8f6b3ebc3da83db078a2c8a567cbc710020f145ee47a5959e0f143d247cb89b60a8479f47b38f960f641ee87b28f972c4c1f287ca9f770f641f287c09f733ee41e183dd0ea13ee648883d10e9d2c7e7dc83d907862c7a7dccb13079a2e4a7dbcaa5079a2af27d8c56709353ebe5cb87cf079e2c5a3dac7b507821f7a490c91712420f143ad497992f210244b94fa988ae2a125efc54f0aa62f7a521c54f0aaa290a4dec49f095226f27d0c457096d3e762508c18871315641c44e8f82be3a3a712c2a105752c161788b04933f104c4cf4987930e38927cbc409168138ce5b38e329f23156433085989f13309c2cd4e2b854219dc68e47e58ac61f92495c92b080e38aa495c92b17452c161778b048b8f106c2e34e8b87c61f1a670c3c9171d30ce20789fe92cb12b44b2496d9d1611ca233c5670a8a119623284668843057c6dc43898cb63ce41c484210766167405d8c328cc319841d9460f8a9e33820efc96d03be1ac223bc60f08ed3e060b3817100393dc62078b508977155425d4f43878634ca6dccdb907460e946f346598ae63d0c32c4f6d87ba0f0c3ea4f65881e1ee27b0c2bd15912da617882ef16051bde2098b688d0b1bdc3424f33844202a412046798442057c33c464384123ccc32182ba8dfb1bf412045e39f3e178a7afc40f168d3cf679e857687c30f8458b46438b82190a7a8c17308fd3d3626d8ea49e931c5c23d46819ee61a0414345038412140a7a3c2f708fd3cd60f882849e470d8c1a64e9f881e2d02597ce9f12462cba786c1591e13116c23f4f0389a2315a77cc4d1090536262688d88973700d40d14b5f96be2e6a3a5c54908b61d2a77bcaf9081e2c32777c41b1c312ca65948cc09dcf0f541ec83dd0f5d3b962ad859a96530f5c1ed8b2894572ebc1ef8b1893f728ac1e989fa9dc308842aa825099eb33d45604edb8aa2270267ac3df154933063f587b507a61f3a1e3cedb198233d41e34edb9dca3b8476d4ee5971a2eb41e68b0c9dc30f0c1ec8b1a9db72ca41e08bd0878f2e5c1e38b169daf153c2aa855114753b4e1b18eb49d9f116426c84b88513014c02a82889d970f8c1e483df0f593b1e76383d107ca2c6a763c7af079a1f5275fc1f103793aee0ba847e9d6b0b641a64eb18a9e3e92727c4db18912936727834c8e13116426f8709149930b62b4818b08b6126a335cc2d0b350dbe34f836f095e19aa757c42118913a9649387249d3f137425185009d37126c1b483149d2f34741508c2c9d270b9423d4e8f8a9e1c94620cf450d3214846204e8b8a3e183a1fac4d307e93a2605281311a0907ee7b9828703f606f2742c2211f4939fe7a1857285fb00fc17e4e7b88c205a423e4e7789a229f273ac5670a89379e6f384769ce31b041214e6f845e0aac1424b6f96de224420788bc96df105c2088b6e9cbb3974733c40f08222222730ce61156a105c4324e61881e104442e4e5d96d2105c45b4e599cb22dc420b88be9cb3103c72ac4111125262e4c589899312105c414498b881e1044410482b9316105c4154e4f89a2343a6c7c4d11b1d392e20488808b7f16fc2ba4e4188122ac271ec2b3050938de26b82050a2d2e7e5cf8409169138ce5d2840916a138b6117828c8d530a84354494392862a72715c409169d2e6e5cd8409080a2d12713cb49081e2ea25cdcb43081e2e6a712c99708122612710c41510cd261e203898696cf101c2098b669c33137c2ab85988977088434884ba930f104c4c34b5f880e104c2068b5e9c2f06f4142476f814e1dba70ac7671f0d384e20b89089c1b261420b88229c0f104c4484e0588262232700c415101937f620984151041252e209894a9bf3107c2cc4df78826262a6afc58b1abd37ce209898c9be3104c4c94ded881a20f26f5c4550aa2403a245c45909be122a6f3c6bf048532d665a851a998b331428d463b8aca3e6a30dc4570442156c6ca861b0c2a18ec292839f08ed36f60af8d339a663cda6dcc5770d3219d47cf84770752090a6d7c40d105136a62568ae49b4b105c5a34da3882622226a4c5511a91367610285149b33057c6cac221047d363e2d085109b13056462b4d8387860f545e64d8188b2137c25b4d7b832a144a6bcc3770a2135c66b88d751102103c44c4d758822105c5a24d718826103420a88869adf228c20b8b4e9ad72ac420b885e9ad32d2c20b889e9abf0ddc2244d5786b21122682c2a11a09354e26f8d1c9aa318841284d4d8736044c1ff4d4b86b20d326a4c49f0ae935161788b649a832fdc1df8bd49a7b0b7c1b0834c8cef19dc35a4d3b941a0a845d24d37878622a2699c22120090fd62c083f49a6309fc120822113b134b609a81310fcd313662685769997332c4334d298c5e077e2a781de9a4b0a7448e4d238542247205ac019001e02d2690c3950039308661085769a3f16942244d1d8ab60a842cd4d198b5211241b68500964f0f64593453d9f1214f268bc29f0e4a3e1429e4d1384fe3e843924d0f85ca0b6423d4cdd99ba1ac2597c4a3165d342e25785729a0b) (ReplayFast.packedGroup 6 0x186c5fd471b8a92151c5098a39145a0f542548a2920c228da371c6d30dc61b9438d8067009a028429785910b12163c83290610426144c0fe820304020a140d1826d028a04140878fe318bd1c6e2a38719874a228a372c5490a8e152c46346e3893e128c37180670a9241a48308f5f174d1b8e03385490a5e16442c4858f074e0f5437186e517ea32d410983350a2607f410182631a8e0a145138bf88dcb152483088c48dc715242a589b1015a41844db46d38e2a0c2c2a4854b0e3a0c3c83686e5093e1c6437180ad0da51b962a5871b0daa02b4372506d861601b2834c54920d241ae25184a9176141a62a490679766127c5dd49b18a92152c1ea80ad1361231e5da89b9015a231a38ec06d0db3151c2a586d90e390356297859101a941962a3854b20ca12745e380ad139141962a3854b177a02b44df50638a92002418040d59ee6035238ac5470e2a0e945cb43738b12163c1b983690a211c561d28549171e12a42568b9516121c548308e9f171941862c4858f06ee22c282fc3dd0fad1fe62a3854b0ff202a44df4d0189d234023b2c54b0eca1cdc05687c0a0bb15a412e505b899e118c26143fb81220fea0aac155037941660af896ca0af3db43e2505582de135423e505389a21442828c1a3009a09d2827c57f0b29107620e8c488cc31564330859ca09b1024441504b84f212d452981370f2941266d483d91cfd411e151822704f53fc62318ff095d713840cb4a5180aa07f468049ef95d6294415189eea08b07f40e1431b86b60c6a49dcf31053a24ea821c2ed08e1191e312864704a6148c1da4cb1984e1c0a1a0c8d1068222ca631c89f0682225a62fcc63196204a462f4c6382460474631411f9bbe38a408f8e2e9d6b080c279481188122042602c08b01812fce0aa81ba95b70cd435648bf86b23ad23f6c33f07f909f6113827c8cc7025c067460597e62ec41ea8c0489630d8416f831c826b121c5f586050cc612c2099c13515b61e9c099886e826b04d445f81310fd904d609c81350e8d40de172840307fe3b4c23f4fa1899a40da278c50109e23e826abc08f01a1304e0548c12988310ac6ab83fc92db310428e896c988331042ba4177825e176a02dc04100b605da81fc213032a01b4273849a83bf0f240ef4f238522092a700ce011211244e1bb833c8b33154426f859885cb14fc1ff840305ca3c8a3aac9130eaa0f543a74929922e24a41eb875a92270f8c1ee891292433ee44904a87884604347ee86668d77137425186ba944f2a1c1518a268b4f118c24d433b8436169c781851b0a2611f4241835f08ba13dc10081a304da0cea81ec04105b11c7e2ad871f1f293fae0298feaa0730b4c01685b298ef12fc63b434b86b23f84007834aa06f1174261502da05a18fa817d02f04b940d67c5827ea06732e4818cc271f9540be14d860ea05b18b4812502b815a3e1a812c22304f9408e1f18ebaa043041c7ec4923924615d21aac0d905790b1614982c4858f133c1634059829601641aa501f81b202127f8c4cb1fe135d620a8d74a03b13546694c9d852632720b5c4d502d532960538ca4a03700c402750178aa60f442b950158312126a378c6f10a25404e14b8594a01f0b842ba4ebb814a3e92420c841082e280a37ec6fd1f9533166628510846308cc118845b06121c5c75d8cf48d571aac540500d80a6015c201500b81963f341de500989d21452720c45b157f15a40c58e9a956739045598413157d1c4e20384130e25401e241847d08be0bea7e4cfc9000540161ec83c31649400620d844c9f230a7c3b84187830e13da77bc4d118ae05d434e44619dee10342098afc82d711840b5847c9db70e147c84a45948a2bda1a7c34f000515762ae8eda9ffb13942614fb79f6e0f0c1ec8aa69ff710a405c4e41880e39027fac1c705753fc627084c295e32bc44e74cef8ace33ba7f7c6351fd13dce02980551ee53c76268847c9dbb3c7478242d980ae0b62578c57f15e13ace7598edd1c12072c75b4eb39d66071c0e68e029d6737ec0e48eb291bf0a8414f88de9e430a7c13e4af199ea2bc278ecf1d0b2e3c827f4cfb10c052bc61c98af09fcf07c40fb84c29fcb010423d4fdf812e033216cc2d900393f5e20d8c649897036c7178c4b1b21021604280c081b7036c6cb80e51ca1036e06c80db1b3d329e65380029fab186411f43f78c5a1a441fb827c9f9f080c27b4fcd86ce0c5a776ceed128917362ad85cc948b2a8c14e8a449f970a7c15e4ea99d523c4c15c8efc9f8b1acc5f385148b8b153c2e28f988a7b069c29e4ecb8ad233d42a24b139f7a2c4a4eec29f13b93b1e7658ec69e7b026c2a24eed9846069c5514e8d845608b400e4cf5846208cc00e46298c52000a660ccc10f560f8c5864cc187ba0f543d74c998a9e3cf2600ceed1e2a09e4746459f8b32167c2ab8a99053e2ba2594c54f19312c4e52b82a313e50f865948cc107c22eb256ccabb081e2b6a54fca9f09be2a623d2cb130f492ab62b5839704661512515cc011f8a28aa4e9c29f0542274a4fdc9fb14310f4e67a8aad15920f4c56c4cf599ea0f641ea8aaa98032cfc5e583d318013f161ec83d516552b56565840715a93f0e14e87989f83292415189e69f7b0a8414f89e09f5f18943584093812602542a2453d982e0a7c29e4ccf88ba133c6674edb8aa22f6266ec5750e4a))) (q (q (ReplayFast.packedGroup 6 0x1a6411e867508e9012600a80210a9615243b3854700920e740638341015a1d14645872b0aaa08841878c5d0e7d0d8e33984708683031c1d3854b0a921d9c2a3872901ab035465242ad8b121c7403640d58a96151c3b6830f16ca1da2063c5470a960f7405480a71061012600a854b01ee14bc2c880c700921d8c4a680dd01ce32ac6738ff31fbe0a1c6aa89a50546256a063c73501ba039c41d852f0b2232ac6738fdf1fe60a1c6aa88a505462132024c015014a00ae20b87b88043152c3b280d507ba22540528994802b09b401080c700922ef4063801501ee00ac6b2832113d635da015c0f71aca008406380f70a92151c2a583a716122c5c4ba8aa5161e25b482c8159120a149c2c8858f0a5a068408180fb1a7e079c67383bd05720d9c46c8d548043031c06b80f700420ab41bc802b0682011c2e786371aca35dc1d3843f07cd0d06194832f1ac100ae06382ad06f203dc01582c186523592015c35b018e0ab41bc80150042035c07b80470b9e18dc6b283a707ce10dc1bf40218a9200840158340818f013406380f7028b316403b8ce6818f031c0a242ad81ee3162063c437009a0c7c06b80f718b2008402385cf0c6e031a06ac5470a960352063c3a507cd009e38986cf0d9500562c4858f004e09b400a804d0b6a0ddc48984490a220b5c8318f66802b009c07b8589055a0d8c00a852900da031c160844c8a5316242168375089100562a4852f0b2214a402980550012005417f8d65198e349c6aa83a704f2197a063c363004e10a420d80c701ee151c131861b0db2172c26b84e902321bcc37886c7025e1c642a485470a961c2c2cf86af0d6a19d4322870d1372268c57289c48e1b151c05688c71ec11c2e2a3854b139602b45e546f59166101c45146f38de62c9c205879e8de70e9459388a48de315242c484511ff20be46b28ce7198e35b41d3811d18c6220236cc52b0b1e3ff22e5c5890426172a363c5470a962c5c4c080ad10f9031e1b182ad004e14bc2c885890b1e3dcc1438285018e10b4036902703f1031e2c8852f1ee6149c2c4852d077a11240638fd3022e06dc1e9cd3d07f90d8e15683d3004e14bc2c88287050a3dcc2c4858f06c611245288375204e144a1b1c52b0b12163c296861b00da3f1c620836306d6045c2608517002e2fba30dc5890b1e084c0fc43d38a8e152c06a83d3055a098c7db80f713a63552302c5890b97163c28943d38a8e2f848028b98855b098c1e9852f0b22019c7b982ac87a716242c783d303d214442c4858f0de10f4e01385890b1e11241ba806d1976080c28943798a920be206ac9ab0a8e2e5c05688ae804f03dc01380d48247155480740d58a8e14b406a826d19ce0f4c091900d16bd048e09183739fa61bd2091c5890b1e084c69f85130572181206ac0d50dea0b047e940d58b12163c1bc86f30289009e07b80d7063e01341b98c590042011c2e585d301aa0b04036805300a21b646638c7d0246009c1ea86d08583035c2c4858f0426144c0fe82010406349c68a8d55058203e465540d581ee01341b980a1020a339c13180d500da084c03e8d3e8c0b080c6aa40f78e2a181407b861b0d8e11821bcc06906f11bd62c4858f0a2232d482046c78a920f6425683df174d186e3fc87150c0a186c1968333064e26cc514461b8ff21c5430280f70c36152436383a7161e1c2c24f89fb16220dd42c4858f11211b1e29785910b1226cc22489fb0852014c00a8f730e1a1b1c8318cbf02121bd24d9c5490a4e14b417c89b3088a03e41de49b3814216242268cdb077604140d0807d1a5d1fe638a860501ee1fe466087150c0a0ad430d89b313f716242c78449196a10b403649b38e2a181407b87f9056a186c2a489fb07ba2c3c24f89b3162127ee38a860501ee1fe42a3854b0ec21eac0568c8a936714ac29385890b1e340481f85128ff315241ec89b281ef186c2a485890a8e163c36c87f9065a0ccc1938a2901ee0f841ba82f9188e013c00786b311233404448806c81ef28a407b89fa945315246b08c4f0bcf00d42f349fb8db2149c2c485470b1e14b45148049177a03ec1de8ca304c606640d089fb1a12144c12781e91a8d2ef62a485e6945316242c78c4706b63d4c03684e91123084c289434185f2311a07bc6d90b12163c45885490a4e14b417c8c47068631d41a080f7088a0ef21a0c6d90b12151c2c7844d19b610a47e381291eb2084c4488d5d0a2613941a047f98a8e0e9458b461b8ff20e942a485470c351fe62a483a50ff212b42578bb293670f9425687c68ff31524369cb0f09522c5230dcbb5178e12ac58b46058e2a15242a3854b0c0a0c3c15a861b1366289c36987f8944f15242a386e293670c3c15a861b0a8e41845b748c78a8e28645e582a314e51c762168be28c37152446383dd0e3a418430d87ef1363128c3f8471d87ba0f5438e849f0fcd231e2a4906920c2231c24f8e8b174d231e5d483e30f911b4e36989b9093a27223f4c5470a96268c3e780a511451c761ea83dd0fd11c6e45180a91061186e83484a9093e186a15ac54b05691b8e5da8bc7093a2ef2369c5490a8e1fe40548801093a1fca30dc3dd0fed181638a830f0da6151c3718605074a2ef2302c06704c61c6c30283a520d11816033804d0a9216242a3858f0a96418410986050a26080427281a302b2389c1ea89b317fa) (ReplayFast.packedGroup 6 0xc52328c00d002e02c231cc75d0c72029c05687688c731f24052899c8c6316a459a461b834e3b3a304c0951a4112e625c863104f505260a48fcf0509178e05280ed0bc63e1a300c2a7063117f62d284988bf7274c4f445f7898e12961b2851880ff01fc25285f7095a129c60145f7894a303423684a51f39173e2548f3e8b93133c0da829303d9171614e84e38262048a24cc57d0cf5124e6ca8f8b1a39120627284e2884f116c7a343cb82622f921a8c5c30d410b0e2098afa851f0a3c05380a9105d0a3e45080a5134109de13b8897014a265a13bc0a70152209a0f9c3cb03e60f741f18b8c83e70f2c5e883cb07ae2e5a0f5c1eb0fd61f3c1df87de83d7415c1ea8cbc837f0a3c08a41af84423aea0d5c54b2025064e26b8fa082fb094c1d78f9482cb411c7ec81ab037e04320a7c2a3044e02f41e885c481e7069c82340cd9f320a84062c6a31932191426b8d9d05750306267905b03ce135c37340bf899e06d4263409989aa05bc62b40838e3a201415082a30f150166127805880ff270c4e38b2d1675011e27784f506ca131a022c2291e4500961ad80c28003378c01280011b0d00960b288da803f117424040018d92007c6ee80451fa6361c0b28dd503e637440fb8de5090e07c46e98ff70c02194431c81f51bae01dc6e6800101f2009406780cd075a0eec1268de10b2e3d5c213819304ee0fa404140019b9223cc0b28dd503e637440fa8dd7049e07dc6f2848703e2374c7fb85fb0b9218047b7801f1bba01fc05f83ad0002011c18f832b0d5a376204bc4cf03dd020e7d68dca804b00940418dd10312124a041c0971b9203141278dd7010609340b28dd505860aca041c1f50131009600c81eb062e007c6ee83391b0e0cd46ec8025012e23cc18f831d075a372404180c11ede173c02340c583d6026404b8dc9010600640a781f703e607d40f88de51ba2375c6e9801f1bba03146f18487195216e419c85df1b0e23cc07940c5862a0c5c1d68485018a2494654414f802201b2088c24f02f9025e24980971bca07dc04cc1651ba9025e24981651baa07c40f98dd31ba204442fe8097090a3fda04bc49302ca37540f98dd1012e372c0fa8dd703e2374c13c8099051a01ac00c831d1eee37846f18597090e2a6a088c0971b96124c0b28dd503ea375c0f88dd304f207cc6e8814f00d6020c00c8fff1fba06bc08884b3096a0fa41a88dda8927004424941eb803e07aa249c01f00da07ae1ad8ddc8303124c24c854481871b24036407f849e030a00fc07b00fe007a0b2c07d00f2007e6e68d87033205946ee8339003d05960c086c906d201b40c081f70102375200fcdd1030207ac6e9814f1bc6237c0818033009e373c304800f003e2f9c2428ff70bfa17dc0b281a10c3506060c088df820600d47d141819bc637446f28dd911be377c193819f0301237e6f184fb11b506066e786090269030e0c080c29013026479e42dd85ba202246dc1a11ba90f861f088c799823b9c1f283df0f8922be1ee83e3174d0e76269821907391ce639a84070e71224666f8ae090fb27bc54d829d1475213e5198ae3053a2a4a416c82d13da0a8c527482d85420a7c4ec480b9016238447682a31205202e46f88eb053a23d2402c71d1f861e9a38ec71d0f111fe65898a448fd3038c07480eb1c3d1e7e61f82b918851dce564886d015a25c23aac75512511d2638c87d08e4f1c9c3a4880f015220123a4c0a5014e236a393c74f0e4e02b43a4476f8bb23ffc55047658ac6169e27085a68ebb1cfc44e80a910591c767c887728e3333f43b788328e2b0a7c15089d68e271c4c44a83db10e91c4e1e783c510e51c3650d8a75053a2b2a385ca7b143e0a7456846fd826238aa379c905082a202a378cb1908262c1a36cc64d05f11b4620a841716911b3619a847a8d971b2c02983c307aa1b347fd86d08d9f3cdc7c28f30823f29fc08f46c782e63c0a347ccb1197119ce10c85128cbf133c37544c980ae0154264463784461bf219dc4d10675186e0e38dd48c13373c2378dd88bf3015402982910bf1172e034806709e6182427b42398036006411c459f822a100a294ce7f153911d623a840b080e213223ac84f082a29aa238c40f082e214221fc05500ae01821f3c1b505263f840f6439d852e05b40f34225853e3e247e540a3844a028c1204391853e40b47e5434185e22a72174c4290891060e3ae8779015a1caa096c5890b1e146a07bc9bd136a128c4db40c780f601e469a40aba052126a024c55518d23652010c521047d005600a82b501ee15242a587670042012406387e907ca0f8c05580a510e622641879061113a229445084551a92035634f86650d7102ae3f4854b0a921d9c15a897513320c3c4ce89a519ba115434f866520c21ae44d04049802a00842a585490ece03dc2a3834100921d8c1d380d48093005407b8021068202b402484110f89012600a80f700420d040248391015a0c3c3d5818b0fd2028c055824d0a9615243b3896d02b612142a483111a2a060c2fe85ad05d2359417f803b025a31f21c8c01501ee00841a080ad0fd2028c055854b0a921d9c15a87c90aa211542ba86990cea0e743e6868f16ca08f40ad869108160b541c88006873b1ee482190610f550dfe82187b88683152c2a487670a8e1cd43a28c8b0e520e9c1ce830f0e7e11542a8857518ba)) (q (ReplayFast.packedGroup 6 0x2a3470741d9896a37d403e8e0903a20764701814d1bf512d605080bb020a075c0f081dd033212d4748807d1d6d12d60a6814b1d9106c606b810f075a06c46028f6f096a13140808d8b03ae07846d3814d1b41131600081d703c238d40a68e30896b12d40d8808b098a040403e8e2e898b362c1a581e103aa36ec6d090391b6912d613c81010002077471c42799b1607746d5411f80e2047a0d8c1b101ea04046cb41b19c4603ec6c8411f888a047c0d080731d3905061518836823f01c40378d9e800b04541dd8293021e046414b80b303620a542c68593000a0ac460481f5027e080c228811f069613143b682790fbe042408e82770fc63a6475684b51d4d001608a842d036216442c3858d0b2600140a0845084f31a14588875e800b0a4c0878119052e02cc14a85931e9e047c028834b03ae07840ee81d500da001410084c504f238bc7148e3f1c8e390c8258e3484f31f7c08e8ea11d4e3a647568279096a1a143ca47df9ce601f474040058eda01647398e4d1d0e39f40028e7880b304740438e511d423a9c7488ea31d2a0b4c01480588edb38bc03e8e388e2b125c18b837709e91a1605280a712b5110620589ae8363043c14b84410526043c14a82970e2a1ce40d886850ffe1bd238ac71511691c6e43f84ad11911c5620388a48d7704bc800468588ea153c2bb86991f3e09fc59a8a6b07de09da238c40b174910be15e863f0c823e7c34d842e85c304c41704441904e101c41141e59c96225a0d8c863080e217a08ac5910b0e16342c981410899043e14a8293172e1104238858d1ff6043c214809d0726164c1de84491ec6045469e85671eaa3fac00581b11fce3f840f2847b02b21a14346cac9082a21b2342c68510d237ac4334685882a35aa336c8a50826224a299c415134911ce239871b014e02944d144738f9e1d14056876c88e3163414984411ff6043c0838429013a0a545cb8393201a0a5c2c88593077a2a5c224844d1ec634f42a6856706da3d547f5812f022a0b7c33881b11fce002c1bb84c31fc211ec26b81e502b211c45f28fbd044a215c3428a99093a2a42238c47108e6089442b8a8b0d0a105c575447388e637ac4e08a9b10fa24e2239c82d137624e4549447188e2229444988c91a8a233a238c22510ae2154251847288832e5c14a8293052e11c472c853308222dbc206884d0882217a299c41110621f7c1ea882288e30a5c4c4829308e220a42b58295172e159c72c8533082a22f443288b9107a1aec59688bb15e20e9413f4533905215ac14a8b970526159c72c853307d20eb45608bad1752283c38a868d083602e482a8107174e127c33648299cb22f8441482951cc120a64148297131520a6149882908222fea414c39310520ffc20d8851188a0a7c1118a2114d61abc35a8f9f0c8a090415e83a5023a2262428c29308e311c45314829820e2fc420d8be11cb20a5414982971052104420a8417133221445604999852e2662428ca2114c520a660a882910a22194510cc451442291260ac40f10ba10344118bfb881e11044254bf18526043c5f7c39307792f9646b841517952f865cb8b6e903b103c20b88ba8fbf20c43ef883290370a7413e47df8822206c3ef881c977b0a7c14e8846972f0a4c6b8856515f70e4c7fd842915f52e367e5870d05792da620a8dae967f10543e44b3b8aae137c1124b359a522912346cbaf0d1a283a499c9331f312cb62ad82a30c1e15dc20d8699017218b48104b1196222134054872c962302b4052878e8d1b0a74113868d19712bee08783bc95e30a842ad858d0b2618547cf8f390c7e166c15d84d7040a144a2cecadf151e16746074aeb853e0a845784ae597fe330c4694ae1a06a311253fc11d1f9529ee20a884894db05bc77c4a6b853e183a528cbb7109f1054464482d905a213a522c29f204928a6536841510a5289e13e827b180a24947fb4a1f85463e52144c5550a9e287a11ac289046912362ab848c8b3b04e42ce49fb8ab237e229cc52b0a7127be8348a2686b30d641be49e986ca31da2aec56f0ab91e4e266879293bf132c57540038afa0da42bf8f751d6a000a4ebc6c90a0915762a7855c8f6b237c3da49cb87aa3db24e3cc7f01090676260819d098d271619c86018202406a29cc5330a8214e430049c385ae3f6a2cecfcb12a616724dbc4d7185926ce14e899e93571a0c19e499f844e09c2493c9270ae9265e26e8f3e931f137471549619dee39da499c9531f9524a64cf898e92470dec2244857844a258442b8a7113be02b4682491397e2042446b4905920a306426f8c1e920b136c26e8c149207307461284d91845123622c84df091923ce0f781e5052641123f0cb9907ba1f82475c4c7098223860fe84f48d0b1a1428048df91be0f347dd48df91be0f441ee8b0891bf1eac1e187ac91b7098c12f80b2900b05e47bc47eb9f1e0942377c4dd1d49007e266801e88e7154449185008043057c33a8f9f004211ca28ec4530a3a1bbc26147df853e3e6430786a308721faa2cec3e31f31110614f854f0fbe167430786b508821fae3228fca8d1b1c7c35786b51f3e18b4322868d04fd1f7e20d84390172041c1c8468d9f961a3479047b1961e0f743d8478b895612a459f475d96d22c541768b4c8e3b0294054885e8dcf168433946ad952e032c49942ff807e02d417f467b854e) (ReplayFast.packedGroup 6 0x14ce05e8824896b104c40643f987f235ba238c28f0e8602b43b54441882e2d42212c41716810fe620a8e0687230e441fc878707861dea1fcc3c507ba28721c8c77914160f4450c434b9e5613ec77d42b1983a309424e8c1084ef24dc4a0849d125d095e0e4900283c3241448141d18cee335a0d8c5370a82126a08fc4a108aa410a08ac58d0b26045208ec7eb0579045610c816f195e144c2c9816f19a605ac212410f853a18ac40d40a1853e09e2002c005021e2d7a043c40f111501667a584c0800b043c1d6829705260a5421b8005036204543ff811f00b20a740e881e104ee028425a862d04fa047404383a5112d021e14e84b50c5a09f40438f9f1b2a00a411383a504ae0fbc34742578b1a04bc073844d015e106c2e8871f0bae407a050c1e101420e9445240a1875a028413b8555053a0abc1a580ad04ae188c31f8699171a042477082bb0aea0464097893902f2081436f815920a2075458c83271d0509de13b8533106509de14e8437096a18b413e811d074a208a08ec109023a09dc34789c70d8507862c681e105622f2c05688d685630fe41c8868f05620fbc45943f9825e113420d84c483a3047c0d88059053a089c3ff810f052e07440f082410c2a3e7c49a863f04fa244c31b81d980fa28f20e8c11f0362016414e8227021e16343ff82970b2615541fc8471088207442c3812f1f9608940ec86c30c82106c05d862508923d8c1288377061e1b3424389bd1369161e226841b03b2131603e8c2e896b163431f86af057a1aec62244718aaa0a740918575025e1a6434b844d0c5a3ce420d827d188a20cc08489ae888306c408f805907f20a5c22084af094612a44be809912f511061d680050362047c02c83f90882155414e82270b1a0a5c23883e5095a12d42628c45083611340978fcb0d8618fc320862d0c4a289c12844c5937602644e044b5844e1abc358862d0c4a0944513825288e306c408f805907f2043c14b897888830a5c2c68593093e129c4bf897b02de086477c851302d632bc212c1d511e50fe614e822704823e7c31f82d3857a04ee03e82ba823f06c414b81150526043c00287ff023e04ec1fc841b05a6109457088450816288a212c2d3088202b42128a19023a28821fcc58d089a04bc1fc82d3084a11061d2883a884b02b4506810907210fe631b82d28697089c7cf862d048209f4084825685a7253c2058818856304245d180ad135909e615e89530e49095e5d280ad135d076614f8637057a18f479c8fa703c104561318005021e099408a81d90e8e22941ee88d683b3105423841d78e321d2445280a51349045614b810f000a06c402c826503ae11cc08a841b053e3e9c35a86451f96039c095873883af01640d88297052a043c00282650b1a075c20d903a83af07640f081d703ff1d8c20a872883af0f740eb882283c326b4205883083b32b840ec81dd8f9e10543a241d995c218dc09886f483af0a7c098840b135a40c47d341d1888220ca05bc019001e02da0d8c295021e2aca0a6caa9095a2b4a07cc44d01f240ea0a0c4ed032d042e0b58f48804729ec52440058046098c0024059821e0a4c23a4023800a008c149810f052e0a540e287ff00b101c64a38835015a274202cc58d055e114409784490836046402c810b109227344ab8f5d14b208842aa80710c1d042e085811f93aa102c41a410b8d1e258c551885b044224742aa811f1f490166097805902160a7448e8e872066244a085c059021604ee512840b108d047e056870c821729ac14f884514460424743405980b227d44f988371292153c307822300e33e940568fc080b303fc56a82a30df21dcc71f4025820a095a011c293021e0464011802503ba37bc02c80711ce5016601180050526043c08c802503ba37bc081806f1b3500960028293021e04640118e8100fa39cc08180791b35008e002858d00b2113407c8023000a016406b8437021e0eb47ac810b041e0092085cefd1dea074472f4023800a163402c844d020e035c21b810f075a0a4c14a810b0276047c1ad8f591e4a39a446c8c051dd2177c2f085b90ca60abc12682b103fe080c76a80231e4e32a426f842482770324157411f823e01e40d8411f875a035c60285e10ca6047c03c80731b860d0c70d410b800a163402c844d01ae10dc08783ad052a0714085834b03ae078409d80f9028207640a68eeb03a2396a0eccec31ca607461fc8c7f1809053606b83ad029a2a843058af500f230140d8c1031b2d05067748ec11cd205343b78c0482773c4c78583f9084619a457a8079180a36c47b58e62823f0fe4211410b800a163402c844d00e6040c03c8d8a80b3047c2228059021637d40ee80791d39042e03b8058820b2ef40a0886e80b3047c222800501ae0eb408280591ede30140854105800a111408f81b1010e035c08783ad05260a542fa85f30be22bd47ee8c05020a047409d80c901f60abc6c58db103ae16bc6d3413b9b2e37a41a581e103aa39a47298e6505a600a42d581991cad01660028445023e06c402c810b820a01f413c80fb1bd2077472f41059b3e03ec72840598c1a021c050811f088a001406b8437021e0eb41498295017604140ec81d1069607840ee81d504c606641578059021604ec7538e9120723a8a09dc13b00fa2ef477841d185260a540e28df500fa38240e88e031542))))) (q (q (q (ReplayFast.packedGroup 6 0xe266fe8e0c818b0984131856f018a1e9406286d304c2036c0f9826301e2153c1c48ac311f21e740af871d18990e2620a886710c2207439740f19596105443740c58da6098406d81f30316098c2b485a7018a15c47dc8389053603c41d987c1171e22540af80a50262186412140f1878603c21c4c6d304c2036c13181f3018a15a40c583771f7215c42d388a90e6e03c43e08b8f172622540af80a50a7a379c53482e7045e0cf42ed8f6b20b903c61ee87db08421f5a062c6d304c2036c131837707120a6c07880c51f3107ce10c81f28e6f098c1e183b387a200aa1c4c8a90a9e062c1318f990d42170c1c483b3005603b444a43b3876622f407688aa87671f5c39b80ad11750e26131818b11523e6435085c30a9e1d040ecc02b01da226c7cc86970cb6153c43286991f3e15a40ec884d045e21b482e8389101e02ec331889702be0ffc11f841b0a460eca015c02b0e691d067cc86970cb61a642a786d30ad2062c2d38385047a304c10f885720b908f620a83851f321a642a787410e7a115c45d8691047a36e2454c26311521f863f083c307a21f42454c26301e320bc63886a10b86154c52888a90fa2229409880a501e122a667e88ba905f2e642098b5c904f0c3403647c592ee12b44d346f792ea12b44cd441f930612b44dd40db81b6097c4c543b7959a12b455341df95ae12b455540db81b61bdc55e83b701b61bdc560818b0792077a1dbcad901b7098c37b80db0f8a0edc20f8bcd095a2c6a20fc827095a2c221dbcec70dee062c0ef83b7095a2c321dbc6f7174d077e7cc86970cb63ce42a781df13f6107c14d83b690532f5c2568b248fab2fe42568b2a8f8b036c37b87a3963212b45db475f8fea12b43db40db84c615bc0f582630dee1b4c0c5875f0a9e3e6435186450f460a6c12c8c99057a0aec26b812f040a145419c81a302b2313406d8f650f891e8e7cc86a10b86153c37b818b02861e8c74f88a90faa03b60528ebb026203b410f88288f473e6434b865b1e72153c37b87a31132236c3e280a5026238ba3d1c18b13f6107c1dbc4d70362417405d83b68ebf1bdc7b88bae8e772abc2568ae28def098437b826304be2da44e5814311b6103439d88bb1c5e153c09946d38da61d7c24f84a91776127c254882e8ebf1e8c36984ad09520c3c58a84ad0ade1d7a3a1c4150e8523064658415177522ce2098b72905f105446547a38f4620bc36984a904be22ca3d1c2610da612a43d182630fba231425488c10fb91e8e36984a904c61744369882f0952098c5ef87a3082a31c43e686a1014a04c42e180f1984201e4078482f8da612a441788ac918b0f745ca48c197be2e5445ec0a9117715dc6268fa50d3211bc2918c7a905f1b4c25482631176097c41748bb89521d0c1e8881d114122d64d08413132107661e881d912651e8e3d18ac7103b0e14054855318e21a6432a881c83b30764638481d903a3132459c4151341207623783aa8da722d4369856f116622ea369c81d117612bc36948bb894623042578877103b0c3c40e88b5918a10545d9481d89462074460856f1167105c5b9487f9e82114240ec261103921f61e883c30f8d207640e887a90db08bc436825c90f722ac20a8b8e90db198c5f648658ad20e0c2a1825d10af02ec1da481d831615a4131825f10a2266c56187c70ece226c5db813107a22f3c758881d0d42087c14d85c304ba02ec0764851882a368a424c66304b920f677783fc905302ec82e4827881e2d5a40ecf990d46191464c880989f60aea3f5c7eb17611bde73386f68fd7105446047e39a3a38dc71244678c1239d21cac39508cd1f7e04880b08da7105436947cf89c217ba3d7c42917dd0486316812104f91ea62d2844c8f2b104c4b94349869213023c5c4130f511e1e0d2851c8ebf105443d47198e321d7a3bdcf371a4a0766351864503b11dd64fb83dd0ee91dbe599878b167913ae27584ed00d90d862758361032d178e09885e28e631cc420b87a88edb083c03647638402013c0d1476193021d841e88976847308e433d46438952190a328c65104951d7e439841715f11d26585840915f10b0e20382c285e30bc44384719882a1d2230bc131014a30ea20cc25901a500e601c8400821b1c6458a4063844e206c14e86e9057a022c090810d00c610621d4c22312860ea430b46e789a61b9a1b1c45506c51d2620988708e8b27f46de89068e733f9c10e47298b060ff238cc41316051be658b8b051661064e0d281928deb1ebc13189f88dbf1eac13189f68dbb16946bc436f86de342a067c809019d19a625186688d9b10a454446c38442156c1508d1d0d5e1ac47158f9f0c4a1b74129468582e632ba06ecd9301ba363233bc29d1fea3cc2334c55109b2249a329c5a50357134c0d5463789b21402315c4c1098e07f45f9435386a6140227cc4f909fe3c02311c15303cd014e029806c8c1b162422442898aa60a220f9c4d30b6907ae0f981ea8beb162c22845f38afe15142f8c39b0732007207cc0f90779050622e814111d502fe05f8365058d17865d58bff17ba0efc5e345df882a2f1a2ebcf2f09850f4e29f83d28ba30f0c59144b7903a223c2088b6c813f044c1cd809e8223093c6508110820b01546594025804a041442d435386a612da2dccf371e7634722d7cfcd1ec516ae20b841310e5161e57f841710ed) (q (ReplayFast.packedGroup 6 0x128c232425d818a32bc0ba84cd1cf611743c9857d010e15243648569031630b426b82d7087a33d476585f304c6026c12e829b0c523264719462987861f0c20487ba84ab12dc25182550826098c3de45ff88262d6212ac087019603142ff8231985a062c00186c90462098c12a45ff895e098c3c544bd81520f7462644b781960b6c241c0cb08ff104c20a888e85b72d3420b88a085a317c41fe40878906031406584bd05b6021c16884a308fd120e06282db010e18ac44242d181960b44241825f1341120e06280cb05b6021c20984070c562d8a168c0c5019612f416d84b70946021c2ff82d107ba11fa168c5ff096e128c04380c505b6032c25e82d108ff18ac5cf42d1818a0b6c06584bd0826101c5bf80a90a9e3e647588c4d0d32148c0ac865507560b9c241847f0b1614fc22f82d116c117fe06280cb097a12dc25182630d0512de04380c504c6032c25e86c90bfe05d40b488c1094e12dc31483dd162a2d342048ba1072610a435644b78196031425e82db04c623042a885ff02b208ec27784b7051e313225bc23b096d17fe04380c505b6098c06584bd118218a42ff83dd169a10245d0862b9a7a02722ffc5510aee1a6434b867f1e7218ac5e48bc11b02386419f83ed0bfd18ae2bb86990caa02a420984071f4a148c1d582e7090611fc2c5853f08be0b445b146298e861f322ffc09d174112de3e688030ffa137c05984711c8d021e06580c5097a12dc2518086896f032c25b42db8ad61524364857d08ba133465787930d42415473d84f7207a0b7416d822f0c5512f62a486c908b6062c616830f0622000c1898aad04c610f427b84cd097a13ca27bc17502d2007225ec1f71e1203b43b1443d8d92315c73d817500390d366c0841b0fd90b4604e8c410699095622d85690a92126c186825482171354085425b84b6033a12ac5691d6a033c82e40cb818a13446b880cb06ee1b7436485a5196a209c24085a5198a0dac22440cb818a35c42d286c90196414c24080c509a235c42d280cb196a414c4b0858309ee0d94369414d8e32129c36840cb818a35c44b084d1029a05d42d284bd0a2628d41ba82610a921b242b585ff0196120421e8a4d186e18a412a82d0897b0dd40c3c6c9127d05360628d7112c216942688483195e401c01a814d0606144c0d18375030d053606284d108fa35c44b08caf0b0616940a69053198a12f4369c36b07fa1b4a0a6c2131ae21b240a646d38e3222142538b9e8d4315242be845d155919ee69b88988bff19ec61b82d70bfd0f4e2b5900a810f021c1e945ff89a230dc2ff847c8d072cfc39f467b88be16ba331c4810db9031606286068c3321f482f8b8e8c0f21442f4cda51135170e39e84150f8d169e3b380b30002214444d891500ba2d1a29ecbbf08262dfa273c4e717220f443e444e787ba0f0c3ec449186ee16942878fab0d05031624f80c5085e031424f8465882a1186209888a885f1b4444e441d931a104c4ce440d84323272202c03f06010f4e45c84151751021e2088086877704f42ed43b78a7e0ff210ac6c90bd210ac036821520110b0e26584e10a210aae6708ba6851b0aac03642598cc632b20efcb1d07862c3a0a6c37500d903be20b8409112d036e2d28e710579031613086d3018a098c06d814d0ad2062c2d3831106260d3404e80ef03be0f941ee874883bf2cdc1ec82c282ab181c15e414d81de036c13188c681df1b4c06280db03160c442b485a701de0554189834d013a053420381d9954a12b4561415581b61cec2b4818b018a1b4c06d8155036209647d881df0b4e10141e9814c82ab036c0ef86d3018a3e6434b8f390a9e135c2cd8b29083a0a6c20d814d0726139c0c58311194e15a42d386c9077a24fc12a81d881df03bc14681550ad2062c06286d304c606c412c85a52075055636980c503160c4c18885690b4e0d3404e8e3281df031406d856903160a340d8815501de096620d83bb205d03be062818b1f6214fc2b483bd04b21b4c36480c503160c4c7d8853f04c624fc2b483bd0196119407680bb1f321a8c322824d1dba0edc0778ef1076701f415e40ef9f321a842e183b301de0cac23043b7876e10343e384ad0dbd0ede37a84ad0fcd0ece09782b91d52165c780428d8da61b2411ac4e709d201b20ecc3930922163c2c4851b1a960ff20aac0db0faa10343d140ed80822e6a06dc30f018b15bc13080c501da098c12f87c502aa036c1e6876082ab25944b540db8da6098407680c504c6097c3e28c710d2e196c20f83510a9e036c2d2818b02aa0ecc1ba8515040a113c0978c2082ab153c3e286d30ad2169c26b84e919320a6c14f886503b21604117886d20ba198c11a828d0b2205520ecc959095a2572076c0c504c203b47db86d304c20314076873b01b6062c1318351076e135c0ec83b2876f3e6434b865b1e720edc2a78c991d5e0a6c0a688650c060ff21a8c41b1652135c1b383b281db03142b780ed047b098c3da40ed818a1b4c13080db0316098c1a880ed09ae0ecc1b381d986ea04fc67540ed9f321a842e1854f19320a6c0ec823d01da21d425688aa847b1eb425687d683b31b4c2b485a7047a326414d8f990d42170c2a781d8847b153c11e8415117a368a1a8c75f0e3620a40528131085e0a6c2a98c7106a203b21d9c18b0ad23ecc0d8849b0a5619ea062c0c504be) (ReplayFast.packedGroup 6 0xf743fd405b80b608dc6b880fb04d20b5e09f85da831b1824066846080b708dc06d806500b6169c24f808708c21084217405b81b635c407d8377010e15bc364850f0922016c16b830b0602003449f8515031a414211bc26701f6036c6b883bb0b4a0ddc10d851509ae112420d8c490d5e3e7c0438461084210bc24f8e15105507ee11b81fa8cab2efc1ea8bfc83f70a440b981fb0122011204fc237013d04ee09d8a328c530e5c14e86290ca2104c48c8bc518f229d2328c7bf16ba26cc533462993ea2b4452c899f0f4d0a76386841314122aec14e8a66842b202c10a80cd053e273c20989d0842b3f04209821513c9171e4f3841313c90856209857081b7085407d808708c235c42aa83770b4a182430782a101b611242e3863c8c1f19b4220c415088118266b58415082621722c3c779082a1caa118c4150f3904de09b823081e723e452480f3158915c652380f3157108561338214859708ac328421581f608542a484d11e06056418782ca842b021c23084211c1a03ec6b88377010e11842b8889b101e22046cc84091f3e225c2ed82150c7e04bc6b58703114915c60438461044235c407d83770816105c5a18e01168e2d2c0af847705ce176c10a850f027d10862aa841508263804444888d0842208225bc37701b50b2e04384611ae21b7426b85b506ee120c16588a51046220424984091ad6085444b42cb9ae21694205841716862d444c2857f092616546b582cb0bb5120e20a841311063d0c410446188c211964ff84171075118620a8413107103ee07d8718829b0a5c269839d02da086479781ef034609a401740fb894e03ec0a68461113904562698219022a334c0b781d503dd109631686450ced107e502841710850f4e01781a2872f282420b884684ab23ec56e80f3149d03ee38c80fb04aa12bc16d435185423894613868884ab1c6407d84af08fd08d61e68425112903ee4b080fa846330cc50741d98b4a35c209bc4151bd903ee07d81370e3212b40c2c3cd07b22e3a09bc397026e08c423285710bd104de1338397026e03ec043828904aa15dc34c8f9f030a1e8c20f902b119106161e985770d46191434c8f9f1d0a061481581d90256348a0c2c35110cd04ee5718c0b12622a4c0d386ce826f0e5c04380fb051209b412a87671d0a0f4a07dc0fb026e0e5c38c8269087904de07d854b026e00143648235027605b41cb8b33095e303c269818482771c641cb80fb010e12bc2418a3104ce04ec56f4483846a03ec2a58137000a1b24269816d030b08641ce81ef005e068c0c28153190208a402280370c12060211ac26901f708d407d87a3083e1d7c241808707be28ca241c087095a27f41efc55504421b6a12dc2eb16e908d609b856f0d92096c3d1841f07be28ac1ec876f09a6086411a43df909e021c2568b3913fa115c2aa88bb074212ea12dc13704b60e5c1ef8719095e0f645d943df872e134c10c85870d920f641ef8ba7046b169411a85128463021c5088087046104de09b84658f460e5c4274137896e120c25b8465010e0e5c13382550c1e1f1c09b81d88c1f021c12a85719c4204ee1508f371a461a8c322813a826f04dc69144e793da1dfc4ec8137126512de134846581f61e8c20f84650ae20f645998b390842241a232c41f109e021c256874481f7119407d8483872e10f43d840fb81f60e5c1e98087072e3e6434b86210536183c20d8c9909ae159c12a8ee1044205e4374849b01763d8a232c25b072e1c641ec85e8872f12b438c40fb8e3203ec2568397087b0f941ec87c6872f12b41cb83d39bee1bda1cbc08704aa08842a787671f4903ee12d80fb0e310dee2098e0081f7159c04384ad07b20c9c19983df14222e9c13681d905f22d1c1508dad01f610243d78b9c84b71c6406b8485010e12b47cc86a30c8a09b412a825b12d60d46691825d80fa389212dcf990d2e188434c8f9f075a0884699824104b617347bc8085124a2faa12dcf990d323e7c561902b10cd09565088231882a20fa0a3c969081e259a049c0930161032e22d82d71d3503161cb83d2816b105c43c409b96b6105c456408781960314043809b04aa035c05a8caf02e608c44d089a5132a128c1e88147133908c606280b5195e05cc04d8483094637cc12a83dd018a02d4657817301ae026c0438df1028f031465781750f2611742be85490d92062c61684d705ae326467a829b04b6417205ac09b010e032c06284b7094612bc05a825f133a08c44ba40b584be026c25b84a31be612dc04d84af018a032c04382310f29026e04380c5047612dc251825501ae02d465781590136157427385770d323e7c31c82428137031405a8caf02ea05642668e7b08ba1e4c2be8255096e021c2a486c90ad2062c61684d715b60b5c21e8cf5157e3b2c2ee85f3066e026c130819b20ba0a6c0a3825d1896326409789e31595097606b83d11f2e1f0a0a3c0a907ba391427f8e38816b12dc25180b5019f119421740b584aa035c25b84af0476021c06580c50a9215bc2b4845b185a08c40018abf0f6a0da4067800f05ae02d4027847b04c2312c1bd858b028e11241a886f084ab095425b84a3018a09743148caf02ea133473d845d0f261524364856905ae33d413185f3166d097612a84b709460974314c2630f91097625780870196031411882630f55095625b825504ba))) (q (ReplayFast.packedGroup 6 0x6141d282350e31061602481591e061242066c5550aea1a647cf80cd082e40ac5a283c9168105de5ca83cd1629028e1c4813b0c12016c0248159005a3c0c1dd402d806e016c01683890aaa15d434c8f9f01ae001c2f4902b0db5018e0c281de805b182401b8177071200a602d80d7086e181c2aa85750d323e7c7c3804900521a8c322867f0c5a115c294802d0cf2056c1ce84bb082e028c20582e70716018c2d8860b0c9e06a41a281da82ef262c304805b006e035c72e8d75005b155432c8529005a15d434c867f08ae18b47cf8f8702b612ec1ce835107160e3434540db80ce087201bc03701b605dc808878281b705dc2c38177006e016c2b783e507ba0e444f380db0eea286c1878a130e4a1a5c79c86990cfe137c6c08e191e7e0cfc1f6809d1a7505de0bb82f3857e00aa0bbc03700b60f9430482f30e32155402d85750d461914307813b02ee1c0a179c5550aea1a8c32283dd07c622640988703175d02460488680800f15542ba86991f3e3e1c02480290442115c4a1815b07aa105434880a3082e102c16a85b3000e16ec32583cd05e50f5601485750d32115c4a1815b0d22022416a85d50d4d05fe2bf8652806f118423f817f006e18241ddc0cf0b72183a147c471051e1f321cecf370d2e155411086d286ff110445243519b320b9e01684571f0e056c25d82d5011216dc2d98cc90b760fc41f981db103606a215fc413082a1cca13ac4671579085610a841708162d4a10ad04d114d04e609c8d2d19962b5a0bec55902f907ee2fb84c2838b160467941c380a232ea0d7c5610c8d06362aa81ae8303133c1f3417f8ade09d209cc8670e7a04e445b41538b4a0fd2066c67b07aa0f2444a4095812a0f0c1ee8790812b1e3c1e88a68806f09a4066816d02a601141148581052e152c23a84d3043207bc01b83430162068c04a818082c707bc0f6820f0385054e13381fb061e05fc0fd80cd02da071411d848500b615bc0c6839d03e6054c0f5816282ff033412f80990e1e034417381fb0ade0a240c6839d03e6054c0f5821482c73b647628f1f029600b40b18c9b02fd093e17782ed0f7107ee066829702da07ec0c64215855e016c7358ed91e2a093c416852913e2277452041fb89a608641dd802f03dd033613380cd02e63c0c0c6c25f02770d4416d40f3a01a009a066c25f04d2099c23a854b00b615bc6b880cd0b020a44079813b06ee14343da8eff0c1e1824230807d1a4504ee2d2805b0ae2063430740f380b60c3c30787250d3219d438c80f30c0e11fc3048da908ae00ac821888108c20a841e540f380b61ecc21e83d907ca115c1bf40cd88ea35c427382af0512016c2b780cd06ee1ed438c82f90ae63c7c78a813b0d3220b433a81fb05de27fa066c2890b4a016c2b885730d321a8c31686450c5208547da84d7019a1aac28a841b040a113c09782bf0b8d033606680f28c531a5c31086990c5a18a22b8c56f0f4a1f841c8844905423f5a273c30f0e32016c17c86f502760e5c2a784e715021a6433a81fb13fe412450141fb80b6104c1768a9d142904ee157805b0aaa15cc34c862d027607ec37b80f381e6104c2b846f785421dec783825585de0bb452e41fb84aa28a209dc2af00b604ec14e8ce903f51bd6157843d07b20f9404187b905da3c1a2b8c57111ed11d623a82da8da7115c4a1839f0a4913e627c8b2507862c622a0c3d907ca1f4227cc3cd07b22e6212ac77b04a911d612f826706a108c6118872e88cf1054430442f89fa3c421a8c05b08c211fc30487cb0c1d0d2e4718415100d03ee27c834a80b7021c230805b0c4603ec1a841fb978a29d45658c79123107963dc83d1168103ee07d86c90a8205cc134854903f610bc22d842718ae16142c9824b059602c42338095012240dc3e1840b03c907ee36480fb0a82099c0b982690da6128c0678099084e315c2c9824b059602c43048095012207ec81b84750ef6183a378cc0f093e306a2dcc4df0b711ba62b788b28a831504115822d0e2e3d42336ca1707ba1e121a8c38906a210be36984a3019d0d4633680fb1ae210bc04386d308c211fc1a886f10dea1ba439a83d1061e2252374c3dd0dd11bd620a84170f720f441878b408de3155423f8d330aee056434b8c571e72162c224841b1c9e183a374c4130e650d4604384610aaa013436f860906a2183a36fc5a912bd109e0ba842686a3088426d83511a3a124c10286b102b2068c31288048db70f0c45546d380b60b6a2e8c5d1172a0f743ee40db81b60f541f187788da32214367c1e5082e1ab62058b428907021c518849f146d10be02d80fb05b6128c23f8389085e0c3c067447f88fe381444f447f882a105c5a5442f80b60b6c07d860f0cda136c23f83350946021c230842f0826222c7868482885f10bc44a8f0902b234cc24983d110be09b439a41e5910a079223fc08708c2016c16d84a301f6183c3368415082e1b445a083351e120564699849307a2182413687b885b711fc16d468997660f0c5e9468389b6301a33bc7f50efe0a843d0466d80b6188e31185e909520b6a311c47f095221422d3c087142e12a4508413588de04d2287c5550aa228b2210c33d06120c0202dc0fb00b607cc6b843bb8c46068a155cd830555036e3be83dd141d016e07d80db1ae216941bb805b09a21b741b48cc480b7016c3074237977e) (q (ReplayFast.packedGroup 6 0x111c625808307da119c3f94097855e133c26381d3053a0c1204ac26b008605b40498297049608b41158537043e150c13382c70cbe133c231857d006209a42a5830f0936065c18480d102f206540cc801d012e00ec19e8f5906b2110c22383ff020e02c41ce839107f20a2404a8a8304a102c61578c4b010604e2021c04309da135c13380b1055e12cc018848504d209ac032830f01be03ec0cd819102a20a747688ef11c1e095c77140fb89ae019406f82af01f606540cc86351d66202c09ccef100f236c207dc4d701be13b407d81a1067204e206fc39d01bd04e603282af066e04e419287f882733c547788ebd1c1e3c3c23381cd09fe24b207dc21d0345037e25d83f8808700c423184c904ce02c4049826900ca03ec06f830903623a340cc86351ae2010c26183350b16114207dc031061e099c157826b04d205c40cf819b053a10841b683971e2a3bc478b862309f6076a06fc03108c602c4049826904ce092c2c9858d098618d406f83390e72068a06fc4511ae102c61348093008a067c2a58463045215f40b885f902ce0cbc12c8d71006210842758371008a17e423183091f02027c47881b71e81024e06f81a10062012c12382450492118c2be826904d6099c2a5809301621f7c2b38343012e27141a18681055e03ec1ce892107221e9435b813907f103ee19280fb03b504e604a85d104fe12ec217893a81bf04e42a5826704d609a4018824706020c843a98d5706da09242be830d06ba133c0f68097034a08141be844701be0e443d2893b012a29cc53c83c50f2d037e1fc862301be0fb21aec35d073a0e5e49087a507e20fe21aec3f9064b0abc31183971e290c861878030827309a411a840502710c06190803f04d20c02190c0311ae2091c12282c70bf2092413381390956068c0c48f4084ff186425485d084ab17445674139867a00c2048c60f07c61822039c1431e0a3a841e98ebc806309ac09c807f04d2099c0488031005e06840cf8045055e0a7470880731de50616338835d098100c617c871904d604e4018826704fe061414882290ce20c6c359809d0ae10616157807f0ce20c6c04e829d030a3c1a048c269203609a438c82fd012104e609c819f04ce09ac1348031034206641ea802f04aa025e14b809684ab15f42a5901b008a0c842a18537036213b45f985e7005e121438c82af09660a7412a83cb1d990c86022802f0a96092c2c9858d07721c64157829d0f6a3c547788e0f1d7a0c940e683208773118c2be85670a8a0d841dc8922895710c479a821c868b1db40d1433180d624f470b42c78bf2118c27582c6864b12bc256834482730be438c809193d609fa018c26704d609a4192819f0062050c38c82af07c20a747508f1502720cc42554031852208a4022803101210cc619884af095a16745fa44ab89562b92192c26b04d20c922b8c0190749158651a831b0a21139e1e088a285e321cc178887685fb08d417e4471806a013a180c2350601114609f84508833001c495425584aa20b417784188797139c8018ede830b181c17682ef030909561758607049e0bb412a82ef095a0f941e58ab10b8a22021cbc025082e0e5a1e5c839140e1ddc1e589e4872f1fe42388083202e1a5c3108529072e194407845298a520a8c1508a468a53273c14f89e48a2b0f8478a450d8e9a104c3a744e79dbe3ae40e58e0a8977174430c85cf0fc10e761ce87f884b71d7412d44b9953e2a8a0efcbc303be29ca1f9c3f31a062ee2219c36b086511d60fb821c86c70e141b144718e1617ec15189d314950fce5e48ce517890c16707806f1b610b7e16f830511d50bae1f982eb1769119e75e8f0508de3c521ddc4cb0776113e27086dc887b419c5e344198e1a3f0414f82a113a10fd642d8a6700ba23d2175c2eb05de2dda1f9c2ed05de2d3a1f8c5d10c8618621f6c5870c1e0afc304877b0f1d0e763d2839105421f82158c39d05610f9e24e880087a711bc09c433187a60cc2048c09101610a76304829d07c70a8423043d5800e0fe21e9c4af095a1fc21e6c00716dd0eee7f8846313be13847f743a5822e1a021cec6f1094612a4603439587ba07921c6c227034f069c26f84b88717136434140fb8bba03ea1c0cb7d082e2332196ced70ae90c961f0832484b7096c5d940c580320312190c92f0956250213fc32104fe0ccc193832d1b650c961c082f906490d46265851a865f33bc1ca801c86531464475432184fe0cbc19483211b810cbe6db832f1e350c9638c827f84fe0d4419183251b890d466df832b1e510d165478c0f0fe228c40a78bd28663200425587f285cf116c3a5858508f5011e02384c284b3106412c40df9d56371406f8e6a84ff3c7c78c83311b6908d600c800f016103ee07d8f2d1dfe13f479441df834e245a0edc5df11a506a62b580c90f5d061635688808277384c40740ef96660f943fa40cd819a105c40840cd901a102c486405590ce0424569405189a608640c583d303dd00de5228a7f04fd001e0038460805b05644b64007800e11fa014c05500a207b2003c03704d204ec01680371ae2155402d862b0c1215d434b8f39000e22141c480291b120122014c0ef16a2354c5a4400781ae016c3038389000e00a2016c02d04d200da016c02d0711028e52d83cd14d100b609d805b006e00b405180cd0aaa15d434c8f9f1f0e) (ReplayFast.packedGroup 6 0x53c1368217003a007c64e838901aa143c3b38c691a61035676b8575019e183c22a80d482d702e452180cd04da0074147866d18c226841ee876a819b09b400e80b91dae15cc34c8f9f02d6033400f860705b62d9430782bf165e0d5c3dc416b803e181c05c801d1dae15cc34c8f9f05b6183c1c480cf08c22cbc5b28f33031a0d5c44040cd8c721da47c3878080431c9434c80cd0042261a0b1c6cd0f69030e2d4821b00b60d441ba84cb0bde139406140b98da216a410d80b90d92016c26583510a260dd4272806c817315fc0a784d303e609b457385271afa237c3d784291fbe02e20a7c26d003a007c30786070a9e053c0b141678402059a0a0c4cd0281022e2d2808a82cf0da438a414180d605020b1c727069631841c4414f9d1e0e220a1c89f114222740da80c0824b136c1a940fba0b2243a076c6bf08f1032e20b88328193104c48c40a386ee0b0a045c37705d1007e00f80990116007c781814301463c240c58c2d066e11d40d140a38116007c2b48f030286062c7848c2d01960c4417d847501d9016616c82d08077028c1e1841314bd007e00f810f0aba15d434f8665195e11fc067848b0c1d007e6b8814301f6022c092816309aa007c22e803b0192053c194813f085a112c1af8058829f15ac57d40fb822a0492064c6a108ba007c21f80c90ad613543d780fb0e2e0612092c143003a043c657814f024a02cc304847f05b6033c26c8669041213bc3938e48824b35c40b3814f028615bc09282d70f6904962688167029e32bc0a1801d0116043c2a4847f019e1b442bc81270d321a7c34b82990c1e19fc3328f39045e137c2468d810b323ed40bc833f08360a6c09284010a6a21220b3ccaf1ae2058e31586d0829f098c04540f1843603c20a6c4031da60ffa0a1c261011504e60f2839507861eea045c08b067635c416d8caf0116043c307847f09b61c94593869f0836170468c4133803a0e2201dc18100761722093c5a5209d049654086971e721b4423f883d019d04862a08b1907ba1eda087ccaf00b50426265844e820f3e8429d81bb00d6146207dc1b303f503c626885b481df35045da40e18f26016a06fc4710345034632e83b481630d9c4d5409f85d61be204acbb507ae2fda049c551019d022e657800680e705dc1e183d91641017626e850280ab28c42518a2c803b097c00e4023804600c6426841714b9008e20a84131095007602a802302e6007465786c7006202540a6405584ce09ac018801d004605cc65780070ff23c7422984d11cf61b1c77c82af04d20704380807300aa251446b8eed171201746ff405583ba022c02a8845147e28e40988b3a80ab024c113805511a2069c466409391d2015440a408b93c2216425c86fc80e7001c3fc890115d22bbc4f98af7071a295a011c267004600c414e4023804602c202ac131057a18fc316841503be411a011c01d1ae2169413380070afa06ac00e8d7104ce001c011803104d20eec02a807314661e2451d884705c23522039c08b00e6024c04f8817119e35246f58699084a1a8a04fc1310b8a2474087849f07a2041c0848bd91ff62fa2049c8c90262247416b80ee80e71d1c3fa80730ff5022e3cc8a9b1526216c24f84e280ab11841338269003a00c46b88023000e0eec02a808b0ef60f9416b87188117170c045873308261cd2045cb3f00e7352424f86990242048a02ac0550ee2276441a89db0262127c13c4055800e132c2d2805500e6022c09888551a921a6434b86a30cea3ce432287e306ee212c08f87188117247413c83dd093e29ba039c0070996214c098891d00e638aa02ac72d082e1e32011c02304ce024a011c26701e2099c00e8d71004605fc559402384ce171c133801d006235c413480070776008c118808b029e09f40838055013e21844348ffb093e218c1f78c64813f099c134801d006235c400380230462022c13e854b024a049c2fe824700ca000202ac107159a3fec02a408b8a9e001c265862f0c661a6c35a85770b3601ce1f284d70dba1c62022c0e10579010e0458a86806300c40b680450522007426982190ea607ba018c07304d2099c021809f04520a440a4806b066200c4165409f8522037c00e4043803a010c134826b04ce027c16b83cc813f007404b804384ce09ac1ea801d099601cc1338269052208a402180d10492066c07d81710bf2027c7c0846b069103ee1d280191f8903460228267003a132c0398229052209a411a80d10631037e2a585fd1ae1034602182350b5e19c4260407384ce01cc00380b184d60fe2039c01d09c201cc04bc4cb0dba35c2039c26b04d20074148854b09c2277c2318fe9032a17f41f0819904ce01cc0a181331d3a01e46cf407384d609a400e82910a9613844ef84631fd206542fe8ff1032201140cc81b70d0a08a413383e100e63c0403c8dc680e70bf40a183e11cc201cc14d8597050e0fec754407387c20acc0398514812b05cc14b84d5203a05ac17b8fe102c5007600e826b04ce0f52049c26b0d190076342801c8123033c025c4dd05b5010e7ef8680803b007413582670c1e0fe406786230122265c16d4031855238f200ec26704d60f5404a849704d2010c0b68093052e092c1168031061e034404a84d704d608ac13382c70cbe118c2a58309003a012c0d180df055e133c2be809713d207b40ea833d06b2)))) (q (q (ReplayFast.packedGroup 6 0x15c1fe842b013a0c52034c06904ca0fe2034c0691cee037400f854909a2001409385a508f614fc22f82e5201a29b400e84f702260a6407880ca80d3007c02080fb0bb61a72032c0710485009e7f2847c800b001407d87a8800b001407d85da800b001426885a5031e01a421a400589a239ec00e80dd0a92169421681150316069c289802700da07a4274816b00ca031408b818d04c20012032c7ff125613442d281a70a26009c0f484d701ba04540328e7b0316106c2a4805b000e09b46288119164e04840cb41a7885a009c49f41979c3a30041fa418fa0323da20aac15512a903ee26885a501f611143648f6881f7134468f80dd01f6065c26885490b4a111c0c789d71f92144a0cbc2c9027e134406e85a508920ddc0cb82c9034e03741318418834f13440d385a51f0611142a4853118da09cc81d41a789a203742d28d8f0b9622c20cbc0fb0e51063e2a484d1024e16941ba816a81bb037421f84810a7506361468e2c831706f475f81f8830b14a450440a5814e02944a6405181ee01420c0c2a10cd502ae0fb80aa820f1294083417f809a07aa0bec17d13621fca0bec49f07cd05e664a8c930b2905de0ac8cae82e70564087417184121aa20b7c34d0b3105b666c89c882d712641a7859482c713bc1008f2f008d055642280ad1431014602889b882a3021c012414f8dd613aa0a1c6c90421022e04588dc828302f4138871f0c4a106c3208154826f156c1288faf1f2904960b7801e8247056400f411f8c06277a08dc05b19a1042602d8f4c8013002402740dd9ae2015e06e805709a21694181851106ca24fa06ec4d101ba03ee6a588bf1d2503763c9845d01aa134436c40d586ee35c2066c33714f9032e5f386b30a210186030814102a1032611c8314818704c44c740c198961e6c3f487130262037205fc35f09e902e60438f3e816b0a3c0eb84dd0c71028e20d8f7a8143123476780a102363efa050c61b0549022e48b80ad102901464e4849d137d00de18482de804b11b400e802102b2014401b8389011600b424f84ad026e365430a8d33044200940508411156a2bf45b8830f0542008c5aa40a1910e21c41e4830f1105009601081591b2a3e7c31f8ab716d6222c7c682a1004900de045838900a200840ac856f006e12a424f84ad01422e145b68a050e3234cc1e4830f16b5028602d811f01463b5c5b5888b0442408c13687bc811701440108037095202e405a849f00b6022c0508b7e817300dc06186228147047c50040519ae200840ac8051071225b42548deb05b60adc0038021019e02862d2814f0146277c2708463031e3fa2028c41700a20284254849f10de016c467811f11a90286050802d805a0082050c413104501462a7802102b2014402d8f4508ae104c44f4051806e12b401081591bd6188c2d580cf021235c201bc02102b225b41c440239e7218840be402180420352002c0050531008600e8d710c1e02e40508021010e008c39286990d2e19fc79c83890c1211fc82c8093006e08bc1498709019e014416d820d1e99014614981f304c6014201bc7250d46191434c862d1f3e153c01b884b0752220205cc0a10042021c01183890c12416404984cf017202fc30740b9845e02e205fc7250d46191434c862d1f3e02fc01bc415006e297205fc7250d2e3ce42a7884b1102088c68980c10742149205cc5c903020a2c1628c9d0386002c08b80bf08560d1c1db40a1803a028420984170042021c00f83890c1e35c482c872501261a6434f86750cfe170405c847f08ae2a747d4812505e207cc16d40b98e4a1a7c2e082930966103464e82db0286081437740a18042021c05c841708260282060cd17053e1e1a050c60f109a153c14f80a100fa16fa05cc0230c11009672a8b70804335c40108024816b223c20a8b4c804b007c311802308c218242aa85750d46191430782a104ba048a010c023000e008424f84ad004a022c5bf8109160d022e256849f000e132c045801d156e26345008b0103e61b7470084d702be124a012c4ad0046001c012808b82121c62012c6c90046001c2658663095a127c05a40218046001c012840d0042022c00e80fb1325022e00e80cd071100860108023000e103400e80cb20b20322010c023000e10342d280210212118c4ef84e11fd206540a74021803a008405c808b09220b5a05cc7250d3219d405c8e8f01821bca05cc0b908390096012860e829f132c37040258046001c26585a5004a14a479f84d70ce61c9435186450d3218b47cf801d07123a3c47b880d006e23ba012c7250d2e3ce434c862d0cea008c00384cb082e104c0128f3f09ae1b7438c8a850a4214740d2827b109901560438054823f132c3e74023804635c206ac01f0c0d0336747809281831c9434c86751d1e105c08f88128173105c08f881e8047098405c801f0c4609b4011409386f604ea011c01f019a008c303801d071225b40ad816108c211fc2aa822108ae15d463086d112861a6434f83e90cfe1a442e0808905aa16c432784f109b6183a011c01f0c0e03340999059003a024c23085550aea318434c869f0e4e18b42e08295042e030464e81a50046411c30740cd81720b6a049c16b019a09b400e801f01aa0e24049856f0aea1a6434f867f0b821b441f48163019e11fc18f86370e46181c4b6816116ca0e8c32440d582d6) (q (ReplayFast.packedGroup 6 0x1ac1b8882701621832019c26d0a56163c6b8906100661db439c8263000d00ce6b8906104da1db429585270a5e16442a3858f043a10c423a8739204e02ac0f08263050a1fe46ac4029805200cc1898142805300cc01e80290066036c10e852b0a4e011a014c033033600a4189876c80f7151c56482a1179501d6012882c808f01ac055403d8626061a019c1230a92151c01980470d9200f403f4033808e00cc2c885890a8e163c2a582cd19ce06841368c5903ba017e072811a808f35c401981230d9215242a3804700fe0ac402f81e300f611d403a407b841e0ab203ac54b0a92151c028852b0b22163c13b821d03ea07c47f38e6f120a066c67f8d5902be224202fc54700660e040918549008e0ac42ab807f0d920814295852f0b22163c131830b0bd6409c7ad876d09860a144828b130cd603b2023c3ad0b2216242c78121032a34540a5804701ae098c6be85eb002a35540bc811101ea32aa023c1a10336065401981230d9214ac2a3858f008e0c2c7ad83451b0a032c10e404780660eb42c885890b1e011c0bc80151af9011e2a485470a960bfc04f8d64807b0c2c1084033824600cc4608123021600f402f869f0b8214ac2c78fe7008e01ec09e8c7d040a01d4283407b806615243f5403d8246152437489ee806714ac091810b0b1e3f9c02386c90066050401e80871e5e053426080f7034230e403d8fed1a1903de25185510246121c07b414d824614ac2c78fe70b121a945f18d7081ef152c2a485470562015483380f7040a0f7c0c0812704da2b7a0a0c52b0216163c7f381411fda35dc0d0807b18b10506091852b0b1e042c4758369098104f60e9813c8067127c22a855100663d1209ec52b0b1e1ce413080248217048c02d84ef1b0a0fcc102813d0216104c5bc410b8a92042c1c58c0282170fcc02d802502161a6433a834116fe03ec5bd413d80b6152409e84df09b2303c012810b0d3219d41a08b86827b104c5c084dd1705048e364821306e504860cd8cfa823702cc0bc40298b22163c01480da822b1564151869282271aec15e410d85420502016c08700590336301819d08c614e204cc175003d01be4078503114101666a6805880bf042c196403b8bfe2e42005c00b0076160411785490ad20a9c720403b801604cc08586991f3e017c078803a80bf017c099810b0d323e7c00f8159182e2974005845b0a9215a4203823f14c2087c2bf85450732390202fc13302161a647cf801f02b2305c0058d71082608fc0028a5b14e2147c4db836e8017026422d800b099a009c2b480cd02161a647cf801f02b204cc11f821f0f2610fc2a4808700be10240b482630be61f0c086405f801613340668793010e098c09c810c8017007c043800b084e067c6e2806f00be3872086cadb1b8a01ec794410b810e1c94085810d0aa620ba085c10d0aa2021c2bc87250226042c32a4113810e1c9408980870af21c942b7830f1455044e71980870af21c940d4830f0241042e0868551010e15e43928237177e06a45b3409d82b2021c08586130d0e0274130860882173dfc34d8115047d03b65798af70ff2295c48086fb15dd032e7f381e08173057c3608d94814b02940e581cd1a35029667681c919e1015e239808700ad028e2918660814318645ea409b82463652039cc8f191213f464b406381da366201cc6bf187900660c180a5107602a440c401186d22382005c00b042a002c1e186ce8017002c58f800b0022115c27c8033023500460058d7100b615bc27c87b500c6153c00280730022001c2d486df027a0db4051844c802315bc11e400b8c1e00441e88d7100b6006423f860705e6001416d84db0072032c005869f019e199422c86b8807309b4003400b88b6152402d8569164e106c37f810b002e002c11985f28023004443d8019804211fc307815908ae046a008cd7100b6001401c81130022002c00c839b0136008423f860f02b2136c00e901d0712024c024846119ea032c05c8f4d05ce0282089cd71000a044c085c47f0c1e0b6c26d802102b2016c038845f0216024c00e83890092118406580b906123d34050c6990d3e033c104867f0cca028201ccd71000a0bd423f860f05b6136c01c807102271b2c20b871080730e6c0a6811300b62c9c20d8d3d0071015624184a900a9054e093801d00a202a421e906b0dc5049e0be87f70fde12a41c0411f844219bc7c341198b6a0ddc3f281a10162347a08bc061003d045628f810d810e15d2064cf7f0d3636540b98574810710dc6b8400f8a1a134c2d1823b04de099410c86e70a361ffc23682f90e62093c059854702a6020c1578f071c7612840648639023e003a064c35f035a0c6c24a80c882130a8c77240c589c2031207dc4b30211016637f8058812b22bc04a403788d200da06ec5550d520a840ac80dc81e3048c60b40dd821e16fa065c0870e4903162d08765099635ea060c5750d321a7c30885c1013b073c0c9850280e313dc00f40698eb62374054891680af11cc0128766807b128c253810c80670564010401b800a35c2007c50b0a120ddc1a1804f00660034479400581f6176c00284d10b06015c20183fd0856403404e8549024e15fc07d85a500d21c84038801b0032003c22f859f037e401c23d8291050200f416e893f0606144c7e384e90ada09cc0cf80c105e501c600284d10b06) (ReplayFast.packedGroup 6 0x15241b3806d005e054c6c28d3f09fa35da00ac033002200d418f8009000200a42c885890b1e005464b8c8d00e6067c0cc8c85190e04d40bc403580660cdc008c035000200cc2a4852b0a4e151c01e80330022180400480010a56149c2c885890b1e05e400a83ad006e0c6a008c001006614ac29380370021002600080330a9214ac2938547001200d46be803d80fe00de0cc849a806b00040148604805f00042958527202900260148d3900660ce4004401186f21c6400080290b12163c28b85490a8e01fc6c28d3f1aee359427e825a801302046b940018066067c000800900aa00cc01485490b22151c2c7854b002200bc00a83ad06720cdc67d8d65074e268c5da815f02fe245c020860c805f35f4008c001001201540198339066e004401a80290b12163c28d8547074e00bc5e38cf109fe33da01ac0290b12163c28d80550a8e152c6978d6109fe05b2017c5490a8e0e9c2378bb4802300a42c4858f0a3615242a38d39002233e2000c00900aa00cc01485490b12151c2c780011a7233e46be8339066e146c008cd731ac613fc2378c0c8003152c01780b30b1e00a42c8801103de00bc00480550a9216242a3817900021d5449085b5061e09da008c54700aa00bc0ee8009006600a42a485910b1e00d401b803d013e32142378bb5012a0f142da80a1061e00440f38fd0807b16442c4858f0ea605e201bc753191900d60198337001100be01b8009806616442c4858f0e3200bc0808009192205e419383791919002601f858f0052164401a81e7001201542c48047007a014c082844c807b151c2a48bb519f235f4237803c808f00a4004871900a2338c03e8d38807f067c019403580663f44019802f0202002438c80550a8e00d40238001007e33346338cf90252139c00a403f806600bc080800900aa1b9401a87190a8e152c0af826304da268c418897118be0a0c0288056800300a46428c89039a000201ac719006615242a3854b125e245c04582ef0bce3232017c055006600a42a3854b033e00bc239803f0332037c02f400980aa00cc014852b0b22151c2c7854b0206067c07e804f001200bc006803503de017c034804703fa06f425f819c80bf163c014859103de15242c4854702f232146448c8d000211bc0e6892e80af00a46a78d390572338a02ac033033e008201fc0330a9604040594037809a00ce01b803301aa015a019c03f0e32017c19980370066015202fc71906f2311c02f8c5880af00dc02ac029025900fe6298549007e02ac38c40538a8e0f1c1d6801480a30f0400a4041820a079a01ec3791ac500de0148037018e00a461f80370102313a01bc0290a92151c01b80cb13d6014c01e8c3f18a601440d18041092e0c3c62d84fb0d123032020c0370052032c029803d187e01440d185490a8e015460684fb0082316a01ec0cb13d6014c01b80290a92151c03c8d3919e234bc23781a3007a01546068057060e35c42a38055070200a42a482b102ce13746a14057805227bc1d38c8906b6152c05b831c807b1b242a48547061e06247a0803c80ab14ac2c7808700b6058c2eb4053866a27aa028cc3508de311a023c029014a31bc63381c718d5010610080be807f0be46b1403386b616442c4858f0e32036c7c98033075a00fc00a8178806f01042a4852b0a4e14bc2c8858f0196015c03b829b032209b4131807b00b600dc02a85a709360d842768053050e104c0c24037819601ec02d805704c609b40c88077053601ac02381590a9214ac293852f0b220d6c01b849b09da014c1438074806f016c2c780370a8e15242a580510d2a0eb400a8d3280f7015c131826d00ee151c047807b1431023e02b807700d61054131826d0a8e152c3b981550542235a03bc19100d6032c03b86c91a12341c04789ef074e3442047c52b0a4e023a03bc02900ee34ac03c8c4280ef1b24295852700ee023e282849a80ef01ac06589ef0d9214ac2a3858f06b619f446c84c300b60e042438d7f074e359a035c06b0a8e032c2a488b313dd01ae02b802900d603fc0478c3f00ee3352047c057008e032c0c8806b01fe03d4295852709360c3c36485490b12151c03c8c53185630c4071808f089a31542f0803d08760ebc2548bd081c730c401485910b120b3c3cf8608811f1624101887f086501ae014806b1851015e04780cb0a96015c0598c9080af15242a3854b00ad023e06580470a92151c2a5808f013e015c614409f8a9602ca047c0e50052038c04f85ed011e01e464f409f81ca03a404f40e58a92151c09381dd061e054430c40cb98b200a403c8d3e813f00a4035c0791911011e38c804701963162023c0470e32017e195832718a5011e38c8c4701b6358a020c041006715244e14029805200cc38c804701ca027c0fb805f06d23e4c0d08c471fa601aa02fc0e500bd027e0d0852b0b1e027c07584c1005200cc30140eb81ca016c62c409f81ca00cc2a4854705f2027c62340e58a9200cc17c87190197032c06dc3330581032e6b180ab865635f2035c32b0646313a02fc1a118b1011e29680f280671b24019403d855603ba019c5490a8e152c019803d0342011c02f80b300ae320c61480eb1921017e2c885890b1e152c673805f18b1011e0d081450a8e07740ca85490a56149c2c7808700b6078c10d8127029e126a01ecd5b006700a402680331ae2))) (q (q (ReplayFast.packedGroup 6 0x19401e4047890a0eb4258404382ee365200fc4df09ba121400f803700863dfc0234043803636540ac8caf0ffa3ccc1f9401f8086088426f84dd0aae135c00f848902f601f42e680471efe17946ca8f8702ba01fc61780870762023404285bd0bb20e1c1c785d3015e10444e340879d123ccc44d407f840e010a023c0430542011a03ec2a10c4a011e32082070575007e1508221023e3de400f81370c4a04bc20d8641057608140958439008e004c5fa404783b2144c26588c28087137c26e84d700fa010c02a8071008d010e00d8049199e010a03ec4d709ba137c03f807d00ca0a84110855701223de42e684890176022420d82d30c7e1a441c183bc80ff088426f84dd09ae01fc0434089898a1a3a03fc01b054200dc038807f0ead021e1508037010e0224667807f0eb1022601b82a100fe1fc2043c03705421ff403fc09104e101f603e8bdb123e333c5e9407d803601c448d40338442017415085570066121c0488250806701742ab82a10116088426f84dd09ae00cc15d863f1f3e090403e8087015201c4488407d806e1f740548b94806701742ab84dd0542022c047817b08aa088426f820500fa0af434780330c7e05647cf862d0d220904044807f17b6247c64e803714ee1f741fb861702c901fe02e85570542022c04885cd00fa1a3c11082bd0c7e3e7c12084550d2200cc26b807f00e2103c48540918c4a1904169408f88aa0884150855704a2189c332848e811711541108d99017218542438d50810f006c0ec805d006e007403881ff0fb61f5c3a884cb02be144c10286a88103088435786b10d6a3e7c312864504820d542e6407f8762022433a816102b60fac61e842305aa16b4333407b942602a44a84007882a001a00cc1d700320a8402d407980ce1f4a00bc41b0027019c226400d802e004c006846b0372130a030c06100d2019c6b84001818a000203bc1190001003e00780008043008433b40758042051a039c57b000101c6373800080df1f94000406d8c760002035cf9b000101a67c1800080cf168c00040658aca0002030c5630001017e0108adc80bb008413a405b8042182202cc0210e09015e010870680ab008456f405380422b5a028c021027d013e01087a0809b00844b7404980422bb2023c02111f5010e01088fe8083008452a403f800215ec058403784e6000201ac7ff000100be0ff80a70a660062003cd71088200041398021000200740048609000e1f94018802f006a25340ff80c3133900c601082d6800f00240038031006b0bcc01080090c123a24230403180420074304894d03fe0a8405e813100161c0c0d78640805f0084304802f134100261328000800f105c6b8840b1682000401085650b46001c00480f8805f1f347448a16805b155c2ac803a804309bc000401f8442156c08e401581461c7a008c3db0e31002e1e78718801310a4008400787260042002c2ed0e31000600083f88007128438c4001802a04946b880150006007c0ac860f0a9e000409984bd04da0afa001c60f002a04cc00387250d323e7c04d80050c1e001c00084150006153c00a8009003e201c01f8836801304cc0008415002a000c00f809d0969001600a800505b5001e00a860f000a04cc043810f02b2001c00488ff11ce037403e80328013001c0008133002a183c0438005082a21ac421820701b9001e00a860f000204cc049810f02b2021c20a8413107205c442e400380b600540998003003e0564024846080070984003860f000200540028413000600244778a6500b61c9434f85c100ba082428180fb09ae30b454a400991da294c52a820b01f5000e307805b0e4a1a647cf80030029001e307805b0e4a1a5c79c86990cfe3e7c0008015000a04cc2c0822f004205640b48175048602b42038011000e1d2c23f816f019d001e392869f0b820e4c2f8800b0daa1b1435e805d0dad000e07881328003183c00a80030c12001c2668001002a000c3048261003e056400e80050266010430a8f3900620024048810908c1002600a8005000e007c030845d099a19340998015000a001c0018609003a098400f8159008215bc30f86a30062088c7cc8615126a188479c843704da00bc1f4830f02720e4417984170059001e001860904c2005400f815900b61c9434c8f9f026636542304003802a0014004805b0e4a1a6434f86970cfe170479c80030a7e116c1f98043006a2eec5e0816f0021000e15b8007002a011c0058c2d0622000c189803709e6019c038404787e60b6c021c05b0e4a1a7c2e0854f124e02042804035881601ba004c015000a00242328015003e05642a78087006a105c04980c11141002604c81330a9e001406482a10c5e190435882bd1a3a32e409784d708363e8429d844b034a3cc400f815902d2012400480e114e201647a54015802a181a020cd95182e0192004c54f1b2a0024024403f82b2030200ac01d002a0e22000c0010c6100f600081c4806f00045564035969a0304484403384420a847ea402f803e045c3c98169020d00b62ad82a3143e04547ec804304a500a615086151f3e3ce431f8113197100961778718802b00b40124011910a2d0c20b8896801318547cf8f390c7e20242cd40018066004419c8011006601342a580b30066004402680010052151c2c4858f0a2e002400a83ad04aa01cc15a81eb0c1a) (ReplayFast.packedGroup 5 0x2e62008c00b001a00e41c48011001600340018389007200940318013006e003e0078d70802302a400880030442006a00fc05b003200aa006c0131ae200dc018400b8072004c0ec8017001200dc1c4800b00e6008c0068021003e00ca010cbd700320172006c7f5009e00840068e971a3a1ad432283b280470884009802f0f8e1fd402780210fae0efc01187e70c7a12da017c05b00322edc1e28bd68017005c01d802f002235c40058035171d00ee1c48039002e00dc3fa804f001a34743578f9f1c2900be01c8017071200bc019c05b00322eda017c3890072005c00f802f00822f5a017c3890072007c00c8042803f157c1108385017a304c068401b9e66055c01280330755006600686c2802f006c009c03705e60074004801f01ae075c00b801f015200640098a17003e005c054805b0102347400680611775004e6b88019002e007c054805b00ce00d4037801304420204639810d0075004e02d80d70dda01ec00681d101a604bc06c80e70026398c0f48e6c8033035c00c801e802f035c02880411ae200f4126801f00de035c0eb8e0d005e02d40538825002e0f1476d403d807a00244a6403d8012252a00fc01d0712007c01cc00908c1007e02d8f870c2a3e7c310863f003e00e400f803d078a35c4209803516b900f600f8f871f3e18fc30a862106fe00e62e682a10089007e00f8f870c2a18846b88035007202f42e685e3114900e67c38f9f0c7e3df45ca401f9f0e187432b8d71006a007c1d58385105e00a67c38f9f0c7e0a84169401f873e35c40338f870c2a196c01480690a9a007c05e83b4803f35c401a882e802b076436e83771abe32dc01f400d801a137c004884109ae005404b804a802b003400484dd083e007426f848509ae076400f80151251007e26b80710036002401b800d09be00e43c18a2f11fa23940018b8b0152285200ac4cb003d003600e8015001a137c26e84d712520134265803d0dba01d201ec015001a137402684df125200e626581d9090a135c00fc01f0a210056020800d003a00dc0ff80390542137401e89a91ae202f40058015035e106c32082bd025e004a01ec00d003a00e426f8929090a076426585608073003426f801d1252137426b8097116900ce1d0839f00720902006c05b001a11541108557054202442e6808905a618fc34883b1008200ca013c02500060d8a00fc35b0ce20c5c17184c0801b003400f84d709ba015426f805f09960164013803d00870174020c0351ae100f61d680cc804f015426586dd0106014a006c01f09ba137c00d804909ae13347d081a50086185449a90470082003422e853b00ae343c013804700ba)) (q (ReplayFast.packedGroup 2 0x740014001803a005c01b80070026000c067860700b60e240008009000a0bcc1c480a9082620e40148892800b0dfc440802b1ad2119400282210d8611dc26b815f00e204ea001c389007208842af800b001a000c0138037003e0dfa001c00b001a000c22a8039002600dc1c480110172003c02d80190082) (ReplayFast.packedGroup 1 0x16c0308003000214f46b8801300da0ddc03580091a3e00b429b807900ee00542c985f50996135c1b5812f0292089434789da8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24422 : (runProg 6 (evenMask 217) (s24422,get4 s24422 0) p24422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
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
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h8 h23 h28 h30 h46 h64 h78 h79 h84 h92 h99 h102 h106 h108 h116 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s24422 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4901,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1174 71),(R Z5459 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2345 u110 110),(R Z5852 u127 127),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3503,Z6976,Z3503,Z3503⟩⟩,⟨⟨(R u8 (R u7 Z344 7) 8),(R (R (R Z5002 u78 78) u102 102) u106 106),(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨Z1479,Z5562,Z1479,Z1479⟩,⟨Z2611,Z6108,Z2611,Z2611⟩,⟨Z3806,(R Z7349 u108 108),Z3806,Z3806⟩⟩,⟨⟨(R u92 Z586 92),Z5245,(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5658 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6400,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨(R Z4420 u127 127),(R Z7729 u108 108),(R Z4420 u127 127),(R Z4420 u127 127)⟩⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),Z5361,(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R (R Z2082 u72 72) u102 102),(R Z5747 u102 102),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6704 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4808⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4941 u78 78) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 Z1239 57),Z5484,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2413,(R Z5870 u127 127),Z2413,Z2413⟩,⟨Z3572,Z7047,Z3572,Z3572⟩⟩,⟨⟨Z440,(R (R Z5018 u78 78) u106 106),Z440,Z440⟩,⟨Z1560,(R Z5583 u127 127),Z1560,Z1560⟩,⟨Z2669,Z6192,Z2669,Z2669⟩,⟨Z3863,(R Z7457 u108 108),Z3863,Z3863⟩⟩,⟨⟨(R u46 Z656 46),Z5283,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1829,Z5677,Z1829,Z1829⟩,⟨(R u57 Z2946 57),Z6472,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4636,(R Z7814 u108 108),Z4636,Z4636⟩⟩,⟨⟨(R u92 (R u84 Z1013 84) 92),(R Z5379 u106 106),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u46 Z2143 46),(R Z5765 u106 106),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u126 Z3301 126),(R Z6802 u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩,Z4832⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4962 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5505 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2467 46),Z5988,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3616,Z7158,Z3616,Z3616⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z5042 u78 78),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5610 u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2766,Z6272,Z2766,Z2766⟩,⟨(R Z4064 u78 78),(R Z7553 u108 108),(R Z4064 u78 78),(R Z4064 u78 78)⟩⟩,⟨⟨(R (R (R Z806 u72 72) u78 78) u79 79),Z5310,(R (R (R Z806 u72 72) u78 78) u79 79),(R (R (R Z806 u72 72) u78 78) u79 79)⟩,⟨Z1879,(R (R Z5708 u102 102) u106 106),Z1879,Z1879⟩,⟨(R u121 Z2962 121),(R Z6528 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4747 u78 78)⟩,⟨⟨Z1074,(R Z5411 u127 127),Z1074,Z1074⟩,⟨Z2244,(R Z5783 u106 106),Z2244,Z2244⟩,⟨Z3335,(R Z6876 u116 116),Z3335,Z3335⟩,(R Z4859 u106 106)⟩⟩,⟨⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R Z4982 u78 78),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5534 u102 102),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u121 Z2542 121),Z6040,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3722,Z7259,Z3722,Z3722⟩⟩,⟨⟨Z553,Z5209,Z553,Z553⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5641,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2852,Z6332,Z2852,Z2852⟩,⟨(R Z4276 u106 106),Z7654,(R Z4276 u106 106),(R Z4276 u106 106)⟩⟩,⟨⟨Z884,Z5337,Z884,Z884⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5727 u102 102),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z3034 57),Z6610,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4787⟩,⟨⟨Z1119,Z5429,Z1119,Z1119⟩,⟨Z2260,(R Z5816 u127 127),Z2260,Z2260⟩,⟨Z3430,Z6898,Z3430,Z3430⟩,(R Z4875 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4923 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1197,(R (R Z5463 u102 102) u127 127),Z1197,Z1197⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5857,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3519,(R Z6988 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z5006 u78 78) u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1497,(R Z5571 u127 127),Z1497,Z1497⟩,⟨Z2626,Z6126,Z2626,Z2626⟩,⟨Z3829,Z7383,Z3829,Z3829⟩⟩,⟨⟨Z609,(R (R Z5258 u102 102) u106 106),Z609,Z609⟩,⟨(R u99 Z1794 99),(R Z5663 u106 106),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2907,Z6418,Z2907,Z2907⟩,⟨(R Z4472 u102 102),Z7782,(R Z4472 u102 102),(R Z4472 u102 102)⟩⟩,⟨⟨(R u84 Z950 84),(R Z5366 u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u57 Z2095 57),(R (R Z5752 u102 102) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3200 126),Z6725,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4812 u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4945 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 Z1268 121),Z5489,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2428,Z5958,Z2428,Z2428⟩,⟨Z3579,(R Z7064 u108 108),Z3579,Z3579⟩⟩,⟨⟨Z456,(R Z5022 u78 78),Z456,Z456⟩,⟨Z1584,Z5590,Z1584,Z1584⟩,⟨Z2677,Z6224,Z2677,Z2677⟩,⟨Z3875,(R Z7483 u108 108),Z3875,Z3875⟩⟩,⟨⟨Z663,Z5296,Z663,Z663⟩,⟨Z1833,Z5691,Z1833,Z1833⟩,⟨(R u121 Z2950 121),Z6492,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4735 u78 78),(R (R Z7844 u108 108) u116 116),(R Z4735 u78 78),(R Z4735 u78 78)⟩⟩,⟨⟨(R (R Z1044 u5 5) u23 23),Z5387,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u46 Z2154 46),(R Z5769 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 Z3306 126),Z6833,(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4838 u102 102)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4966 u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u92 Z1328 92),(R Z5511 u106 106),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6000,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3635,(R Z7172 u116 116),Z3635,Z3635⟩⟩,⟨⟨Z529,(R (R Z5046 u78 78) u127 127),Z529,Z529⟩,⟨(R u92 Z1644 92),(R Z5615 u106 106),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2771,(R Z6288 u116 116),Z2771,Z2771⟩,⟨(R (R Z4080 u78 78) u102 102),(R Z7574 u108 108),(R (R Z4080 u78 78) u102 102),(R (R Z4080 u78 78) u102 102)⟩⟩,⟨⟨Z811,Z5314,Z811,Z811⟩,⟨Z1914,(R (R Z5712 u102 102) u106 106),Z1914,Z1914⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6572,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4768⟩,⟨⟨Z1079,Z5415,Z1079,Z1079⟩,⟨Z2248,(R (R Z5787 u106 106) u127 127),Z2248,Z2248⟩,⟨Z3351,Z6884,Z3351,Z3351⟩,(R Z4863 u106 106)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z4986 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5542 u106 106),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u121 Z2550 121),Z6048,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3753,(R Z7279 u108 108),Z3753,Z3753⟩⟩,⟨⟨Z561,Z5220,Z561,Z561⟩,⟨Z1715,Z5645,Z1715,Z1715⟩,⟨Z2858,(R Z6344 u116 116),Z2858,Z2858⟩,⟨Z4316,(R Z7674 u108 108),Z4316,Z4316⟩⟩,⟨⟨(R u84 Z894 84),Z5345,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5732 u102 102),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z3059 121),Z6656,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4794⟩,⟨⟨Z1125,Z5434,Z1125,Z1125⟩,⟨Z2295,(R Z5831 u127 127),Z2295,Z2295⟩,⟨Z3443,(R Z6913 u108 108),Z3443,Z3443⟩,Z4884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4929 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1213 84),(R Z5467 u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5862 u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3528,(R Z7007 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5010 u78 78) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1533 126),Z5575,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u99 Z2651 99),(R Z6154 u108 108),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3835,(R Z7407 u108 108),Z3835,Z3835⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z5268 u106 106),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R u99 Z1805 99),(R Z5667 u106 106),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R Z2925 u116 116),(R Z6434 u108 108),(R Z2925 u116 116),(R Z2925 u116 116)⟩,⟨(R Z4520 u102 102),(R Z7789 u116 116),(R Z4520 u102 102),(R Z4520 u102 102)⟩⟩,⟨⟨(R u92 (R u84 Z998 84) 92),(R Z5370 u102 102),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z2105,(R Z5756 u106 106),Z2105,Z2105⟩,⟨(R u126 Z3206 126),(R Z6744 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4817⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4950 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1276 121),Z5496,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2451 u79 79) u127 127),Z5970,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3594,(R Z7091 u108 108),Z3594,Z3594⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5032 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R Z1603 u79 79) u127 127),(R (R Z5598 u102 102) u106 106),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R Z2689 u20 20),Z6234,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3883,Z7506,Z3883,Z3883⟩⟩,⟨⟨Z770,(R Z5302 u127 127),Z770,Z770⟩,⟨Z1837,Z5696,Z1837,Z1837⟩,⟨(R u121 Z2954 121),Z6504,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4739 u78 78)⟩,⟨⟨Z1053,Z5397,Z1053,Z1053⟩,⟨Z2202,(R Z5774 u106 106),Z2202,Z2202⟩,⟨Z3321,(R Z6852 u108 108),Z3321,Z3321⟩,Z4843⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4972 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1363 u28 28),Z5516,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2506 u108 108) u110 110),Z6012,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3703,(R Z7198 u108 108),Z3703,Z3703⟩⟩,⟨⟨(R Z543 u67 67),(R Z5052 u78 78),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1659,(R Z5624 u127 127),Z1659,Z1659⟩,⟨(R u126 Z2809 126),Z6300,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4096 u78 78),(R Z7601 u108 108),(R Z4096 u78 78),(R Z4096 u78 78)⟩⟩,⟨⟨(R u65 Z843 65),Z5322,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1923,(R (R (R Z5716 u102 102) u106 106) u127 127),Z1923,Z1923⟩,⟨(R u57 Z3020 57),(R Z6588 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4775⟩,⟨⟨Z1104,(R Z5421 u106 106),Z1104,Z1104⟩,⟨Z2252,Z5800,Z2252,Z2252⟩,⟨Z3412,Z6888,Z3412,Z3412⟩,(R (R Z4867 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u8 (R u7 Z336 7) 8),(R (R Z4991 u78 78) u102 102),(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨(R u92 Z1439 92),(R Z5548 u106 106),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6060,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3763,Z7301,Z3763,Z3763⟩⟩,⟨⟨(R Z572 u28 28),Z5227,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1729,(R Z5649 u127 127),Z1729,Z1729⟩,⟨(R Z2873 u127 127),Z6358,(R Z2873 u127 127),(R Z2873 u127 127)⟩,⟨Z4356,(R Z7701 u108 108),Z4356,Z4356⟩⟩,⟨⟨(R u84 Z904 84),Z5350,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2061,(R (R Z5737 u102 102) u127 127),Z2061,Z2061⟩,⟨Z3079,Z6672,Z3079,Z3079⟩,Z4799⟩,⟨⟨(R u71 Z1158 71),Z5439,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u46 Z2300 46),(R Z5837 u127 127),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3469,Z6937,Z3469,Z3469⟩,Z4891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4937 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1221 84),(R Z5471 u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u46 Z2370 46),Z5866,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3566,(R Z7025 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5014 u78 78) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1547 u78 78),Z5579,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u99 Z2659 99),Z6172,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3859,(R Z7430 u108 108),Z3859,Z3859⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z5276 u106 106) u127 127),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R Z5671 u106 106) u127 127),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R Z2929 u116 116),Z6448,(R Z2929 u116 116),(R Z2929 u116 116)⟩,⟨(R Z4568 u106 106),(R Z7808 u108 108),(R Z4568 u106 106),(R Z4568 u106 106)⟩⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),(R Z5375 u106 106),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u121 Z2126 121),(R (R Z5760 u106 106) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6773,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4825 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4955 u78 78) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1282,Z5501,Z1282,Z1282⟩,⟨(R u46 Z2458 46),Z5978,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3610,(R Z7124 u108 108),Z3610,Z3610⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z5037 u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1614,(R Z5604 u102 102),Z1614,Z1614⟩,⟨(R (R Z2741 u54 54) u61 61),Z6248,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3988,Z7531,Z3988,Z3988⟩⟩,⟨⟨Z777,(R Z5306 u127 127),Z777,Z777⟩,⟨(R u99 Z1851 99),(R Z5704 u127 127),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u121 Z2958 121),(R Z6518 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4743 u78 78)⟩,⟨⟨Z1067,Z5406,Z1067,Z1067⟩,⟨(R u99 Z2226 99),(R Z5779 u106 106),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3326,Z6869,Z3326,Z3326⟩,(R (R Z4849 u102 102) u106 106)⟩⟩,⟨⟨⟨Z247,(R Z4977 u78 78),Z247,Z247⟩,⟨(R u92 Z1373 92),(R Z5520 u127 127),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u57 Z2518 57),(R Z6022 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3715,Z7232,Z3715,Z3715⟩⟩,⟨⟨Z547,Z5194,Z547,Z547⟩,⟨(R u65 Z1692 65),Z5636,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2826,Z6316,Z2826,Z2826⟩,⟨(R Z4116 u78 78),(R (R Z7628 u108 108) u116 116),(R Z4116 u78 78),(R Z4116 u78 78)⟩⟩,⟨⟨Z864,Z5328,Z864,Z864⟩,⟨(R u71 Z2007 71),(R Z5720 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3030 57),Z6598,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4781⟩,⟨⟨Z1113,Z5425,Z1113,Z1113⟩,⟨Z2256,(R Z5810 u127 127),Z2256,Z2256⟩,⟨Z3424,Z6893,Z3424,Z3424⟩,Z4871⟩⟩,⟨⟨⟨(R u8 (R u7 Z340 7) 8),(R Z4997 u78 78),(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨Z1461,Z5557,Z1461,Z1461⟩,⟨(R (R Z2586 u54 54) u58 58),Z6084,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3783,(R Z7328 u108 108),Z3783,Z3783⟩⟩,⟨⟨(R u92 Z578 92),(R Z5237 u106 106),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5653 u102 102) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2884,(R Z6386 u108 108),Z2884,Z2884⟩,⟨(R Z4384 u106 106),Z7722,(R Z4384 u106 106),(R Z4384 u106 106)⟩⟩,⟨⟨Z917,Z5355,Z917,Z917⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z5743 u102 102),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6684 u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R Z4803 u106 106)⟩,⟨⟨(R u71 Z1167 71),Z5447,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2310,(R Z5842 u127 127),Z2310,Z2310⟩,⟨Z3491,Z6953,Z3491,Z3491⟩,Z4896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4902 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1175 71),(R Z5460 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2346 u110 110),Z5854,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3505,(R Z6978 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z387,(R (R Z5003 u78 78) u102 102),Z387,Z387⟩,⟨Z1487,Z5563,Z1487,Z1487⟩,⟨(R Z2612 u116 116),Z6110,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3823,Z7362,Z3823,Z3823⟩⟩,⟨⟨(R u92 Z589 92),(R Z5246 u127 127),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5660 u102 102),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6404,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨Z4440,Z7770,Z4440,Z4440⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z5362 u127 127),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z2083,(R (R Z5749 u102 102) u127 127),Z2083,Z2083⟩,⟨(R u126 Z3195 126),Z6708,(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4809⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4942 u78 78) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 Z1242 57),Z5486,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2423 u15 15) u39 39),(R Z5871 u127 127),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3574,(R Z7049 u108 108),Z3574,Z3574⟩⟩,⟨⟨Z446,(R (R Z5019 u78 78) u106 106),Z446,Z446⟩,⟨Z1566,(R Z5586 u127 127),Z1566,Z1566⟩,⟨Z2671,Z6202,Z2671,Z2671⟩,⟨Z3864,(R Z7464 u108 108),Z3864,Z3864⟩⟩,⟨⟨Z657,Z5286,Z657,Z657⟩,⟨Z1830,Z5678,Z1830,Z1830⟩,⟨(R u57 Z2947 57),Z6476,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4648 u127 127),(R Z7833 u108 108),(R Z4648 u127 127),(R Z4648 u127 127)⟩⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z5380 u106 106),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u46 Z2147 46),(R Z5766 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u126 Z3302 126),Z6812,(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4835⟩⟩,⟨⟨⟨Z87,(R Z4963 u78 78),Z87,Z87⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5507 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2488,Z5994,Z2488,Z2488⟩,⟨Z3617,(R Z7159 u108 108),Z3617,Z3617⟩⟩,⟨⟨(R (R Z518 u3 3) u15 15),(R Z5043 u78 78),(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨(R u92 Z1637 92),(R Z5611 u106 106),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2767,Z6276,Z2767,Z2767⟩,⟨(R Z4068 u78 78),(R Z7561 u108 108),(R Z4068 u78 78),(R Z4068 u78 78)⟩⟩,⟨⟨(R (R Z807 u78 78) u79 79),(R Z5311 u127 127),(R (R Z807 u78 78) u79 79),(R (R Z807 u78 78) u79 79)⟩,⟨Z1888,(R (R Z5709 u102 102) u106 106),Z1888,Z1888⟩,⟨(R u121 Z2963 121),Z6530,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4748 u78 78)⟩,⟨⟨Z1075,Z5412,Z1075,Z1075⟩,⟨Z2245,(R Z5784 u106 106),Z2245,Z2245⟩,⟨Z3337,(R Z6878 u108 108),Z3337,Z3337⟩,(R Z4860 u106 106)⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),(R Z4983 u78 78),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5535 u102 102),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u121 Z2544 121),Z6042,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3729,(R Z7261 u108 108),Z3729,Z3729⟩⟩,⟨⟨Z555,(R Z5212 u106 106),Z555,Z555⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5642 u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2854,(R Z6334 u108 108),Z2854,Z2854⟩,⟨Z4292,(R Z7656 u108 108),Z4292,Z4292⟩⟩,⟨⟨(R Z885 u20 20),(R Z5339 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u71 Z2018 71),(R Z5729 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3046 121),(R Z6614 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4789 u106 106)⟩,⟨⟨Z1121,(R Z5430 u127 127),Z1121,Z1121⟩,⟨Z2261,Z5819,Z2261,Z2261⟩,⟨Z3433,(R Z6899 u116 116),Z3433,Z3433⟩,Z4879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4925 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u8 Z1198 8),(R Z5464 u106 106),(R u8 Z1198 8),(R u8 Z1198 8)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5859 u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3521,Z7001,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5007 u78 78) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1498,Z5572,Z1498,Z1498⟩,⟨(R Z2634 u35 35),Z6128,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3830,(R Z7384 u108 108),Z3830,Z3830⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5259 u102 102),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u99 Z1796 99),(R Z5664 u106 106),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2914,Z6428,Z2914,Z2914⟩,⟨(R Z4476 u106 106),(R Z7783 u108 108),(R Z4476 u106 106),(R Z4476 u106 106)⟩⟩,⟨⟨(R u84 Z952 84),(R Z5367 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u57 Z2097 57),(R Z5753 u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3201 126),(R Z6727 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4813⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4946 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1270 121),Z5492,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2429,Z5962,Z2429,Z2429⟩,⟨Z3589,Z7073,Z3589,Z3589⟩⟩,⟨⟨Z457,(R Z5023 u78 78),Z457,Z457⟩,⟨Z1590,Z5591,Z1590,Z1590⟩,⟨Z2678,(R Z6226 u116 116),Z2678,Z2678⟩,⟨Z3880,(R (R Z7484 u108 108) u116 116),Z3880,Z3880⟩⟩,⟨⟨(R u46 Z665 46),Z5299,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1834,(R Z5692 u127 127),Z1834,Z1834⟩,⟨(R u121 Z2951 121),Z6498,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4736 u78 78),(R Z7845 u108 108),(R Z4736 u78 78),(R Z4736 u78 78)⟩⟩,⟨⟨(R (R Z1046 u5 5) u23 23),Z5388,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R Z2160 u58 58),(R Z5771 u106 106),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3317,(R Z6835 u108 108),Z3317,Z3317⟩,(R Z4839 u106 106)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4968 u78 78) u102 102),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1339,Z5512,Z1339,Z1339⟩,⟨(R (R Z2502 u108 108) u110 110),Z6006,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3641,Z7182,Z3641,Z3641⟩⟩,⟨⟨Z535,(R Z5048 u78 78),Z535,Z535⟩,⟨Z1646,(R (R Z5616 u106 106) u127 127),Z1646,Z1646⟩,⟨(R u126 Z2800 126),Z6292,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨(R (R Z4084 u78 78) u106 106),Z7582,(R (R Z4084 u78 78) u106 106),(R (R Z4084 u78 78) u106 106)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5316 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1919 u102 102),(R (R Z5713 u102 102) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6580,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4770⟩,⟨⟨Z1082,(R Z5417 u127 127),Z1082,Z1082⟩,⟨Z2249,(R (R Z5788 u106 106) u127 127),Z2249,Z2249⟩,⟨Z3352,Z6885,Z3352,Z3352⟩,(R Z4864 u106 106)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4988 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5543 u106 106),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u121 Z2551 121),Z6054,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3754,(R (R Z7288 u108 108) u116 116),Z3754,Z3754⟩⟩,⟨⟨Z564,(R Z5221 u127 127),Z564,Z564⟩,⟨Z1723,(R Z5646 u127 127),Z1723,Z1723⟩,⟨Z2863,Z6348,Z2863,Z2863⟩,⟨(R Z4328 u102 102),(R Z7682 u108 108),(R Z4328 u102 102),(R Z4328 u102 102)⟩⟩,⟨⟨Z897,Z5346,Z897,Z897⟩,⟨(R u71 Z2023 71),(R Z5733 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3060 121),Z6664,(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4796⟩,⟨⟨Z1126,Z5435,Z1126,Z1126⟩,⟨(R u46 Z2296 46),Z5832,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3445,Z6923,Z3445,Z3445⟩,Z4887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4932 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1215 84),(R Z5468 u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5863,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3530,Z7010,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5011 u78 78) u102 102) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1535 126),(R Z5576 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u99 Z2655 99),(R Z6162 u116 116),(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3837,Z7417,Z3837,Z3837⟩⟩,⟨⟨Z644,(R Z5270 u106 106),Z644,Z644⟩,⟨(R u99 Z1808 99),(R Z5668 u106 106),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R Z2926 u116 116),Z6440,(R Z2926 u116 116),(R Z2926 u116 116)⟩,⟨(R Z4524 u102 102),(R Z7791 u108 108),(R Z4524 u102 102),(R Z4524 u102 102)⟩⟩,⟨⟨(R u84 Z999 84),(R (R Z5372 u102 102) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u121 Z2121 121),(R Z5757 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3208 126),Z6749,(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4818⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4951 u78 78) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1277 121),(R Z5498 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2452 u79 79) u127 127),Z5972,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3596,Z7101,Z3596,Z3596⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R Z5034 u78 78),(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5600 u102 102),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2719,Z6236,Z2719,Z2719⟩,⟨Z3885,(R Z7508 u108 108),Z3885,Z3885⟩⟩,⟨⟨Z771,Z5303,Z771,Z771⟩,⟨Z1838,(R Z5697 u127 127),Z1838,Z1838⟩,⟨(R u121 Z2955 121),Z6512,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4740 u78 78) u102 102)⟩,⟨⟨Z1056,Z5398,Z1056,Z1056⟩,⟨Z2212,(R Z5776 u106 106),Z2212,Z2212⟩,⟨Z3323,Z6858,Z3323,Z3323⟩,Z4845⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4973 u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1364 u28 28),Z5517,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2507,(R Z6014 u108 108),Z2507,Z2507⟩,⟨Z3706,(R Z7211 u108 108),Z3706,Z3706⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R Z5054 u78 78),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u1 Z1666 1),Z5626,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2813 126),Z6304,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4100 u78 78),Z7618,(R Z4100 u78 78),(R Z4100 u78 78)⟩⟩,⟨⟨(R u65 Z849 65),Z5323,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1925,(R Z5717 u102 102),Z1925,Z1925⟩,⟨(R u57 Z3021 57),Z6592,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4776⟩,⟨⟨Z1105,Z5422,Z1105,Z1105⟩,⟨Z2253,Z5804,Z2253,Z2253⟩,⟨Z3413,Z6889,Z3413,Z3413⟩,Z4868⟩⟩,⟨⟨⟨(R u8 (R u7 Z337 7) 8),(R (R Z4992 u78 78) u106 106),(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5549 u106 106),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6068,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3775,(R Z7303 u108 108),Z3775,Z3775⟩⟩,⟨⟨Z573,Z5231,Z573,Z573⟩,⟨Z1734,Z5650,Z1734,Z1734⟩,⟨(R Z2875 u127 127),Z6360,(R Z2875 u127 127),(R Z2875 u127 127)⟩,⟨Z4372,(R Z7703 u116 116),Z4372,Z4372⟩⟩,⟨⟨(R u84 Z905 84),(R Z5352 u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2062,(R Z5738 u102 102),Z2062,Z2062⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6674 u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,Z4800⟩,⟨⟨(R u71 Z1161 71),Z5441,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u46 Z2302 46),Z5838,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3470,Z6940,Z3470,Z3470⟩,Z4892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4938 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1226 84),(R (R Z5472 u106 106) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2401,(R Z5867 u127 127),Z2401,Z2401⟩,⟨Z3568,(R Z7031 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5015 u78 78) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,(R Z5580 u127 127),Z1553,Z1553⟩,⟨(R Z2661 u116 116),Z6176,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3860,Z7438,Z3860,Z3860⟩⟩,⟨⟨(R Z651 u79 79),Z5279,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5673,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R Z2930 u116 116),Z6450,(R Z2930 u116 116),(R Z2930 u116 116)⟩,⟨(R Z4572 u106 106),(R Z7810 u116 116),(R Z4572 u106 106),(R Z4572 u106 106)⟩⟩,⟨⟨(R u92 (R u84 Z1007 84) 92),(R Z5376 u106 106),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u121 Z2128 121),(R Z5761 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6775 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4826⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4956 u78 78) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1288,(R Z5502 u127 127),Z1288,Z1288⟩,⟨Z2461,Z5980,Z2461,Z2461⟩,⟨Z3613,Z7137,Z3613,Z3613⟩⟩,⟨⟨Z493,(R Z5039 u78 78),Z493,Z493⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5607 u102 102) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6252,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4012 u106 106),Z7533,(R Z4012 u106 106),(R Z4012 u106 106)⟩⟩,⟨⟨(R Z781 u15 15),Z5307,(R Z781 u15 15),(R Z781 u15 15)⟩,⟨Z1857,Z5705,Z1857,Z1857⟩,⟨(R u121 Z2959 121),(R Z6520 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4744 u78 78)⟩,⟨⟨Z1070,(R Z5407 u127 127),Z1070,Z1070⟩,⟨(R u99 Z2233 99),(R Z5780 u106 106),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3327,(R Z6870 u108 108),Z3327,Z3327⟩,(R Z4850 u102 102)⟩⟩,⟨⟨⟨(R u8 Z259 8),(R (R Z4978 u78 78) u127 127),(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u92 Z1377 92),(R Z5522 u106 106),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u121 Z2535 121),Z6026,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3716,(R Z7234 u108 108),Z3716,Z3716⟩⟩,⟨⟨Z548,(R Z5198 u106 106),Z548,Z548⟩,⟨(R u65 Z1694 65),(R Z5637 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2827,Z6318,Z2827,Z2827⟩,⟨(R (R Z4120 u78 78) u127 127),Z7637,(R (R Z4120 u78 78) u127 127),(R (R Z4120 u78 78) u127 127)⟩⟩,⟨⟨Z873,(R Z5330 u106 106),Z873,Z873⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5722 u102 102),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z3031 57),Z6600,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4782⟩,⟨⟨Z1114,Z5426,Z1114,Z1114⟩,⟨Z2257,Z5811,Z2257,Z2257⟩,⟨Z3425,Z6895,Z3425,Z3425⟩,Z4872⟩⟩,⟨⟨⟨(R u8 (R u7 Z341 7) 8),(R Z4999 u78 78),(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5558 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2607 u116 116),Z6092,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3789,Z7337,Z3789,Z3789⟩⟩,⟨⟨(R u92 Z580 92),Z5241,(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5655 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2885,(R Z6394 u116 116),Z2885,Z2885⟩,⟨Z4392,(R Z7723 u108 108),Z4392,Z4392⟩⟩,⟨⟨Z932,Z5357,Z932,Z932⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z5744 u102 102),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6688,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,Z4804⟩,⟨⟨(R u71 Z1169 71),Z5452,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2336,Z5843,Z2336,Z2336⟩,⟨Z3498,(R Z6955 u108 108),Z3498,Z3498⟩,(R Z4897 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4921 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1182,(R Z5461 u102 102),Z1182,Z1182⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5855,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3506,Z6983,Z3506,Z3506⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5004 u78 78) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1495,(R Z5565 u127 127),Z1495,Z1495⟩,⟨Z2613,Z6114,Z2613,Z2613⟩,⟨Z3826,Z7364,Z3826,Z3826⟩⟩,⟨⟨(R Z594 u108 108),(R Z5248 u106 106),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u99 Z1792 99),(R Z5661 u102 102),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6408,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨Z4448,(R Z7772 u108 108),Z4448,Z4448⟩⟩,⟨⟨(R u84 Z947 84),(R (R Z5363 u102 102) u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u57 Z2086 57),(R Z5750 u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3197 126),(R Z6710 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4810⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4943 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1245 57),(R Z5487 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z5872 u127 127),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3575,Z7059,Z3575,Z3575⟩⟩,⟨⟨Z452,(R (R (R Z5020 u78 78) u106 106) u127 127),Z452,Z452⟩,⟨(R (R Z1574 u15 15) u23 23),(R Z5588 u106 106),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨Z2672,Z6212,Z2672,Z2672⟩,⟨Z3866,Z7474,Z3866,Z3866⟩⟩,⟨⟨(R u46 Z659 46),Z5290,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1831,(R Z5679 u127 127),Z1831,Z1831⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6484,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4720 u127 127),(R Z7837 u108 108),(R Z4720 u127 127),(R Z4720 u127 127)⟩⟩,⟨⟨Z1023,(R (R Z5381 u106 106) u127 127),Z1023,Z1023⟩,⟨(R u46 Z2149 46),(R (R Z5767 u106 106) u127 127),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u126 Z3304 126),Z6823,(R u126 Z3304 126),(R u126 Z3304 126)⟩,Z4836⟩⟩,⟨⟨⟨Z141,(R Z4964 u78 78),Z141,Z141⟩,⟨(R u92 Z1317 92),(R Z5508 u127 127),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2489,Z5996,Z2489,Z2489⟩,⟨Z3619,(R Z7163 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z5044 u78 78),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R u92 Z1638 92),(R Z5613 u106 106),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2769,Z6284,Z2769,Z2769⟩,⟨(R Z4072 u78 78),(R (R Z7562 u108 108) u116 116),(R Z4072 u78 78),(R Z4072 u78 78)⟩⟩,⟨⟨(R (R (R Z808 u72 72) u78 78) u79 79),(R Z5312 u127 127),(R (R (R Z808 u72 72) u78 78) u79 79),(R (R (R Z808 u72 72) u78 78) u79 79)⟩,⟨(R (R Z1893 u5 5) u39 39),(R (R Z5710 u102 102) u106 106),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u121 Z2964 121),Z6532,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4749 u78 78)⟩,⟨⟨Z1076,Z5413,Z1076,Z1076⟩,⟨Z2246,(R (R Z5785 u106 106) u127 127),Z2246,Z2246⟩,⟨Z3339,(R (R Z6879 u108 108) u116 116),Z3339,Z3339⟩,(R Z4861 u106 106)⟩⟩,⟨⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R Z4984 u78 78),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5539 u102 102),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u121 Z2547 121),Z6044,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3742,(R Z7268 u108 108),Z3742,Z3742⟩⟩,⟨⟨Z557,Z5218,Z557,Z557⟩,⟨(R u65 Z1704 65),Z5643,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2855,Z6340,Z2855,Z2855⟩,⟨Z4296,Z7659,Z4296,Z4296⟩⟩,⟨⟨(R Z887 u20 20),Z5340,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2019 71),(R Z5730 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3047 121),(R Z6622 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4790⟩,⟨⟨Z1123,(R Z5432 u102 102),Z1123,Z1123⟩,⟨Z2262,Z5828,Z2262,Z2262⟩,⟨Z3437,Z6900,Z3437,Z3437⟩,(R Z4882 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4926 u78 78) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u8 Z1202 8),(R Z5465 u106 106),(R u8 Z1202 8),(R u8 Z1202 8)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5860,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3522,Z7003,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z5008 u78 78) u102 102),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1499,Z5573,Z1499,Z1499⟩,⟨Z2635,Z6138,Z2635,Z2635⟩,⟨Z3832,(R (R Z7393 u108 108) u116 116),Z3832,Z3832⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z5260 u102 102),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R u99 Z1797 99),(R Z5665 u106 106),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2920,Z6430,Z2920,Z2920⟩,⟨Z4484,(R Z7785 u116 116),Z4484,Z4484⟩⟩,⟨⟨(R Z969 u67 67),(R Z5368 u102 102),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u57 Z2099 57),(R Z5754 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3203 126),Z6733,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4815 u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4947 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 Z1271 121),Z5494,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2432,Z5964,Z2432,Z2432⟩,⟨Z3591,Z7076,Z3591,Z3591⟩⟩,⟨⟨Z459,(R Z5026 u78 78),Z459,Z459⟩,⟨(R Z1600 u79 79),Z5596,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2680,(R Z6228 u116 116),Z2680,Z2680⟩,⟨Z3881,(R Z7485 u108 108),Z3881,Z3881⟩⟩,⟨⟨(R u46 Z670 46),Z5300,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1835,Z5693,Z1835,Z1835⟩,⟨(R u121 Z2952 121),Z6500,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4737 u78 78),(R (R Z7851 u108 108) u116 116),(R Z4737 u78 78),(R Z4737 u78 78)⟩⟩,⟨⟨(R (R Z1047 u5 5) u23 23),Z5395,(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨Z2189,(R Z5772 u106 106),Z2189,Z2189⟩,⟨Z3319,Z6848,Z3319,Z3319⟩,Z4840⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4969 u78 78) u106 106),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1341,Z5513,Z1341,Z1341⟩,⟨(R (R Z2503 u108 108) u110 110),Z6008,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3663,(R Z7184 u108 108),Z3663,Z3663⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z5049 u78 78),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R u92 Z1649 92),Z5619,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R u126 Z2803 126),Z6294,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨(R Z4088 u78 78),Z7597,(R Z4088 u78 78),(R Z4088 u78 78)⟩⟩,⟨⟨(R u1 Z817 1),(R Z5317 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1920 u102 102),(R (R Z5714 u102 102) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z3018,Z6584,Z3018,Z3018⟩,(R Z4773 u102 102)⟩,⟨⟨Z1088,Z5418,Z1088,Z1088⟩,⟨Z2250,Z5796,Z2250,Z2250⟩,⟨Z3353,Z6886,Z3353,Z3353⟩,(R Z4865 u106 106)⟩⟩,⟨⟨⟨(R (R (R u71 (R Z333 u67 67) 71) u72 72) u79 79),(R Z4989 u78 78),(R (R (R u71 (R Z333 u67 67) 71) u72 72) u79 79),(R (R (R u71 (R Z333 u67 67) 71) u72 72) u79 79)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5545 u106 106),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2560,Z6056,Z2560,Z2560⟩,⟨Z3756,(R Z7289 u108 108),Z3756,Z3756⟩⟩,⟨⟨(R Z569 u28 28),Z5222,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1724,Z5647,Z1724,Z1724⟩,⟨Z2864,Z6354,Z2864,Z2864⟩,⟨(R Z4332 u106 106),(R (R Z7683 u108 108) u116 116),(R Z4332 u106 106),(R Z4332 u106 106)⟩⟩,⟨⟨(R u84 Z901 84),Z5348,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z2030,(R Z5735 u102 102),Z2030,Z2030⟩,⟨(R Z3069 u127 127),(R Z6666 u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩,Z4797⟩,⟨⟨Z1127,Z5437,Z1127,Z1127⟩,⟨(R u46 Z2297 46),(R Z5834 u127 127),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3446,Z6926,Z3446,Z3446⟩,(R Z4888 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4935 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1217,(R Z5469 u106 106),Z1217,Z1217⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5864,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3563,Z7022,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5012 u78 78) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1541 126),Z5577,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u99 Z2656 99),(R Z6164 u116 116),(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3854,(R Z7419 u108 108),Z3854,Z3854⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5271 u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5669 u106 106),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R Z2927 u116 116),(R Z6442 u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩,⟨(R Z4556 u106 106),(R (R Z7792 u108 108) u116 116),(R Z4556 u106 106),(R Z4556 u106 106)⟩⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),(R Z5373 u106 106),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u121 Z2123 121),(R Z5758 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6758,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,Z4822⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4952 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1279 121),Z5499,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2453 u79 79) u127 127),Z5974,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3608,(R Z7114 u108 108),Z3608,Z3608⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z5035 u78 78) u127 127),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5601 u102 102),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2735,Z6240,Z2735,Z2735⟩,⟨Z3886,Z7513,Z3886,Z3886⟩⟩,⟨⟨Z774,Z5304,Z774,Z774⟩,⟨(R u99 Z1845 99),Z5699,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u121 Z2956 121),Z6514,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4741 u78 78) u106 106)⟩,⟨⟨Z1058,Z5403,Z1058,Z1058⟩,⟨(R Z2213 u35 35),(R Z5777 u106 106),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3324,(R Z6859 u108 108),Z3324,Z3324⟩,Z4847⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4974 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u92 Z1370 92),Z5518,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u57 Z2509 57),Z6018,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3708,Z7221,Z3708,Z3708⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z5055 u78 78) u127 127),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u1 Z1668 1),(R Z5631 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2816 126),Z6306,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4104 u78 78),(R Z7619 u108 108),(R Z4104 u78 78),(R Z4104 u78 78)⟩⟩,⟨⟨(R u65 Z854 65),Z5325,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1928,(R Z5718 u102 102),Z1928,Z1928⟩,⟨(R u57 Z3022 57),(R Z6594 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4777⟩,⟨⟨Z1108,Z5423,Z1108,Z1108⟩,⟨Z2254,Z5805,Z2254,Z2254⟩,⟨Z3417,Z6890,Z3417,Z3417⟩,Z4869⟩⟩,⟨⟨⟨(R u8 (R u7 Z338 7) 8),(R Z4993 u78 78),(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨(R u92 Z1443 92),(R (R Z5550 u106 106) u127 127),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R Z2584 u58 58),Z6070,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3776,Z7314,Z3776,Z3776⟩⟩,⟨⟨(R u92 Z575 92),(R Z5234 u127 127),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1741,(R Z5651 u127 127),Z1741,Z1741⟩,⟨(R Z2876 u127 127),Z6368,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z4376,(R Z7719 u108 108),Z4376,Z4376⟩⟩,⟨⟨(R u84 Z906 84),(R Z5353 u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2064,(R Z5740 u102 102),Z2064,Z2064⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6680,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4801⟩,⟨⟨(R u71 Z1163 71),(R Z5442 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u46 Z2304 46),Z5840,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3471,(R Z6942 u108 108),Z3471,Z3471⟩,(R Z4893 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4939 u78 78),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1232 u72 72),Z5479,(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨Z2404,(R Z5868 u127 127),Z2404,Z2404⟩,⟨Z3569,(R (R Z7032 u108 108) u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5016 u78 78) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1554,Z5581,Z1554,Z1554⟩,⟨Z2667,Z6188,Z2667,Z2667⟩,⟨Z3861,(R Z7440 u108 108),Z3861,Z3861⟩⟩,⟨⟨Z653,Z5280,Z653,Z653⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5674,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u57 Z2939 57),Z6452,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4584 u106 106),(R Z7812 u108 108),(R Z4584 u106 106),(R Z4584 u106 106)⟩⟩,⟨⟨(R u84 Z1008 84),(R Z5377 u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2140,(R Z5762 u106 106),Z2140,Z2140⟩,⟨(R (R Z3234 u61 61) u64 64),Z6787,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4828 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4959 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1296,Z5503,Z1296,Z1296⟩,⟨Z2463,Z5984,Z2463,Z2463⟩,⟨Z3614,Z7139,Z3614,Z3614⟩⟩,⟨⟨Z503,(R Z5040 u78 78),Z503,Z503⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5608 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2757,Z6260,Z2757,Z2757⟩,⟨(R Z4056 u78 78),(R Z7535 u108 108),(R Z4056 u78 78),(R Z4056 u78 78)⟩⟩,⟨⟨Z803,Z5308,Z803,Z803⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5706 u127 127),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u121 Z2960 121),Z6524,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4745 u78 78)⟩,⟨⟨Z1072,Z5409,Z1072,Z1072⟩,⟨(R Z2238 u108 108),(R Z5781 u106 106),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3331,Z6871,Z3331,Z3331⟩,(R Z4854 u102 102)⟩⟩,⟨⟨⟨Z267,(R (R Z4980 u78 78) u102 102),Z267,Z267⟩,⟨Z1393,(R (R Z5532 u102 102) u106 106),Z1393,Z1393⟩,⟨(R u121 Z2538 121),Z6028,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3718,Z7242,Z3718,Z3718⟩⟩,⟨⟨Z550,Z5206,Z550,Z550⟩,⟨(R u65 Z1695 65),Z5639,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2830,Z6320,Z2830,Z2830⟩,⟨Z4240,(R Z7639 u108 108),Z4240,Z4240⟩⟩,⟨⟨Z881,Z5334,Z881,Z881⟩,⟨(R u71 Z2012 71),(R (R Z5724 u102 102) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3032 57),Z6606,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4784⟩,⟨⟨Z1116,Z5427,Z1116,Z1116⟩,⟨Z2258,Z5814,Z2258,Z2258⟩,⟨Z3427,Z6896,Z3427,Z3427⟩,Z4873⟩⟩,⟨⟨⟨(R u8 (R u7 Z342 7) 8),(R Z5000 u78 78),(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5559,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2608 u116 116),(R Z6094 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3800,(R Z7339 u108 108),Z3800,Z3800⟩⟩,⟨⟨Z583,Z5243,Z583,Z583⟩,⟨(R Z1761 u102 102),(R Z5656 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2888,(R Z6396 u116 116),Z2888,Z2888⟩,⟨Z4408,(R Z7727 u108 108),Z4408,Z4408⟩⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z5358,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z5745 u102 102),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z6694 u108 108) u116 116),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4806⟩,⟨⟨(R u71 Z1171 71),(R Z5453 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2342 u110 110),(R Z5846 u127 127),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3500,Z6965,Z3500,Z3500⟩,Z4898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4922 u78 78),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u8 Z1196 8),(R Z5462 u102 102),(R u8 Z1196 8),(R u8 Z1196 8)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5856 u127 127),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3517,Z6986,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5005 u78 78) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1496,Z5566,Z1496,Z1496⟩,⟨Z2620,Z6118,Z2620,Z2620⟩,⟨Z3828,(R Z7366 u108 108),Z3828,Z3828⟩⟩,⟨⟨Z599,(R Z5257 u127 127),Z599,Z599⟩,⟨(R u99 Z1793 99),(R (R Z5662 u102 102) u127 127),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6414,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨Z4460,(R Z7774 u116 116),Z4460,Z4460⟩⟩,⟨⟨(R u84 Z948 84),(R Z5365 u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u57 Z2091 57),(R (R Z5751 u102 102) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3199 126),Z6713,(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4811⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4944 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1248 57),Z5488,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2427 u15 15) u39 39),Z5956,(R (R Z2427 u15 15) u39 39),(R (R Z2427 u15 15) u39 39)⟩,⟨Z3577,Z7062,Z3577,Z3577⟩⟩,⟨⟨Z453,(R Z5021 u78 78),Z453,Z453⟩,⟨(R (R Z1579 u15 15) u23 23),Z5589,(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨Z2674,Z6216,Z2674,Z2674⟩,⟨Z3868,(R Z7475 u108 108),Z3868,Z3868⟩⟩,⟨⟨(R u46 Z661 46),(R Z5291 u127 127),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1832,(R Z5686 u127 127),Z1832,Z1832⟩,⟨(R u121 Z2949 121),(R Z6486 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4734 u78 78),(R Z7839 u108 108),(R Z4734 u78 78),(R Z4734 u78 78)⟩⟩,⟨⟨Z1032,Z5384,Z1032,Z1032⟩,⟨Z2151,(R Z5768 u106 106),Z2151,Z2151⟩,⟨(R u126 Z3305 126),(R Z6825 u108 108),(R u126 Z3305 126),(R u126 Z3305 126)⟩,(R Z4837 u127 127)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R (R Z4965 u78 78) u127 127),(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨(R u92 Z1326 92),(R Z5510 u102 102),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2500,Z5998,Z2500,Z2500⟩,⟨Z3620,(R Z7169 u108 108),Z3620,Z3620⟩⟩,⟨⟨Z523,(R Z5045 u78 78),Z523,Z523⟩,⟨Z1640,(R Z5614 u106 106),Z1640,Z1640⟩,⟨Z2770,(R Z6286 u116 116),Z2770,Z2770⟩,⟨(R Z4076 u78 78),Z7572,(R Z4076 u78 78),(R Z4076 u78 78)⟩⟩,⟨⟨(R (R Z809 u72 72) u79 79),Z5313,(R (R Z809 u72 72) u79 79),(R (R Z809 u72 72) u79 79)⟩,⟨Z1911,(R (R Z5711 u102 102) u106 106),Z1911,Z1911⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6570,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4750 u78 78) u127 127)⟩,⟨⟨Z1077,(R Z5414 u127 127),Z1077,Z1077⟩,⟨Z2247,(R Z5786 u106 106),Z2247,Z2247⟩,⟨Z3341,(R Z6880 u108 108),Z3341,Z3341⟩,(R Z4862 u106 106)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z4985 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R Z5541 u102 102) u127 127),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u121 Z2548 121),Z6046,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3752,Z7278,Z3752,Z3752⟩⟩,⟨⟨Z559,Z5219,Z559,Z559⟩,⟨Z1712,Z5644,Z1712,Z1712⟩,⟨Z2857,(R Z6342 u116 116),Z2857,Z2857⟩,⟨Z4308,Z7673,Z4308,Z4308⟩⟩,⟨⟨(R u84 Z892 84),(R Z5341 u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z5731 u102 102) u127 127),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z3058 121),Z6626,(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4793⟩,⟨⟨Z1124,(R Z5433 u106 106),Z1124,Z1124⟩,⟨Z2264,Z5829,Z2264,Z2264⟩,⟨Z3441,Z6911,Z3441,Z3441⟩,Z4883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4927 u78 78) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1209 84),(R Z5466 u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5861 u127 127),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3524,(R Z7005 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5009 u78 78) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1530 126),Z5574,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2637 u35 35),Z6150,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3833,Z7405,Z3833,Z3833⟩⟩,⟨⟨(R (R Z623 u5 5) u15 15),(R (R Z5267 u102 102) u127 127),(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,⟨(R u99 Z1799 99),(R Z5666 u106 106),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2924,Z6432,Z2924,Z2924⟩,⟨(R (R Z4516 u102 102) u106 106),(R Z7787 u108 108),(R (R Z4516 u102 102) u106 106),(R (R Z4516 u102 102) u106 106)⟩⟩,⟨⟨(R u84 Z997 84),(R Z5369 u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u57 Z2100 57),(R Z5755 u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3204 126),Z6742,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4816 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4949 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1274 121),Z5495,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2449 u79 79),Z5968,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3593,(R Z7078 u108 108),Z3593,Z3593⟩⟩,⟨⟨Z462,(R Z5027 u78 78),Z462,Z462⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5597 u127 127),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2683,Z6232,Z2683,Z2683⟩,⟨Z3882,Z7495,Z3882,Z3882⟩⟩,⟨⟨Z758,Z5301,Z758,Z758⟩,⟨Z1836,Z5695,Z1836,Z1836⟩,⟨(R u121 Z2953 121),Z6502,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4738 u78 78)⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R Z5396 u127 127),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z2196,(R (R Z5773 u106 106) u127 127),Z2196,Z2196⟩,⟨Z3320,Z6850,Z3320,Z3320⟩,Z4842⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z4971 u78 78),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1358,Z5515,Z1358,Z1358⟩,⟨(R Z2504 u110 110),Z6010,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3665,Z7196,Z3665,Z3665⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z5050 u78 78) u127 127),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1656,Z5623,Z1656,Z1656⟩,⟨(R u126 Z2807 126),Z6296,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨(R Z4092 u78 78),Z7599,(R Z4092 u78 78),(R Z4092 u78 78)⟩⟩,⟨⟨(R u1 Z823 1),Z5319,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1921 u102 102),(R (R Z5715 u102 102) u106 106),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u57 Z3019 57),(R Z6586 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4774 u106 106)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5420 u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2251,Z5799,Z2251,Z2251⟩,⟨Z3355,Z6887,Z3355,Z3355⟩,(R Z4866 u106 106)⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),(R (R Z4990 u78 78) u127 127),(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5546 u106 106),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2576,Z6058,Z2576,Z2576⟩,⟨Z3757,Z7298,Z3757,Z3757⟩⟩,⟨⟨(R Z571 u28 28),(R Z5224 u102 102),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1726,Z5648,Z1726,Z1726⟩,⟨(R Z2872 u127 127),Z6356,(R Z2872 u127 127),(R Z2872 u127 127)⟩,⟨Z4340,Z7699,Z4340,Z4340⟩⟩,⟨⟨(R u84 Z903 84),Z5349,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2042,(R Z5736 u102 102),Z2042,Z2042⟩,⟨Z3071,(R Z6668 u116 116),Z3071,Z3071⟩,(R Z4798 u127 127)⟩,⟨⟨Z1128,Z5438,Z1128,Z1128⟩,⟨(R u46 Z2299 46),(R Z5836 u127 127),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3447,(R Z6928 u108 108),Z3447,Z3447⟩,Z4889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4936 u78 78) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1219 84),(R Z5470 u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5865 u127 127),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3564,(R Z7023 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5013 u78 78) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1544 126),Z5578,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u99 Z2658 99),Z6166,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3858,Z7428,Z3858,Z3858⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z5275 u106 106),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5670 u106 106),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2928,(R Z6444 u116 116),Z2928,Z2928⟩,⟨(R Z4560 u106 106),(R Z7793 u108 108),(R Z4560 u106 106),(R Z4560 u106 106)⟩⟩,⟨⟨(R u84 Z1002 84),(R Z5374 u106 106),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u121 Z2125 121),(R Z5759 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3231,(R Z6760 u108 108),Z3231,Z3231⟩,Z4824⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4953 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1280 121),Z5500,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2454,Z5976,Z2454,Z2454⟩,⟨Z3609,Z7122,Z3609,Z3609⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5036 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1606,(R Z5603 u102 102),Z1606,Z1606⟩,⟨(R (R Z2740 u54 54) u61 61),Z6244,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z3976 u78 78),(R Z7518 u108 108),(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩,⟨⟨(R u8 Z775 8),Z5305,(R u8 Z775 8),(R u8 Z775 8)⟩,⟨(R u99 Z1848 99),Z5700,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u121 Z2957 121),Z6516,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4742 u78 78)⟩,⟨⟨Z1064,Z5405,Z1064,Z1064⟩,⟨(R Z2214 u35 35),(R (R Z5778 u106 106) u127 127),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3325,(R Z6861 u116 116),Z3325,Z3325⟩,(R Z4848 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4976 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 Z1372 92),Z5519,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u57 Z2512 57),Z6020,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3713,(R Z7223 u108 108),Z3713,Z3713⟩⟩,⟨⟨Z546,(R (R Z5056 u78 78) u127 127),Z546,Z546⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5632,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2825,Z6308,Z2825,Z2825⟩,⟨(R Z4112 u78 78),(R Z7621 u116 116),(R Z4112 u78 78),(R Z4112 u78 78)⟩⟩,⟨⟨(R u65 Z856 65),Z5327,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u46 Z1935 46),(R Z5719 u102 102),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z3029 57),(R Z6596 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4778⟩,⟨⟨Z1110,Z5424,Z1110,Z1110⟩,⟨Z2255,(R Z5806 u127 127),Z2255,Z2255⟩,⟨Z3422,Z6892,Z3422,Z3422⟩,Z4870⟩⟩,⟨⟨⟨(R u8 (R u7 Z339 7) 8),(R Z4996 u78 78),(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨Z1447,Z5556,Z1447,Z1447⟩,⟨(R (R Z2585 u54 54) u58 58),Z6080,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3780,Z7326,Z3780,Z3780⟩⟩,⟨⟨Z577,(R Z5236 u102 102),Z577,Z577⟩,⟨Z1754,(R Z5652 u127 127),Z1754,Z1754⟩,⟨(R Z2877 u127 127),Z6382,(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨(R Z4380 u102 102),(R Z7721 u116 116),(R Z4380 u102 102),(R Z4380 u102 102)⟩⟩,⟨⟨Z915,Z5354,Z915,Z915⟩,⟨Z2073,(R Z5741 u102 102),Z2073,Z2073⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6682 u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4802 u102 102)⟩,⟨⟨(R u71 Z1165 71),(R Z5444 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2308,Z5841,Z2308,Z2308⟩,⟨Z3489,Z6950,Z3489,Z3489⟩,Z4895⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4940 u78 78),Z35,Z35⟩,⟨Z1235,(R Z5480 u127 127),Z1235,Z1235⟩,⟨Z2407,Z5869,Z2407,Z2407⟩,⟨Z3570,Z7038,Z3570,Z3570⟩⟩,⟨⟨Z436,(R (R Z5017 u78 78) u106 106),Z436,Z436⟩,⟨Z1557,Z5582,Z1557,Z1557⟩,⟨Z2668,Z6190,Z2668,Z2668⟩,⟨Z3862,Z7455,Z3862,Z3862⟩⟩,⟨⟨Z654,Z5282,Z654,Z654⟩,⟨Z1818,Z5676,Z1818,Z1818⟩,⟨(R u57 Z2941 57),Z6460,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4624,(R (R Z7813 u108 108) u116 116),Z4624,Z4624⟩⟩,⟨⟨(R u92 (R u84 Z1010 84) 92),(R Z5378 u106 106),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u46 Z2141 46),(R Z5763 u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6789 u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,Z4829⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4960 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5504,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2465 46),Z5986,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3615,(R Z7141 u108 108),Z3615,Z3615⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R (R Z5041 u78 78) u127 127),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5609 u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2761,Z6262,Z2761,Z2761⟩,⟨(R Z4060 u78 78),Z7552,(R Z4060 u78 78),(R Z4060 u78 78)⟩⟩,⟨⟨(R (R (R Z805 u72 72) u78 78) u79 79),(R Z5309 u127 127),(R (R (R Z805 u72 72) u78 78) u79 79),(R (R (R Z805 u72 72) u78 78) u79 79)⟩,⟨Z1871,(R Z5707 u127 127),Z1871,Z1871⟩,⟨(R u121 Z2961 121),(R Z6526 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4746 u78 78)⟩,⟨⟨Z1073,Z5410,Z1073,Z1073⟩,⟨Z2243,(R (R Z5782 u106 106) u127 127),Z2243,Z2243⟩,⟨Z3333,(R Z6874 u108 108),Z3333,Z3333⟩,(R (R Z4858 u102 102) u127 127)⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4981 u78 78) u106 106),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5533 u102 102),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u121 Z2541 121),Z6038,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3719,(R Z7244 u108 108),Z3719,Z3719⟩⟩,⟨⟨Z551,Z5208,Z551,Z551⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5640,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2836,Z6328,Z2836,Z2836⟩,⟨Z4260,Z7652,Z4260,Z4260⟩⟩,⟨⟨Z882,Z5336,Z882,Z882⟩,⟨(R u71 Z2013 71),(R Z5725 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3033 57),Z6608,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4785⟩,⟨⟨Z1118,Z5428,Z1118,Z1118⟩,⟨Z2259,(R Z5815 u127 127),Z2259,Z2259⟩,⟨Z3428,(R Z6897 u108 108),Z3428,Z3428⟩,Z4874⟩⟩,⟨⟨⟨(R u8 (R u7 Z343 7) 8),(R (R Z5001 u78 78) u127 127),(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5560,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2610 u116 116),Z6100,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3803,Z7347,Z3803,Z3803⟩⟩,⟨⟨(R u92 Z584 92),Z5244,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R Z1762 u106 106),(R Z5657 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2897,Z6398,Z2897,Z2897⟩,⟨Z4416,(R (R Z7728 u108 108) u116 116),Z4416,Z4416⟩⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z5360,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R Z2081 u72 72),(R (R Z5746 u102 102) u127 127),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6698 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4807⟩,⟨⟨(R u71 Z1172 71),(R (R Z5454 u102 102) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2344 u110 110),Z5850,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3501,Z6973,Z3501,Z3501⟩,(R Z4900 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24422 ok24422)
