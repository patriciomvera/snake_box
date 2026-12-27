import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s13180 : Store4 := (node (node (node (node (node (lf 90117) (lf 16174817457) (lf 3162383) (lf 126456051843126)) (node (lf 3288604689) (lf 98530627489893313900199942) (lf 3342673) (lf 868442)) (node (lf 87971467575436) (lf 53332287234073) (lf 123151745351687) (lf 11140382740)) (node (lf 11879637129) (lf 131407076245678) (lf 1008892085149630492) (lf 15570911306))) (node (node (lf 73735) (lf 11437512784544503578646) (lf 3178785) (lf 15435874362)) (node (lf 29138736029715) (lf 1712269) (lf 3457393) (lf 6051162634893771505672)) (node (lf 35736342749209) (lf 1843297) (lf 136347495727115) (lf 7305631313796454940698)) (node (lf 783720904639398026) (lf 974947) (lf 11543314476) (lf 999913472794493008))) (node (node (lf 352267) (lf 1564735) (lf 3178801) (lf 136352327729216)) (node (lf 13745439023113) (lf 13893198023) (lf 83571944112152) (lf 93467615510536)) (node (lf 1008911880453030032) (lf 7181459523) (lf 83568655663128) (lf 15570599972)) (node (lf 8707709974640019669132) (lf 2097401) (lf 8855301945472603127860) (lf 8707709974640019669132))) (node (node (lf 1433745) (lf 106115691421873) (lf 3440961) (lf 6711623766)) (node (lf 1269787) (lf 15101206673) (lf 98965375451188) (lf 8191291192222633558024)) (node (lf 12148056227) (lf 61030076604459) (lf 774704904525938716) (lf 108863462883376)) (node (lf 11745452199) (lf 3318163) (lf 864791189785149494) (lf 11745452199)))) (node (node (node (lf 286739) (lf 3959857203) (lf 3293455) (lf 589882)) (node (lf 10805715085) (lf 126457663250566) (lf 3375461) (lf 15033204832)) (node (lf 103364831715468) (lf 6107521051) (lf 6711590923) (lf 104459510726676)) (node (lf 15637815461) (lf 202317723713584) (lf 1080949679992897564) (lf 14898937944))) (node (node (lf 1122439) (lf 12752183462) (lf 3326241) (lf 12885491776)) (node (lf 10182728842672787832836) (lf 5436465227) (lf 3252619) (lf 7305541231908302716936)) (node (lf 87045020344130017658339344) (lf 53332287299617) (lf 16644137080) (lf 15570518042)) (node (lf 1417261) (lf 8121147495) (lf 11543461932) (lf 1417261))) (node (node (lf 1400971) (lf 11732417495893667069982) (lf 3375413) (lf 704584)) (node (lf 48929945346057) (lf 16040714439) (lf 85770967367708) (lf 111059801817096)) (node (lf 2886000675) (lf 23891583012) (lf 10201137176) (lf 108862791794726)) (node (lf 3288719399) (lf 1941693) (lf 98962758090804) (lf 3288719399))) (node (node (lf 1433735) (lf 141300197744801) (lf 3162439) (lf 15033172054)) (node (lf 1269898) (lf 52232775721031) (lf 6711361547) (lf 7305631306099873546252)) (node (lf 30239724199971) (lf 1974509) (lf 98966515908636) (lf 108864402407486)) (node (lf 16040583343) (lf 3547567) (lf 100061598515254) (lf 16040583343)))) (node (node (node (lf 10872766598) (lf 169328347856932) (lf 3227925) (lf 7114276922)) (node (lf 11879456905) (lf 48933703852041) (lf 3539301) (lf 136354475212896)) (node (lf 6375612447) (lf 794653) (lf 126453166162010) (lf 108861718052886)) (node (lf 127555161342116) (lf 132507057856721) (lf 136349911810076) (lf 15973810286))) (node (node (lf 9739988966106397196292) (lf 1414164371814629402) (lf 3211559) (lf 12885606464)) (node (lf 84023517438318590189256710) (lf 5302214727) (lf 3449251) (lf 84671522357256)) (node (lf 123705863938201) (lf 123709957996704) (lf 8486313005409049673752) (lf 108862389141536)) (node (lf 26941055082509) (lf 7986798647) (lf 1080958476085919788) (lf 26941055082509))) (node (node (lf 9887652990688889487364) (lf 12886466734) (lf 3359031) (lf 15033172040)) (node (lf 48930482233353) (lf 62128917192777) (lf 85771235967004) (lf 15570370568)) (node (lf 93469629776035) (lf 13208400242012121219110) (lf 10201251864) (lf 122056931524646)) (node (lf 4228243499) (lf 17249018049) (lf 1035926877187637300) (lf 4228243499))) (node (node (lf 1187857) (lf 1153027620231151792) (lf 3342663) (lf 819286)) (node (lf 15944730714125) (lf 12618104419557713690646) (lf 1138746) (lf 114358605185036)) (node (lf 88859811120685952352403462) (lf 62129856929895) (lf 85769020981276) (lf 111063962566726)) (node (lf 11215908654132681342992) (lf 3227913) (lf 1008906378532274230) (lf 11215908654132681342992)))) (node (node (node (lf 1409392645) (lf 12617949348) (lf 3277079) (lf 7114358842)) (node (lf 14027202705) (lf 12175328513094792527882) (lf 3391851) (lf 131956831289446)) (node (lf 4228112407) (lf 15034212558) (lf 15033171979) (lf 7305766419586253045782)) (node (lf 1400875) (lf 141303419117745) (lf 94564711350316) (lf 936853182003937342))) (node (node (lf 9740205143287027277830) (lf 12953559197) (lf 3326247) (lf 1080969471202197568)) (node (lf 100065759912070) (lf 14027448523) (lf 3219847) (lf 6493992579054663139336)) (node (lf 123708011454609) (lf 6913040483) (lf 864774698050256920) (lf 91270471270436)) (node (lf 103915460059301) (lf 25233924214) (lf 136350985551916) (lf 103915460059301))) (node (node (lf 385055) (lf 35738356162593) (lf 3162431) (lf 15435874376)) (node (lf 10738671766) (lf 15101206735) (lf 94564711235595) (lf 855758701897170952)) (node (lf 55528894341157) (lf 16175145191) (lf 83569998069784) (lf 114360618450986)) (node (lf 7449600047) (lf 3162371) (lf 136351522422836) (lf 7449600047))) (node (node (lf 5435957261) (lf 5033746499) (lf 3178833) (lf 1117015860944044122)) (node (lf 1946329101) (lf 66526426882121) (lf 105560230330379) (lf 855760900920426508)) (node (lf 15503646887) (lf 131957436235950) (lf 85768618557468) (lf 15570878534)) (node (lf 12953460909) (lf 3178765) (lf 8855446061760190873654) (lf 12953460909))))) (node (node (node (node (lf 155653) (lf 16174686353) (lf 3211535) (lf 12214681654)) (node (lf 5436088337) (lf 98531217785703672605851654) (lf 3359063) (lf 16107044954)) (node (lf 103364831715482) (lf 66526963769369) (lf 1105992) (lf 13288128532)) (node (lf 15637815463) (lf 1974385) (lf 9150593952646429409308) (lf 13959364688))) (node (node (lf 188423) (lf 11437512780695877238806) (lf 3211553) (lf 868410)) (node (lf 29139004465171) (lf 1941645) (lf 3482023) (lf 6272523563778688778248)) (node (lf 53330676293663) (lf 53332690018385) (lf 1138788) (lf 91269800181786)) (node (lf 95669055742090) (lf 974899) (lf 94564711579692) (lf 95669055742090))) (node (node (lf 614411) (lf 35738356244535) (lf 3211569) (lf 123151745466440)) (node (lf 48929945346069) (lf 14966972619) (lf 83572212580376) (lf 96766150443016)) (node (lf 1335331) (lf 7181459491) (lf 1008889885857742872) (lf 93469628776486)) (node (lf 8707709976289488437388) (lf 2040040) (lf 105565196386356) (lf 8707709976289488437388))) (node (node (lf 1695889) (lf 106115691421857) (lf 3473729) (lf 737366)) (node (lf 50031738724379) (lf 16174948497) (lf 1116991671687872523) (lf 999873890375893000)) (node (lf 12148121765) (lf 1630363545429098538) (lf 774704904928591900) (lf 114361021104176)) (node (lf 12819226795) (lf 3350935) (lf 864791191127326774) (lf 12819226795)))) (node (node (node (lf 77978150488493595035746308) (lf 3959873587) (lf 3326223) (lf 6711590970)) (node (lf 11879456909) (lf 48933703852103) (lf 3391845) (lf 126458870415456)) (node (lf 2214846491) (lf 52232909840411) (lf 704523) (lf 87970996813846)) (node (lf 15637717129) (lf 202317723467824) (lf 10469802012) (lf 1900632))) (node (node (lf 1237127) (lf 12752183446) (lf 3178789) (lf 105559827857472)) (node (lf 47832447000599) (lf 5436465223) (lf 3375481) (lf 9126969352)) (node (lf 87046200935750735069642768) (lf 123710025113761) (lf 774702705502683160) (lf 855768597501820954)) (node (lf 26941055131685) (lf 8121147479) (lf 1008900881242652716) (lf 26941055131685))) (node (node (lf 1663115) (lf 106115691372719) (lf 3391797) (lf 737352)) (node (lf 18143619751945) (lf 16040845519) (lf 85768618082315) (lf 114358336749576)) (node (lf 3422871587) (lf 1892455) (lf 1008889885857857560) (lf 111061815083046)) (node (lf 4228259887) (lf 17181802684) (lf 1035926877187522612) (lf 4228259887))) (node (node (lf 1695879) (lf 106115557105825) (lf 3227975) (lf 126450683117654)) (node (lf 1286173) (lf 52232775720983) (lf 7114014731) (lf 91268860657676)) (node (lf 10846928735012479320070) (lf 16175177901) (lf 819740898920677404) (lf 114361960628286)) (node (lf 1450033) (lf 3383707) (lf 1008906378532159542) (lf 1450033)))) (node (node (node (lf 872488965) (lf 169328347856916) (lf 3162391) (lf 737338)) (node (lf 14026940553) (lf 1477229061658452038) (lf 3359079) (lf 131948912394340)) (node (lf 2080595991) (lf 191321466421276) (lf 136348770959450) (lf 114359276273686)) (node (lf 127554490237064) (lf 132507057660081) (lf 810742497637990444) (lf 7674737351848366751806))) (node (node (lf 79791760533807327459983364) (lf 1414162721943142426) (lf 3227943) (lf 105560230543424)) (node (lf 84023517546404981246148614) (lf 6375989323) (lf 3473785) (lf 7305604282303086018568)) (node (lf 106113677893777) (lf 140752589668512) (lf 98966247473176) (lf 114359947362336)) (node (lf 1351106279510458380) (lf 7986667575) (lf 11543543852) (lf 1351106279510458380))) (node (node (lf 11611119757) (lf 105565935550638) (lf 3522871) (lf 131948912345160)) (node (lf 88520954929289) (lf 12396644407632502259728) (lf 1116978478823964700) (lf 130851011411976)) (node (lf 1351717) (lf 13208400238163494748198) (lf 1008889886126374936) (lf 15570616358)) (node (lf 7449468971) (lf 17248952545) (lf 12080414772) (lf 7449468971))) (node (node (lf 1140957193) (lf 1153027620231151776) (lf 3457353) (lf 15435874390)) (node (lf 1946378261) (lf 53332287348809) (lf 105559827677195) (lf 9395961868)) (node (lf 12282290339) (lf 62129856929871) (lf 10469457948) (lf 114362497499206)) (node (lf 11216124826914795126800) (lf 3260681) (lf 100062269718582) (lf 11216124826914795126800)))) (node (node (node (lf 2483134469) (lf 1499191) (lf 3293463) (lf 131948912345146)) (node (lf 1543675923) (lf 13826089098) (lf 3441003) (lf 136354877866086)) (node (lf 6375596055) (lf 1835231) (lf 7114358795) (lf 855766398478565398)) (node (lf 58827831877675) (lf 9445818464107210014896) (lf 94565114003500) (lf 999903577189843006))) (node (node (lf 83572548509830) (lf 12685058221) (lf 3195179) (lf 12885721152)) (node (lf 12215050374) (lf 14027448519) (lf 3416479) (lf 90169080578056)) (node (lf 1008894837687255184) (lf 7181475939) (lf 8486367048604578218008) (lf 108862657576996)) (node (lf 95119232770189) (lf 206716307161176) (lf 98962757861428) (lf 95119232770189))) (node (node (lf 81605370723245044590002182) (lf 175926223028272) (lf 3350935) (lf 868424)) (node (lf 10268885128) (lf 16174948559) (lf 94567328940076) (lf 7453376393276635529224)) (node (lf 55528894275589) (lf 16712016103) (lf 10201366552) (lf 11409227818)) (node (lf 11879702699) (lf 3195139) (lf 100061329965110) (lf 11879702699))) (node (node (lf 2214731785) (lf 47833655337027) (lf 3211601) (lf 15033172058)) (node (lf 88521223397517) (lf 48934106505241) (lf 105562445267008) (lf 1044943974596919308)) (node (lf 11879637157) (lf 1080995317645164718) (lf 10469687324) (lf 130855172161606)) (node (lf 16174686381) (lf 3195149) (lf 100062672486454) (lf 16174686381))))) (node (node (node (node (lf 286725) (lf 8855301943827497320592) (lf 3244303) (lf 105557948629050)) (node (lf 5436219409) (lf 13826056326) (lf 3178845) (lf 16643981402)) (node (lf 846764701413228684) (lf 66526426767385) (lf 9060434006) (lf 13959299092)) (node (lf 15637733513) (lf 62129856716849) (lf 123155772080156) (lf 15570960464))) (node (node (lf 319495) (lf 105015642742935) (lf 3244321) (lf 16643981370)) (node (lf 29139004497941) (lf 129756332376204) (lf 3359091) (lf 6493884492663606050824)) (node (lf 35736342732825) (lf 53332690018337) (lf 15435874315) (lf 108861986488346)) (node (lf 94569476931722) (lf 811059) (lf 94565114232876) (lf 94569476931722))) (node (node (lf 1155211) (lf 35738356211759) (lf 3244337) (lf 6711590984)) (node (lf 18143619768329) (lf 16040714443) (lf 1008889888743620632) (lf 104462731952136)) (node (lf 2617548835) (lf 23891583074) (lf 83569595187224) (lf 96768163708966)) (node (lf 1433647) (lf 2105581) (lf 98962757976116) (lf 1433647))) (node (node (lf 1433739) (lf 106115691323553) (lf 3522881) (lf 123152013983830)) (node (lf 85232590831888008332066826) (lf 132506252353681) (lf 12214951990) (lf 7305586270103599759372)) (node (lf 98967590576290) (lf 1630363545428901930) (lf 94568469331996) (lf 11811881008)) (node (lf 16040452267) (lf 3449251) (lf 105565330604086) (lf 16040452267)))) (node (node (node (lf 1335431) (lf 1482805) (lf 3178773) (lf 704570)) (node (lf 14026940557) (lf 44535120453641) (lf 3424613) (lf 15033253984)) (node (lf 2214846487) (lf 794715) (lf 1138774) (lf 91269531746326)) (node (lf 15637815433) (lf 132507192074449) (lf 1035913683316555804) (lf 15972810840))) (node (node (lf 1368199) (lf 12282282134) (lf 3195173) (lf 1035933474257289280)) (node (lf 47832447049751) (lf 6376005711) (lf 3408249) (lf 82472499068936)) (node (lf 87046201075363972919787536) (lf 141302345490593) (lf 774702705905336344) (lf 91270202834976)) (node (lf 26941055131661) (lf 8121147447) (lf 123156845821996) (lf 26941055131661))) (node (node (lf 80999653353768227677749252) (lf 105565935550638) (lf 3473717) (lf 123152013983816)) (node (lf 48930482233365) (lf 1712209) (lf 85771235917852) (lf 9127526408)) (node (lf 11476967587) (lf 61029808136231) (lf 83569595301912) (lf 114360350015526)) (node (lf 7449485359) (lf 17249018097) (lf 12080332852) (lf 7449485359))) (node (node (lf 1695919) (lf 141300197630113) (lf 3260743) (lf 7114358870)) (node (lf 18143888236565) (lf 48934106488855) (lf 9329000506) (lf 7305703363693911605260)) (node (lf 10847144907794593103878) (lf 1941677) (lf 100066027552796) (lf 12751405118)) (node (lf 62126769446957) (lf 3178761) (lf 100062269603894) (lf 62126769446957)))) (node (node (node (lf 1409359877) (lf 1540277) (lf 3211543) (lf 123152013983802)) (node (lf 11879587985) (lf 1477229061658451976) (lf 3408231) (lf 868452)) (node (lf 4228112411) (lf 1826911) (lf 737291) (lf 10067050518)) (node (lf 127555161342088) (lf 141303419314385) (lf 819749697295401004) (lf 891817185730150462))) (node (node (lf 9740205138888510980100) (lf 12953559221) (lf 3260711) (lf 123158187999296)) (node (lf 84023517546408279848181766) (lf 7449731147) (lf 3539321) (lf 87970057289736)) (node (lf 123708011454621) (lf 1153045214564843680) (lf 100065759117336) (lf 10738139168)) (node (lf 97318390292645) (lf 2039929) (lf 8855473077860397006892) (lf 97318390292645))) (node (node (lf 774704907479523466) (lf 12819284142) (lf 3359035) (lf 136347495727176)) (node (lf 87971199107208) (lf 12396716473473078771728) (lf 10469212171) (lf 7305766411889671651336)) (node (lf 29140078338083) (lf 131407277777095) (lf 9150593950447406153752) (lf 130853024677926)) (node (lf 4228243495) (lf 17248952513) (lf 126455917625396) (lf 4228243495))) (node (node (lf 2214731789) (lf 1153027620231053472) (lf 3195211) (lf 16107044950)) (node (lf 18143888187405) (lf 66526963769431) (lf 105562445217856) (lf 15570403340)) (node (lf 15503515811) (lf 62129856929839) (lf 864776897476165660) (lf 13288276038)) (node (lf 11216124835161333678096) (lf 3293449) (lf 1035927976699150390) (lf 11216124835161333678096)))) (node (node (node (lf 2483200005) (lf 34638307581975) (lf 3162395) (lf 819258)) (node (lf 1812111379) (lf 1712331) (lf 3285391) (lf 16643981418)) (node (lf 6375858207) (lf 15034212558) (lf 131948912345099) (lf 8191210135125922136086)) (node (lf 90068884478223274941366282) (lf 9445818464107209818288) (lf 864785693569187884) (lf 8191291226307494019142))) (node (node (lf 106507) (lf 12685058205) (lf 3309867) (lf 126456722931776)) (node (lf 1253401) (lf 14966989007) (lf 3383707) (lf 91268592222216)) (node (lf 1008911880453062808) (lf 6778806339) (lf 864774698452910104) (lf 114360215797796)) (node (lf 8707709976289488486564) (lf 25233924184) (lf 864790090273521716) (lf 8707709976289488486564))) (node (node (lf 1187979) (lf 175926223028256) (lf 3375425) (lf 16107044936)) (node (lf 87971199107208) (lf 132506252353743) (lf 1116987273641295883) (lf 891787498916200456)) (node (lf 10773348923200854310916) (lf 16712081641) (lf 126454038577176) (lf 15570649130)) (node (lf 12819243183) (lf 3227907) (lf 100062672142390) (lf 12819243183))) (node (node (lf 3288473609) (lf 47834058006599) (lf 3244369) (lf 7114358874)) (node (lf 103914654638235) (lf 66526426882073) (lf 1116998268757737483) (lf 10066509844)) (node (lf 11208532105) (lf 131957436039342) (lf 1116978477548650524) (lf 114362765934666)) (node (lf 132504104607917) (lf 3244301) (lf 1080963973644058678) (lf 132504104607917))))) (node (node (node (node (lf 286731) (lf 3691421747) (lf 3260687) (lf 6711476282)) (node (lf 9731940489) (lf 15436669062) (lf 3318163) (lf 1080987063388242016)) (node (lf 103364630364300) (lf 6376087627) (lf 9328869462) (lf 720916)) (node (lf 11879620745) (lf 202317723713616) (lf 85769021325340) (lf 130855843250256))) (node (node (lf 581639) (lf 104465886920854) (lf 3277089) (lf 105559827742784)) (node (lf 29138736029701) (lf 1695823) (lf 3391859) (lf 76974940848136)) (node (lf 35736342700049) (lf 53332689952801) (lf 16643981323) (lf 10335485978)) (node (lf 95668988559498) (lf 203417570787378) (lf 94565114265644) (lf 95668988559498))) (node (node (lf 1269899) (lf 35738356211743) (lf 3309873) (lf 136347495612488)) (node (lf 48930482233367) (lf 14966972615) (lf 83572212662296) (lf 108860778528776)) (node (lf 2885984291) (lf 195719848542244) (lf 1116976278525247512) (lf 104464745218086)) (node (lf 3288719403) (lf 2105533) (lf 12080185396) (lf 3288719403))) (node (node (lf 1695883) (lf 141300197744817) (lf 3547567) (lf 1117015860944044118)) (node (lf 10470252682) (lf 1080987069898670224) (lf 9060401210) (lf 7305604284502109274124)) (node (lf 1368103) (lf 1630361895557480490) (lf 810733701544968220) (lf 15570698288)) (node (lf 12819226791) (lf 3482023) (lf 100061330079798) (lf 12819226791)))) (node (node (node (lf 1335435) (lf 29140480991253) (lf 3195157) (lf 6711623738)) (node (lf 10805715081) (lf 48933166964745) (lf 3457381) (lf 131956428636256)) (node (lf 4228128799) (lf 745501) (lf 9328951386) (lf 104463671476246)) (node (lf 96768164659336) (lf 132507191877809) (lf 10469851164) (lf 130856782774366))) (node (node (lf 1630343) (lf 1414164371814629418) (lf 3162407) (lf 105560230510656)) (node (lf 84022336846697872777953286) (lf 7449747535) (lf 3424633) (lf 7305586267904576503816)) (node (lf 106113677893785) (lf 140752589668560) (lf 810731502521712664) (lf 104464342564896)) (node (lf 24741897609229) (lf 7986798679) (lf 94565114347564) (lf 24741897609229))) (node (node (lf 9887580933094851559428) (lf 12886466742) (lf 3522869) (lf 1117015860944044104)) (node (lf 48929945329673) (lf 62127843434569) (lf 1035913685531148316) (lf 122054918258696)) (node (lf 11476983971) (lf 13208400242012121219142) (lf 1116976278525362200) (lf 11140792358)) (node (lf 3154468903) (lf 17249018081) (lf 123157382692916) (lf 3154468903))) (node (node (lf 927837190414745734) (lf 869299194305052832) (lf 3293511) (lf 131948912345174)) (node (lf 2214830107) (lf 52232641372183) (lf 136347495383051) (lf 108861046964236)) (node (lf 10847144912193109417990) (lf 1957999) (lf 85768618328092) (lf 15570812990)) (node (lf 62126769446929) (lf 3211529) (lf 12214403126) (lf 62126769446929)))) (node (node (node (lf 2483101701) (lf 1482916) (lf 3227927) (lf 15033172026)) (node (lf 14027071633) (lf 12175256455500754599946) (lf 3457383) (lf 16643981412)) (node (lf 6375596059) (lf 53332690034775) (lf 1080987063388209159) (lf 15570485270)) (node (lf 127555161325704) (lf 132506789224625) (lf 94563771826220) (lf 8191246185913173721150))) (node (node (lf 9740205143286557491204) (lf 12953559213) (lf 3309863) (lf 105560230625344)) (node (lf 10201784454) (lf 7449731143) (lf 3187075) (lf 6272631650169745866760)) (node (lf 123708011454617) (lf 140752589553824) (lf 10201022488) (lf 15570567200)) (node (lf 97318390292621) (lf 206716307161176) (lf 11543593004) (lf 97318390292621))) (node (node (lf 253969) (lf 1581121) (lf 3391803) (lf 819272)) (node (lf 87971199107208) (lf 101553901350691461298454544) (lf 10470121500) (lf 7674701293364533772296)) (node (lf 55528894275619) (lf 127558852591782) (lf 1035911484024848408) (lf 108863060230186)) (node (lf 7449468967) (lf 17248821441) (lf 12080463924) (lf 7449468967))) (node (node (lf 3288473613) (lf 1153027620096835744) (lf 3244363) (lf 16643981398)) (node (lf 2214830101) (lf 53332287348761) (lf 105560230330375) (lf 7305766414088694906892)) (node (lf 12282355879) (lf 131957436235982) (lf 10469572636) (lf 122059079008326)) (node (lf 12953460911) (lf 3326217) (lf 12214517814) (lf 12953460911)))) (node (node (node (lf 1105927) (lf 11437512784544503578662) (lf 3195163) (lf 1080990361923141690)) (node (lf 1812127763) (lf 1663117) (lf 3441009) (lf 136355548954736)) (node (lf 1318945) (lf 1827022) (lf 131950724382820) (lf 7674737329858134196246)) (node (lf 783720904639398026) (lf 9445818463007429755056) (lf 94564711465004) (lf 999907975236354118))) (node (node (lf 221195) (lf 12684992669) (lf 3391789) (lf 12885770304)) (node (lf 18143619768341) (lf 16040730831) (lf 83571943604235) (lf 6494019600652427411464)) (node (lf 1008911880453062800) (lf 7181492323) (lf 105563317338136) (lf 11006574628)) (node (lf 8707709976289488486540) (lf 17181909224) (lf 8486367063997741006900) (lf 8707709976289488486540))) (node (node (lf 1187975) (lf 175926222913568) (lf 3408193) (lf 16643981384)) (node (lf 10738671752) (lf 16175079633) (lf 98962757812235) (lf 8191246156226359771144)) (node (lf 10773348927598900822020) (lf 136355549880550) (lf 10201415704) (lf 1071984266072408106)) (node (lf 16040468655) (lf 3293443) (lf 864791188845625398) (lf 16040468655))) (node (node (lf 5435957257) (lf 56630687899719) (lf 3293521) (lf 819290)) (node (lf 103914654638221) (lf 66526963769417) (lf 12886040640) (lf 10737680404)) (node (lf 15637733541) (lf 1080995317645164718) (lf 10469720092) (lf 13556711498)) (node (lf 12953460881) (lf 3293453) (lf 12214632502) (lf 12953460881))))))
set_option maxRecDepth 524288 in
private def p13180 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xfbc1fd848e8fcb008c3f24837870a07d241ac23d042920ce029810883bb09dc0ee833690630ce41a3482f83f209da227c44f042106ce01e8041036520b61eb832e90570f4c1e54235846a0852139c13504e520a61ea820104ed209e0f1825086cb010c020836488c3118412e41b383da06ca412c209046512be0a681a086cf010c0208366893712bc24d482383f209c21b3c33b06cd20860f18254856b010c15a8400903f03d402647eb809a1fac095481181be02e20cec1ab028e0672136c21d01361f6420c80ae84d709b413583ca901f0ab4200439981e2013a1c9c39907260f2a3ffc073002600c20eec1dd101d1fee1b483ca8feb0ca416947eb87f6108a3ddc1e90f751fa624382d28fbf0b1c142443d810203d400c843c895312a4018422f841208ba21ec1ad087902a607880a8897b0aec1424395865204aa1c8c39507220f2a25dc06104a110360588413081910d6200843489730fc401a443b83d20dfa0cec1c70876067225bc0ff00a9093612b824c89630fc4018440f802a103c018443d809a10f40ce4411882202a208bc1170801129603b801b03621292254c3ef07f6013a237c46f0505129601e87e8880f00f4203441b804a106a251c3ad0fe90f8e15883e2893b07243fd40058396001224bc10d1021000e086800289270aac3ef448f807a1ffa246c1cf0fd500d60108034806300840184037804200da019c021006505ae012816a80a300f4028419d80820672072c03f01c90a0e0138282809b00f4026429980860a62140c027050105c6012817082df00940b740b1804602c2059c023016502d601180b4815f008c057429780860a5a027c03d009d119e258848c887f12ec21f43dd89520f72208c4a90821100625b840087b312dc1ec446588ce1192227c467089d1216251849688e7128c23944818946123a1d3c4bd074d116e25e8492885b116c2404427893a109a1edc4b907b50f7e25c842c874f12941d34313890a0c4a005c3df00150f761ee800a87b70f6c00543d987b2002a3ecc0250fb106e602481b8833f01240cf47b5812e1ed20d3c049034d068602481a0834b01240d240b9805602e205dc02b017500ee014803a816f00ac05b4287805e0a1a144c02f05110a160178284903b07a43f9440f87de12e420780a8903708dc0de47c187ae1f0240cc36d0379205e0e5808104b207c240ac23704e1204e1eb82370f5109d619587b884df09d41e3826e883b12dc20e47cf807a01dc0d8801b009910de00587cf086d204604d80bf015d101e0d880770fad05b6012816c80b7101c02d480f81320af4037480d83ee01ba405c2590251202623483ec87c7008402183e30fb51fee01087fa892b0d3c01c84948fb3073c3ec4475897211d2403c09500dd201604a813a8fcb016c3f280b0844b089412a429b80960a6a401c47905a5200615e831e8fff004c02847fb83ea1f0c3ec47db8552008413c87da8fbf00843edc28d0505102e205805a894f0c9c3fd448787e211f2200c40100b5106e3ed816c807312ec25383a6801301ec01080388007031403d81c90005001612c81f4800700840018487086e05ac00480050fbd000e01083f50836000a3fec1dd04a91f86005805b0fc20f6a3fcc14d0ff111c622d84708807100c02d47b180b61ec416947fb80b60b5c3d8c7b10801078602481e08ff301240da81a488af12ec22b443d887a121c1ff4461895e11820f0c14f03c2069a3e7c48707bd11563e78454895f12c425744098812016a3fbc20904250fae1f584548f971f2c108438d841208421bec1e9057e0e341be47f5841208c422a84bd09560ee23f9c2bf00dd10ce254843287e312a41f847f1807a06c402847e78f960ee221dc43b0fce07ca3e8c7d107710fee25c83fa8fab1f540f947eb808200940a487eb033a10c425c843a8fdf04d413b4055808a01521f1c47100b60f8c2054405880a016a3f6c05b05061014235c4a908d511be21b848708dd1fae0a4816c8c3f066c30f40038062000c05747e9809a07c41fd87e78972110a223c44700b5105e25484168fcb105c2548404888f101c3de80ae87c30f842234413896e104a3f1c0310943016c25083ec885f12dc217441f8972107a234c4b708d11f8625c8402886b108409540e7808e039a20cc419093a10d23efc0af0062104c25b83ec834701240d147dd87c210da24cc4bb09311f6e21b805b07c210220d1c1e303451f660a4816a8faf07c43eac05b0882128625b840087cf0f9c25040e9808e03a2229c1e904a10fa61f484528893112422a47c58f8a11523e9c3bb0fa3084c3e5c4ad089712ec22543e5895e0f94230825a88bb1f2c12843bf86ba0efa1f5c3eb08b91f3e1f5845d04b91f3612e822108ba114625e84508f9701b418e4449897a11223e4c20704251f1e05582208ac30c442b043d187a20f023e2c4bd0955120e172833683df12f4241412783de049c12f41b983c206820cfc14d0372067a3e1c42f096e110222cc4b708b11f0611b83ca8f7f018c09d47bd893a1062160c02f05820a123ddc2cb00dd1ee615e83188f6f023c069813a8f6b0cac3d9c2bd05cd1ec625b84788f5f00a4049803a8f5b0ee41a387ab895a122e25d848a8f530db41e547a7879e0f023d2c3ad07751e8e0f6838a8be3082c121822e8bd717ac2f382ff0be117ae17a82f90bd5) (ReplayFast.packedGroup 6 0xd6c1e144e9875a180a273c7ad095a0e9443243a382b220fc430821987460862264c3110d1913062608679061e160a260c30d062215f225fc7ab076d12e6040886687cb0f941dc449b8936127a20cc1eb083112de103886a8963022402a434f84fe0be41dd84b3090a0d3a24ec20707620e9a24bc203073d0f8e16f83e288930804138443d82b2103620687a4877f0f341df441f840202a220cc11f04bd105e09b833288270564207c2070421103610387ca84270ef4256844b0fee084c10385dc87fb0ff432683050aa50ff617f83030a890fe6121883a801b003428143f581c220921f1c3d3065d00ae19f83a900550e5e04b82e6866b0f4c19a42c585b60b1405440dd902203721c8c82508920e321c5c27f069d0dee43787a486f301fc25c437780ea1faa1aac085106d09b608c826c8617071c21e427d80fe0f8a13dc07d093906e600d87f0836b006440f400581020012017c08b005d035e00c80d6833f0f5442f417183c6067a0b4c4e9029f00fc020882482930b2c0f2806e81ff022425b40fd871620f41de40db83ca0dea06ac14902e1031e37c872a81870ebc1d5869a818319641b8865a816b106405a40af828a07540b540a987aa0e72035c355108101a60a781b880bf0ddc036837880a30f7c218402f836e0152016c339005721a41dc4029869a215a00fc7dd02d900363558029001a007c06080c30d99007e017802b00521ab41478714801b21c43558029005602a4356809b005a1af4017806b00be007c15086a700320a7436482b104f2031c17380af0d6a003420a80d502261ac407e8390801b00f401680290d7a01a400f800d07f60f6c07f81450d821aec0d081a9036a014403b86c281ab02a401486ab00561ab4017809b01620bb436640af803200f404d810d01ae01d41fe83f9082e0f742008169015d031e06380a9005e00ac014832b0d9a036c36782e90981031e014802b01521ab401780d50d6a031c36640a9815201cc017828f10e20a8437940a98d560054018802f051a1aac00a8069005a00ac00f800d07de0fec05487530e2e1e1404d829d05421e0437a827900a203fc0d481a10eb902a643880a9005e0a3c0158715005e0a3c014802f0056036c42e832b0f120bbc26040a987da104c1f786ab002a00bc147802d005600a400f80d5097e09ec39a87150e9e0a7424b810d01361dfc1588279015109ee01486ab0056035425f83ed08260fbc017828d002a00b400f87330e261d3424b810d013602c413d827d015302a41ed40f182360bbc05840a982d21002017c0a90d5600ac0178711018203c401488730dd21dd406d885d06560c2c3bb424d83da097a078c02f0e621b9c12680f101521aac015802f0e3e026c065807b081d093607586ab01ce03b4017872481e300bc01580f1021a1c42078c06b00be03c417380a90d5600bc01682a1081a1d241cb8383019601ec00a8069005e00ac00f803107da0fbc1fa841307f60f8406b86e50dda125c00281c903ea086c12686f6881b0a8405486ab019601ec00a802f00620fbc1fd80d70df503c605486ab019601ec00a80f1065b12c421240f1864202a435580cb00f600bc09580eb0542039c078430b85d61302054c02f00521aac43680a90db9035e07a80d681ff01040a483da81af01d402740a9805200bc01586af018602a435480ff0d66039c07d80d681ff03fc264850501c6139a07fc029005e00ac35780c30136044c0588415083e02a435480eb01ca0a7c36d830b0dbe03fc06bc0d7098103fe151806b01fe0f2c1968318815300a4017802b0d5e026c07486b302261034054486d805200bc01586af0dba0bac43686de8153006405440fd81fa039a43dc14502d521d60cd85f08d5700a43558875051e1c1a43ac02f0e0521c6017887110e721d4439877490f3052420d487790920d2243ac28f051a1e0a439c2910ee521c601780290d8e1b3414586ca90df12b422587c890db01ac18f486b876e21a61d384aa818f031c17684c08e43069c3ad46e98f160e4e147877887230e441c981948dcf00bc01488690d8e0a443ba40f18dce1c8407886e88dcf03d407686e690d30a3414580290d99219e0a2885a852f09e414b486588960842431c339068921860ac834888231044027485f846e07f413b470b843220c237fc6cd018e1ab237ec6ff018a032c37e46ff8dfe0304385485d80be050409d823900d60e441734833847e20ca42dc1c908351f3608981150f9921660a2885783ae05b225cc2d3097211f242ac087007508960f3822490a7018c030838082e3073c0b8485188c20ef2427c3d3109b0b7c19b449f86760d120dfc23f06da014c0df44918e861d2c1b0875488cf119c24f444f86760d1c10cc44f0921058e0b1821890971d7437a81ad0ecd1f8613c87e08e130da438448498902113227fc237008a01240fe84fe8f8f01140238106820b08e4022804702091c26025804505be0a92289c33b068d041609a810487670ecc3e344d389a60c3c28944ff86d606fa272c4e5048613fa1f4c3ad07d11be638480f10df10fa611083bb07d212d2423c2e70549123e009848f00652116022804702620412421c045008e0412417c237105d21061648288907f0d2424dc7ab07710d8e24d8362907b0f9c259483b88c21e920cec3610339104620883fc907301240f1806e891f)) (q (ReplayFast.packedGroup 6 0x340b0425d801a201a0f5c00d1071042e00687ba80df00340374011801a0042077c19903d606fa072c1530efd027e105849304860fa4085825d013e03bc072841d062507b612183ad09460f9423080e103da047c3f5859e81ff0b7c1b483e3066e03fc161477f83f2070a397c131106517de1b6805303810bde17b85f68e3b014c38dc0e9020d0e2e19f838a8e33054c0e146f787ae08e43f7428185560a0236ec01306f1096e121825b0be10e261d4837107111ae635c871c838708fc029836d0385015e02b80328d5f1abc38a42ed85da1d3a36dc6b90e350dce1b982cf070d0b9604d82e488730eac21c46b98d720bbc17587948d731e5c176879a8c9f009c15b87ec873300641cc439d855e0e1416b42e582321ae2033c3a900cd05ae172839c816b046410e80b502d505260248148822f00fc08b464780fa00840e682b70fc5184e18b86488a8f0d7c3c54031802a01ec065803085ef0c0c32782f70a8d006e3c6873f0f061dd400d874e8bef0c0c2a786470602199a2b9c2e905d61c622b6c0550549115612184550925152e309830f0ae5079e11581e7045912be187856c8927090c11841d183aa07443a14439875a17da124c0971039047608e824882d707540b5441780ee1b6a14bc2b1052d0e9604c83a487970f5c20b43a187ae1bda1c7c099071d07f60fe83a08283034c0a040c3876a030a1aac2af0a950d3e1d5834e805b0ea401642c586d20b12160c2c1097a0a92058c1130161075e0d686dc8247008c08c84088037006c09186f280370514014842f07da006c01a86cd0f161b940c68764824712bc0a28029087211c41a6877f08661114216843103ae0adc01382790fb60f2c366876510aa02141aa872f0926106c09187348eff00f402186f3095f0a7c3bf449381a61c1c38a801d01360f6a1e5c34d10b210e423884930d9a099e0c6878a84930764124426184c2099c1e541e583ca12ba197c3cf065d069e12187c4826708e40ff813304ed05360a681a68f8b082c1d941dd87ae08e40ee82728e1705e4113469f82b21c2a34dc69b0d3e0dc434e46a58d4a1b121d2c2bf0f8900e61058038868f0564245844b074a0d1a404c65f0ca20bd432445dd841217723fac2430c511a8e02186a28fe7017409f439f86d220aa092c243024a11821b5c3d506d607f41cf47f1824a21423f5c23f020508ee1d5866282c708ec0b14271878a0f2413847e7861a0c3c2c247e18f7e0c72139c3d7047209ca233c33908cd1eae0e787aa814b081c05244a581ea1292057c09b043a02ba1c7c1df071e08123ebc083101d1f5623e82d2806b0a3401a47d3904209ba096c10f04b204b23e6c0990f9905ae10e816a894f044425346bb85561aea3e6c1df0fe51f2e03d80d100651f1e1e983368f8b0e3c17344a7855a129a3e1c10f039610023d6c04103a2101201ac07f00691eae02088788f031f0c0b741ab83561232397c085055e0e1416a420384060e7c04981968e57162c187867e8c4318f431082430c011c962ff863b0486187229bc5350a6e14fa38fc7a50bfd1c3e04d84468d73010435c448f80e6123a243c07f05220b5c24380328c1b18342fb82430c611bfe0b082168dfb1e943e285f08a1f08f43e344cd8a1e0c3c2664545878e151235cc1d1088d1a9639780c50e1d1a8e15887e08d431a8c35c86a103561a9235cc1ad035e1ae235fc06504a11ade11b88228d471a8c35b81b10d7d1bee1d584bf897e127a2bfc57f062219ea108c08f007502ce04d80b2829705140a582108df30eb43f3840e874b0e941084037806e202435846f7826a0cca376c145039205b2374c1190d1911861d68460846708240cd823280cf0cfc1b880668dcf023c09d44a584b2072c25246e588620fec0dc440b821e020c20541a783ca069a15dc2bb05111b76009804c8163027c05846db835a071c0f8432d865a04b2141c27905620a0a118c20b04611b3e02081c703561f5a364c1c703e91b0e3a4821d0ed11b061e78336872b020c1ca4141811e050235dc28b0fe9139e011802504450e861b5881a8433139c1d0821889cf139c1dc4467870e119c1a246b584020f5440a46b3869a1de2358c2b104f20a02134c26904c60f2a357c74f043a1db2237c2b7028a11ba1c4c389107a0ee221bc209074d087e1058243043d0e6e1b583d503fa0e6a057c145086e02ba1aac1cd06a906e603b81b8836b01d40da44478046111a085c10b0f9911be1a6846f00511aae13f87748bc308fc3d4446188c20ee2052c0a50fa5030e06185e0820304c407481008d531bf437f86b484b706ac12d46a7897605020d2c14d03491a3604d80b08cf302dc11646438c8616e2326c0b7044d000e38a86cd0eca1d3c00187348a87005401943038606150a321c69d03361892317c76d0eca096439a4537848614da2f0c3a90ce50b0e16182a48bbb21dc10845838bc614f4055862e8afb1cdc3b382590edd154e01d819487170dc41c542c385860a6a16cc2e105b201ba10cc219068d10a6216842888930f54224416182c200422a5c085070a07343ea44b7875a12da2a0c159089d0d8e0f6838886af05d41ab406786c60ee2025c04500960174033884686070c0c17a82ff0a81151602e81411085150e2a182fd060a190a2a1c54305f2152a282c3ad075617820edc1db03410b2616482848a07) (ReplayFast.packedGroup 6 0xf620d9c0390aca16c40d3c3ad0936069c33282ff0c89069e17c865680730eb403383b9095a115c1da815b0072069c17c849b003d069e0ad82e302db0eb425f4101878e0402092c23d108a0c4a033c0ef0c75001e00380670abd001e0928535000e049417e83050bcd0496033855b01df0eb424d40bf875a0ee425a8465095a112c20c4067800e0c14071402b861e027a00fc5a310ea182a005c01f0b5d001e071800b000e00ac033839b076e12b42458287093e1aac2f940678016180a015c00b000e1802005c125000e0e6c1db84ab001618fc41a80bf0c7e170c19f839b03660eda005c0ef0016019c19f802b000e0e6c1db84ab08a205b425f849d0a5e069c2dd416d895a115c22585b10b46172443a83a881df20d4092406780160494003839b106a0edc25580ef0b6214942ab816d0ba1002e0158125000e0e6c1db88350bae002c25584510ab219b40d386188057038c092800707360edc256848b0956019c31f8835005607ec0eb820f04fe07bc29f420f842618aa0ebc39b076e12ac05fc525017e16fa015c00707360edc09280670c7e20d4259848503ae081c015800707360edc2598485024a019c31f883503ae12ac29280bf8a7605b43164067824a001c1cd83b7095612b4245820f02c6019c0fd80bf067e06cc10c827f0a6607be0f782f084331724109c7190a2506ce24e84aa817f06cc1cd8525076e02fc077c5b10cd5019e1098007024a083c19f839b076e12cc24283b500ce03bc13f834f06a60d7c10c40ef8b6219ba033c06701de0e2210cc2870d65084e003839b076e12b40928163096a11942258213083214c2109c213000e14941cd83b7041e058c05fc5d5095a112c255840f017e1f22109c00707360edc256812502c612d4232844b0832172a107c125000e0e6c1db84b508ca12b422581630832175a0ebc5bd0b7e01442e041b38b62155a0b6c40d017e0dea0b5c3b50a8d056e11f871c82af0f4c0b5415580f20e620a5c0850739049e03981d68243020c35d40af804a02ba072c0270d4502961d680a4815702043e140a782221f5a050c2f90df501461d7838a803f096c30c400b877a12ac22883a3003e1672003c50d001616c42ff812500160ed407280a7029616c41de84ab06960eb42068051000e13cc29c80bf0c55001e1a5800702aa081c25a84650956114425983e7095a10fc05080ab0ab602fe00e8451040e139c2b540ab83661472050c54d0a1219bc1b9812706c609341ba8121017e106c11140078a56001c2d14051881a0eb42d883bd0352014429c80070c5501462068153077a0f9425a4007803a12ac228820709ce12b424c80a101560e9c111800706ca2164028815c8297029c005837b0b6217fa053c0a7018e174a053c5b100170ed407280c70bae0ef425a84650956114425983e7095a112c1a58213001618dc336851b0bf6156434983ab040e10340558127014e0ecc1118245048e052c0b6841b08620b3c1ef87a302b9002e06381250426175c1de84b508ca12ac22884ad09160d2c1d1821902b6054c0ab820f067a002c1f1801f8a5a16542d281a70b35002e1de84ab08a214142c1853d0bc613e427b83e90446028400581d5003d0cf619e83448a1b0d643c54125824a16c4392850c8b630ef4256848b093d084e10985d6824b157c2c786030c7e049431145a98e120c4a2cfc2f90cd1031e0638235042e05e411486bf02c1143e0bc86788a1b156c31d87f10b15031e1da80e5046a14341278313008e011428784d709e21394063450d85f21434189457f8fce15fa2b2c5650b1515be187863283db07b42b74597875a0edc25983e703361e8c168861485e302ac1784151833205422b5c0a1074d1596188868887770eec33245418ade0c4430a43a788a202ac1d98223028a07540b6843107b60d041d343a98c16165c20985da87370ea41cd44558aca0c3c2d442e385c617fa1cdc3ab075a17d2071c3b501c50dae34985fd0b62186c0cd863885c718ec34a85b30c3a066e0cd86fc84930e6c1b582490d690b6e17182db00dd10f6031813e87770c442bc43a1860a1922118c3110b15082e09c81ff04dd07760ee857883db0c3c30741dd861e1982072c65f01c707b407280e3007215dc0ee820b0c920bf411885488417082c118c137109d082e3248549015602e438a41ed80721502071c03901ca17bc304857701c60776188865081c718a42bb81dd08aa038c32541dd823e213a01cc1dd1012182432b85ef0cb60eb419d83bb007212b20eec1dd01ca0f5409a884c83bb0e7c07285ef0c12195c31481dd10121e941fc84ad023e115c11880e102061fac11e85a1087a171a0eec60907a604042a481dd05fa19220eec20b07d202ac32440e58cbe07741d081ed0cae171c1d1821901ca16820f6c3a1073e07b42b584ad08ae18242f7823101c2171c31483a308c2168408f87ea874320d40eec577061e192a082c135020a07741d0456b87720eb42f7439f873e177c1cf87f50c090e7e30482430bdd03fe07f839e8a8315ac18785e88947018409f441d8412150220cc40f02a60f8a1f2c46507c720cc20c81c285b308fc2fb41ed8c0e195432986270bda07b42e24101820204c41508336829307fc16c400d801a0522124c00d0491077600681dc8627003437f42df801a1f3216cc00d10190b0e00682d882c3))) (q (q (ReplayFast.packedGroup 6 0x1f6018824b00060f5c132813907a204d4131817303de01de3d4805080630774001820b0076000c1eb86b707a201dc100835f0ede19340a482a703ee0b0c01880e9022a1ca203bc3d70d6e082c138864d02e605dc037815700a20b7420f405186be05940cb4035854e0a241bf8779056e1e42018c6d100421e1403f806902f61d743a087ad002e0fc401a82870ef1000e1e88051006208e403b80ad0a8e0d2c0bc81b300fa000c42a810880071cd405f874f0d9a000c03d81f903b605243ad82a70f5502fe08680b70e29000e10d80b7000501f63a78257043609943b281c902de10cc22282110e9e1d940e486cd031e01f40f881a902c902b6125823907aa0804414813300de02b410886cc815b0a9c3b283d50706095c056875b0bc2068a056c07d004203ac10d804104f6071c364874f0886110411283fb08021c5409381130de603ec393407783ba11242a3403187a2014412b821b00622154379807704961b9c39a8075015a0d2c0bc81b30e9e02fc0d481f90eca07240eb40bf84ae086c0d0875b01aa10cc222841704ce1d92056c0510dce151c100819f03f501de02888550de607742a3838304021d9403b80be80630f4402886cd0062151c1c183d504021d9403e80bf049602b441781fa815b01443df813b0512025c05640bf8eca095c10d876d04de072c05f87bf0fc207d43c4844108b204741c0878c806306cc0ee824b0e4205e43a786cd04ae086c3ec8433085e11141f681e70e6a00c438341e7900a04ec0448765082e1bca0dec1e7037902a603782dd01520cd20fec3c5079209da0fdc36905b607bc429841e83df0da416d806f058a15b20f6c1011089077605b870a83af1e040f8417f82fe07840fe41bd84a208aa0d9c1730cf106be0de81e1031d03fe04f80ff06da1f040eb84ad035e122c24f81b301fe0db4274826b0386054c41f41af836620cc07fc1af01fe06ca0d7c1d7095a122c24f81af0bad075e1de83b9075a17aa0d9c007013e06cc24d83ad095e08ea0d9c1b306da163c3e084c88367175c1d18454835f0e8c2db40af803a02ba0d3c083094d05ae424886082cf059c17e82f90a91059e1d0855082c7058c17a82ff0c91058e2cf865082c309bc0698226815b0c6c3c487750f061b3414680ac82af0afc165882c81b318341cf827f0c41031e0a286e50051027e0638503106a027c2698312818f036406383bf02c103663d380c7906a03642d480c681b3058c10b81a5013e1a6c02f835f0c861d7a065c0cb0499031e04f84c08187005c01a409f818e027c06c80c30b5220d411a8303042e0c4c3f980df02fa1afc11440c3906a085c0a980c306260edc256848b034d027e06380d9106a05ac11a821702a60c4c35f822902ce133406183490912055c22d833906a2135c187809f05f2141a0b5c0c702d5069e266883102af133c187851082a3214c0ab40d9834e16a410a8151046a08f418980bb0fe603620a8c1a70b5208d410a81a7047a0f1c1e481b3035e05420d9c1b30316085a0d9c235042a08f40a8c151062506be3d784970075069e11a81610f4e0c4c003852882c3085410b83c9009605820cdc43d072d05d6030806306fd05b633f815d861a1a220a8c24f017604f40a886a509ca13c20a8c4c5061a130a092c69b0f1d03fe13987fd0ded03163688737018a1c5a07ec6910d0a0c5c33b40f38e261dac10e874c8153042c054406780ce1e2a071c0e3033d03be07786bc80a30bdc181805081931d3c064870c81df1d24146874c81c713fc12440c18e721bac0d78742817f018409d40ad8c96184c328409f81821972033c3930da10146028830105e6153a028c55505f6199a01cc7870efa0d843ac402d8c3e16d2015c31d003f01b412a400b860a0be42a64007800e180c00385ff0872126a003c007005a002c2c3830f0cf9002e00f8007005a002c1d6802b077212d423284ad08ae122c01c834904b613b418940398ac60c3c2d3402d906a002e003801f0056175c37c83ad077212d423284ad08ae002c1d683b9095a115c25584510746166c2f8821f091a0ce421b402b800e18dc01584fb062500ae003801f0b3a0e8c2eb401f82c6001c0ad801f075a0ee425684570bae081c3e8802b061e03cc24986108057081c1d683b9095a115c37c815309a2161c008802d0b1a15c40ba81510be1007e2b78574800f00ac003801f034e0eb424d812500a100ae00f800700560eb424d81250e5500ae033801f007205b40b18541033615842d5401f8056007a028c0e305f20772015c3ad01c60be424d8670803f05b4171816d003e001c397872a803f05b4033802b013e0eb41dc84ab08a212cc1f38485095a115c1b5801f01c60dcc2cb805109b216ac2c9859905a2081c37c83f9043e03f405684b8813f05b42e98067000e00ac0b680bd017e038c1d683b9095a112c3e486f9003a081c25a84650956114425983e708e6115c1dd80ad01de1604187809f0a8103be188858909960b4407e8293070e191c14a40ad848e02b4110402b836600ac1e980fe805706cc01c83ad00ce0ee425684570896038c01582f901de15e42e4860b0f92090c24980ed08c100ae0d48321075a0ee425a8465095a115c0b6815d0ace00ac2dd415d875a0ee42558451095a115c22582070df21f2425b84e7003a0d041a1815d03da10ac249814f013a) (ReplayFast.packedGroup 6 0x3ac02a81a900de077c40b874480e7043c048874b008610042108013086a02341ca83210e8a0e943a6404f821e1c0400980f5013206d4046812903521d1412b838e803301343a3810f0e9e1d44048874b00861c04009836f03b2013c375801900ea03d403980a90fbe1d2401382790c9e0ad403b8421011a1d12054c021017d01ce3a7875100e61af414780a680e7013c375870101ea01d4026874703b2043c3a880910e96010c3ef8749004e100c3a983fb031601cc0da404f8ea2013c05480ac817f12843e5404f809a1d1c0ec874f0ea21f7c3a48027009e02b6150874c809f02443a5804301060ca4027840a809b1d44056804d0d7a1d4c00082bd03d61d0c0c5818d0e721d1405f837d0ea902fe0a380910e961c041b0830b00f30a84375404d815a1d3c026828f097a1d22026c07b0e0200543a88001015a0af40f587430e9e1f2c1f783fb05421bac07a804d024e030403c8744815b1d3c380874d0132020c19486eb015a1af400a82910f960fdc027c42d009d02b605680b7831a1d4a056c11f01321bac3a8874d01061d3c19480a90002011408587550e8a052c0e6838508fe19741f081f504ae1f1c22e40a98e9e0a2c053c7df0e91001600280ab0881026638080f500b1024604880ac812b0004069803a81230a7438080f900b101ce39c81b10e8a1d4c38080190026063435e80730951016602c809880f306243a9405980b2062c3a940598ea6026439c8701012a0274391804701361c343a680790032004c000818d00761d1406981b10f9e1d3c39683ff06520ddc25283e100b204443a381f30ea2042c04840998d7a1c043a680790032004c25440958e9a01e4380801900261042048c3850ea9023e06b86ea811b0204405408b85d21d3a038c7e90065013e14f809105a500f61758285058e1d42009c013007a032435e403d817a000401d4013817a002633c80b880031d3c02786bd00261bac044872d01a202343a6832901161d140478749055600043aa8385090e0054380400180261bac3a7804f0d7a022439680d101320024046874d00261bac3a7804f0d7a022439680d10652022c3a2800100e20fcc213803d025a1d1a01ec063063a0cdc1eb845280270174031806100261cb412e8745009e1af404c803d091e06a40d881ad0e7206943a1409185521d2a01ec04f0d7a1d3c06787008027013c35e80130e9e02643e5803d07dd013e0278749011f018c142404f811a1d34047872d010e1bac3a7812108f600f61fd80a8800302343a6875100020c8c3a740018ea200043a480c30dd600f4396808f017d00f601e8027011a1d34156809900e2029c027808d0e9a0ab405b86bd01221d140e3874301aa11ec1fd81b9029a1ce2027c755009e1d1404a872d01221af405bc08d0e9a0ab404c80710faa02641f880b6814f029c401404f807a009c046874d055a026403881cd070a052c0d3847b08f21cb41fd8117011e1c8c35e8013009d030e0008749004e1d4404c808d0e9a022c04487450e5a0a7c3a5804301861d540e68385034d030e3a8874b00860224396811101161d1404386bd004e02343a6809901861d0c0e3827d01be069a061c74b010e1af4046874d01c6030c0dd81a481871af4061873881c702343a682ad013201c41f683f708d210b43ed82d701bf0d2c1c18174815b0a7c37540018ea20004046874d055a026406a847d07e202b43a2808b012a0244375872d0d7a02de00987cb0e9d02b60e6875300d61d52000c08d0e9a1d4415680ad0dd6021c04480d50d7a1cb4046874d013201c405b800081ab0264046874d00e20b4a000c02108fa11e41f880a7000200ca056c08d0e9a1d441568099015a1cb404786dd0d7902fe35e8013011a1d34156809906f102b63a88111007a02343a682ad013201c43d8811f013202341988500813302343a680630e9e0a2c1428748811b023404986eb0d7a02fc3ff80ad0eaa024c35e80990e9e0316147875300d61d2204cc3ef07f602fc056875501261af404686eb01321d1424781b9035206b439c81e50e8502fe04986bd012e1cb405bc0d10e9d013e02780eb01cd02b604c8745039a024c35e8021011a1bac009803d012e1cb403884bd0e920adc3a7828f0f960fb4200810d0e1a024c04b80df016d02a606b870080fb041c0cc83f4806300c436d407780ee06340c081870e821d4c237879080ef1b4c1a686d103061af2034c34d056e216a028c02700860ac42024035839221ea018c5730d7100b62a4855d04fe1542011c003016e06f200bc05f063603f409240038a1e00c400183d100ee00d400b81ff0075005e01a801707ae20bc12581fd04ee008c42a835f0aa61d4c0c8876700c605d4049817105121e443c2875d10961acc1c2802d091900d600b824b043600d4100814906be0a9c3a981930da21cdc01287f900f61d7402087d9039e10cc202810d016e1c5a01ac1fd032a0d7c011c1510151005e1eb882f0496095c1128069002e21540c0818502fa07f401182030151008e37a87370eba00d43b387170e82071c011810d080d005e1eb882f044a05cc1258321002e07f402884830151005e12b818302f61cdc3688717018a1d0403d8017021a0cb203bc003006204e41e8826500ee154c131835f07ae1fea03bc003027200ec0b980310006098c13283d707a201dc03e817f01c5)) (q (ReplayFast.packedGroup 6 0xdb402982c1000606fc0e0818703120032001c0070006078441382288013005c0178007001206cc0084009802a005c01984b508ca12b42258003013e00240078049008a017403284f509c2136c0f6870902ca081401d87f7098e147c06586a0802f011c004815c8007000c02b8077002d015e08280208007001c11b81f9006612b422b800300ce054c02b836d103206bc0cc81e102c20904117801480af002402b4067806612b42258009002a0e3402b401580121872001c0090a46000a009c081002900260338033095a112c03d84570026002402384ab061e01f403c8033095a019c22b844b002600242bd407d808e0c3c19d858e80f7004c0ad854a8027004c01984ad0916127c2db4013806612b42458347013e004a03cc3ab086d01de186804680cf027c01984ad0916004a006c067007d002e31285d90d2e16e420e869c800f001c03e80ff007e002c03e807b001a01dc07f861d0b661c7c03c84ad047204d422b810301c208cc34a407d80f60f5c09b833710020f2a03dc0ff0aca03fc082816c80f317fc2c580a50ab5003607f88130d12003407f8230801b01dc40980ff03f200340e183fd02a603fc20685fe80ef08d407f85d280130e340a9800880af027c2e9403f80ae140c01f40578cb2015c023830f02b615da02bc6090b42027c2e382090d3e195a01fc65f0cae00cc256848b093e196a00ac10f039600542138056806700cc1de40178d12005c2d64005807e001203ac03f0e1d01a601f806880e700fc0914071807e02aa037c03f015d01ae01f835480b700fc2234059807e0f6a02bc03f00b5015601f8404809f00241f583e2808f011c325404d850e1dd2023c67f008e1a1433180a10d01011e1e087a7078e0f3433d86830cc60b4417987830afe0106150871a8007027c001403f807e01041dc803f0756142a020c4ad013e126422b804106ce175c0a784ea808305a426f403f807e145418784d4807f01342778047009a13f404f84e3009e137401f8041029e0e4422b815308be0f8a027c04d007e010404f84e309de0e440ac8520809b1e9c28c830d0a29011e1e88526802f005c41a83a30b9e0e8c18685cc802f005c1d1809f0ad1005e1d18311002d010e05e8210803300642e7403d8ec21da412c8730806f05ac209403382c600840b3802f82620404074810280431cac01083ab005e126c2c7402f861e1a041d5849a804315ec187866280331fdc30b4017813e173a00ac10f0119004e24f85d6801b04bc0fc87d3037d002611f805300fa0b62000c0010d7a002425e82850e9a0a9c16387510e9e0a44191804680031d4c3a78009001a1cb4000803b01a61c3401e8701013602443a580150e9a0aa4021801300d6062c0c687550e721d140e68085070a1f940ce811b02321d0c3a88747058e07aa00ac4bd001300343968019002e002406987ae80131d2435e802f0e02005400480910e961d240098036802f005c006872d0032025407740178e9a005c03f808500e61af200bc00d0e5a0064009870101221d2c00487490d6211c41fb854300410026006872d0e921d3c1748751001209d43a640098e921d3c00c800d0e5a002402687b70d7a0a3c048874b00261c0400a807f00660fb4234828306960fbc1fd82b1008e0bd4000813f07a2013c37582a3096209a435a8016809f1c040aa8054809b1d243a782e90ea20034396801901221d2c158832106561d3414580470043008435e40478e02004c00a807f00e100263a4874f05d21d4402386bd001a1cb400c804d02620022026c7490e9e0a3c380801501d6003439680910e961d2413c80270086004c02686eb008a03ec3dc87230e9a027403f803307da0f640a18010809b1ee402c4047801a1cb400c802181a6002200cc7490e1a0bb43a480910e96006420a8475052e03a41848722803302443a587490e1a09e415880190e02026c0138043002602cc07880b10dd2086c3a887230e8e1d4c0c58739003a008414c847707ba051c410874280430004023810b0122208424840198e1a1d24048874b0e02004c35e80150042013400c86b0809b1af43a4802f851e1d3a010c70d05da1d2200cc46d08e21ef41fb80570d19003600c800d0e9a0c9c18a811f005e008401386bd0e920cc43a9818d00d61d143aa83850a2e0d64143402f801a00643a68327010602443a582b30222010c3808013005e03dc21a402f80320264375800d0e9a0c9c04180910e960acc088801300de01341648755039a074c3a28743009e00bc1c180eb05aa10a4095404d80321d343a4804d05161d3a026c0910e9609e423580190e9a0134140406f803200343a68327010604443808013084a04ac07580ed00ab039c391404f838a006404c86eb000207640e987470e8606dc151826104090136045800c80331d3c00c800d0222004c192804d025601d403c404d88460fec150808f0e01006638080f500f100363a880910e96003415880a6801b00643aa874f001a031402786bc801b00643aa804d0e8e043c3a7875101221d2c02187010002015435e801500f602a400681d080ab00643aa804f809a1d1c02a806f009e072c039c0b70e8901be3a88027014d0156041807501021d343758745008a0b7a027c75100321d54165804d0e8e043c3a780910e96010c0008403081210041fd83e10842013c375804500e6) (ReplayFast.packedGroup 6 0x1002e000c021800d000a0f140258011001205cc173822900da01ba000c0070002013c00e4007800201c4007809f007200dc103801500510006034800d000a006404980030002005c3d94001801a001400c804f0576001c005803d0c5e003c00d8013000206142be40018ce600041a684670ce1006600380dd001602e400c401b80e60cca00cc007001a001402782bb007a1aa4016400b80160634028400b80a2060c0068005009e0aec00380dd01721aa400580570002087429a400f802e013c1438003009e1a6400c8675004200bc3ba400d801e0b34003804f0006027c03c82870062006c01f803306521de4363818d030a1d840008025004600f401587770222003400f843b0ef500361c2800d00d5008e00980708037001c02782870062020c00782cd00061dd401382ab008e1e2c0c6818b030a1d9439f801b000205140ba803b017a008c21d80db0eda18bc3ad810f0d9d008e165801f01761e243b6871505de02d2007c051009e003c0c280010316063400182cd000e0a1c0188023007e017c00d40238106009400b821b0ec21cec0e4803508661b94377829f0ee20aa402a811106361dda007c047050e01943ba40078046001c028800f0086005c1e3808b008200140228047807e0124366400f800e007c011804f050e005c021808b078e003c38d806105420012011c04d00a2008c0238033009e0a1c00382a700c61b1c01d818d030a02f406987030ec200041168711013602140e4801f00b604643b4404d80a2008c0238033009e0a1c003821b003e02ec38886c7030a1b0a023c04f050e001c00180050f6a0ae40238777060e1dc2011c04f0099001e0018075000e02f4028804f000a008c069818d0316061402987650e0e02141448715000a013c001801b0eea10ec06d82ab0eda1abc172875a80a70014028803f009e008c0c28001000e034c05e800300b210ec06d805300c21d5c388826d0e050166028803f009e008c0c28001031a001c0698059017a01a4143806103aa0184388877b0e061d8410e8119055e019a02cc051009e000c00b8397000a008c022c07b030a08b2011c0230d9a01241448774804700cc01f82890d8d001e03b800701020162003c017013e001c021807d0045001e03b804f0512001c004805d0021001e047831d008e00ec02280070122023203bc00300eb005c1cb4067810a01d2030c769007e1db2022c04500c200cc01f86d4808b1b5c3c980450f31018636c80490f2900c639a803f0e61002600483c50085002603180090126021c14d82a4801300240b980770451002604480dd01760184033806300120a2404a86a9063201fc0188550812b0b8403c400980c60a140044007800e025436f803f0dc5025601980490f3d024618b80188113025c0448043078a0a94031829a81030c7c040400980120d5a007c00f01b1023e00786a6811b003c3064003877e000a045c00f08790206197800280ff003c29b407d801e151203dc00f028101e6360800280ef003c25d4073879e000a038c00f0c6101be007825080d3003c1274067801e094a02cc00f027901461e1800280870f040014039801e1792014c00f0c7d0076007863c8027008400c40058006140c143878300ce1dcc02286cb0f0a06343b18077030a062c14f80010e7a1df40028013006a01bc3b581e903c61e1c3ac8039069a06aa009c7730f06011436580670f0a06140c5873d053e1df40028279000205140c687630436004c39980bb0102000438980f3021a07a40348786802700040a2802701a61c4c0798705013607a400e80590f0e10c40144005801e1e0c02286cb00ce01cc10d800501a6004a002c07304361e0c3c280450d9606343b1800100ce0014399401384a603ca002c00f01020ac40a281c9004e010c12987050ed600740388051021e001400980e508561bb401484670146057a039c00f0f061e1402286cb031a1d8c0008067006a01bc128876a80df09e40e4805101021ccc069871300de1c12028c7dd08660ac40288073021e1c4c069873280ef000c3c18785008a1b2c1ae8785031a1bc43b1818b0e7a061400081450dca00a402f878680cf000c3c1804f00a61dcc02286cb0f0a215401d818d0de20efc0c2818b02ea1d8c000873d018e1e1a029c287009f140c001404380861b2c38280cf0f05010e02187330f060334382401980060efc04f85cf00321a24007863500a6054c0ac85ad009e185a029c5dd0c2d00660298003001e18d4347866908c6140c00c868b050e047c251843d033600bc12f837f0ee60e143bd401980061614334844d0a061a2c01782870e6203dc00c40538902000c281868b10c61a2201bc00f0b85005e3d38002802b0ec41b8833f005e1252007c3d1000500362e785f9006e1a1a005c6c50eda0114143876880130d6c00140078f3a1e8402286e0800700340038003041a002a001c015001e000c104804f02a60022007c01700a6003c0234009889e0022032c0330d8d003e186800e80af1ab438a80450e21014e1e88105001900fe145803e80930a3401f4045851e00fa019c291007d00be13f803e80430bcc01f4007813e001a006c047061e0032001c0030d2d002e001800a802f000c320401580061892007c0030d21003600185908013000c34e40078bb2000e0108009047e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13180 : (runProg 6 (evenMask 217) (s13180,get4 s13180 0) p13180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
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
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h74 h79 h84 h92 h93 h102 h106 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u105 := (R (R (R (R u106 (R Z2185 u74 74) 106) u108 108) u110 110) u122 122)
  have u98 := (R (R (R (R u106 (R Z2188 u74 74) 106) u108 108) u110 110) u122 122)
  have u123 := (R u121 (R u105 Z2956 105) 121)
  have u125 := (R u121 (R u105 Z2959 105) 121)
  have u113 := (R u121 (R u105 Z2961 105) 121)
  have u89 := (R u121 (R u105 Z2963 105) 121)
  have u97 := (R u105 (R u98 (R u65 Z1694 65) 98) 105)
  have u34 := (R u98 Z1712 98)
  have u100 := (R u106 (R u102 (R u98 Z1749 98) 102) 106)
  have u114 := (R u106 (R u102 (R u98 Z1755 98) 102) 106)
  have u66 := (R u106 (R u102 (R u98 Z1756 98) 102) 106)
  have u41 := (R u105 Z2083 105)
  have u107 := (R u121 (R u106 (R u105 Z2112 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2115 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2119 105) 106) 121)
  have good : Claims4 f s13180 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R u84 Z1226 84),Z3382,(R (R Z5502 u63 63) u127 127)⟩,⟨(R u7 Z342 7),Z1787,Z3696,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127)⟩,⟨(R (R Z700 u74 74) u110 110),Z2260,(R Z4485 u100 100),(R (R (R Z7097 u28 28) u74 74) u92 92)⟩,⟨(R u84 Z1002 84),(R (R Z2877 u117 117) u127 127),(R Z5036 u114 114),(R (R (R Z7757 u28 28) u52 52) u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1364 u28 28),Z3469,(R (R (R Z5580 u63 63) u93 93) u127 127)⟩,⟨Z443,(R u102 (R u98 Z1963 98) 102),Z3829,Z6717⟩,⟨Z764,Z2454,(R Z4687 u114 114),Z7300⟩,⟨(R Z1072 u117 117),(R u57 Z2939 57),(R (R (R Z5257 u63 63) u100 100) u127 127),(R Z7843 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1553,Z3545,(R (R Z5652 u63 63) u127 127)⟩,⟨Z548,(R u71 Z2016 71),(R Z4014 u107 107),(R (R Z6819 u28 28) u92 92)⟩,⟨(R Z809 u79 79),(R u57 Z2524 57),(R (R Z4840 u100 100) u107 107),(R (R (R Z7529 u28 28) u52 52) u92 92)⟩,⟨Z1127,(R (R (R (R Z3120 u92 92) u108 108) u122 122) u123 123),Z5349,Z1127⟩⟩,⟨⟨(R u71 Z321 71),Z1634,Z3616,(R (R (R Z5790 u107 107) u109 109) u114 114)⟩,⟨Z599,(R u102 Z2071 102),(R Z4292 u114 114),Z6875⟩,⟨(R u84 Z892 84),Z2735,(R Z4931 u114 114),(R (R Z7690 u28 28) u92 92)⟩,⟨(R u71 Z1167 71),Z3326,(R Z5434 u107 107),(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u57 Z1242 57),Z3388,(R (R (R (R Z5531 u63 63) u93 93) u100 100) u127 127)⟩,⟨(R u71 Z362 71),(R (R Z1816 u100 100) u107 107),Z3775,(R (R (R Z5842 u63 63) u114 114) u127 127)⟩,⟨(R (R Z704 u74 74) u110 110),(R u46 Z2304 46),(R (R Z4599 u107 107) u114 114),(R (R Z7141 u74 74) u108 108)⟩,⟨(R u84 Z1009 84),(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z5044 u114 114),(R (R (R Z7763 u28 28) u92 92) u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z1389 u89 89) u92 92) u123 123),Z3475,(R (R (R Z5597 u63 63) u100 100) u127 127)⟩,⟨(R Z462 u42 42),(R u7 Z1981 7),Z3854,Z6724⟩,⟨Z779,Z2472,(R (R Z4732 u63 63) u127 127),(R (R (R Z7360 u28 28) u52 52) u92 92)⟩,⟨Z1076,(R u57 Z3020 57),(R (R (R Z5291 u63 63) u109 109) u127 127),Z1076⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z1578 u63 63),Z3563,(R (R (R (R Z5679 u63 63) u100 100) u107 107) u127 127)⟩,⟨Z555,(R u71 Z2022 71),(R Z4086 u107 107),(R (R Z6842 u28 28) u92 92)⟩,⟨(R u1 Z823 1),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R (R Z4848 u63 63) u100 100) u127 127),(R (R Z7590 u28 28) u92 92)⟩,⟨(R u7 Z1135 7),(R u126 Z3208 126),(R (R Z5384 u107 107) u114 114),(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z328 71),Z1642,Z3642,(R (R (R Z5801 u63 63) u107 107) u127 127)⟩,⟨(R (R (R (R Z651 u73 73) u79 79) u93 93) u109 109),Z2194,(R (R Z4399 u93 93) u114 114),Z6939⟩,⟨Z928,(R u126 (R u102 Z2812 102) 126),(R (R Z4951 u63 63) u127 127),(R (R Z7734 u28 28) u92 92)⟩,⟨(R u71 Z1175 71),Z3339,(R (R Z5446 u100 100) u109 109),(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),(R (R (R Z1310 u28 28) u30 30) u58 58),Z3415,(R (R (R Z5562 u93 93) u109 109) u117 117)⟩,⟨(R u71 Z366 71),Z1836,Z3783,(R (R Z5852 u63 63) u127 127)⟩,⟨(R u7 Z714 7),(R u62 (R u46 Z2364 46) 62),(R Z4632 u109 109),(R (R Z7250 u28 28) u92 92)⟩,⟨(R (R u84 Z1018 84) u92 92),Z2916,(R (R Z5056 u63 63) u127 127),(R (R (R Z7768 u28 28) u52 52) u92 92)⟩⟩,⟨⟨(R Z162 u20 20),(R (R Z1470 u30 30) u61 61),Z3500,(R (R (R Z5624 u63 63) u107 107) u127 127)⟩,⟨Z515,(R u7 Z1990 7),Z3861,(R (R Z6769 u28 28) u92 92)⟩,⟨Z797,(R (R Z2502 u108 108) u110 110),Z4794,(R (R Z7446 u28 28) u92 92)⟩,⟨Z1088,(R u57 Z3033 57),(R Z5300 u114 114),Z1088⟩⟩,⟨⟨(R Z270 u38 38),(R (R (R Z1603 u79 79) u93 93) u127 127),Z3572,(R (R (R Z5692 u63 63) u100 100) u127 127)⟩,⟨Z564,Z2047,(R Z4108 u117 117),(R (R (R Z6846 u28 28) u52 52) u92 92)⟩,⟨(R (R Z859 u89 89) u113 113),(R Z2635 u52 52),(R (R (R Z4875 u63 63) u107 107) u127 127),(R (R Z7594 u28 28) u92 92)⟩,⟨(R u7 Z1143 7),(R u126 Z3303 126),(R Z5403 u114 114),(R u7 Z1143 7)⟩⟩,⟨⟨Z334,(R Z1654 u92 92),Z3651,(R (R (R (R Z5806 u63 63) u107 107) u114 114) u127 127)⟩,⟨Z657,(R Z2213 u41 41),(R (R (R Z4420 u63 63) u93 93) u127 127),(R (R Z6996 u28 28) u92 92)⟩,⟨Z943,Z2826,(R (R Z4975 u93 93) u117 117),(R (R Z7748 u28 28) u92 92)⟩,⟨(R Z1203 u20 20),Z3353,(R Z5474 u107 107),(R Z1203 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z1340 u74 74) u92 92) u122 122),Z3427,(R (R (R Z5573 u93 93) u114 114) u117 117)⟩,⟨(R u71 Z370 71),(R Z1894 u38 38),Z3803,(R (R Z5867 u63 63) u127 127)⟩,⟨(R u7 Z722 7),(R (R (R Z2449 u79 79) u107 107) u109 109),(R (R Z4671 u63 63) u127 127),Z7258⟩,⟨Z1023,Z2924,(R (R Z5229 u93 93) u114 114),(R Z7787 u108 108)⟩⟩,⟨⟨(R Z166 u20 20),(R u126 Z1542 126),Z3506,(R Z5640 u114 114)⟩,⟨(R (R Z544 u79 79) u107 107),(R u71 Z2007 71),Z3868,Z6795⟩,⟨Z804,(R u57 Z2509 57),(R Z4832 u114 114),(R (R Z7491 u28 28) u92 92)⟩,⟨Z1107,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5312 u63 63) u127 127),Z1107⟩⟩,⟨⟨(R u7 Z314 7),Z1614,Z3606,(R (R (R Z5701 u63 63) u100 100) u127 127)⟩,⟨(R (R (R Z595 u74 74) u92 92) u108 108),(R u102 Z2058 102),(R Z4231 u114 114),(R Z6852 u108 108)⟩,⟨Z882,(R u84 Z2699 84),(R (R Z4890 u114 114) u117 117),(R (R Z7647 u28 28) u92 92)⟩,⟨(R u7 Z1149 7),Z3317,(R (R Z5417 u63 63) u127 127),(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 Z338 7),(R u1 Z1672 1),Z3689,(R Z5821 u109 109)⟩,⟨(R u46 Z670 46),Z2250,(R Z4455 u117 117),(R Z7005 u108 108)⟩,⟨(R u84 Z952 84),(R (R Z2873 u117 117) u127 127),(R (R Z5023 u107 107) u114 114),(R (R (R Z7752 u28 28) u52 52) u92 92)⟩,⟨(R u84 Z1219 84),Z3372,Z5491,(R u84 Z1219 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u84 Z1227 84),Z3384,(R (R (R Z5505 u63 63) u117 117) u127 127)⟩,⟨(R u7 Z343 7),Z1788,Z3716,(R (R (R Z5836 u63 63) u109 109) u127 127)⟩,⟨(R (R Z701 u74 74) u110 110),Z2261,(R (R (R Z4510 u63 63) u100 100) u127 127),(R (R (R Z7130 u28 28) u74 74) u92 92)⟩,⟨(R u84 Z1003 84),Z2878,Z5040,(R (R (R Z7759 u28 28) u92 92) u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1365 u28 28),Z3470,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127)⟩,⟨Z446,(R u102 (R u98 Z1969 98) 102),Z3830,Z6719⟩,⟨Z768,Z2459,(R (R (R Z4692 u63 63) u114 114) u127 127),(R (R Z7322 u28 28) u92 92)⟩,⟨(R (R Z1073 u93 93) u117 117),(R u57 Z2941 57),(R (R Z5279 u107 107) u114 114),(R (R Z1073 u93 93) u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1554,Z3546,(R (R Z5673 u100 100) u107 107)⟩,⟨Z550,(R u71 Z2018 71),(R Z4020 u109 109),(R (R Z6829 u28 28) u92 92)⟩,⟨Z811,(R u57 Z2525 57),(R Z4842 u100 100),(R (R Z7568 u28 28) u92 92)⟩,⟨Z1128,(R (R (R (R Z3121 u92 92) u108 108) u122 122) u123 123),(R (R Z5351 u63 63) u127 127),Z1128⟩⟩,⟨⟨(R u71 Z322 71),Z1635,Z3617,(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127)⟩,⟨Z609,(R u102 Z2072 102),Z4307,(R Z6878 u108 108)⟩,⟨(R u84 Z901 84),(R (R Z2741 u54 54) u61 61),(R Z4933 u117 117),(R (R Z7692 u28 28) u92 92)⟩,⟨(R u71 Z1169 71),Z3328,(R Z5439 u117 117),(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u57 Z1248 57),Z3390,(R (R (R Z5553 u93 93) u107 107) u114 114)⟩,⟨(R u71 Z363 71),Z1823,Z3776,(R (R Z5846 u63 63) u127 127)⟩,⟨(R u7 Z707 7),Z2310,(R (R (R Z4619 u63 63) u107 107) u127 127),(R (R Z7192 u28 28) u92 92)⟩,⟨(R u84 Z1012 84),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z5046 u63 63) u114 114) u127 127),(R (R (R (R Z7764 u28 28) u52 52) u92 92) u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z1390 u89 89) u92 92) u123 123),Z3488,(R (R Z5619 u107 107) u114 114)⟩,⟨Z503,(R u7 Z1984 7),Z3858,(R (R (R Z6738 u28 28) u74 74) u92 92)⟩,⟨Z780,Z2489,(R Z4778 u114 114),(R Z7366 u108 108)⟩,⟨Z1077,(R u57 Z3021 57),(R Z5292 u114 114),Z1077⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1584,Z3564,(R (R (R (R Z5686 u63 63) u100 100) u109 109) u127 127)⟩,⟨Z557,(R u71 Z2023 71),(R Z4099 u114 114),(R (R Z6843 u28 28) u92 92)⟩,⟨(R u1 Z825 1),Z2613,(R Z4869 u107 107),(R (R Z7591 u28 28) u92 92)⟩,⟨(R u7 Z1137 7),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z5385 u107 107),(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z329 71),Z1646,Z3645,(R (R Z5802 u107 107) u114 114)⟩,⟨Z652,Z2196,(R (R Z4407 u93 93) u117 117),(R (R Z6961 u28 28) u92 92)⟩,⟨(R Z938 u20 20),(R u126 Z2813 126),(R Z4954 u100 100),(R (R Z7736 u28 28) u92 92)⟩,⟨Z1182,Z3341,(R Z5447 u100 100),Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z1311 u28 28) u30 30) u58 58),Z3422,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127)⟩,⟨(R u71 Z367 71),(R (R Z1839 u34 34) u52 52),Z3784,(R (R Z5857 u114 114) u117 117)⟩,⟨(R u7 Z716 7),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R Z4644 u109 109),(R (R Z7252 u28 28) u92 92)⟩,⟨(R (R u84 Z1020 84) u92 92),Z2920,(R Z5202 u114 114),Z7777⟩⟩,⟨⟨Z163,(R (R Z1472 u30 30) u61 61),Z3501,(R (R Z5628 u109 109) u117 117)⟩,⟨Z517,(R u7 Z1992 7),Z3862,Z6772⟩,⟨Z798,(R (R Z2503 u108 108) u110 110),(R (R Z4798 u63 63) u127 127),(R (R Z7448 u28 28) u92 92)⟩,⟨(R (R Z1100 u30 30) u54 54),(R u57 Z3034 57),(R (R (R Z5302 u63 63) u114 114) u127 127),(R (R Z1100 u30 30) u54 54)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z1604 u79 79) u127 127),Z3579,(R (R Z5695 u100 100) u114 114)⟩,⟨Z577,(R Z2052 u38 38),Z4116,(R (R Z6847 u28 28) u92 92)⟩,⟨Z864,(R Z2637 u52 52),(R Z4883 u114 114),(R (R (R Z7595 u28 28) u52 52) u92 92)⟩,⟨(R u7 Z1145 7),(R u126 Z3304 126),(R (R (R Z5407 u63 63) u114 114) u127 127),(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z335 7),(R Z1655 u92 92),Z3656,(R (R (R Z5810 u63 63) u107 107) u127 127)⟩,⟨(R u46 Z659 46),Z2247,(R Z4447 u114 114),(R (R (R Z6997 u28 28) u92 92) u108 108)⟩,⟨(R u84 Z945 84),Z2828,(R (R (R Z4978 u63 63) u93 93) u127 127),(R (R Z7749 u28 28) u92 92)⟩,⟨(R Z1205 u20 20),Z3355,(R (R Z5475 u107 107) u114 114),(R Z1205 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1341,Z3428,(R (R Z5574 u93 93) u114 114)⟩,⟨(R u1 Z389 1),(R (R (R Z1923 u97 97) u109 109) u117 117),Z3805,(R (R Z5868 u63 63) u127 127)⟩,⟨(R u7 Z723 7),(R (R (R (R Z2450 u79 79) u107 107) u109 109) u127 127),(R (R Z4679 u114 114) u117 117),(R Z7261 u108 108)⟩,⟨Z1032,Z2926,(R (R Z5231 u93 93) u117 117),(R Z7791 u108 108)⟩⟩,⟨⟨(R (R Z189 u66 66) u100 100),(R u126 Z1544 126),Z3519,(R (R (R Z5642 u63 63) u114 114) u127 127)⟩,⟨(R (R (R Z545 u73 73) u79 79) u107 107),(R u71 Z2010 71),Z3875,(R (R Z6796 u28 28) u92 92)⟩,⟨(R Z806 u79 79),(R u57 Z2512 57),Z4833,(R (R Z7524 u28 28) u92 92)⟩,⟨Z1108,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5334 u93 93) u114 114),Z1108⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z1628 u28 28) u30 30) u64 64),Z3613,(R (R (R (R Z5704 u63 63) u100 100) u117 117) u127 127)⟩,⟨(R (R (R Z596 u74 74) u92 92) u108 108),(R u102 Z2059 102),(R Z4232 u114 114),Z6863⟩,⟨Z884,(R u84 Z2701 84),(R (R (R Z4893 u63 63) u114 114) u127 127),(R (R (R Z7648 u28 28) u92 92) u108 108)⟩,⟨(R u71 Z1158 71),Z3319,(R (R Z5422 u93 93) u107 107),(R u71 Z1158 71)⟩⟩,⟨⟨(R u7 Z339 7),Z1767,Z3690,(R (R (R Z5822 u63 63) u109 109) u127 127)⟩,⟨Z680,Z2251,(R Z4456 u117 117),(R Z7020 u52 52)⟩,⟨(R u84 Z997 84),(R Z2874 u117 117),(R (R (R Z5028 u63 63) u107 107) u127 127),(R (R Z7753 u28 28) u92 92)⟩,⟨(R u84 Z1221 84),Z3373,(R (R Z5495 u114 114) u117 117),(R u84 Z1221 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1232,Z3385,(R (R Z5509 u93 93) u100 100)⟩,⟨(R u7 Z344 7),(R (R (R Z1813 u97 97) u100 100) u107 107),Z3742,(R (R (R Z5837 u63 63) u109 109) u127 127)⟩,⟨(R Z702 u110 110),Z2262,(R (R Z4590 u107 107) u109 109),(R (R (R Z7132 u28 28) u74 74) u92 92)⟩,⟨(R u84 Z1006 84),Z2888,(R (R Z5041 u63 63) u127 127),(R (R (R Z7761 u28 28) u52 52) u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1384,Z3471,(R (R (R Z5586 u63 63) u93 93) u127 127)⟩,⟨Z452,(R (R u102 Z1974 102) u110 110),Z3833,Z6720⟩,⟨Z770,Z2461,(R (R Z4707 u63 63) u127 127),(R (R Z7355 u28 28) u92 92)⟩,⟨(R (R Z1074 u93 93) u117 117),(R u57 Z2946 57),(R (R Z5281 u107 107) u117 117),(R (R Z1074 u93 93) u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1558,Z3547,(R (R (R Z5674 u100 100) u107 107) u114 114)⟩,⟨Z551,(R u71 Z2019 71),Z4024,(R (R Z6839 u28 28) u92 92)⟩,⟨(R u1 Z814 1),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R Z4843 u100 100) u114 114),(R (R Z7578 u28 28) u92 92)⟩,⟨Z1129,(R u126 Z3201 126),(R (R Z5357 u100 100) u114 114),Z1129⟩⟩,⟨⟨(R u71 Z325 71),Z1640,Z3619,(R (R Z5796 u107 107) u114 114)⟩,⟨Z621,Z2076,(R (R Z4368 u63 63) u127 127),Z6910⟩,⟨(R (R Z915 u66 66) u114 114),(R (R Z2743 u54 54) u61 61),(R (R Z4936 u63 63) u127 127),(R (R (R Z7693 u28 28) u92 92) u108 108)⟩,⟨(R u71 Z1171 71),Z3333,(R (R Z5442 u63 63) u127 127),(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1288,Z3412,(R (R (R (R Z5558 u63 63) u93 93) u107 107) u127 127)⟩,⟨(R u71 Z364 71),Z1825,Z3778,(R (R (R Z5849 u63 63) u117 117) u127 127)⟩,⟨(R u7 Z710 7),(R u62 (R u46 Z2351 46) 62),(R (R (R Z4620 u63 63) u107 107) u127 127),(R (R Z7217 u28 28) u92 92)⟩,⟨(R u84 Z1015 84),Z2910,(R Z5047 u117 117),(R (R (R Z7765 u28 28) u92 92) u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z1391 u89 89) u92 92) u123 123),Z3489,(R Z5620 u107 107)⟩,⟨Z512,(R u7 Z1986 7),Z3859,(R (R Z6754 u28 28) u92 92)⟩,⟨Z783,Z2490,(R Z4780 u117 117),(R (R Z7413 u28 28) u92 92)⟩,⟨Z1079,(R u57 Z3022 57),(R (R Z5297 u63 63) u127 127),Z1079⟩⟩,⟨⟨Z268,(R (R Z1600 u79 79) u93 93),Z3568,(R (R Z5687 u100 100) u114 114)⟩,⟨Z559,Z2030,(R Z4100 u114 114),(R (R (R Z6844 u28 28) u92 92) u108 108)⟩,⟨(R u65 Z843 65),Z2632,(R (R Z4870 u107 107) u114 114),(R (R Z7592 u28 28) u92 92)⟩,⟨(R u7 Z1139 7),(R u126 Z3301 126),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z332 71),Z1652,Z3647,(R (R (R Z5803 u107 107) u114 114) u117 117)⟩,⟨Z653,Z2198,(R (R Z4408 u93 93) u117 117),Z6985⟩,⟨(R Z940 u20 20),(R u126 (R u102 Z2818 102) 126),(R (R Z4965 u63 63) u127 127),(R (R (R Z7737 u28 28) u92 92) u108 108)⟩,⟨Z1197,Z3351,(R (R Z5448 u100 100) u114 114),Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z1337 u74 74) u89 89) u92 92) u122 122),Z3424,(R (R Z5566 u93 93) u114 114)⟩,⟨(R u71 Z368 71),(R (R Z1844 u34 34) u52 52),Z3786,(R (R (R (R Z5859 u63 63) u114 114) u117 117) u127 127)⟩,⟨(R u7 Z719 7),Z2401,(R (R (R Z4647 u63 63) u109 109) u127 127),(R (R (R Z7253 u28 28) u92 92) u108 108)⟩,⟨(R (R u84 Z1021 84) u92 92),Z2921,(R Z5218 u117 117),(R Z7778 u108 108)⟩⟩,⟨⟨(R Z164 u20 20),(R u126 Z1539 126),Z3503,(R (R Z5637 u63 63) u127 127)⟩,⟨Z518,(R u7 Z1993 7),Z3864,(R (R Z6783 u28 28) u92 92)⟩,⟨Z800,(R Z2504 u110 110),(R (R Z4812 u63 63) u127 127),(R (R (R Z7449 u28 28) u92 92) u108 108)⟩,⟨Z1103,Z3071,Z5304,Z1103⟩⟩,⟨⟨(R Z294 u66 66),(R (R (R Z1605 u79 79) u93 93) u127 127),Z3589,(R (R Z5696 u100 100) u114 114)⟩,⟨(R (R Z593 u74 74) u92 92),(R Z2054 u38 38),(R (R Z4119 u63 63) u127 127),Z6849⟩,⟨Z869,Z2645,Z4887,(R (R Z7596 u28 28) u92 92)⟩,⟨(R u7 Z1146 7),(R u126 Z3305 126),(R (R Z5411 u63 63) u127 127),(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z336 7),(R Z1657 u92 92),Z3663,(R (R (R Z5815 u63 63) u107 107) u127 127)⟩,⟨Z663,Z2248,(R Z4448 u114 114),(R (R (R Z6999 u28 28) u52 52) u92 92)⟩,⟨(R u84 Z947 84),Z2829,(R Z4987 u117 117),(R (R (R Z7750 u28 28) u92 92) u108 108)⟩,⟨(R Z1207 u20 20),Z3357,(R Z5476 u107 107),(R Z1207 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1358,Z3441,(R (R (R (R Z5576 u63 63) u93 93) u114 114) u127 127)⟩,⟨(R u1 Z392 1),(R u102 (R u98 Z1951 98) 102),Z3823,(R (R (R Z5871 u63 63) u117 117) u127 127)⟩,⟨(R u7 Z725 7),(R (R (R Z2452 u79 79) u107 107) u127 127),(R Z4683 u114 114),Z7262⟩,⟨Z1046,Z2928,(R Z5243 u117 117),Z7824⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u126 Z1545 126),Z3524,(R (R Z5646 u63 63) u127 127)⟩,⟨Z546,(R u71 Z2012 71),Z3881,(R (R Z6808 u28 28) u92 92)⟩,⟨(R Z807 u79 79),(R u57 Z2515 57),(R Z4834 u117 117),(R (R Z7526 u28 28) u92 92)⟩,⟨Z1124,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z5343 u107 107),Z1124⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z1629 u28 28) u30 30) u64 64),Z3614,(R (R (R Z5706 u63 63) u100 100) u127 127)⟩,⟨(R (R Z597 u92 92) u108 108),Z2064,Z4247,(R Z6865 u108 108)⟩,⟨(R Z887 u20 20),(R u84 Z2710 84),(R (R Z4897 u63 63) u127 127),(R (R (R Z7650 u28 28) u52 52) u92 92)⟩,⟨(R u71 Z1163 71),Z3321,(R (R Z5427 u93 93) u117 117),(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 Z340 7),Z1770,Z3691,(R (R (R Z5824 u109 109) u114 114) u117 117)⟩,⟨Z681,Z2252,Z4463,(R (R (R Z7043 u28 28) u74 74) u92 92)⟩,⟨(R u84 Z999 84),(R (R Z2875 u117 117) u127 127),(R Z5034 u109 109),(R (R Z7754 u28 28) u92 92)⟩,⟨Z1223,Z3375,(R Z5496 u114 114),Z1223⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u57 Z1239 57),Z3386,(R (R (R Z5526 u93 93) u100 100) u114 114)⟩,⟨(R u71 Z361 71),(R (R (R Z1815 u97 97) u100 100) u107 107),Z3756,(R Z5840 u114 114)⟩,⟨(R (R Z703 u74 74) u110 110),(R u46 Z2297 46),(R (R Z4592 u107 107) u109 109),(R (R (R (R Z7133 u28 28) u74 74) u92 92) u108 108)⟩,⟨(R u84 Z1008 84),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z5043 u114 114) u117 117),(R (R Z7762 u28 28) u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1388 u89 89) u92 92),Z3472,(R (R Z5592 u100 100) u114 114)⟩,⟨Z454,Z1977,Z3835,(R (R Z6721 u28 28) u92 92)⟩,⟨Z775,Z2463,(R (R Z4731 u63 63) u127 127),(R (R (R Z7358 u28 28) u92 92) u108 108)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R u57 (R Z2948 u41 41) 57) u58 58) u61 61),(R (R Z5288 u109 109) u117 117),(R (R Z1075 u93 93) u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1559,Z3550,(R (R Z5678 u100 100) u107 107)⟩,⟨Z553,(R u71 Z2021 71),(R Z4028 u114 114),(R (R Z6841 u28 28) u92 92)⟩,⟨(R u1 Z817 1),(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4847 u100 100),(R (R Z7588 u28 28) u92 92)⟩,⟨(R u7 Z1132 7),(R u126 Z3203 126),(R (R (R Z5362 u63 63) u100 100) u127 127),(R u7 Z1132 7)⟩⟩,⟨⟨(R u71 Z326 71),Z1641,Z3620,(R Z5800 u107 107)⟩,⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R Z2081 u100 100),(R (R Z4386 u93 93) u107 107),Z6925⟩,⟨Z917,(R (R Z2744 u54 54) u61 61),(R Z4946 u114 114),(R (R (R Z7695 u28 28) u52 52) u92 92)⟩,⟨(R u71 Z1172 71),Z3335,(R (R Z5445 u100 100) u107 107),(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1296,Z3413,(R (R (R Z5560 u93 93) u109 109) u114 114)⟩,⟨(R u71 Z365 71),Z1827,Z3780,(R (R Z5851 u63 63) u127 127)⟩,⟨(R u7 Z713 7),(R u62 (R u46 Z2358 46) 62),(R (R Z4628 u109 109) u114 114),(R (R Z7248 u28 28) u92 92)⟩,⟨(R (R u84 Z1017 84) u92 92),Z2914,(R (R (R Z5053 u63 63) u117 117) u127 127),(R (R Z7767 u28 28) u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1469 u30 30) u61 61),Z3498,(R (R Z5621 u107 107) u117 117)⟩,⟨Z514,(R u7 Z1987 7),Z3860,Z6757⟩,⟨Z796,(R (R Z2501 u108 108) u110 110),(R Z4793 u114 114),(R (R Z7444 u28 28) u92 92)⟩,⟨Z1082,(R u57 Z3032 57),(R (R Z5299 u114 114) u117 117),Z1082⟩⟩,⟨⟨(R Z269 u38 38),(R (R (R Z1602 u79 79) u93 93) u127 127),Z3570,(R Z5691 u100 100)⟩,⟨Z561,Z2036,Z4104,(R (R Z6845 u28 28) u92 92)⟩,⟨(R u65 Z849 65),(R Z2634 u52 52),(R Z4874 u107 107),(R (R (R Z7593 u28 28) u92 92) u108 108)⟩,⟨(R u7 Z1141 7),(R u126 Z3302 126),(R (R Z5402 u63 63) u127 127),(R u7 Z1141 7)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z1653 u92 92),Z3649,(R (R Z5804 u107 107) u114 114)⟩,⟨(R u46 Z656 46),Z2207,(R Z4415 u93 93),(R (R Z6994 u28 28) u92 92)⟩,⟨(R Z942 u20 20),Z2825,(R (R Z4973 u93 93) u114 114),(R (R (R Z7739 u28 28) u52 52) u92 92)⟩,⟨Z1202,Z3352,(R (R (R Z5453 u63 63) u100 100) u127 127),Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z1338 u74 74) u89 89) u92 92) u122 122),Z3425,(R (R (R Z5571 u63 63) u93 93) u127 127)⟩,⟨(R u71 Z369 71),(R Z1893 u38 38),Z3789,(R (R (R Z5862 u63 63) u114 114) u127 127)⟩,⟨(R u7 Z720 7),Z2402,Z4661,(R (R (R Z7255 u28 28) u52 52) u92 92)⟩,⟨(R (R u84 Z1022 84) u92 92),Z2923,(R (R Z5226 u93 93) u107 107),Z7779⟩⟩,⟨⟨(R Z165 u20 20),(R u126 Z1541 126),Z3505,(R (R Z5639 u114 114) u117 117)⟩,⟨(R (R (R Z541 u73 73) u79 79) u107 107),(R u7 Z1996 7),Z3866,Z6794⟩,⟨Z803,(R (R Z2506 u108 108) u110 110),(R (R (R Z4825 u63 63) u93 93) u127 127),(R (R (R Z7451 u28 28) u52 52) u92 92)⟩,⟨Z1105,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z5309 u63 63) u117 117) u127 127),Z1105⟩⟩,⟨⟨(R u7 Z304 7),Z1606,Z3591,(R (R (R (R Z5697 u63 63) u100 100) u114 114) u127 127)⟩,⟨(R (R Z594 u74 74) u108 108),Z2055,(R (R Z4120 u63 63) u127 127),Z6851⟩,⟨Z873,(R (R Z2663 u113 113) u123 123),(R Z4889 u114 114),(R (R Z7645 u28 28) u92 92)⟩,⟨(R u7 Z1148 7),(R u126 Z3306 126),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z337 7),(R Z1658 u92 92),Z3665,(R (R (R Z5816 u63 63) u107 107) u127 127)⟩,⟨(R u46 Z665 46),Z2249,(R Z4453 u117 117),Z7002⟩,⟨(R u84 Z948 84),(R (R Z2872 u117 117) u127 127),(R (R (R Z5001 u63 63) u100 100) u127 127),(R (R Z7751 u28 28) u92 92)⟩,⟨(R u84 Z1213 84),Z3359,(R (R (R Z5480 u63 63) u107 107) u127 127),(R u84 Z1213 84)⟩⟩⟩,⟨⟨⟨Z88,(R Z1363 u28 28),Z3443,(R Z5578 u93 93)⟩,⟨(R u1 Z398 1),(R u102 (R u98 Z1957 98) 102),Z3828,(R (R Z5872 u63 63) u127 127)⟩,⟨Z758,(R (R (R (R Z2453 u79 79) u107 107) u109 109) u127 127),(R Z4684 u114 114),Z7273⟩,⟨(R Z1070 u93 93),Z2930,(R (R Z5252 u100 100) u114 114),(R Z7827 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u126 Z1546 126),Z3528,(R (R (R Z5649 u63 63) u117 117) u127 127)⟩,⟨Z547,(R u71 Z2013 71),Z3895,Z6818⟩,⟨(R Z808 u79 79),(R u57 Z2518 57),(R (R Z4837 u63 63) u127 127),(R (R (R Z7527 u28 28) u92 92) u108 108)⟩,⟨Z1126,(R (R (R Z3119 u92 92) u122 122) u123 123),Z5347,Z1126⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3615,(R (R (R Z5707 u63 63) u100 100) u127 127)⟩,⟨(R (R (R Z598 u74 74) u92 92) u108 108),(R u102 Z2070 102),(R Z4291 u114 114),Z6866⟩,⟨(R Z888 u20 20),(R (R Z2713 u100 100) u114 114),(R (R (R Z4900 u63 63) u117 117) u127 127),(R Z7687 u52 52)⟩,⟨(R u71 Z1165 71),Z3325,(R Z5431 u100 100),(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z341 7),Z1773,Z3694,(R (R (R (R Z5827 u63 63) u109 109) u114 114) u127 127)⟩,⟨Z692,Z2259,(R (R Z4468 u63 63) u127 127),(R (R (R Z7072 u28 28) u74 74) u92 92)⟩,⟨(R u84 Z1000 84),(R Z2876 u127 127),(R (R (R Z5035 u63 63) u109 109) u127 127),(R (R (R Z7755 u28 28) u92 92) u108 108)⟩,⟨(R u84 Z1225 84),Z3378,(R (R (R Z5498 u63 63) u114 114) u127 127),(R u84 Z1225 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13180 ok13180)
