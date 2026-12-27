import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s33946 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244369) (lf 108864805060676) (lf 90117)) (node (lf 3422855203) (lf 1144040758250029158) (lf 3422855203) (lf 3422855203)) (node (lf 13490512069) (lf 1117009263874179124) (lf 13490512069) (lf 13490512069)) (node (lf 61029808136231) (lf 1103496269324222506) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 15771984035) (lf 9371846795140289593372) (lf 15771984035) (lf 15771984035)) (node (lf 16040714439) (lf 9150620988537844842550) (lf 16040714439) (lf 16040714439)) (node (lf 132507192058063) (lf 6494001586253917896712) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11879587985) (lf 981879285827190828) (lf 11879587985) (lf 11879587985)) (node (lf 11289650596080848748562) (lf 139646432870440) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 103367511432038389123694614) (lf 8855491114249139077204) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130743) (lf 8781587004781436207116) (lf 16712130743) (lf 16712130743))) (node (node (lf 10404098780955983101962) (lf 119856096297024) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1441187619047604256) (lf 1116987273641459756) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 105785658223678075989245982) (lf 1103478674856214536) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227925) (lf 122056528871456) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 55528357404707) (lf 1053928081825529884) (lf 55528357404707) (lf 55528357404707)) (node (lf 14698537163) (lf 1144034160575987764) (lf 14698537163) (lf 14698537163)) (node (lf 1925227) (lf 1103496271069052996) (lf 1925227) (lf 1925227))) (node (node (lf 95118293082253) (lf 131950455947275) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693907620) (lf 8634058096983858167836) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16174948559) (lf 1026937269984591936) (lf 16174948559) (lf 16174948559)) (node (lf 1974385) (lf 936849886690279432) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 117653515960331) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503480342) (lf 136347495432232) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1761481) (lf 9372062999808240975958) (lf 1761481) (lf 1761481)) (node (lf 1941725) (lf 999900282278887444) (lf 1941725) (lf 1941725))) (node (node (lf 18143888187405) (lf 139647037456448) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734143692867) (lf 8412724198492798189612) (lf 46734143692867) (lf 46734143692867)) (node (lf 8265145767599913156766) (lf 134702523580428) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3277089) (lf 96768163708966) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483134469) (lf 3359079) (lf 2483134469) (lf 2483134469)) (node (lf 30239724216359) (lf 900805692213329948) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832771269) (lf 1080992560946430004) (lf 14832771269) (lf 14832771269)) (node (lf 1062978719843958954) (lf 7305541231908302716936) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1187975) (lf 1008892087498440732) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 9371981903129110954012) (lf 11879702695) (lf 11879702695)) (node (lf 5704933443) (lf 1117012562409111616) (lf 5704933443) (lf 5704933443)) (node (lf 811091) (lf 130851011411976) (lf 811091) (lf 811091))) (node (node (lf 14295408773) (lf 131950455947316) (lf 14295408773) (lf 14295408773)) (node (lf 12013887643) (lf 1080992560946429992) (lf 12013887643) (lf 12013887643)) (node (lf 1558297154224209946) (lf 9371972933313251541088) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1148553160883421374) (lf 7674737329858134196246) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 6375596059) (lf 1080980466318344203) (lf 6375596059) (lf 6375596059)) (node (lf 15369674949) (lf 1053942375476805684) (lf 15369674949) (lf 15369674949)) (node (lf 1013431976714698912) (lf 16442884116) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3309867) (lf 111062083518506) (lf 3309867) (lf 3309867)))) (node (node (node (lf 73735) (lf 3457393) (lf 73735) (lf 73735)) (node (lf 22542605918217) (lf 9150404801462079504412) (lf 22542605918217) (lf 22542605918217)) (node (lf 6376005711) (lf 8486403093894271664182) (lf 6376005711) (lf 6376005711)) (node (lf 62129856929839) (lf 7453178234893030866952) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 2214731789) (lf 109960223064104) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446953) (lf 1035922479140667432) (lf 62126769446953) (lf 62126769446953)) (node (lf 1744981) (lf 1117021358502264896) (lf 1744981) (lf 1744981)) (node (lf 2007269) (lf 7674566187574735667212) (lf 2007269) (lf 2007269))) (node (node (lf 7896026205551422750854) (lf 1035927978913873974) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 69823216672799) (lf 1144008871808237612) (lf 69823216672799) (lf 69823216672799)) (node (lf 14832853149) (lf 9150639029324633423974) (lf 14832853149) (lf 14832853149)) (node (lf 3293449) (lf 114359544709146) (lf 3293449) (lf 3293449))) (node (node (lf 53330676293663) (lf 1080983764853276683) (lf 53330676293663) (lf 53330676293663)) (node (lf 127008023060679) (lf 963880277192015924) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772442787) (lf 1103472079396962336) (lf 15772442787) (lf 15772442787)) (node (lf 3350935) (lf 999906881764573252) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286731) (lf 3424597) (lf 114362497499206) (lf 286731)) (node (lf 11208532131) (lf 1144042956669141003) (lf 11208532131) (lf 11208532131)) (node (lf 14027399365) (lf 1026938369496236084) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563297027211302) (lf 1103496269726875696) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 614411) (lf 3408255) (lf 614411) (lf 614411)) (node (lf 3288703019) (lf 8486457122796149047324) (lf 3288703019) (lf 3288703019)) (node (lf 53331750412361) (lf 963880277192015936) (lf 53331750412361) (lf 53331750412361)) (node (lf 131407411994831) (lf 8191102041038283653128) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1204243) (lf 1053936877918584843) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 1026920777309929512) (lf 1466531) (lf 1466531)) (node (lf 16577716439) (lf 8265123247394833252438) (lf 16577716439) (lf 16577716439)) (node (lf 16577781975) (lf 7231817312605183361044) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361555) (lf 125353386082368) (lf 10537361555) (lf 10537361555)) (node (lf 5033746499) (lf 8486457131592242069548) (lf 5033746499) (lf 5033746499)) (node (lf 123710025195679) (lf 1103490769484300296) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227927) (lf 96768029491236) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335435) (lf 3375457) (lf 1335435) (lf 1335435)) (node (lf 55528894341157) (lf 6715389547731715719196) (lf 55528894341157) (lf 55528894341157)) (node (lf 15772377291) (lf 1080987063388209204) (lf 15772377291) (lf 15772377291)) (node (lf 1630363545429098570) (lf 1103496271471706186) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10537246853) (lf 85770967089180) (lf 10537246853) (lf 10537246853)) (node (lf 1433647) (lf 8412724189696705167388) (lf 1433647) (lf 1433647)) (node (lf 16174948553) (lf 1117009263874179136) (lf 16174948553) (lf 16174948553)) (node (lf 202317723467824) (lf 7305766411889671651336) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1220629) (lf 123154362794036) (lf 1220629) (lf 1220629)) (node (lf 135802505339063) (lf 1117010363385823272) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711852233) (lf 9150593986731289870426) (lf 16711852233) (lf 16711852233)) (node (lf 1720444884563640414) (lf 114359142055956) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 720662262378037388) (lf 1008916276754251848) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 46734143692805) (lf 8634112148975479734316) (lf 46734143692805) (lf 46734143692805)) (node (lf 9371950412022486253726) (lf 1103503963892465676) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3211559) (lf 107763280150566) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3359083) (lf 4630814725) (lf 4630814725)) (node (lf 88858040197222780681601030) (lf 1008892084880834588) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15906513037) (lf 1144046255204073524) (lf 15906513037) (lf 15906513037)) (node (lf 1941739) (lf 5682263782215928414216) (lf 1941739) (lf 1941739))) (node (node (lf 1302667) (lf 1035913685262712860) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 9150666010240467468316) (lf 12819226795) (lf 12819226795)) (node (lf 5839151123) (lf 1053965465221333056) (lf 5839151123) (lf 5839151123)) (node (lf 2023669) (lf 5682272791614206427148) (lf 2023669) (lf 2023669))) (node (node (lf 10256632915856606773254) (lf 136347495333899) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11946770586) (lf 819749693805723692) (lf 11946770586) (lf 11946770586)) (node (lf 121510733373595) (lf 9150639026026098540640) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227907) (lf 130851950936086) (lf 3227907) (lf 3227907))) (node (node (lf 10805829787) (lf 1026938369496236043) (lf 10805829787) (lf 10805829787)) (node (lf 8412670170696942895236) (lf 109955995140148) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181492323) (lf 134702523662358) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 104465416306736) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122439) (lf 3391859) (lf 1122439) (lf 1122439)) (node (lf 1333091880732508168) (lf 981870486714056732) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 7449731147) (lf 8412670160794827784246) (lf 7449731147) (lf 7449731147)) (node (lf 69826572574799) (lf 6272613635771236352008) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3288473609) (lf 123154362794024) (lf 3288473609) (lf 3288473609)) (node (lf 132503030849709) (lf 100059182432296) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531270608053633044) (lf 8486511190180933402696) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121147495) (lf 91268860657676) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416376969) (lf 109955995140103) (lf 12416376969) (lf 12416376969)) (node (lf 12819292335) (lf 8043600165833586163756) (lf 12819292335) (lf 12819292335)) (node (lf 1810645) (lf 9372063008604333998182) (lf 1810645) (lf 1810645)) (node (lf 3244301) (lf 96767761055776) (lf 3244301) (lf 3244301))) (node (node (lf 10625756950164884652048) (lf 1026943869403299936) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8486466154191170060422) (lf 1035937872303685684) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 195719848542276) (lf 1103496268653133856) (lf 195719848542276) (lf 195719848542276)) (node (lf 3227973) (lf 999907981276201030) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548899) (lf 3408215) (lf 114362765934666) (lf 548899)) (node (lf 11476983971) (lf 774704900767809564) (lf 11476983971) (lf 11476983971)) (node (lf 936859236700815496) (lf 1117010363385823284) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407143297191) (lf 134703463465030) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1663115) (lf 3539327) (lf 1663115) (lf 1663115)) (node (lf 3288703013) (lf 9371900838335818137628) (lf 3288703013) (lf 3288703013)) (node (lf 53331750363153) (lf 1035937872303685696) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773452495) (lf 7453250292487068925960) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1812127763) (lf 4295393287) (lf 1812127763) (lf 1812127763)) (node (lf 1387137825643986964) (lf 116553870213160) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798001593970114710) (lf 8412724221582542372950) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 25233924214) (lf 7231844334202947633172) (lf 25233924214) (lf 25233924214))) (node (node (lf 14698111123) (lf 126450682822667) (lf 14698111123) (lf 14698111123)) (node (lf 15235326147) (lf 9371900847131911159852) (lf 15235326147) (lf 15235326147)) (node (lf 122610245099727) (lf 16442785800) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162395) (lf 12349374500) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597603) (lf 3490145) (lf 1597603) (lf 1597603)) (node (lf 125905692565637) (lf 8043555121041219354652) (lf 125905692565637) (lf 125905692565637)) (node (lf 14832771275) (lf 1053967664244621364) (lf 14832771275) (lf 14832771275)) (node (lf 13355938164155175485482) (lf 16443490398) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 139275) (lf 85766202163207) (lf 139275) (lf 139275)) (node (lf 7449485359) (lf 9150593952646429409308) (lf 7449485359) (lf 7449485359)) (node (lf 16174948497) (lf 1026938369496236096) (lf 16174948497) (lf 16174948497)) (node (lf 132507124990160) (lf 107761266884616) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 46732801187861) (lf 125351036878859) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925142) (lf 1026943867054456872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843401) (lf 8855473103149164445786) (lf 1843401) (lf 1843401)) (node (lf 140204310388959) (lf 828752501456273430) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 990879889489035404) (lf 963886877550231636) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14295802051) (lf 9372026947921477763116) (lf 14295802051) (lf 14295802051)) (node (lf 193520556818464) (lf 1103473178103300116) (lf 193520556818464) (lf 193520556818464)) (node (lf 3326247) (lf 111061815083046) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 3506539) (lf 13221568645) (lf 13221568645)) (node (lf 127005875298467) (lf 1080949679992504348) (lf 127005875298467) (lf 127005875298467)) (node (lf 990906280788394124) (lf 963870381587300406) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16175177901) (lf 81372987424776) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433735) (lf 1144000075715018759) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 819749693805658152) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 1053967664244621376) (lf 14295916739) (lf 14295916739)) (node (lf 2023651) (lf 7231817308207136849932) (lf 2023651) (lf 2023651))) (node (node (lf 10671546515) (lf 139647305891892) (lf 10671546515) (lf 10671546515)) (node (lf 532509) (lf 963864884029063212) (lf 532509) (lf 532509)) (node (lf 120410684874907) (lf 8855473108646722584676) (lf 120410684874907) (lf 120410684874907)) (node (lf 3482023) (lf 7674566195271317061658) (lf 3482023) (lf 3482023))) (node (node (lf 10671579287) (lf 1080981567373705302) (lf 10671579287) (lf 10671579287)) (node (lf 47834058006599) (lf 123151745286196) (lf 47834058006599) (lf 47834058006599)) (node (lf 15504023779) (lf 1103496267982045206) (lf 15504023779) (lf 15504023779)) (node (lf 3359031) (lf 8191246178216592326704) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 1053928081825726492) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 8412697182392592056374) (lf 14027448523) (lf 14027448523)) (node (lf 110621361578709332567638062) (lf 7231844327605877866504) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5436219409) (lf 136348770959400) (lf 5436219409) (lf 5436219409)) (node (lf 1080961229026328720) (lf 117653515960360) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14832804037) (lf 8855419056655101018196) (lf 14832804037) (lf 14832804037)) (node (lf 8523800663) (lf 7674701295563557027852) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416360585) (lf 116557292929088) (lf 12416360585) (lf 12416360585)) (node (lf 17114325151) (lf 954857684640202796) (lf 17114325151) (lf 17114325151)) (node (lf 53332690034775) (lf 1103458883646619656) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162383) (lf 12349341728) (lf 3162383) (lf 3162383))) (node (node (lf 10805813393) (lf 1117015861950873696) (lf 10805813393) (lf 10805813393)) (node (lf 44535120453701) (lf 1144024264971190324) (lf 44535120453701) (lf 44535120453701)) (node (lf 195719848296484) (lf 1103490771363348516) (lf 195719848296484) (lf 195719848296484)) (node (lf 3260743) (lf 13960151120) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 963856087935942684) (lf 15235113123) (lf 15235113123)) (node (lf 12175256455500754599946) (lf 1035947767908483124) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1071983720075411622) (lf 2007224) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 9887652997286160605194) (lf 9060220939) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 95119232770189) (lf 9150548916650155622428) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716473473078771728) (lf 1144024264971190336) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8855513644349823500462) (lf 96766150443016) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403094675) (lf 109960223064116) (lf 10403094675) (lf 10403094675)) (node (lf 11437260579116744491030) (lf 125351036977192) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101255881) (lf 8855473100950141190230) (lf 15101255881) (lf 15101255881)) (node (lf 16712130745) (lf 91269397528596) (lf 16712130745) (lf 16712130745))) (node (node (lf 18143888236557) (lf 131950455947328) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 8412697176895033917484) (lf 14161633475) (lf 14161633475)) (node (lf 140202699612319) (lf 1103466580496564236) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293467) (lf 108862657576996) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1409359877) (lf 3424613) (lf 1409359877) (lf 1409359877)) (node (lf 1026915284114751620) (lf 8855211860285916020764) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15906463941) (lf 1053968763756265524) (lf 15906463941) (lf 15906463941)) (node (lf 131407411765419) (lf 5903588682303826657288) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 385055) (lf 954848891969896476) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 9150611967044938924060) (lf 4228243495) (lf 4228243495)) (node (lf 8855446076609906933904) (lf 1008926169741606976) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132506990543024) (lf 8781541966586139164680) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 14295408787) (lf 128649974415367) (lf 14295408787) (lf 14295408787)) (node (lf 16644513974) (lf 1144039658134208552) (lf 16644513974) (lf 16644513974)) (node (lf 1794139) (lf 9371999951612480929882) (lf 1794139) (lf 1794139)) (node (lf 140204243271902) (lf 999900282413105174) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 4228128799) (lf 1026937269984591883) (lf 4228128799) (lf 4228128799)) (node (lf 15369576645) (lf 981884780365135924) (lf 15369576645) (lf 15369576645)) (node (lf 15101321377) (lf 1103489670777962516) (lf 15101321377) (lf 15101321377)) (node (lf 3522857) (lf 7305703380186586021930) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11074183301) (lf 3342703) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981061849222) (lf 7822239228152575868956) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062970472298741900) (lf 1035927976698970166) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1957999) (lf 82472499068936) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 9328558120) (lf 1695919) (lf 1695919)) (node (lf 35737416605737) (lf 963864884028997672) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 1053968763756265536) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 8781343810401557757964) (lf 1859763) (lf 1859763))) (node (node (lf 14429708439) (lf 900819990092513334) (lf 14429708439) (lf 14429708439)) (node (lf 1564735) (lf 1035922479140732972) (lf 1564735) (lf 1564735)) (node (lf 990912328639266970) (lf 9150639028225121796196) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178761) (lf 7305793443383040573466) (lf 3178761) (lf 3178761))) (node (node (lf 14966579351) (lf 1008926172358901850) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 131948912050228) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772475619) (lf 1103469879971020826) (lf 15772475619) (lf 15772475619)) (node (lf 3522871) (lf 999903583229689918) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740205152082650513412) (lf 3473785) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 129204227498147) (lf 7822320292945868685340) (lf 129204227498147) (lf 129204227498147)) (node (lf 13893198023) (lf 9150593966940080570422) (lf 13893198023) (lf 13893198023)) (node (lf 140203907735787) (lf 87970057289736) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14026940557) (lf 819749699241558060) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 126450682724392) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 9371972926716181774420) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986667575) (lf 8191246158425383026700) (lf 7986667575) (lf 7986667575))) (node (node (lf 1515681) (lf 117653516058635) (lf 1515681) (lf 1515681)) (node (lf 4362592305) (lf 1026915279751872556) (lf 4362592305) (lf 4362592305)) (node (lf 53332690001951) (lf 1103469878763061256) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293455) (lf 8191246169420499304480) (lf 3293455) (lf 3293455))) (node (node (lf 1008894837821505680) (lf 1117018061242564708) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1477224663142154308) (lf 1026937269984591924) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1099004218327990436) (lf 134702523793446) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457353) (lf 8191246185913173721150) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 155653) (lf 3342673) (lf 114362363281476) (lf 155653)) (node (lf 2886000675) (lf 1080992562489983082) (lf 2886000675) (lf 2886000675)) (node (lf 110514274869385) (lf 1144030862041055284) (lf 110514274869385) (lf 110514274869385)) (node (lf 13208400242012121219142) (lf 16443064362) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 106507) (lf 3416479) (lf 106507) (lf 106507)) (node (lf 8633859947400709554314) (lf 7896161312436369653788) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040845519) (lf 9371981917422762115126) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735759) (lf 7231871349203642138632) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14027071633) (lf 981879282806915083) (lf 14027071633) (lf 14027071633)) (node (lf 1499315) (lf 100059853537320) (lf 1499315) (lf 1499315)) (node (lf 14967038163) (lf 9371999948313946046548) (lf 14967038163) (lf 14967038163)) (node (lf 17114783975) (lf 122055186694156) (lf 17114783975) (lf 17114783975))) (node (node (lf 85232590831888008332066826) (lf 123154362794048) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 1144008871808335916) (lf 1597507) (lf 1597507)) (node (lf 123710025195735) (lf 134702523547656) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277077) (lf 828753601907441700) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335431) (lf 3277151) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 1116978477548240924) (lf 29140078370853) (lf 29140078370853)) (node (lf 15772278987) (lf 1026943867054456884) (lf 15772278987) (lf 15772278987)) (node (lf 61030076801099) (lf 16443277380) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 10537279629) (lf 85764591550471) (lf 10537279629) (lf 10537279629)) (node (lf 1062946280693907596) (lf 8855419025868775440412) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132505178595529) (lf 1035944469373550656) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856716849) (lf 999900281473581064) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013756563) (lf 119855827861556) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 139646432968744) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040023) (lf 8412724223781565628506) (lf 2040023) (lf 2040023)) (node (lf 16376496348) (lf 12349243412) (lf 16376496348) (lf 16376496348))) (node (node (lf 2214830101) (lf 139646432968715) (lf 2214830101) (lf 2214830101)) (node (lf 55530236715075) (lf 8855446056262632734764) (lf 55530236715075) (lf 55530236715075)) (node (lf 9371954918371161194654) (lf 1103486371706159116) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3326241) (lf 999900283486847014) (lf 3326241) (lf 3326241)))) (node (node (node (lf 4630618117) (lf 3408231) (lf 4630618117) (lf 4630618117)) (node (lf 56628540153895) (lf 954848888547082268) (lf 56628540153895) (lf 56628540153895)) (node (lf 15906513093) (lf 1117021358502264884) (lf 15906513093) (lf 15906513093)) (node (lf 1071985919098699946) (lf 7453115184498247565320) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1302673) (lf 1008892084880637963) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 8855491083462813499420) (lf 12819243183) (lf 12819243183)) (node (lf 5704933395) (lf 1144034160575987776) (lf 5704933395) (lf 5704933395)) (node (lf 811059) (lf 828743704692031500) (lf 811059) (lf 811059))) (node (node (lf 117108525670533) (lf 131948911951883) (lf 117108525670533) (lf 117108525670533)) (node (lf 12752142506) (lf 1144042956669141032) (lf 12752142506) (lf 12752142506)) (node (lf 1558295504352788506) (lf 8855473106447699329120) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162371) (lf 8191246163922941165590) (lf 3162371) (lf 3162371))) (node (node (lf 4228112407) (lf 1144030862041055243) (lf 4228112407) (lf 4228112407)) (node (lf 14295801989) (lf 1080963973643681844) (lf 14295801989) (lf 14295801989)) (node (lf 1859683) (lf 1103472078725873686) (lf 1859683) (lf 1859683)) (node (lf 3178801) (lf 936849889374634032) (lf 3178801) (lf 3178801)))) (node (node (node (lf 188423) (lf 3482023) (lf 188423) (lf 188423)) (node (lf 26940786663433) (lf 900805692213428252) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449747535) (lf 8633977046484216512566) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574823) (lf 84671522357256) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3288473613) (lf 116553870016519) (lf 3288473613) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 1080958476085461032) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 46734814781461) (lf 1144042956669141056) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007253) (lf 7674584201973245181964) (lf 2007253) (lf 2007253))) (node (node (lf 10805764245) (lf 1116992772206690358) (lf 10805764245) (lf 10805764245)) (node (lf 11732417495893667069982) (lf 819749694476828716) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101305045) (lf 9371999958209550696550) (lf 15101305045) (lf 15101305045)) (node (lf 3326217) (lf 122056126218266) (lf 3326217) (lf 3326217))) (node (node (lf 53330676293661) (lf 1080983766665396314) (lf 53330676293661) (lf 53330676293661)) (node (lf 127008023044291) (lf 981894675969933364) (lf 127008023044291) (lf 127008023044291)) (node (lf 8634112179769926238370) (lf 1103473178908606496) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522881) (lf 13154844740) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548875) (lf 3473749) (lf 8781587036667273412678) (lf 548875)) (node (lf 11476967587) (lf 1117024658043895920) (lf 11476967587) (lf 11476967587)) (node (lf 114912455598217) (lf 1035945568885194804) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407143526567) (lf 16443113520) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1155211) (lf 3441023) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 8634031075386093895708) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434569) (lf 981894675969933376) (lf 62127843434569) (lf 62127843434569)) (node (lf 131407411994799) (lf 91268592222216) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1543675923) (lf 1053936880133685292) (lf 1543675923) (lf 1543675923)) (node (lf 1466515) (lf 1035927976698888232) (lf 1466515) (lf 1466515)) (node (lf 14967038103) (lf 8412697199984778100822) (lf 14967038103) (lf 14967038103)) (node (lf 16577781943) (lf 7305604288900155785236) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698127515) (lf 125351036977163) (lf 14698127515) (lf 14698127515)) (node (lf 13356277955) (lf 8634031084182186917932) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862871) (lf 1103492968507588616) (lf 140202833862871) (lf 140202833862871)) (node (lf 3277079) (lf 855785095276511268) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597579) (lf 3408225) (lf 1597579) (lf 1597579)) (node (lf 55528357404677) (lf 774704902110019612) (lf 55528357404677) (lf 55528357404677)) (node (lf 129207314768067) (lf 1117015860944044084) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630363545429098538) (lf 16443326538) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 11610988677) (lf 85765396856843) (lf 11610988677) (lf 11610988677)) (node (lf 3288719403) (lf 8486511165991677591580) (lf 3288719403) (lf 3288719403)) (node (lf 14027399313) (lf 1144030862041055296) (lf 14027399313) (lf 14027399313)) (node (lf 132507192107185) (lf 8191210127429340741640) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46731190509587) (lf 123151745187851) (lf 46731190509587) (lf 46731190509587)) (node (lf 101717107859607) (lf 1026940568519524392) (lf 101717107859607) (lf 101717107859607)) (node (lf 1745097) (lf 8486529214475047567450) (lf 1745097) (lf 1745097)) (node (lf 1720444884563640382) (lf 122055723565076) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 990879889489084564) (lf 1035937874518523976) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55531042021381) (lf 9150638997438796218412) (lf 55531042021381) (lf 55531042021381)) (node (lf 1843297) (lf 16442818572) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 7674737338654227218470) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 3391851) (lf 9463472261) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 1026906483658752028) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832672909) (lf 1144050653250650164) (lf 14832672909) (lf 14832672909)) (node (lf 15906726061) (lf 5903624711100845686792) (lf 15906726061) (lf 15906726061))) (node (node (lf 1433739) (lf 1053928081825431563) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 9372026939125384740892) (lf 16040452267) (lf 16040452267)) (node (lf 6107586579) (lf 1117015860944044096) (lf 6107586579) (lf 6107586579)) (node (lf 2007267) (lf 828744804203675660) (lf 2007267) (lf 2007267))) (node (node (lf 10256777031044682629126) (lf 136348770959412) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 104465551409306) (lf 94562295382060) (lf 104465551409306) (lf 104465551409306)) (node (lf 122610245066955) (lf 9371999954911015813216) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260675) (lf 828750302701420570) (lf 3260675) (lf 3260675))) (node (node (lf 10805829783) (lf 1035945571099918422) (lf 10805829783) (lf 10805829783)) (node (lf 1630279) (lf 116553870213172) (lf 1630279) (lf 1630279)) (node (lf 6913024067) (lf 1103486372377247766) (lf 6913024067) (lf 6913024067)) (node (lf 3309875) (lf 7453367408067613327408) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1237127) (lf 3424627) (lf 1237127) (lf 1237127)) (node (lf 1333091880732491784) (lf 1008892084880932892) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 6375989319) (lf 8412679167994082541622) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574767) (lf 6493974564656153624584) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5435957257) (lf 125353386082344) (lf 5435957257) (lf 5435957257)) (node (lf 132503030833297) (lf 4295393320) (lf 132503030833297) (lf 132503030833297)) (node (lf 1531270608053633044) (lf 9150593976835685220424) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121147479) (lf 7231916387398939181068) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237129) (lf 109960223064128) (lf 1237129) (lf 1237129)) (node (lf 12819292319) (lf 8412535047308448284716) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 9150666053121420951658) (lf 14832803997) (lf 14832803997)) (node (lf 3260685) (lf 891813892027105312) (lf 3260685) (lf 3260685))) (node (node (lf 10625756967207516225552) (lf 1035951068658057312) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8486466157489772093574) (lf 1053952271081603124) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 195719848542244) (lf 16442982432) (lf 195719848542244) (lf 195719848542244)) (node (lf 3162439) (lf 13289062470) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 122059750096976) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 85765396955164) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1144031961552699444) (lf 1663051) (lf 1663051)) (node (lf 135805189808295) (lf 134703731900490) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 80999653353768227677749252) (lf 85770966892555) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 8043744272225569259548) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192721) (lf 1053952271081603136) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773452463) (lf 7010555456314998652936) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5570224147) (lf 9060220980) (lf 5570224147) (lf 5570224147)) (node (lf 1499191) (lf 117653516058664) (lf 1499191) (lf 1499191)) (node (lf 15101255893) (lf 8486511197877514797142) (lf 15101255893) (lf 15101255893)) (node (lf 25233924214) (lf 7305631310497920057364) (lf 25233924214) (lf 25233924214))) (node (node (lf 8043492070650799079562) (lf 128651921014848) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624729795) (lf 8043744281021662281772) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612375) (lf 1103512759717183496) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195163) (lf 104464611000356) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 94569074278532) (lf 8412490002516081475612) (lf 94569074278532) (lf 94569074278532)) (node (lf 15906513099) (lf 1080989262411497524) (lf 15906513099) (lf 15906513099)) (node (lf 131407546245347) (lf 16443621486) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 385041) (lf 85770967187484) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 9371954881531346681884) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353737) (lf 1035945568885194816) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507124990128) (lf 7453376393276635529224) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10182836931262867980292) (lf 125353654517812) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076626847213796245654) (lf 1117015860944044072) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2040033) (lf 9150621008329054142554) (lf 2040033) (lf 2040033)) (node (lf 140204310388927) (lf 828753600967917590) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1302559) (lf 981901273039798283) (lf 1302559) (lf 1302559)) (node (lf 15369543875) (lf 100059853537332) (lf 15369543875) (lf 15369543875)) (node (lf 193520556703776) (lf 1103475377126588436) (lf 193520556703776) (lf 193520556703776)) (node (lf 3408169) (lf 114360350015526) (lf 3408169) (lf 3408169)))) (node (node (node (lf 10000375941) (lf 3162479) (lf 10000375941) (lf 10000375941)) (node (lf 127005875364007) (lf 1116978477548339228) (lf 127005875364007) (lf 127005875364007)) (node (lf 1062963874826322060) (lf 981884780365217846) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1941733) (lf 828744803935240200) (lf 1941733) (lf 1941733))) (node (node (lf 1695879) (lf 1144000075715018763) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 94562295316520) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 1080989262411497536) (lf 14295916691) (lf 14295916691)) (node (lf 2023635) (lf 7305604284502109274124) (lf 2023635) (lf 2023635))) (node (node (lf 12282159251) (lf 100064618348598) (lf 12282159251) (lf 12282159251)) (node (lf 434221) (lf 981879282806980652) (lf 434221) (lf 434221)) (node (lf 999920078253867210) (lf 9150621013826612281444) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3514795) (lf 87971265249306) (lf 3514795) (lf 3514795))) (node (node (lf 12819095707) (lf 1080981565829988363) (lf 12819095707) (lf 12819095707)) (node (lf 56630151028807) (lf 125351036977204) (lf 56630151028807) (lf 56630151028807)) (node (lf 15772459235) (lf 1103503964563554326) (lf 15772459235) (lf 15772459235)) (node (lf 3408183) (lf 108863462883376) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9740061023700435124228) (lf 3408249) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11745468587) (lf 1080949679992602652) (lf 11745468587) (lf 11745468587)) (node (lf 14027448519) (lf 9150566945342316298294) (lf 14027448519) (lf 14027448519)) (node (lf 110621361578709332299202606) (lf 7305631303900850290696) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 9731940489) (lf 94561490010119) (lf 9731940489) (lf 9731940489)) (node (lf 1080961229026328720) (lf 119852807651368) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295802005) (lf 9150566961834990714964) (lf 14295802005) (lf 14295802005)) (node (lf 8523800631) (lf 7305793435686459179020) (lf 8523800631) (lf 8523800631))) (node (node (lf 1220745) (lf 116553870213131) (lf 1220745) (lf 1220745)) (node (lf 140200551833775) (lf 963864884029161516) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825498701915) (lf 1103463281693196296) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211535) (lf 8191210140623480274976) (lf 3211535) (lf 3211535))) (node (node (lf 15100813469) (lf 1053967664244621323) (lf 15100813469) (lf 15100813469)) (node (lf 40136939708425) (lf 963886874261880884) (lf 40136939708425) (lf 40136939708425)) (node (lf 125909316706469) (lf 1103496268921569316) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293511) (lf 14899675230) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 1008892084880736284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12175328513094792527882) (lf 1053962166686400564) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1108012517094375590) (lf 1103496270666399806) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 9887652997285959254020) (lf 117656804573195) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 97318390243469) (lf 9371909845535072895004) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901350691461298454544) (lf 963886874261880896) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9372026984762365821102) (lf 882806691161735176) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12013707411) (lf 116557292929076) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 126450682822696) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711950551) (lf 9150621006130030886998) (lf 16711950551) (lf 16711950551)) (node (lf 136905708437688) (lf 96766955749396) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 2214830107) (lf 131948912050187) (lf 2214830107) (lf 2214830107)) (node (lf 15235375299) (lf 8486484153190006341676) (lf 15235375299) (lf 15235375299)) (node (lf 140202699579599) (lf 1103469879031496716) (lf 140202699579599) (lf 140202699579599)) (node (lf 3178785) (lf 114360215797796) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483101701) (lf 3457381) (lf 2483101701) (lf 2483101701)) (node (lf 125355869642884) (lf 9150359765465805717532) (lf 125355869642884) (lf 125355869642884)) (node (lf 13624713357) (lf 1080990361923141684) (lf 13624713357) (lf 13624713357)) (node (lf 1071986469458690250) (lf 6124949611188743929864) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 647215) (lf 954848888546885643) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 9371972895929856196636) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 1026940568519524416) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 111059801817096) (lf 974947) (lf 974947))) (node (node (lf 117108525670547) (lf 128651921014836) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819259563) (lf 1053968763756265512) (lf 12819259563) (lf 12819259563)) (node (lf 52232909840411) (lf 9372063002007264231514) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204243271870) (lf 12349259798) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6375612447) (lf 1035944471588290644) (lf 6375612447) (lf 6375612447)) (node (lf 13490495621) (lf 1008906378532012084) (lf 13490495621) (lf 13490495621)) (node (lf 123710025113761) (lf 1103490770289606676) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162411) (lf 12349423658) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3375473) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981531652230) (lf 7896026204447548293148) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1695823) (lf 1053942375476887606) (lf 1695823) (lf 1695823)) (node (lf 62129856929895) (lf 5903651732698609958920) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7600842271574581133446) (lf 9060220968) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62125695672361) (lf 981879282806915112) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569923) (lf 1080990361923141696) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 828750301761896460) (lf 1728691) (lf 1728691))) (node (node (lf 14429905047) (lf 954863185621057590) (lf 14429905047) (lf 14429905047)) (node (lf 35738356211759) (lf 1053936877918650412) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305051) (lf 9371999957110039068772) (lf 15101305051) (lf 15101305051)) (node (lf 3211529) (lf 107762474844186) (lf 3211529) (lf 3211529))) (node (node (lf 14966841503) (lf 1026940568519524363) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821732469624815622) (lf 136347495432244) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15504007363) (lf 1103473178505953306) (lf 15504007363) (lf 15504007363)) (node (lf 3162431) (lf 12752191550) (lf 3162431) (lf 3162431)))) (node (node (node (lf 9740205152083120300038) (lf 3506553) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 15772000427) (lf 8043681221830785957916) (lf 15772000427) (lf 15772000427)) (node (lf 14966972619) (lf 8855464076158700388406) (lf 14966972619) (lf 14966972619)) (node (lf 132507192090831) (lf 6493992579054663139336) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10805715081) (lf 94562295316491) (lf 10805715081) (lf 10805715081)) (node (lf 3691421747) (lf 128649974415400) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248672326) (lf 8634112170965712289876) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17114800375) (lf 108861046964236) (lf 17114800375) (lf 17114800375))) (node (node (lf 1515657) (lf 117657073008704) (lf 1515657) (lf 1515657)) (node (lf 4362592289) (lf 1035922479140831276) (lf 4362592289) (lf 4362592289)) (node (lf 69825498701903) (lf 1103472077786349576) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326223) (lf 108862389141536) (lf 3326223) (lf 3326223))) (node (node (lf 1335331) (lf 1144039658134208523) (lf 1335331) (lf 1335331)) (node (lf 1477220814650114056) (lf 1035944469373550644) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 9003074083391570215076) (lf 1103490771497566246) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162443) (lf 108864402407486) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 286725) (lf 3375445) (lf 122058944790596) (lf 286725)) (node (lf 3422871587) (lf 1080992560946429963) (lf 3422871587) (lf 3422871587)) (node (lf 14027399367) (lf 981902372551442484) (lf 14027399367) (lf 14027399367)) (node (lf 13208400242012121219110) (lf 1103489672657010736) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 221195) (lf 3359103) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 8043735265026314502172) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297862) (lf 9150666024534118629430) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735727) (lf 7305658325498614562824) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14027202705) (lf 1026915279751708683) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 954863182198259752) (lf 12282388643) (lf 12282388643)) (node (lf 14430134471) (lf 9150666041026793046100) (lf 14430134471) (lf 14430134471)) (node (lf 17114783959) (lf 8781650055176219508748) (lf 17114783959) (lf 17114783959))) (node (node (lf 10671595675) (lf 123151745286155) (lf 10671595675) (lf 10671595675)) (node (lf 4765294659) (lf 7896161321232462676012) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195727) (lf 1103486371437723656) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162391) (lf 91270471270436) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 1144000075715117084) (lf 55528357437477) (lf 55528357437477)) (node (lf 14698504387) (lf 1035951066443415604) (lf 14698504387) (lf 14698504387)) (node (lf 61030076801067) (lf 1103496271203270726) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 11611021453) (lf 774704900767711243) (lf 11611021453) (lf 11611021453)) (node (lf 1062944631225090188) (lf 9150566931048665137180) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353743) (lf 1053958868151468096) (lf 132506252353743) (lf 132506252353743)) (node (lf 202317723713616) (lf 12349145096) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14161240211) (lf 119852807651339) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091751) (lf 1053958868151468072) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711950549) (lf 8486511200076538052698) (lf 16711950549) (lf 16711950549)) (node (lf 2089087) (lf 107762072190996) (lf 2089087) (lf 2089087))) (node (node (lf 88521223397517) (lf 954873081225707592) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042021443) (lf 9150611975841031946284) (lf 55531042021443) (lf 55531042021443)) (node (lf 9371954918371161129118) (lf 1103490769752735756) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309861) (lf 12349390886) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483200005) (lf 3424615) (lf 2483200005) (lf 2483200005)) (node (lf 30239724199971) (lf 963856087936040988) (lf 30239724199971) (lf 30239724199971)) (node (lf 14027366541) (lf 1144042956669141044) (lf 14027366541) (lf 14027366541)) (node (lf 16175177963) (lf 8190984947447971807240) (lf 16175177963) (lf 16175177963))) (node (node (lf 1433745) (lf 1008892087766876188) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 9150638988642703196188) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 1026943867054456896) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 7305577262904345001996) (lf 679987) (lf 679987))) (node (node (lf 954848892909928580) (lf 131950724382772) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12752142490) (lf 1144046255204073512) (lf 12752142490) (lf 12752142490)) (node (lf 12765570287405265141786) (lf 9150621011627589025888) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3187075) (lf 108861718052886) (lf 3187075) (lf 3187075))) (node (node (lf 6375596055) (lf 981902375571374166) (lf 6375596055) (lf 6375596055)) (node (lf 15369543813) (lf 1116992771199516724) (lf 15369543813) (lf 15369543813)) (node (lf 6913040483) (lf 1103473178237517846) (lf 6913040483) (lf 6913040483)) (node (lf 3211569) (lf 12349472816) (lf 3211569) (lf 3211569)))) (node (node (node (lf 319495) (lf 3506545) (lf 319495) (lf 319495)) (node (lf 26940786647049) (lf 954848888547180572) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302214727) (lf 8855337975369133785142) (lf 5302214727) (lf 5302214727)) (node (lf 62129856897103) (lf 6051252706886319079432) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 5435957261) (lf 116557292929064) (lf 5435957261) (lf 5435957261)) (node (lf 91882494582086001678942224) (lf 1116987273641295912) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 186922681647172) (lf 1144046255204073536) (lf 186922681647172) (lf 186922681647172)) (node (lf 2023543) (lf 7305658327697637818380) (lf 2023543) (lf 2023543))) (node (node (lf 1237141) (lf 1116992772475125814) (lf 1237141) (lf 1237141)) (node (lf 11732696719620923834398) (lf 7379517379178834346028) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1843421) (lf 9150666050922397696102) (lf 1843421) (lf 1843421)) (node (lf 3178765) (lf 90170691190816) (lf 3178765) (lf 3178765))) (node (node (lf 53330676293649) (lf 1117012563415990362) (lf 53330676293649) (lf 53330676293649)) (node (lf 7896134315035445444742) (lf 1008916274136809524) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876069) (lf 1103475377931894816) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 909835988728627270) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3490133) (lf 122059079008326) (lf 286739)) (node (lf 12013838499) (lf 1144046255204073483) (lf 12013838499) (lf 12013838499)) (node (lf 13490495625) (lf 1053959967663112244) (lf 13490495625) (lf 13490495625)) (node (lf 127008828350631) (lf 134702926594110) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1269899) (lf 3473791) (lf 1269899) (lf 1269899)) (node (lf 3020251173) (lf 8855392004271011168284) (lf 3020251173) (lf 3020251173)) (node (lf 62128917192783) (lf 1008916274136809536) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203773485263) (lf 6494019600652427411464) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1812111379) (lf 1116987274916986924) (lf 1812111379) (lf 1812111379)) (node (lf 3557187621) (lf 1116992771199516712) (lf 3557187621) (lf 3557187621)) (node (lf 16577650887) (lf 8486484176279750525014) (lf 16577650887) (lf 16577650887)) (node (lf 16577650871) (lf 7674539170375017906196) (lf 16577650871) (lf 16577650871))) (node (node (lf 10671579283) (lf 125353654517824) (lf 10671579283) (lf 10671579283)) (node (lf 13624713411) (lf 8855392013067104190508) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862863) (lf 1103496267042521096) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293463) (lf 891813892295540772) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335443) (lf 3440993) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 7379472334386467536924) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8634058124478159274122) (lf 1144037459110920244) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1630363545428901930) (lf 1103503968455868496) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 11611119757) (lf 85771235524636) (lf 11611119757) (lf 11611119757)) (node (lf 3288719399) (lf 8634085118581622439964) (lf 3288719399) (lf 3288719399)) (node (lf 16175079633) (lf 981902372551442496) (lf 16175079633) (lf 16175079633)) (node (lf 132507191877809) (lf 104462731952136) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46732801122323) (lf 123154631229492) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015642841255) (lf 1080983764853276712) (lf 105015642841255) (lf 105015642841255)) (node (lf 2040021) (lf 8855464095949909688410) (lf 2040021) (lf 2040021)) (node (lf 1720444884563509310) (lf 828747003898052630) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 990879889489084556) (lf 1117002667811340360) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11953940559313576148996) (lf 9371999926323713490988) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 53332689952801) (lf 1103512759985618956) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260711) (lf 8191246172719034187814) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000343173) (lf 3441003) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952419553286) (lf 1035913683047710748) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15906414733) (lf 900819985864589366) (lf 15906414733) (lf 15906414733)) (node (lf 16175177957) (lf 828743704423596040) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695883) (lf 1080949679992307723) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 9372062967922403770396) (lf 12819226791) (lf 12819226791)) (node (lf 14430150867) (lf 1144037459110920256) (lf 14430150867) (lf 14430150867)) (node (lf 2007251) (lf 6493947545257412608012) (lf 2007251) (lf 2007251))) (node (node (lf 10256777044239291965446) (lf 139647037456436) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 532533) (lf 900814488306352172) (lf 532533) (lf 532533)) (node (lf 122610245066907) (lf 9372063005305799114848) (lf 122610245066907) (lf 122610245066907)) (node (lf 3285391) (lf 7231844337501482516506) (lf 3285391) (lf 3285391))) (node (node (lf 12819112095) (lf 1053959969609433174) (lf 12819112095) (lf 12819112095)) (node (lf 47833655337027) (lf 117653516058676) (lf 47833655337027) (lf 47833655337027)) (node (lf 6913024035) (lf 1103489670912180246) (lf 6913024035) (lf 6913024035)) (node (lf 3391797) (lf 107763951239216) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1368199) (lf 3506547) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 1026906483658850332) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 8486466144289054965814) (lf 7449731143) (lf 7449731143)) (node (lf 69826438324327) (lf 828750301493461000) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288604689) (lf 126452897726504) (lf 3288604689) (lf 3288604689)) (node (lf 97318457409680) (lf 109955995041832) (lf 97318457409680) (lf 97318457409680)) (node (lf 186922681532436) (lf 8855401042256591503444) (lf 186922681532436) (lf 186922681532436)) (node (lf 8121147447) (lf 96766418878476) (lf 8121147447) (lf 8121147447))) (node (node (lf 1515671) (lf 109955995140107) (lf 1515671) (lf 1515671)) (node (lf 17114325175) (lf 8633895976193365557292) (lf 17114325175) (lf 17114325175)) (node (lf 1810589) (lf 9372063010803357253738) (lf 1810589) (lf 1810589)) (node (lf 3293453) (lf 936849888300892192) (lf 3293453) (lf 3293453))) (node (node (lf 10805829789) (lf 1053965465221333003) (lf 10805829789) (lf 10805829789)) (node (lf 8486466157489704943750) (lf 1080973869248479284) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1603336999258325028) (lf 134702523777060) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211591) (lf 13557497930) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3473751) (lf 130855843250256) (lf 1106053)) (node (lf 15235080355) (lf 85766202261532) (lf 15235080355) (lf 15235080355)) (node (lf 58829979639883) (lf 1008926169741606964) (lf 58829979639883) (lf 58829979639883)) (node (lf 1108016365720846534) (lf 134704134553680) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 9887580933094851559428) (lf 9060024331) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 97318390292645) (lf 8265105201110486532124) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502259728) (lf 1080973869248479296) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9372026984762366017742) (lf 7231916385199915925512) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3422773267) (lf 4295393291) (lf 3422773267) (lf 3422773267)) (node (lf 30239992635415) (lf 119852807749672) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711868629) (lf 9150593984532266614870) (lf 16711868629) (lf 16711868629)) (node (lf 25233924214) (lf 7674566191972782178324) (lf 25233924214) (lf 25233924214))) (node (node (lf 1286173) (lf 128649974513675) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 8855401020266358947884) (lf 14161600707) (lf 14161600707)) (node (lf 122610245099679) (lf 1103463281961631756) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244315) (lf 7674737337554715590692) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1089541) (lf 3375461) (lf 1089541) (lf 1089541)) (node (lf 125355869642914) (lf 8486276978811053899804) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027415693) (lf 1117018059967332404) (lf 14027415693) (lf 14027415693)) (node (lf 131407411962059) (lf 5460866824533992112136) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647185) (lf 85766202163211) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 8486529180390187106332) (lf 4228243499) (lf 4228243499)) (node (lf 132505178546321) (lf 1053959967663112256) (lf 132505178546321) (lf 132505178546321)) (node (lf 1085498367919390896) (lf 8191246156226359771144) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10182981046450943836164) (lf 126452897726516) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 1080989262411497512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2040009) (lf 9371981937213971415130) (lf 2040009) (lf 2040009)) (node (lf 140204310257855) (lf 91269531746326) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2214846491) (lf 1008922873824018516) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182403) (lf 954863182198259764) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101321437) (lf 134702523645972) (lf 15101321437) (lf 15101321437)) (node (lf 3424553) (lf 122056931524646) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 819750800901554310) (lf 1144000075715215388) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1062970472298791052) (lf 1008906378532094006) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 15906676909) (lf 7305586267904576503816) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433759) (lf 94560953106443) (lf 1433759) (lf 1433759)) (node (lf 62125695688745) (lf 900814488306286632) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698602707) (lf 1117018059967332416) (lf 14698602707) (lf 14698602707)) (node (lf 2023603) (lf 7674539165976971395084) (lf 2023603) (lf 2023603))) (node (node (lf 14429642899) (lf 100059853537291) (lf 14429642899) (lf 14429642899)) (node (lf 434205) (lf 1008900880973856812) (lf 434205) (lf 434205)) (node (lf 999920078253867162) (lf 9371981942711529554020) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3547567) (lf 891813891624452122) (lf 3547567) (lf 3547567))) (node (node (lf 14966579355) (lf 1117010364392734806) (lf 14966579355) (lf 14966579355)) (node (lf 56630687899719) (lf 126450682822708) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369789635) (lf 16442900502) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 114361021104176) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740205138888510980100) (lf 3424633) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129204361732267) (lf 1116978477548437532) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966989007) (lf 8412724203990356328502) (lf 14966989007) (lf 14966989007)) (node (lf 110621361574202983892762670) (lf 7453205256490795139080) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10805715085) (lf 94567060111404) (lf 10805715085) (lf 10805715085)) (node (lf 131953275027600) (lf 123151745187880) (lf 131953275027600) (lf 131953275027600)) (node (lf 9003002017000365523092) (lf 8486529211176512684116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798679) (lf 107761535320076) (lf 7986798679) (lf 7986798679))) (node (node (lf 1515669) (lf 116557561364544) (lf 1515669) (lf 1515669)) (node (lf 140200551833759) (lf 981879282807078956) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332690001999) (lf 1103464381204840456) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244303) (lf 104464342564896) (lf 3244303) (lf 3244303))) (node (node (lf 123705863938193) (lf 1080989263955099748) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535120453641) (lf 981901273039798324) (lf 44535120453641) (lf 44535120453641)) (node (lf 1099008066820260036) (lf 16443015204) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3342663) (lf 15973417070) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 1026906483658653724) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 1080983764853276724) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1108016365720617126) (lf 16443228222) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 95117487743109) (lf 123154362793995) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739076749) (lf 8265123215508996046876) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448521) (lf 981901273039798336) (lf 14027448521) (lf 14027448521)) (node (lf 9372026984762097385646) (lf 891813890416492552) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14161191059) (lf 116553870114827) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 128649974513704) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843415) (lf 9371981935014948159574) (lf 1843415) (lf 1843415)) (node (lf 2007277) (lf 891813891221798932) (lf 2007277) (lf 2007277))) (node (node (lf 15944730714125) (lf 136348502523968) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 8634058105779951190060) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202699579551) (lf 1103473177566429196) (lf 140202699579551) (lf 140202699579551)) (node (lf 3211553) (lf 122056797306916) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630585349) (lf 3506533) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 819740897712701468) (lf 1368103) (lf 1368103)) (node (lf 14832722061) (lf 1117019159478976564) (lf 14832722061) (lf 14832722061)) (node (lf 1071986469458690218) (lf 6493884492663606050824) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 81605370723245044590002182) (lf 963856091224653852) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 8634112140179386712092) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 1053962166686400576) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 114358336749576) (lf 974931) (lf 974931))) (node (node (lf 10537312389) (lf 128649974415371) (lf 10537312389) (lf 10537312389)) (node (lf 12819259547) (lf 1080990361923141672) (lf 12819259547) (lf 12819259547)) (node (lf 1558297154224275530) (lf 8486529217773582450784) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 140204243140798) (lf 7305793441184017317910) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 2080595991) (lf 1053958868151468043) (lf 2080595991) (lf 2080595991)) (node (lf 125908377215173) (lf 1026920777309929524) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101305041) (lf 1103496267847827476) (lf 15101305041) (lf 15101305041)) (node (lf 3195179) (lf 7674737340853250474026) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221798021) (lf 3408241) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 8264961085922410414108) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465227) (lf 1080963973643763766) (lf 5436465227) (lf 5436465227)) (node (lf 69826572574827) (lf 828747002958528520) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1187857) (lf 4295294987) (lf 1187857) (lf 1187857)) (node (lf 62126769446957) (lf 1008900880973791272) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569875) (lf 1117019159478976576) (lf 14698569875) (lf 14698569875)) (node (lf 1108019663920054450) (lf 7231844329804901122060) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 100615985488019) (lf 963870384875814966) (lf 100615985488019) (lf 100615985488019)) (node (lf 69823350956087) (lf 1080958476085526572) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853205) (lf 9372026978707803340900) (lf 14832853205) (lf 14832853205)) (node (lf 3227913) (lf 7674737332057157451802) (lf 3227913) (lf 3227913))) (node (node (lf 8191210140627843104918) (lf 1053962166686400523) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98531217821735768159698950) (lf 139646432968756) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007331) (lf 134702523695130) (lf 15504007331) (lf 15504007331)) (node (lf 3277119) (lf 891820490707484740) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9731907717) (lf 3539321) (lf 9731907717) (lf 9731907717)) (node (lf 11745452195) (lf 8265042150715703230492) (lf 11745452195) (lf 11745452195)) (node (lf 16040714443) (lf 9150611981338590085174) (lf 16040714443) (lf 16040714443)) (node (lf 132507192090799) (lf 828752500516749320) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11879456905) (lf 954857688062918700) (lf 11879456905) (lf 11879456905)) (node (lf 3691405347) (lf 131948911951912) (lf 3691405347) (lf 3691405347)) (node (lf 12618104422856248672278) (lf 8855473099850629562452) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130791) (lf 8191291194421656813580) (lf 16712130791) (lf 16712130791))) (node (node (lf 828750302433935496) (lf 119855827861568) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 35738356162593) (lf 1053936877918748716) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364451415) (lf 1103473177297993736) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178773) (lf 111061412429856) (lf 3178773) (lf 3178773))) (node (node (lf 2617548835) (lf 1080990363466727526) (lf 2617548835) (lf 2617548835)) (node (lf 1477224663142137864) (lf 1053958868151468084) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1099008066820014244) (lf 1103492970520854566) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195211) (lf 8191291221909447508030) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 548869) (lf 3391829) (lf 130855037943876) (lf 548869)) (node (lf 6644097059) (lf 1117021359777448042) (lf 6644097059) (lf 6644097059)) (node (lf 114912455614601) (lf 1008923970718318644) (lf 114912455614601) (lf 114912455614601)) (node (lf 13208400238163494748198) (lf 1103490772168654896) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 352267) (lf 3383707) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 8265096193911231774748) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 954873077803057216) (lf 1712209) (lf 1712209)) (node (lf 140203773485287) (lf 7453232278088559411208) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 7674638256168252833928) (lf 1035922481624170540) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388627) (lf 1008906378532012072) (lf 12282388627) (lf 12282388627)) (node (lf 14967038151) (lf 9372026969911710318676) (lf 14967038151) (lf 14967038151)) (node (lf 17114783927) (lf 828747003763834900) (lf 17114783927) (lf 17114783927))) (node (node (lf 120407194837147) (lf 125351036977159) (lf 120407194837147) (lf 120407194837147)) (node (lf 5033730115) (lf 8043735273822407524396) (lf 5033730115) (lf 5033730115)) (node (lf 140202833862875) (lf 1103489669972656136) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211543) (lf 7231916400593078714404) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204363) (lf 3342687) (lf 1204363) (lf 1204363)) (node (lf 55528894308389) (lf 774704901304713244) (lf 55528894308389) (lf 55528894308389)) (node (lf 15772246211) (lf 1053965465221333044) (lf 15772246211) (lf 15772246211)) (node (lf 61030076604459) (lf 16443293766) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293049477) (lf 85765396856839) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693858444) (lf 9371927859933582409756) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101206729) (lf 1080980466318344256) (lf 15101206729) (lf 15101206729)) (node (lf 202317723713584) (lf 7231979435594699227144) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 7748434236364146507923) (lf 119856096297012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 1080981565829988392) (lf 105015777091735) (lf 105015777091735)) (node (lf 1843413) (lf 8855446081551400173658) (lf 1843413) (lf 1843413)) (node (lf 69826438225983) (lf 108861583835156) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 86322065875085) (lf 963880280480464968) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042054213) (lf 9371972904725949218860) (lf 55531042054213) (lf 55531042054213)) (node (lf 9371954918370892693662) (lf 1103496267310956556) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3162407) (lf 104464745218086) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3457383) (lf 4630683653) (lf 4630683653)) (node (lf 56628540137507) (lf 981870486713958428) (lf 56628540137507) (lf 56628540137507)) (node (lf 14832771213) (lf 1117024657037197364) (lf 14832771213) (lf 14832771213)) (node (lf 15906726117) (lf 76974940848136) (lf 15906726117) (lf 15906726117))) (node (node (lf 1695889) (lf 1026906486007955484) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 9371999917527620468764) (lf 11745452199) (lf 11745452199)) (node (lf 5839151171) (lf 1035951066443415616) (lf 5839151171) (lf 5839151171)) (node (lf 1666396739890462770) (lf 81373255860236) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1237015) (lf 136348502523956) (lf 1237015) (lf 1237015)) (node (lf 12752076954) (lf 1144050653250650152) (lf 12752076954) (lf 12752076954)) (node (lf 122610379350171) (lf 9371981940512506298464) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195139) (lf 114359276273686) (lf 3195139) (lf 3195139))) (node (node (lf 6375858207) (lf 1008923973335646294) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 1144014369366392884) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181475939) (lf 1103475377260806166) (lf 7181475939) (lf 7181475939)) (node (lf 3244337) (lf 7305766433879904206896) (lf 3244337) (lf 3244337)))) (node (node (node (lf 581639) (lf 3359091) (lf 581639) (lf 581639)) (node (lf 1333091880732508196) (lf 963856087936139292) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6375989323) (lf 9371846809433940754486) (lf 6375989323) (lf 6375989323)) (node (lf 62129856897071) (lf 6125039683181291503624) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 2214731785) (lf 117656804573224) (lf 2214731785) (lf 2214731785)) (node (lf 91882494649641645491159056) (lf 1144008871808172072) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 186922681647124) (lf 1144050653250650176) (lf 186922681647124) (lf 186922681647124)) (node (lf 8523817079) (lf 7674593209172499939340) (lf 8523817079) (lf 8523817079))) (node (node (lf 1319063) (lf 1144014369970962486) (lf 1319063) (lf 1319063)) (node (lf 11732696719070564040734) (lf 7822239236948668891180) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101304989) (lf 9372026979807314968678) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 91270202834976) (lf 3195149) (lf 3195149))) (node (node (lf 10625612834976808796176) (lf 1144034160575987723) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8486430125394151096454) (lf 1026930672914726964) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 55531981545509) (lf 134702523744288) (lf 55531981545509) (lf 55531981545509)) (node (lf 3178821) (lf 936857586492899398) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548883) (lf 3359063) (lf 130855172161606) (lf 548883)) (node (lf 15235063971) (lf 1144050653854679160) (lf 15235063971) (lf 15235063971)) (node (lf 14027399305) (lf 1080981565829988404) (lf 14027399305) (lf 14027399305)) (node (lf 135805726941351) (lf 134703329247300) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1400971) (lf 3506559) (lf 1400971) (lf 1400971)) (node (lf 24741897609229) (lf 9150539909450900865052) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192777) (lf 1026930672914726976) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773485231) (lf 7305676339897124077576) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3422724115) (lf 1144008872681259052) (lf 3422724115) (lf 3422724115)) (node (lf 3557072917) (lf 109955995140136) (lf 3557072917) (lf 3557072917)) (node (lf 14430036119) (lf 9150566962934502342742) (lf 14430036119) (lf 14430036119)) (node (lf 2039929) (lf 828750302298767380) (lf 2039929) (lf 2039929))) (node (node (lf 14698143899) (lf 126452897726528) (lf 14698143899) (lf 14698143899)) (node (lf 14161584323) (lf 9150539918246993887276) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862815) (lf 1103503963624030216) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326231) (lf 936849888569327652) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597587) (lf 3473761) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 7822194192156302082076) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027415749) (lf 1035953265466703924) (lf 14027415749) (lf 14027415749)) (node (lf 1630361895557480490) (lf 16443375696) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 6346382602072256233604) (lf 819740903148535836) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 8855446047466539712540) (lf 4228259887) (lf 4228259887)) (node (lf 15101206673) (lf 1008923970718318656) (lf 15101206673) (lf 15101206673)) (node (lf 132507057660081) (lf 7453367386077380771848) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 46731190509573) (lf 125353386082356) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076653869361651925158) (lf 1117012562409111592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950537) (lf 9371972930014716657754) (lf 16711950537) (lf 16711950537)) (node (lf 1720444884026638398) (lf 87970996813846) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 990878240020267148) (lf 1144024265575612488) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907571876035) (lf 9150666019036560490540) (lf 125907571876035) (lf 125907571876035)) (node (lf 193520556818512) (lf 1103472078591655956) (lf 193520556818512) (lf 193520556818512)) (node (lf 3309863) (lf 108862791794726) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 3457387) (lf 11074084997) (lf 11074084997)) (node (lf 100617059360931) (lf 1053928081825628188) (lf 100617059360931) (lf 100617059360931)) (node (lf 1062970472298791108) (lf 954863182198341686) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 1974509) (lf 7305577260705321746440) (lf 1974509) (lf 1974509))) (node (node (lf 1302663) (lf 1116978478555529244) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 94561490010152) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 1035953265466703936) (lf 14698586323) (lf 14698586323)) (node (lf 2007219) (lf 828747003226963980) (lf 2007219) (lf 2007219))) (node (node (lf 84023517546408279781031942) (lf 139646432870411) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 532525) (lf 954857684640104492) (lf 532525) (lf 532525)) (node (lf 122610245001371) (lf 8634112179761805312100) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 7305631313796454940698) (lf 3318163) (lf 3318163))) (node (node (lf 14966595743) (lf 1053959967663112203) (lf 14966595743) (lf 14966595743)) (node (lf 56629748359235) (lf 119852807749684) (lf 56629748359235) (lf 56629748359235)) (node (lf 7181459491) (lf 1103490770423824406) (lf 7181459491) (lf 7181459491)) (node (lf 3473717) (lf 7674737344151785357360) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (node (lf 10994466657705893576714) (lf 1035913683047809052) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449862223) (lf 9150548930943806783542) (lf 7449862223) (lf 7449862223)) (node (lf 110620845065368920025317422) (lf 7010483398720960593928) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5436088337) (lf 136348502523944) (lf 5436088337) (lf 5436088337)) (node (lf 131953275027628) (lf 116553870114856) (lf 131953275027628) (lf 131953275027628)) (node (lf 14295916741) (lf 9150548947436481200212) (lf 14295916741) (lf 14295916741)) (node (lf 8523800679) (lf 12349177868) (lf 8523800679) (lf 8523800679))) (node (node (lf 1319061) (lf 116553870213127) (lf 1319061) (lf 1319061)) (node (lf 17114325167) (lf 900814488306450476) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 9372063014101892137072) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 999900283084193824) (lf 3326221) (lf 3326221))) (node (node (lf 123705863954589) (lf 1080987064931844192) (lf 123705863954589) (lf 123705863954589)) (node (lf 1646665) (lf 1117002666804314164) (lf 1646665) (lf 1646665)) (node (lf 1603336999258325028) (lf 1103489671851704356) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227975) (lf 999913478834339920) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 954848888546983964) (lf 12013887651) (lf 12013887651)) (node (lf 58829979607107) (lf 1026940568519524404) (lf 58829979607107) (lf 58829979607107)) (node (lf 1108016365720846502) (lf 134705074077790) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 9887652990688889487364) (lf 9060122635) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292621) (lf 8412679153700431380508) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396716465226540187664) (lf 1117002666804314176) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 9372026984762366017710) (lf 7453277314084833198088) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10134659219) (lf 9328656436) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 123151745286184) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761493) (lf 9371972927815693402198) (lf 1761493) (lf 1761493)) (node (lf 3080313) (lf 8191075026037589147668) (lf 3080313) (lf 3080313))) (node (node (lf 18143888236565) (lf 128652189450304) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 8265123224305089069100) (lf 15235342531) (lf 15235342531)) (node (lf 140202699612367) (lf 1103464381473275916) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277083) (lf 8191246171619522560036) (lf 3277083) (lf 3277083)))) (node (node (node (lf 872488965) (lf 3391845) (lf 872488965) (lf 872488965)) (node (lf 125355399856260) (lf 8633850931400998748188) (lf 125355399856260) (lf 125355399856260)) (node (lf 14832722117) (lf 1144039658134208564) (lf 14832722117) (lf 14832722117)) (node (lf 131407411962027) (lf 5682227753418909384712) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647179) (lf 85771235622940) (lf 647179) (lf 647179)) (node (lf 7449468971) (lf 8855464061865049227292) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353681) (lf 1080981565829988416) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507124760752) (lf 108860778528776) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10537312403) (lf 126450682724363) (lf 10537312403) (lf 10537312403)) (node (lf 16711622839) (lf 1117018059967332392) (lf 16711622839) (lf 16711622839)) (node (lf 1117015867253227720) (lf 8855491117547673960538) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 140203773386943) (lf 96767089967126) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2214846487) (lf 1008922871206674443) (lf 2214846487) (lf 2214846487)) (node (lf 14295834821) (lf 963870381587218484) (lf 14295834821) (lf 14295834821)) (node (lf 15101321425) (lf 1103486372243030036) (lf 15101321425) (lf 15101321425)) (node (lf 3457321) (lf 130853024677926) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221601413) (lf 3309935) (lf 13221601413) (lf 13221601413)) (node (lf 1035923583015338118) (lf 819740898383806492) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062970471896088716) (lf 1026920777310011446) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1941677) (lf 8191029983444245594120) (lf 1941677) (lf 1941677))) (node (node (lf 1695903) (lf 3489988615) (lf 1695903) (lf 1695903)) (node (lf 62126769446959) (lf 954857684640038952) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430134467) (lf 1144039658134208576) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 8191048000041778364428) (lf 1859795) (lf 1859795))) (node (node (lf 12282224791) (lf 100064886784054) (lf 12282224791) (lf 12282224791)) (node (lf 368669) (lf 1026915279751774252) (lf 368669) (lf 368669)) (node (lf 999920078253801626) (lf 8855491123045232099428) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3383707) (lf 12349292570) (lf 3383707) (lf 3383707))) (node (node (lf 12819095703) (lf 1144031962157006934) (lf 12819095703) (lf 12819095703)) (node (lf 98530627489893313900199942) (lf 128649974513716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369789603) (lf 1103512760656707606) (lf 15369789603) (lf 15369789603)) (node (lf 3473719) (lf 8781650074967428808752) (lf 3473719) (lf 3473719)))) (node (node (node (lf 79791760605864921497911300) (lf 3449251) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611234467) (lf 1144000075715313692) (lf 11611234467) (lf 11611234467)) (node (lf 16040730831) (lf 8486511180285328752694) (lf 16040730831) (lf 16040730831)) (node (lf 132507192090855) (lf 8191075019440519381000) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 11879456909) (lf 94561490010123) (lf 11879456909) (lf 11879456909)) (node (lf 131953275011216) (lf 125351036878888) (lf 131953275011216) (lf 131953275011216)) (node (lf 1761367) (lf 8855464092651374805076) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 7674737324360576057356) (lf 7986798647) (lf 7986798647))) (node (node (lf 1319049) (lf 117656804573248) (lf 1319049) (lf 1319049)) (node (lf 1144019320927797406) (lf 1008900880973955116) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 69825498701911) (lf 1103466580228128776) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260687) (lf 107762877497376) (lf 3260687) (lf 3260687))) (node (node (lf 15100813457) (lf 1080989262411497483) (lf 15100813457) (lf 15100813457)) (node (lf 44535120437257) (lf 1008922871206674484) (lf 44535120437257) (lf 44535120437257)) (node (lf 1099008066820260004) (lf 1103475378334548006) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3408201) (lf 7674737351848366751806) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 1138823) (lf 1138823)) (node (lf 55528088969251) (lf 1035913683047612444) (lf 55528088969251) (lf 55528088969251)) (node (lf 13893198019) (lf 1117012562409111604) (lf 13893198019) (lf 13893198019)) (node (lf 9076870067985174806694) (lf 1103490773510832196) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9731940485) (lf 126452897726475) (lf 9731940485) (lf 9731940485)) (node (lf 792728653582860428) (lf 8412697168098940895260) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101206735) (lf 1008922871206674496) (lf 15101206735) (lf 15101206735)) (node (lf 9372022478413690945710) (lf 909828288926007304) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10403111059) (lf 117656804573236) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 131948912050216) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711868617) (lf 9150666042126304673878) (lf 16711868617) (lf 16711868617)) (node (lf 2007261) (lf 936849887495585812) (lf 2007261) (lf 2007261))) (node (node (lf 1946378261) (lf 136347495432203) (lf 1946378261) (lf 1946378261)) (node (lf 1613893) (lf 8855419034664868462636) (lf 1613893) (lf 1613893)) (node (lf 9371954918371161194702) (lf 1103478675124649996) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3244321) (lf 130852890460196) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1409392645) (lf 3539301) (lf 1409392645) (lf 1409392645)) (node (lf 30239321546787) (lf 85766202359836) (lf 30239321546787) (lf 30239321546787)) (node (lf 15906463885) (lf 1144040757645852724) (lf 15906463885) (lf 15906463885)) (node (lf 1071986469458493610) (lf 7231754255613330292744) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1187979) (lf 981870486713761803) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 8855473069064303984668) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 1080983764853276736) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 122054918258696) (lf 974899) (lf 974899))) (node (node (lf 14295474325) (lf 128652189450292) (lf 14295474325) (lf 14295474325)) (node (lf 12819194011) (lf 1144040757645852712) (lf 12819194011) (lf 12819194011)) (node (lf 1558297154224275482) (lf 9150612004428334268512) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 140203706269886) (lf 107762206408726) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 4228112411) (lf 1080980467862077524) (lf 4228112411) (lf 4228112411)) (node (lf 125907571875973) (lf 1035927976698888244) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101206689) (lf 1103503964429336596) (lf 15101206689) (lf 15101206689)) (node (lf 3244331) (lf 108863060230186) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1105927) (lf 3441009) (lf 1105927) (lf 1105927)) (node (lf 26940786663461) (lf 8412535038512355262492) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465223) (lf 1116992771199598646) (lf 5436465223) (lf 5436465223)) (node (lf 62129856929871) (lf 7305604282303086018568) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1140957193) (lf 9328656424) (lf 1140957193) (lf 1140957193)) (node (lf 62125695672337) (lf 1026915279751708712) (lf 62125695672337) (lf 62125695672337)) (node (lf 8043744303020015894674) (lf 1080992560946430016) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2040053) (lf 7305631306099873546252) (lf 2040053) (lf 2040053))) (node (node (lf 118209782145171) (lf 1008906381149601846) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823216672815) (lf 1116987273641361452) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810651) (lf 8855491124144743727206) (lf 1810651) (lf 1810651)) (node (lf 3260681) (lf 8191246166121964421146) (lf 3260681) (lf 3260681))) (node (node (lf 1318945) (lf 1080983766396960858) (lf 1318945) (lf 1318945)) (node (lf 127007486189767) (lf 954873077803057204) (lf 127007486189767) (lf 127007486189767)) (node (lf 15772442819) (lf 1103490770692259866) (lf 15772442819) (lf 15772442819)) (node (lf 3309887) (lf 936856486981271620) (lf 3309887) (lf 3309887)))) (node (node (node (lf 900799099506311300) (lf 3187075) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15772016811) (lf 9150485866255372320796) (lf 15772016811) (lf 15772016811)) (node (lf 14966972615) (lf 9371972910223507357750) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735783) (lf 90169080578056) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14026940553) (lf 954857684640038923) (lf 14026940553) (lf 14026940553)) (node (lf 3691405331) (lf 136347495333928) (lf 3691405331) (lf 3691405331)) (node (lf 12618104419007622332438) (lf 9371981933915436531796) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712130775) (lf 114358605185036) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269787) (lf 119852807749643) (lf 1269787) (lf 1269787)) (node (lf 4362477601) (lf 1080958476085624876) (lf 4362477601) (lf 4362477601)) (node (lf 105785658228184424395685918) (lf 1103475376321282056) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195157) (lf 114359947362336) (lf 3195157) (lf 3195157))) (node (node (lf 2885984291) (lf 1117019160485757030) (lf 2885984291) (lf 2885984291)) (node (lf 114912455614661) (lf 1080980466318344244) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 16443031590) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 8191246189211708604484) (lf 3178833) (lf 3178833)))))))
set_option maxRecDepth 524288 in
private def p33946 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ba2fac6e10be917f637085fc8bf31b842fc45fb8dc217ea27ac6e309e901fe034807e8e371b7c38d5025811a40920c9c08d03250fa603783e887d701bc1f543e580de0f9282cc39320b141060279040a03b01b480e50fba1f601ca8b8c285046545be042810d032e06028b6c5df006543de07490f6a2d7194c39147c58cae0a823dec7c50f7945a632b844ea22f06fc0328317222d0fb603783eca2cf16942d3916589aa15628b1c64b0545458633c873e8fbf20943ef515f8aee2e4a8aec4a9089d456e3b2879190fe1e428acc10b0291102e017801908160f228abc227206945561048236a2a70b2c34f515180d2013c03f47778f36079a05ec7770179453e082847301b54536082914b88ea036a3d3c7a7012d4526099878390aa1e0a8a3c37d03cd451625986b8a2870c5c3a651418fd61d6289fc8691085093612680bca1970acc86547fd91021ff289ec08f057e036a89dc2eb01b52d060308b40a1d702f4875814a968301d400383d6885b02442164b3d967a2d043368b44a27301b416080daa26f12b435c414f837e02140a751358b56126a899c4750b51003618b800c829f044418b814ea263031c17a512f806e025a896c75d0f7d43c622e806107120fd41ec47ff8ffe125a86bc2cb0c361a7a3bdc77b01790d9e3938366910701840a547718ee202f211dc23b049521a644188690d8d1fce0308261007601ca3e3c75d0f8d0b9e1be82e68f5f030c06a87270ce61a8417a400d80c21fcc41287af0492003400290d68fe701843b0878d21e109363f9824c8fbb21543ee512b8f121e52870c013017a43843a347c1904a1f02894c2c50d3d449e06c84b88fd321bc3f4512584160a8a3fac7e10fe91e9e3d380bca247015414c9121841608ca3b9c7730179447e16286b0a23b03dc17650fba1f6079a82fc20920bd446e03080df012601d488cc75d0ed1445e0888148a22b13142b8853ea22715c46a050c380da430a888c4bf09c909be043826ea21f099c3db88788edb1f04412876ca21b03dc14d82eca1d3022c07b829b21d1442e16082548f6f218c3db47538ea62032861c2c12185442683585b0a20f222440dc883103544162d8906b0e2921d643b88748ef31de405e48079106201a881c4ad0d69440637885770e5922164438885215d43fe23b80da8f7721fc3dd50fd869a2e0a3d5c86f0f5543ee3cf875d90de1d7287bc06504c643da0a7c063017a43ac0a750f9871a116287bc03900e51d9e4408766a1eb409c41a50f38bd6434636390d1106943a602a80ae8f531ea4873c8810f791fce87487aa8f4f1dc443f87648e9f197456047458f4e1ebc3a2874f0eb21fcc87347758eea02f2873d0e700ed1fbe43787eea1e301cc00181488f8b22043e250ef88e2036a876d0eb01791d363a680bc8f1321bc3c450eb8f1243a643787748e9b1d343bb47c98e9e1f22873c00707b11e1643f8784a18f01cc05e90c70eb1417e166806d064a09523cbc8550f2d1e2e82f82e28e9b1d343c58148a1a7434c3d350e5837a0522871c87f0f4d1e4e44087928fd721fc3f550e191021dca86fc79b03d1437607690db83ce02f4863879aa1b3030c17647ad8f1621543d650d7829201cc86ac78521a721fc3ac477f91021dfa868c88710cd433e07690c8a0af024482b50cd9112212e441884a84771ebc05e874f0ef108d611a801b0475432e1018248a1930b8c05e87c3218f21fc3b850c580da0b34861c20904a9218644686a70ea31d4443050c1803a00c411950bf890e113a815c6e7205542f633f873a8fb3123c83747558eaa1f6285dc213042a1b7285cc4e7216f203438a87538ea621ea3abc757110942d60ad8332a167028c22c50b18dd21c42857c6e70e5942b643987cd91061f323abc75710e21c52855c48f0b5d42a637a83d509f5429e3738714a14b0b8435350a3841e00ca850c5b1097a20b484fc80909cd4276379872c8fa3221c3e8509b8b5e201c441882aa133077c09f81aaa12f131429f509596f2424e1a68b56a123121c358508f897e139a846c55f0e45402e33183d52015422e17d8243063521ae43586c6901321dc40450898df61cea843c8051033221c40c50859032221c438508382020bb2840c6c7103a21dc435507f89f62014407c887101d41f61a2834706120a0a83dc6dd0bc700b401785e2a0f315b405181f5035941de1638282a0eb15a432983c1089d41ce324855f0852113a838c7290d4a2214443885aa0df1c44836c5af20d721d443b882ca0d31bcc1ae831aa0cf12f42725065841a082c1a45063868a0d24047820b05920a0a830c09108f20e4c216505f8f4e21fc3e147db90fe1f6a82ec8550f15416e06680d30065083e106820f0db94166037847907c9415e23d842ca0ab1ac435c82c520a7120c06d5051823a137a827c56508a941362b28458a097030406781f8a093195c39150478b76411623a84b8a08703540fc504180d203f403f503f858a1a722d1c47300de0ffc1c583e68b3f168c06b859ea07b073c2dd84750b4940ee239840707c940e632b86cd206f15b439150358e2617ac819c873106f220c41b50318d9a40be32b902d8aca1c8a815c7130e5640a64389027910e2212812c1250325408e3768714a04313442698032a03f0b74354501d84220b1c12e501b8ae2131429e50198486099a80bc3d507f1) (ReplayFast.packedGroup 6 0x36c0468348a57b1a9c95dc75110f1475e8eb83d6a573441c29f432189021ce218cc3190d7e0c823b6c20301261db413752b7837a04440c052b5811e0b2406d52b38c9218f2958c2cd04a94abe3a3875aa1d7018c875512b837a0604895814aa25b44b413752ad840609ba955c05d00654aa62ed92a78e161b72952c0a505451ef615582e30f7a09ba951c1d1023e0582950c507253f11fc1f5527588f249d2876c1b721da0532916d22d0b5d4a76315929b86b209b41a142f79042223c40f88490cba18a435d872885df0bdc06282eea5330c0c1a152978ada02b40d85295890640fa949d0270e514a460ef85b0a51f17142f5528d897a139a942c4bd250943ce2e290f2a51715dc88092898b624a1e418888ea50b440427392839012222a940c5630e4549fe380871aa4fb13542aa527b8cba1caa93cc2c906ed49de3228722a4eb0e4c1f352738caa1c8a938c5e924df20cc426526d8c9a1ae2935c64b0e4549a62b985b0a4cf21cc8535265900e20dc2f486c109c915162be8544a4c712f440384e4a4c3133c27a525f8dc21c8a912c0ad244949762af80ad031606ba92dc15b24b31c3428852579012139292ac8490c5d494e1e085faa4a31c340ad8330a49f09ec1a4524d8cba18b2925c5d30c7549263678722a48f0d641a252458abe10a42a95243900e15dc920c82b0b5d48fe2eb8032a47b15cc2a0523b90f61c5291cc085011247dc91bc4bf213e207291ac55f24671b848b552318ac248be0c58554a45b20ac416880710ea139c35e8714a457175c2ea8032a453121c2d7522789ce1394094839f244b06c422c922383be488624385b2a43f133c2a9521d8112021c316513b85d244ea90dc73924331b2439152178d0a1a0c06d81f5096e170290ac68501b507d60fa81ef01b5484e43a9022a4231b34441520f84f618f2906c5d30bed264613d8342926f24dc1a68990a417022404391f8a41318bc903c711240b21d442652038e6a0d12900d11523ff20748fec8750e2947ee23a84b701b547e62e3862ea3ef12fc2a151f58e0a1d02004c7750012092a8f9c08908d21dc28f8c08b01ea036a8f7c55f0ab147b61c5840107c944fe89f8604a3d710b41c6904ca3d3016411b45bb820616ea8f3c3d9228201da8a5c1cf0206452a8f2c03f00c603848f0885723c71e143b251e18342024a8efc6e1046d47762ec863aa3b71f7c1b151d98ace06c28ebd14100e947562c884d50aa5474e32b8456a3a3153481251cf8e0a1cea87dc37d037243ea8e6c1c3062e05228c5c6472315472e2de8722a39300ec03b516d8bc245b28e3c569238b1b8c39151c3811606ba1cbc56b0e450e561cb83950db9445e2b2844e8f5b0c5c88b87ad0491470623983e6a37f10141f551bd8d061ce28ddc4bf0a7946e62b881e8a36f07f43f991b5a1a609228d9c06b03ae036a8d8c7050b161cf28d7c03707ee01d488c8094a35b192432051ab8cf618fa8d4c5d30be9469e32291a58cf218fa8d1c6af0e45468615b87748b7716ec0fc519f8c9e1c8a8cec37723370c0c1a451998ca20a928cbc2c303b64532829c1db20a5465634e869b232717643205191870a0f5a8c7c67b01b546360f480950ece1e728c2c4832309414e1689052a317174c32051898f021da28c3c6450c81461639b917890db0a3c4365183806e01ca8c0c031046d45fe23983e4a2fb052c82e8012889b1134391517b8dbe1c8a86fc77121bd1ffe3b887fea2f30b4434e5177a0ca08ca8bac14b2256060a8b9c783002545661c583ec853b0a74391514f89020e2c1f3512f870a0f6288dc7050e71221e25486b89107192439148818e6e0b441bb487f902e1b1a0dac111036a21de3b28791030121be1c583c890db01040ff80930eda09c2435c56503f10e461c8838f0db9219e382858b0e71218e41885ae8f5f11bc3d747a781061e9a11dc06504750936032824c8e8b019c3a242e7855e0b9a0a7c2b9029d2166041911a90af06dc8ac485580de453a429c1b71105213e041912e80ef018403b407380c201ca03cc06100f101d6030807480f7018403d4181810a0602124c0650491025e04180968137020c04d4271810e09c20c1c08503050f6e03383da87b3019c1ec40938106024a20dc08908350f5e03383d687bb019c1ee424b80ca092a0a5c06302950536031814c8293018c0a444198112106204ac083012902660418098883b022420e484590ee21aa41cc8771089204e43b88128fab21dc3ea47b590ee1ed2419c87710711d2643787488f0321bc3c0477190fe1dc23a1c87f0e851fee43f88528fcb21fc3fd47e38fca1f8a3dcc7e50f7120c64198830904320cc41048179066205a406c83310192126431884e908f218c42347f990c61fe241dc86310751d2e443874a9083221c4244827910e21023f0c7e110b120963f0882690071f844014301904a0c02411c82510ad1e9641287a48f97215441147a190aa1e823a3c8810e8d1b1e43686c68e97219c36343018f960c02009c74b00251d263a480128e8f1d1c00947438e86004a87dc0e700c243ea865c06521954396088806321c945be0da916ea21701b48855077811e41da81dc06f2075411e08190468bef1b842fb425580da095212ec06d04b90966036825884af01b412b425b80da096a141c08f05050f9e03783e682c301ac0b040af8116)) (q (ReplayFast.packedGroup 6 0x3ab29b9cd910e45396e39b8eac913f0fd403481751ca223a4846889f02f2238244fc1b70a72042c8ba814b1cc61e1c2a787fd1cb63aea44dc06900da0fd474588e9090e0fbc06980cf0b4e14dc0ba81791ca2238408581b723ce226c75687370c9e1ac244dc05f062e0ae43a6889b07aa227a8f3c70326e94626392806900da3a2c02f874d0ef60c5c3f08ead0ce61cdc7604e5b87121062725c0cf004240dc0c94e49897e1394402881922de14fa71ac55d0e4527be4f48e4b1c6a066472449e993d238e40ce8e5a93d306840cb8e36930702548c48134913743ac28b889a92b701a4752495380d239424a0c011000a479a474c06b00d23962470c0691cf10f4e1e99373211a23849c3938d0a460cdc474898312a6236c4bb848f13324dd49c8898e91d30f4c9b9908d01a6033c29185a1270e0cdc296938d11c20fbc06880c1004a00544a089b511d2271c4ad88e726ea0f244f482f513de0e9c1708fcc92b727ac4ad9378a723090c9bc4941891e1b7c2af834d0e46193c4a04a038c9e1924501538f8b9221fa9c6c3d326e6423406980cf0a46169a9c5c6fb0e354e260ef817ca6e714d49b953878e3623847f953838c9a17d29b8c5c50bd13f761fa83f71fb942360378069201a3f661fa8ebe92bf0bec4af4e579226089c4c44a01869a246a4b3c34d12a5257e2e2928f0dee4342470c0d3019e1bfc470495b92be27ac12188e891d725dc1a6891e91c31bec2d3482da11a20a606980c10c9e12e238cc06b00d2395c18b8eaa87a720b4037806d0a6a14b4291895b0e320cdc0ba817911c20f4c41488eb0c3a259c32c89d7138e1bcc9c149678df201bc036861d0cb2259c4d0834d1299259e9c1896193060d34494482980de01b44af895d12ce2584378861d0b5e1964949882887a717fc9b883d292b7148c296853524fe4c64500895b12c12806416931924fe033c06985230b4e14d4068938706ee3f64500938b0dee0f549c4538b935e0d744b54a01931e0d745005389819e034c2d3806d13ae271c4e585af1052409c39486011f694e1e0378fe8a70b4e0439653838e524e06431888ea6ff097c74c537d8ac2062c0d5537b862e3dd29bac06f00da19fc30e536f88821c8a4ddc359211126ae14a82ec9353158439149a580da01ac1b68303066920b637d871b0a4614b429a86fb01a60304037806d066e05d40bc936f07a6187433f84b91f650f4e036806907a626ac4f589bb1396258425e86f90b5e20ac41688071026139427d83f31d150f4e037806d00d626944d389c7113625744bb891f0dee0bec7b38f351f5e3c642d781e503c2042c1e9882d21d61f541adc35b063526969bc89a9134a4dd42d7537980de01b49bbc3d51f5d4dd625e882d102642a49b9c96b069a24629b7c8e126de23ac9b8c24312b725644af895d26d2256a9b7c0d3018201bc0368069002a008c30e88e70cfe08dc25c8f9b126b098475e48eb931e0d3449a48e780de01b49b648e180de01b447488e711c2239425e85af105620b4403881320ce42a41d388ed11d64db62e8861aa6d74cbc920487f8dea21fc8545369897a42a49b3c5af101e20a25a0c65721191fc63af87f107ea2d0211dc2ad04751d163a2824aa6bb0c0c1a2515b81ca07040ce853b012a456c9ae536583fa4d8e15d824aa6c312041f3535f8d12176430a535d821a06740c1535b8e0e1cea9acd0bb04a94d5e81b80ae86cf071c15e8366a6ab03d40d280aea6a70e6c36e5351818202fc1c6805b006547562af842123a945d60de8111032e45d2079c0f300fd4d3e3f0866ea69b31749a5c34d17854d268f891eaa68f12bc9a2c1f50f9d4d0e424881ea68347ac827533f90e620dc2f4533d8cfe4cee3818738a673133499bc70d0db94cd61d390ad8b8e17a23e7c5670b811afe35f883b0bd61aec3618713215a0c4235fc7cf10f20c4435f8712a667073495a42f78ae60bdc36086bd0c524cc6866872885ef15cc17b9326a65f0e9c932532d90ba1aa2995c42908ad4ca62e885f4a4e319742e392710c514c9e2b9853ca64b196c2e48628a647195c05682a2877f0ebc1df8032a32702440479192a64308742f5531f9066217a98ec2431f490a2e7dd8eef05163f1298dc80f09f942f638190bca27f090c89f53198dfa1c6a984c56526114c5e813872aa34b19148d253158d8e4c4e40684e4a62315b422a530f8e0a1682783c6590e553b0e7878f0703323b0a982c55b26094c263279308a61b022c00b808f005208dc152429f8116023c151829f0caa4bf2985c22920694c26048808b095a1152983c5c70bd54c16048808d0b0e155a981c017005208ca980d1df05494bfe15292fd802e00a411b51a58122023c8d252fb8dda0c7438a875510f94be62b9853ea2cb02440469164a5ef00dc03a9119109d4bd60f981aca5e71d4c27352f18342065c76a52ef908a222a976c6790d694bae163821104ad4ba686a8148a5cf0b0496e52e5842e086436e52e38dba08641a452e1a03615c440d882b0b614b7e04382ab0ef14b761048256a5b701940fe8742a5b310b42af927ca5af038c0768e38a5ab1bbc39552d382024b460e680daa59f159421c8722a59b04040e780daa59712041f552c99dde00fc7914885910a21c2963c5c720694b1625f853ea58717c4960d0330e2548be26a922e8bdf171c2f752bfa56a) (ReplayFast.packedGroup 6 0x3d640da8f1c9b9f04a41f7806f00d61b8438f87831b9e387c6d281b1021606844c183a7118d37ee1f7882900de111c71387228f3b01bc0368fae87f3256c7aa879f07f21d74037806d0f3a37ec30e479d81ce1fcc30e806f002a008c8ef8df087f3256c24880390f3a1d9c243812900de01b402f91d91e9e224c293851d0a6622e445e88cf097a1bac388887910e21fe440783f909fe0e840858f1d0e8e08147724f558b56256c07381e91e9f01bc2488f4f03423bea7a7c197032a033c01085651e9e064c21a85650c3a1b342db85528c3b159430e4f4f80de377c30e414f8b5a053a78ec1a11e393d0e04382030e8d3cae01f8f1d81c2025277cc70d06693b7e023915a9d7315948cf4eb583424632759c6d709e93946356861892b701a40378eb6892312444ad80691ca1256e248895a904b01bc0348eb71d620fc475e461d88921c8a2bfc1df00d2017c2bf877b25ae038471e457f855a18721eec46b037616ac06980d100d21fd441283dd0afe17fc30087250d3a3b02728c1751ca13a6e95d86a48c3b0acc74644919d3612440ba861c8923124403788e49d530a4c04b4ea190f21c5a74dc3f3092201bc47281751e49124624881751d360fbc7504ea388961132750c7831e52110c9b74e9b9d3601a41fa8e509d373a6c30e4e9f83fa092274dc17509213a3e33186029d0b1d4c38b4e7380de01ac36b86d10a213936331835d25a9081e0738206938f0fbc2208e4c8923271c1f784911c9b110c72e49c780de01a44e384f31c9a3c741fa8f1e938f0fbc24889c69cbb1e0c39149d98f1e20942bf449187de1e0c248806f0e421594220855f086e392c72e8e731e3a3f9c7f28f550a7605bc4ec85ad1ed5397603487210f06157c7258437088215947508e4d1d3e397429d816f13b216b47364e73802a13c42b6844100420fd40a28f1e9cc71b542884e5f8dd61c52727c75309c9081e088820693bf38941fb8e1e91cf09848db4885910a429a450c6510e4508ee12f823a8f07009400a86e30dc20f22248c78311ce01a445084910b6e277a248c8a111ce01a424889df82ea3a8a248c8e70f06228424883ef00d216d44ef83f102ea149c6c18e9b13fb27c439149df914201a44fe88e6936b062c9ae49a58e0e2692450c78311ce26d41f983f7073e01bc45085b713bd228603788a0936b1e0c47383ef00de009400a89b50b6e16d40ba85271c9e0f244f8925e9c9f3f747ef49f1804a005432983c893d73db41fa8f6a936b01bc4da89df82ea3fa24dac3ef07ea26d42de8527138e05d47f049c7804a005491983c8936b05d47f747838f060f4c4f8849113be27ac1ea86e9138e1c4443988071c9e0fcc28b89b49c9f393c47349b589da26d24efc8e71c9e0f4c1f7806f004a00540ba88e509e614dc44f83c8914305d4450495382ea3faa248c8e702ea1242494c8c106aa24a2473c61d07de254c1fa83f313be3ca47928f2b0b6e239a103c199098d081610382050e95396e388874b10e11e0e2d5878312a616ac72d48ef848623ba72dc7831c9f01a40ba8ea49c8317442fb4a0ba6fe3a2a501c8cf03c626724fec1751d4127d641487228f071e0c0ba814f07de18741f989df1e52239c792461d80de3c9a30cc61d0da218624efc025002a1b8c37083c91b711e0e3c18f2291cf20a49b747838f060fbc1e9806f0a6e13cc472cfe307e63faa450cfe707e63f7a3c1c14f0a2e12447f883f307de034c06084b90f0601b47d28fe31c32098c22091a31f891e0e0a783d311de48b4472449180de3faa0a7c06f029e12447f544ef89ee14da248c14f00de01ac24888e71e8512460a7817500de124479344c7810600dc04a87690eca1d743c4877100e609040a4449191420fbc1e98491029e131c29b84e102f20fdc067806f004200e408588e71ef23ffc27784f113063be43c18195032e3d7c21d855303251e0e036806f1f5a00e406881350f061d7c3f990f71f2e44347e849838342260a473c4c711420fbc1e9848f02ea14dc37183f701a6033c2d084cf0aba13d41e088e6937f26fc7a7819d1dbd26fe0d081971da5239e391864f1406282c4fa85c7267e1c5a450c4c7029e12440ba84f700de01b4035801500463ebc7a28f2702f2042c7bd88530f0e41743b3875f0fe643dc7cc8fd304660a1414d884f1df5227e38488e68ce71b9c3944671885218ea263c48f029e01a40378eb5113e01b4742806b1caa122424883ef07a6034c067805f02ea05e47278e73021606dc45084f70a6e16842d38539099e157439284f5137e1d343ba87730ef60c5418b87fd0fc23aa439b8eb90ce219cc2e4824710fe131c3a48419007e3acc21d8e40937f01b403780691d0a0aec15c8eb90e6e3aa2450c06900de01ac72a81b7021601b474280d3019e43ac15d82b305723ae47478ea90e6e169429c833f22ea397a44fc06900de3624044808511423acc72f864f0a9e392a44dc657015a11620a7c3d3091e053c505871710e6201c1fa8489092201a48468ea511d205d4728810b113601a403683f51d1623a445080d3019e01bc28b817913a2169c47083d5036e27f48c487030c3a0ae472d489b87e2122424783ef07a614dc4df84f709ca227c25f89de829f0fd42448491090e0f4c06980cf00da01a48468ea51b2223a4745889b09ee193c44f85a50d62392c39b8e63029e))) (q (q (ReplayFast.packedGroup 6 0x131c1ee882908ae1eec38f856d0abe15a40238e4b13d222e427183a7118e2384102852307a613e445e4205836e0024248810b07de01b4034805f0a6e233c27b889f0e2e052c46488710f0e1ba43b387471e3a081471d43dd889205e403485bd0b6e0f740db81c51ced0f7630e872301a201a401191d3095a19241418e7900da01a4745838908ca01a402f82450afe391427c83dc8f7701b4034805f1d0639c41228e3e8c3b1c7422b44c788ca042c0368069098e16dc30e8d8f1af235f46c081c509f203b415690ea898f0fbc4148447098d1e4603680691d320ab474544c780d24dca224c4c7011201a422384350892362c39144c7810601a4723429d8f0e0a743b9444d801220921e8c26f0f824b7a1e7c79f0f361e243b8829d87a2052a11fc009036a0034248882502f20fbc037806d00d2364411f86af0d5a1864760829d0b7a20b4725856d088e27a446486011d150a760348d910483468c11fc3ef01a6030425c80930b7a4122049c0d101820bc2004c009047e00341f981b502f2271c7bb4009847e00341f9849102160fbc06980c100be039c0db80930b7a12e422084470862113400487bb1dd63f2c0d08465098d024e11f800d07e612441f7805f0482002414e882901261114711872281270fbc06980c10972017c00480e707e600e408587910f763bac04983cf1f0d1eee0db80e702161ab477a9007034211b4263479187de1e0c4fa429d836e039c01c810b0b5616dc14e84ad1d6a034406082f51dd90a762d581b701ce03440608015088a1e443c4905d0f3e1d7c0f487f3032a02bc25682f51c0a0a747c347918f2a4012120c23f001a0fcc24880e70072042c0368241089a10bc7748fb109df3c744c1846507121da43b287890f221f943ca8e49083111360368fa8848301b42228fa8847f003424881b502f21eec2778893047e0fbc1f983f510d611348014009836e039c08590f704c60ab43ac875d0f0a438c42983d507a2002211fc3f511ca3bfc1fa806d1f66024e0d0808301ce00e402f801500462304039823f0f0e1d9c8b88092847f06dc07380390216215c4298241047e0f341e890e091cb039c1fa8039021601b402f88e51f660f3c7cd48e581ce0fd406980cf00da3b9c77182610fe61d643c290e30f2a214c8e68efd09ee0f5477885a726ca1cdc78048c1834206dc07380390eb61d7c3b387a101260d3c0f343cf81060f3a449c3f51efd0f3e0fe83cf0fe60f3495743cf83fa098404180df0fe61d643c290e325b6052c1e780b9049513be00681b50f760fd40bc8f7f001a0fd4248810b07de2304278844b11261e5442983d309dd224e01c88930f0d230600683f5112b0fcc80147bb8aca1eea449c7671e3a3bfa435c7831c411eee29383f507e60fbc8018e2f13f906d603481b51d49091601f8083021606dc78e80e10ed21d943c487490ee209140a441b5801a01bc1fa81b501be23947f884451ddd06d600683f51fe201bc47283ef0f0606d42178fec836b00343dd849100da3e9487b8fc50fe63e440358f3b021600e403983ef00be0224232838910d61e1c0da8f7110ae06dc70f82410ee906d606980c10b7e12e40da91a290d701b47d280d10182017c7a189ab1f751eee00683f5092200e4068806f00da01ac02f80230eb21d6c3f2876711ca3e9479d8ff1021610bc2228fed1dde11941c4841b012e3d0c310828505063eea3cac1c509f2052a006c06f1fd605e4006476d8526024a2bad00107ee4022179c64f0cae0bca0dac0cf018215b4435400d801a01bc7bd400d80de01ac0da800d0eda15d40db8f448aeb256c24883ef00de01b403587951f563d047e790f704c60ab444a85748f2b256c24880e700de01b40a781e90f3e1d743ca90f71f5d1e560378fd28edb1db4248812901a2030494b82ec829f16ac0a7476d801a06d44ad849100de01ac3b687bb1e823d7495b81b70216039c01c87950f221e043cd8133069a079a3ddc95b07ee0fe4293851d0a6622e445e88cf0f3b12f43758e4f0e211db6449895b0922039c1f7805f0eda1e743dd83f90b5623040dd846121bd1eee03782b905661eec19f8fbe8f7701bc7fd476d912601bc0368fab0eda0ae41598ff7067e3ef23b6c06b00de3d040368fab01ce00e400a80230aea1fcc7ca8233050a0a6c14a8ef70eda3ef22bac1b70216039c01c805f0eb21d6c3af87850ee21dfc3d08853026a07a427b84e10b5615d41e98536801b06d44ad849101ce0304037806d00d600540ca81a1032e277c7d58f411dee3d740db80af050a003487482971f2a3ef43f981fd056644b2006c06b00de3d040368fab1f9e377c87b8263001a1d647fb87bb067e4ab47de49df892206544ad83f71b9e068403789df1df537ee2af845493bf06d44ad8dfb018200540578657019e00840c9855f00de10ec4ef87229bf7030400a80af0cae033c01081930abe0fbc72e844e9bbf01bc15682b905663f1c19f8fb89b9f065c0378ddf137e3a8c7ac48c18a4e147429988b9117a233c25e86eb09f6205c91d43f9829e23020dac1b5036e01ac0378f44836b256c24880e700720fbc067806f00420fe4414879d1bf6373c39185690ada157c2208193137e224c45c81b507423b943b48f1d1df53b96073803900de01ac02f875d00e63d1470fc7890216215c11f8748836b01bc0358ef31e7a) (ReplayFast.packedGroup 6 0xcfc13b87230d921cf400a8e690066037401a8863020a040c07f84b1117339946f58e1d1c6236ac7058d911c6606ec157806108de1e9a431c45900ba0a9c0808862915f369c6d485ad1b35218e6f58e310b5a38ba00ac6e10d92104c00a806b00da01bc0a283350a2239bc243842f10c622bc1aa88b8915f01bc036806900be22bc6ca8131001239d26cacdbf1b6e36e46d88dbb1ae6071c02182b908d6037c3d348af80da01ac6d18d951b2e36740988317115d218e497894d1276247c2e3862f0aee218c4284e6f80de01b4035806908b20e7c3c183ef1cde39c41aa8e7580da01ac0348859115e36146be83171ae939c66d18d711b2a36946d38da91b2e36740e380eb08d6042c27c82b921d539be370891b125e24ec48f85c70c5e12f492b884c8aff157c2108425087610d405580a50afd39ae1aa8aac9cd309cc0c780da8aff06442bf48b386aa0d34459457f8afe1c8a733c34d06aa29c22bfc09104e6063c2bf80db00d201bc2084e6585961a6a2bfc6df04ee15fc0194e6194a2493452a4e5d8dce1bb45e34e4f97b62f5c5e98bdd1c97429c2e392050c5d392645483511225187623e861c879b03b41e640bb81c202ea723c71d260139163778e8e8fe303ac3f847ad85721eb23e0c6eb0f8115d6243857487f3192c1fc404180823aa217bc65d05ed390e2af932a9c7f1b8c99c4e3d81ca025271dc2c325a538e6088912a9c4300fc8f04545898a1512443c64f110d387e07291ae856b0ad413742e781da0b9a42cc03710b127c62b089f08d87157436144ef83aa13ba11fc1d5047d381601f8f1c913715b444d4ddf86ba4272440c1db1101373e2b0922e8b77073c2dd4dcd8c9a483242bc06310ad213e06f884e9b03191c92540f3809603ca4fec1d523a127d62e4862e8e8b18043a249f18316155a4f4c18b13bf155436d8348938f120c16580da91cb04fc27a48d591aa23924d5c34d06a623ea484c6d5068524164d589050c8e24224d5c6550c9627ca361c18b0d85260e104825491ab194c46a865706a6241246ac3530cae1924484920b0b8e2134419894111a9256e181832e9283089c2f548ed906617aa474d1ff20352396472865711ed23961a7891491c3089494748cf8582096a3d9c8370f6523260168019046d231e10482589183174c32385f6913f1aa495d8716913b03a43a248938db60cca435d0d500e90f6e1c283da905b11f416586390d311d164a087449053120c0ed87370b49209602c81448c4f3fb47fa86271f751f0625e84fe8f770d541ab8b5e8aeb0fd42ba47a38e16174430a479381fa0bd23c8c349052a418a3b6c5f10e334c7c35346c3899e155234bc5dd0065053e373814e8d2b0e2c8bf461d8c724b622dec21120ed13be23d854f0b49131e32485df084e18ea24cc499098e289c1138a32898f088c1128a4a8933284450e8229142512462b388a0889b075c1bb444984120972221c69501b21a5a1fcc27b05410a76331872b11161f5441c831b0d861812122c085022206f487042418dd2171499f8712801b18049b14009848201ac004800d07de09141f983f5053a0fe44fa8f4687f301ac1fc84411e7d0fe60358f46879f15b40d843cd83421db2120c009001a0fbc120824507e60a742de806b0e46110c79f429d80d61e0c6e64245801223a2120c00911d20034004806b07ea3d1a11dc56909e9081636686c90a2107ae32981b58dc240b20a7c7570e5102ee01f8eb4812707f411d400987de0814004852713e215942244009812606d40bc800911c1024e0068491036a002410282450176053c44e810b00be024c3c881ea8127124400681b50012081412280bb029e03bc0db845f02f204a40d183f903d24a5c3d1809310061a8424c41eb81de06dc1e781eb06a207a205dc241073e05e401f810b00da01a405d8e671d0e038427740bb80d2017c73c803f0106042c0db80e101763c72120c1790216034c067806d00d2017c1e684451c8638e471d808908ca0e240db82411c7a03b415684c7053a13dc27c87fd1c8a10642db84398a721682120c3ef08821e0c12043cd80d23af2122c205086e10e422440bb8ed21d9c3c4829d029602ec1e6824488930fbc72e8204847f153c0c94205801206d40bc849102160034036806900be08fc2268449040a23840db84350c3a3a0c74a8e3f055a03b40d08f2b0ece0a7230ec435036e042c034805f070a011c30e80bb016a0a743b38f1d1c8d187621a80691c8e01b4034805f048a3a2a2bfc06f00d61b3437184e38d92144429b4205801a00242268449047e06d40bc8491021601b4034805f040a138c23283890afe3a0c7388e951d4e0ab40db80ed228515fe085806d00d2017c023857f1cce39ac73782ad0386473418b874d0f0e4b5c3a38f4303fa39a48918e648aff011c085806d00d2017c0db857f1d263a048e6831705721e1c3a687471e8603840fe8e8d1c7a448c73d457f808e0fbc03680691d1603b40db810b01a6033c060805f055a1dd43a684c71c3e1d2412384f709f21c642db85a7097242f447644e380d23aea102c00d00121134224823f036a05e4248810b00da01a402f82051cea3a1c7578e97036e0e1402380ed055a0a743c98f431d220cfc7308197256d131e0db80ed21d50f7611985fa840b00341c48465036a00242268449047e05e424883ef00d2)) (q (ReplayFast.packedGroup 6 0x1c041bb4cfb8cc633ea8d7c34d14d146361aa834d14ed462652382f714a12a365428a9105ee2a328bac65d0cda350a8b8c65d0cda33f28adc65d0cda30ea83bc6df0df61ce423e842d07320e6c83b45f9a1ae17e28a1c5c70c5e3ba41a88851148e44fe410912d897e4c9a895cbcf17962f445ed8bdd1c9f12fc7279326a1ef139427d83f10b5d43b6019830b09b3136436e50d788fa12843584f598b8e3d6499a415582aa1442843d02722013fbe72791f69fcb306c6138c451fa312fc993908709c93f2e90c91bc9a2715f46894f17984229547e88c1282bf13640af92589cef49944394e4f8dce47fa2fcc0150122104c216802507360e342fc8e77052e0bac14a913b1f8e17ec271871f08623fbc7278fcb06e20dac78b4fcb88260d149ae86d50e7a3c5e733834d1f95393e216802f003a0514012826d0826393c1b8836b26663c5a727c42d07320094830826d0122104c1a2935d05f21b5439e8fe503be072c7274fe583ba051c7f250d586aa29b27f7c42d07320e6c83b906121aa0cec7f786dca1ab09dc139834526ba1b5412a90d70d61423657b8c17186e30bc5de84bf0b921bbc336913ea0ef1bec73144e3885a0e3414b8fc701220bac1cc827320c211648bd91a309521b3c1a291b309c539de00a842d071a0e6c2fa8277002a10b400e82371ced398e36e833b0e79072e13980db2666072c73183449f2f0dc407f4f6f8afe3dbc5e792e1179939de209801520c210b40128399073600bc00e81450bf23e5c1538435087a024413980a501b63e5473b4fcb9f960bec835c35514ad40e61368f179b7e3c5c7ff8351148e294c52a8a3d1486402e25f9023210a4c9a7e5c8b91cde0d545348a7514ee29b425f86e70b8e42049934f17979e28fc5e88bdd1f9615cc0cd819f1e2d3dce60d8a4f17ae309c5e08f7318893e562e0872326663e5273bc2a7014a09b473b81df2666072c1a280ff0daa1444727900791720d341aa8a6925c2299a727c57f1c9e3dbe1a88a4725c2291273bc26d200607741ac833b06e20dac19c8e771edd1ffe07887fe9edf09b4727900720161b743728fff1ede171c3178351109a47f45294f6f982e30dc7b78a4aa017221c27150079836309c6218c45200b15cc442500384da051c0eb834526ba03fc17c83391fca39de73b8e6e9edf078c2b98f6e9cef399c1a688b91cee171c3178355109a29d49098a569cef29b40988e769fcb3f947274fff86a229227f2cee906a2294c51e835d25f53e5e7cb917a8bf30054216802f071a0e6c1cc826d02fe0d0419f8193039217e414b82951f8e17ec7fb8e831ff610c425480ff11720d347f28e6e9ff717ec22c871f0dba399c372834d06aa29d45368a151fbf171c8ab4e83871a0e6c1cc84131ff610c425480ff1fbe2ff47418c269ff7116438f86dd0dca3fec7e58351148e290c7dd8a529ff72ff460d8fbb18853fde216839b07321b7c6cb917b0dba10c47f7c6fd22a61ac27f3c35514d517e600a842d071a0e6c13b85f9054e17d47f04f01897a3c027f2c35514d229dc5318a6d0ae60e9c8024fe19f9e10b27efcfcb06a2291c5248a4b14aa29042b99005074e290a7b9c57303c60d747b94fdd867205f27e8c1e325c13f3e00e82369f973ee45e54fc7895a47aa2fcc015085a00bc0c981c9067e05fc1c6839b04da104c14c8435087a17e47d680ff0b823efe7338fbd86aa0d3445c8a6914ee29b47d5923c9f7747fc8fb4fad84da36fc7378fb906a2291c7d68a4a9f732f3c5e98fada3ee3eae2e39255103d3e5e21886b89f2b1b3c1a24f8788fa1ad200acf5500293de6164934725693db685b84ec9ebf16cc7aed06b0e2d3d66937862e9eab157c0c590390aa933fe32d8cfe9e9f0f543014f438b9219b43184f418cba053a79fc3a720cd005600a8f2a9e0304c47804f3d901a21ec8584f2b8abe3c7e2aa8f1d8d9a1c8a787c65d20553c0637590b89dfb017422c4efb8776116277bc75722013bd6528835117b13bce5e98bdb179a171c37592089de340a48114eeb97a228fc5e6928503464a2a774ca5506a22f72773c3c51dcb08c42fd4ee389520ee420840159d2e005275dc875214d3ad656481311a093a5e2108425012222cc13b81910abe3a5a757c84510993aa633192d49d2f39a401984af014a170422c81011d2d3a9e25882eb08b23a5e02e82a6925315fc45cc355069a29aa2bfca4906a22f4207fd2190e7900562af833f0e461b2439e8277067e064400a857f0842109404882851d2e24a4734803301ba041408180ff096200d445c4e978dc209dc0c880150afe157c210842504da02442098459073e24a4734803300ba0a9c1758e971cd60d545548a1b044e3a42751c06321d93a5e6118c27185a49c46144a9986aa2a6248cc00912313a5690290b09d270d545454e918b8e18bc476c8ed10993a3e1aa834d14e629dc53683a724e13a361d392c29d0f1b9c81a4e83949e2f5c6188beb03c60e9c7bb4e81857e0bd273dc80710961394360862e9cef3c7c78785ad1e4139d65e98351149539c611b82a69cdf39241aa834d14c939265218351179536fe5278dbb86a22f5a459c8b31c9136e603f817c9b6f0b2c3594d9d8e7e1cf4381882c9b2f1bec39e4d9582320512431cc4518822fac61c8c0d091e402a00ac57f0aa2157c210842504da024414281910682) (q (ReplayFast.packedGroup 6 0x2b064189226956f15b492f4ab1820606b2557c4bf0ada44b440e881b101220ac9134aad9042223c3944aa3873e226a550c56d08262a2c548c4ad03e61702545cc450ada309c7f2912d246e0e7c40d812910564892543c18501b52a0661388d1a05a1b2439c4777a2761ad22fcc56522f5173e2e486e91cb513a638387408753203441e43a1885a07061cd913e825b005413684130bf213a454886e11c7204b481681c106aa2a1c54541c197ea48ec5fe412d8dc22a8c5578ab1154240b4903834d06aa2a9c4688ab3097e3a5456092ad1502123c38b887310f221ec403881b109639ec3a8883109ce47dc29e862f07520e8435485b3025a07042e7874301da1dda550c355158e2a84727902d15592ac63708aaf156e2ac2564ca4d06a22f52562d1d1148d2ade9038c2114aa12fc7d5862f0d762ada558c6e1205a4622557caaf06aa2b14749902d15612abe6219331205a30aa551c6e11592495c1aa8acb15461b9c8fe881d225a40b45575257a05a495a564cac9188d4b5e92a8ebb9d76222a7a1c4bf0b921bbc7a1884d10a2211441082f91d1e47da956c3b9265149661cf85f4a4af31246148e4f183907460e8811f032547d61ae8bc0a313495c7f2839f26513d663ec8bea9c731b84209902d1b7e3d641aa834d117239bc53a8a69097e462471c874123ea1b94383870314ce295c537901b05f617248404e3986b20db452b82fb0dda4bec38a8873103647dc80d8e38a31311f4416842d0ba244fe1c685f4a10b1b142734fb9820612e27accdbf159a39bc370902d04ee09cc830826d08263bd47dc8a4714923d643828707148a28f480d908520453d66830826d082644fc3a0836d147a408c439884b264a18bc7ac8a4ca27f1b8413684130cb211f4416862d085a1744426839910ea1b74811830314793ee61a88bcf1f564c94316862f17aa19647acc5c31eb13eae25f92ac9eb31c0c30f874106da0952548c4e90bf200542098e63152139866df8ab91cc23a44903918c9d230d541a68a749cc339bc774924d0cba2134424884b111a217456686e70e560d6473083790d4d39865e98bcf1f72171c25f817f25ad2b36529835117b52ae68db8ef4952309b454685650e461b3c7308e67236e2a941aa8a8f240e2a42552caa506aa481c55d85311eb12a961aa8aa515722b3425f924d109a2024273830f1d2139ae23e869a95930d545644e619cd639846018bff240e3002730cfab227e294c52a91891cc144fe89f92592602493432e86e710a22124410888d23ee48343955301a67230da92cd339182d44fe60f8c4b097e4ab49264fab983a294461984bf0b8e4ab43174e6b988a310c60d8a4f17fa1b9c25f8ab78e2221cc403881b24b12a367d58e6b156e0d54543ca8d150d2ade55b835515662ac49038aae956f2adc1aa8e93227e0bdc9808abaa27f481c5534e93954a0bdc5664ab786aa2b2c89f8ab69cd73a4c735835515422b1c7278ac4a46f48dc8964faba6563eac5fa923ba476300a7d5cfab185a30ac6149207a49a462637392069f573eac998933f2672462452a533f982e0bdc61b53398b8e18bc426885110ea202441090a70e22308435e9258a663307c17b8c4a9f5730746248c331f5644b2995cc451886306c6138e4f17f9398e73185650e46367436483710e7211f421692af071a12bc052904ca603171c31792e1909a21d438b4ef390e61c5a731ce6f1de636fc6ce836d0826398c39c86e50e0a0d541a68a5714ce29a453682fb097a171c3638821203622e2731cef31b7e36741b8826d082611f4399842d255e0e641cd838d014a398c38f8459020a0a9c10e8355069a3a445364ef39b7e09b420992e126761ce43828ef306a229445298a4d1d2b3a5499252e19b3a0dc413684130cb211f4399862d085a4abc77a884b07320e6c1c680a510ba398c38f845925bf121c35252af885a009495a524b873e13aa90cd18d1dd148361ac8e8f82fe0d12738c5d123c1349e17a8e7089d3005483b86df0bf209b420987230aca10dc74793290a6a48342748e6f2652349c8c644e9a55e13a4925520d9cce495a747cdbf241a14d47475175869a3292678ccf105ee0d545424cf1a2e233f467886ef1e8615cc9984d27a43245d4693924d109a21444248355104222345558a9d23ee4b542e486ef097e05fc1ac92d7908a427e17c83449a4f349c6a18aaf097e3d0c098909f1099486690c924d05ee1974425835510ba4b5c53d521986aa2afc90c8aa2a5a7212c722c85d0d4913a68ad92d317ca30946148a49182a17247a184bf109a214442588091072208442e8e450a861a940cf83f109d14b4e8ad92d3249a0bdc4258be310ba4b5e24786a4a5a7307490c8c3aa55f31246108a55180630fc25f9325255b21344288809104249662a1819f09cd495e6138c41188a2ff460d8c390ae644b488392558dde198c394524b97ea48ee5ff82f717ed3d667ac8355150148be2e38940a45b089c9475219a25a4d0c7a1513f8b8e18bc1aa8851227e2a8a680d28f0d4e097c3024cfb99f63402909c10505e948362bf8ee91dea462417b91d186a22f3a8a1c36b0661423612a861f23a215fc737908d22863ba477a82f7179d478637e86149d1f0d541a68e6f1d1e298a6dfce671b7d474645c918d236e0bdc8d7c355235d46de1aa834d14e546ce36f86dd068a) (ReplayFast.packedGroup 6 0x2c421b88af001602de216839b0be902c600588af21ae10b41cd838d26e5002e457800b086202c405b8471086a10c427189ec816322bc0058431016202de8bd8a8c816311c4216802f032610d42188015010628246d591a2801722bc830827704e609b420980ff00162a3483b8e6b0162030c063842d07320e6c8d982f90daa0c0c8468dbe8163002c13988af151a41dc73586df01fe418400a808501061c8c21e80011daa3b6435182f51d99002e07f88af20c20054350800121ae072c21680a521f10006058800b016e0214041843d086e3b4c76a8ed71da20fc424b88010fde1d741eb84f91d9202c40008085010605ac03a8e36839703fc457802504e60054042826d0122104c86b917b085a036c017801d1f2e05140e581cd06d63efc81c41cb885a00bc00e8145004a024413980db22f6104c0e5900303b9072e2168399004a4184048841303be072c8038f6e81ff22bc13b8273067e48ec6d180ff1b5a10f46934a8d915e09b42098e63151936b613684130e46367436f8a8c81ff22bc07f802f085a36a623e86b081ff03fc21e88af26de48ec19f8341004a09dc00a80850122064c01980d714120a547fb839b073210dc21e826d1ff63a0a504c0d713db09dc7f082a681ff22bc19f8015010a09b420980ff1f5a3ef4465c9ed13ba282446589bd026248da6d1c0c326c522be795833f0322157c210842504ee00540418091115e10d439186c91b52368c39e88b3006639a47538103020a39946cd8d9f1b5a0df439389a2915f3cac0c8855f0842109413b8015012222cc0198e690156116402e82a702021c8c04188af12514dfe38286dc9d233a445665379885a11c422c537581ae0dda9b9c5fb053211629b7c1c903f24d8e0c980c7005e10b2920c5771a1548ee00c801d0326035c216513f891e16ca4d6c009135925ae004896a9a97206c9204941897e04b60569256802b04b400a826d08262a046a588d112822b047f2913f069a481c6555227a27e0d34650922719553f96560894111a22a0413684131fca13a455b834d194248ec627513f869a329a560c94111a22a0413980ad0ada09b42098ab726c62b0431786bb227d4d8e97091f926870d3465d4d3f869a32fa4a0ca810ada25041a6917b1951250655b88d1150209cc1368413268625045608d3f249a0d348fc8cd292830d3465f8cbb1986171c926884d1066250458a534384e609b4209907719822b0431785c719ab0d3466a4aa185f60c42468ca8111a245d2543c3b9113523465408273015a15b4012809108262a844689343267e07cc0d68a870f9d4d0e5578ce291a32a8425f8a81268602b47f288d124ae4cfa749c4ab01b500960128e92a68f12fc92b5343950215b48bd9330a67f0d346644ce3869a338a998c34d19c1352e00a812d150209cc056856d20c209b42098ab723fa48946a5920915224abc980816326570d346504163815a15b413685c70c5e0d344288849104222340b18e4b193d058e2b99327247a406c33984bb02fe326c33681af035a328c38481630a214c0637380ad08264bd62b6913f897e44fa957d2af069a32aa957c413158234fe1a6862f0b8e335a548c56d22f6339c548834d19512a462098ac123f215b48bd84131f762a4469f4fbb897e3eea673c34d19cd482655b92af24124bd297dc34d19394826373826d08260d3465d85c724114bd61a68cc2a55f15b48bd8cc1869a33026a5c015025a09cc2b680ad23fa2a0455091751a93489472584bf0ada02b42098d491a961b9c89f4d4b815a352c92bcacb0e2d352625f856d22f6104c6a48d6d1f7715cc993881d1036202441585b109ce077c094929695432a04545c34d19792a1e23884af150d2a0655b827304da104c5508a811516495c957884b158221745fc8bff1f76300a957c62f0b8e30dc9268c32a4af305c60e8c21244f49347dd884110b52b0625f80ad0ada0244209884d10a2202441091f702fe06bc09484eb073e226c238842d004a2b027ddc65d24e21a9474ac39f090e226a73dc6f306ba1caa545c0ad0ada104c60d8bfd188a45ec6218a8b0dce4bd40bf8fba95032a84136841320ee2a047f284e924ae234473d8bf9180248ec5da4e7b815a3a5425f9227177a39ec61152278ada171c317884d10a221d44048831244e408c5dd4e95897e02b42b68e951869495e60b8c1f177248ee2e386ed24113f9613980ad0ada024423e842d004a0e3444d8ac1067e3672560c1ad020607b60f680da95032a8483b80ad18362ff462184bf158213a45e086ed0e262b2c5404ac1983612fc62080ad0ada104c32c847d085a0e3444d84870d4a3f9442e4aa184e602b42b6826d082645ec8fe8aa1244a2b045fc8bf5180630042e3862f179621444248821111a48ec7258bf6a47715cc91e90af1bbe05fc1ac935d17692b065608e4b895a1ac2560c56d015a104c72584bf15822abc6118e958b8e18bc42688511012208474a4ac18ada30dc61685c70c5e213442888091581392e2b6917b0826305c60f8e4b18414896056856d012211f42168025071a226c25880db0e46061436781ad039a0d12550cc1b15422ff28fec0ff1f963e5c19f92af231307c40d6513f8e2a21cc7f2c80710363a5627391f7025205fc0d74e9381a610b2545cc1b15162ff273dcacb204513a61b684e8959715b4439887b100e))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc209800b158a307c7dd8c2a958b1b9c05b84130016000405682a5043a2b1455792c718452b169638c168f771eec67380b7001602b44a1834d268e330a4a1c34d19991eee05880b714aa30846258941185902c605881951b7d02c61aa8195016e104c4a1800b0162171c3dd84311eaa2b12795c6c90d961852058c943032a002c1ab87bb16ae10c421b86b126523b640584943832a02dc209800b1e56171c1ab8b611eaa18a432c8e67169a0e9c4a14f5586ae3eac5a94f4385f20d22795c195016e002c1ab8b571e3f1b841ee8723085a10c46d44801832620041a340b78c9e02da4d9c9b310793c5e1138ae69b5b15dc3944a2786ae292a4f6c6d30e7902de2af925f016d24be41388708c130c5430440b78abe24bc07f80b713da36fc2af921b0cb203fc6d6933d0826292c5138a4d0b8e18a4426883311c2284a548c5c5145f1ba481a492f952224bc2af80b701fe28ba782c5fd0bee0f1491f4eeb844a2bba548c355016e24bc5484ed9a23e1ae276bd1290d71205e4188817101a1bc425e857721ed24be2af925f125d294e2a886dc925f24bc4f680b70abe03fc5294ed597023b4e1a98bda94a7157c529835322f628ea529d17b14a52eae5d5835318853b261a68a4a925f3b2449789ed0abe02dc07f8e609d9b0d4c5bc4ec9869a24be4f6855f125e03fc5274e69869e2f5a497c9ed125e157c07f8a3e925f27b421080b70122104c4978ec91cd212b47669335069e157c25685c111ea289c5a689e903ea0afc4434e69869e2d845138b491cd22d546e7835d10e2421c5a84ec9869e2d5a497c92f069e3b22766c5c7106a2104562cac50c513b2618188f516c2289c0c58dcf13d20d145a8826d05920d641b591f9257e212483c888d22022d52497c3030abe292c497818b13d20d14164836b1d4f4afc74bc0a323113a0e25685c09cd70b2c1a14e69a0462d22733c4a90d61398e37d87389cc30d4c5154e39944e0d3c51f49ed816e27b2517ca2f14852e2e5c5835317f938de1a98a3a9b5b0d4c1a68a2a93d315844f44d9d87324d4a6a4ce410c321adc3d190c287bb00c400e83dc941303640638a089a4f172433686288f7745ec3dd4d0b820a0bb2678c4b30d612b1632c86b093cf0d444f34a2f86a628ba560c34d154b0d4c5b84a9186ae2d3a51bca4f06a628da519c35314652a3e23e80da951b0d5c5ad4a8186a62df2504c2ed11a127b61a8835513cf0d5c5a543dd87360e341ee49df869a29224e1c35517a126de32c9090936720342764943a4ca499a495c355151d24265fd83551511234e1a68a6e91a311c47c348cb86da230e383873c917f089c50a48bb8e121852457c303255110f68fa8c4485ef1b6c1a241cb8ac203fe0c58f1e816f157c00089e9001502c623e869e801702c407f81cb086e002c06b80b68017000405880ff039610c421b82f7004a002c35842f786861b642fa41cba4be03fa005c09108fa0b4400540ff800202c40128091039610f421882a3054a0ba446480ff05ee200406b81d3085a41947e748018326467217bc343068e0c2491d823681ff07741b880ff032646f436a834883bb242439e41cb800202c40128091039612b42e0872310021b3c1a18da901fd072e73781dd01623e5c8bd841305ee072a400c1c9039a0d1a271c4bf097a342a17bc34d05ee22e20ebc30306d60d0a0e5c0b103ba035c21683991f2e45ec00090610826138c1ac81d303ae0dac1a486d50a2215fc0e58f17159a2b141a8900b1479138e7cb917b08260d0c1a382f906064dbc7b9857f09c6171c5668ac51dd21b9c25f90812259138e60b8c35186e402c5de41dd80020774924834883bb45ec00080b120c205fc0c9802f061610b41a180d91f960d641bb815f1cde104c0ee88b9082607741a682f786aa463453a8e4f14d107762bf81cb1e2e2b347f78ac483973bac5ee41638686074c0c940ffa27603fc00540b18122000421284210abe277c0c78191116644ec00580b105420a8c1068435068603fe16886b4816344ec019801581560a8a005d13b254a036a000c001156e0054005800104da104c54088d115823f9491340158016418400080ad0ada0054136841304e62a048fe92250162482454892af2602058c4dc40b193ba35244de400b9eaa00061368413000215948bd800b01fe02c42568e631cc103fe0da800081630004005856522f6005420980b101fe000400580250aca435c7ca80a523d502c6000800b0aca45ec00a8413016203fe731856522f609b407f81cb236e2a941aa88ba8397252448e88ab267224c207fce67127902c6000800b004a159413985c121ae07249a4400b9d2e3caa000c00b0dc20004041c4310e45000600586e1115e41841398015010a020c20980ff01620bdc0ee84e31cd63b644658723000219740e589c289c7002c370843d0e450bde00588af20ee38e20e5c9e711a604c491c40ff801622bc830827704e60054209833f2476368c6ca80b109c610f421b8d9d1cd607749b781cb1196200417b833f06821b8413680ff126e174495685fb22a21b74384870b25463f72400c399024a416c21641cb84da39c449b8e67039603fe04180ff0cb60d5478288c3117e15cc46944e3a4be002a17bc9c1136e26cc17b89c283bb249449e892b12860bdc4a741cb936e33c44e140ff941a3d0c4f040b19b52) (ReplayFast.packedGroup 6 0x4dce1a78b48a6df172432d862aa6c71bb43758bb6a6af2d441a78bcca6ab4d54610857118254d562bb857318092b3e575834f159d4d4e5ae834f17b14d2615f80f705e14d1e1a28347011e4cc299fc08d011e0d1a99cc0c70b414cc6184830b0065470e04691c2a627175c10d530b8572239a980c6ed0dd6314297ac48f203d4af69bc845688e311c421652af857e0a0a956c2cb0e754aa6181836d0e0e3fec19a52a58ca617d294ec65d0ce54a662b88d4b2035497e2e4866d253a4b52923c577270219ca74dce9b0e2949062bb8caca47f19348bd523b86a62dda91cd2bd214d48de33186a4a44f186c30b922589020f9290dc64d24bd483606a81db20f9482632992aca36f194c1e085f49a3306d488091b71a3147f61a9834d16ed47d60bf8542a1031c0418183430b7a42028dbc65d0c521aec39551b39d2e036a8c6c1292313077c0d5517586060db41a2512b84da44a6181836d0685447e9239100a1f31bf42b6818b13d210842aa85bd1cca1b5c30b50f78dc2194c81b50d78ca6471a866c34d19252a061a68a80a167226c6df508d8c9e45ea843c5732481420619b895aa0ef0d748804add8452089c56e506d85821aca6a9c5c91aa540e66738bdaa01708a41138ae4a00f15f42b98d14a00730dc0da8c2e91cb15ac4724ffb8b7a0d0a7fbc56901520f0c22c4fef86920d1416482829fcb0d4c5b74fe186a62dea7dfc22915b53eee0008f958c9e471a71fc3031c7d34462be8d109ee723244004da98db20d0a693c22516012e3e3269328970b1c2436e4b3184462cc2557c30306d20d0a049c0ed0125009690690ae80030094000917517f9000632780010dbe40dc0128e6e836b19b469390cd25a903d632686b0816f1b7c18187010db902c61a98b8e810713145c24001804a02dc00080831ee632a407a80251196313c99e8ca30b921bb46508da926162dc2041c025016e104c0da80af1ee632746558c9f0ae6020c55780b11945020e32686e101052abe32690610ba235242fa847d076610b20dac1b5016e12b401280011ee6193c737835316e23e5455742f385e61ada7b9c34d000106d60128001016e06d41a68c9d195632a464f86e70ae63dcc2438f97a0da429a7b9c0251cde0d4c5b8889b073e0f7255bc30306950f7696090ac836b00949958001804a2f2c00080251b52002a000c3dd004a00045fc80af8c9a06d2000c0251802300c37380b707ba12b42e3864f0aca170455b8001015d2ade32786e701b2031c468800105d90f760128c01016e2fd42098bf707ba4cf45fd85c9216221cc40d884b203618a45f9865922350f7605b802517ea2fdc8308413180615cc7b9864d156e0f7421684a108fa35240588bfa9ee700946018c010dce2f2c5fc85c70002002e1a78b4e800319440058001015a0a9410e90348163349c8668faa804b02c46d480251cd22a0405880251b5228de1a68e6881eb36a451b4025816e009425680b10c9e15946d480f49c7338e48564f1f874e4cd471cd31310792b3625e8d0e946f193478f4025804a02dc3268ab71e3d0096058864f1b52009436f903713cf39844f34a098452089c56949e793ce38e2012ca37016e02c46d48a09004a10b4018838d159a1a141418f731cc30d341aa8e6094670d545194f738c9e40dc2b681dd0d9e3e5c95f84b11f952b3621680311f7528de05b80b1146e171c6d4864f267a009404884131ee610b4018838d1f7e19643428629050621340ee887506e2036c2588acd1f9715b48594acd959a42c45644fbf816e10b401880b11b523eee327802501221cfc39c836f06e21b5436480db050640dc6d183489ee702c46d48a098c9e28226d4c64f016e00940488da9155e3e5c7e5913a946f232c99e8413184630d460b8c2f177a172437488e918121c1439c8659204621cc42586288163193c05847bb869a2dd21cdcbd5069e2d62058c39b0f761b7c0588f73206e28da7b9c7bb0dbe3dca734ce6916b51eee1cd87bb1ef312b4671c7cf1b7d2eb62098e4e936f1ca44db85ae973b2e741a98c1a951731141a98bac8f7702dc1cd84130f76338c545933f0f76338c727933099c7306c6218e4f184d1eee6718c4487371eec05b839b086245ea1cdc6df20c21ac476c847d0d3e10b437e803107320e6c45782550c353dce3918da98ada002a3ddc0b70f7612b47dd856501e929d61a68f7283df0d3c53a40f58b8236a4057c025012210b48f5801d01ea4d5c9aa80af0d9e0d241a281ef1ef11f3e0f987ce9f7b01741e44fbb8f7602dc2568aaf00163e5617492250d611eee05b87bb1f2a3c7a518c35314613eb61ac9298999b33345e84fab8cda1bbc3944f958f762ade55b800a9f0f0bec72d4f55897e171c373912d0ae6207440f8821108a212444782f923f24a6c85747bb8f7602dc7aa4f7386a62e027aac413158a3d547b7834d06a62ddc7278b809edf0d341a98b749eab332c8958ccd1c9e339e1a78b5e999b0d3c5aa4ccb979e0d3c5a94ac5958a312e1a6835317052b165b0834f17b92abe005800126451eee3dd8ac5155e312c05b84130016000405682a5043a3354660912d103a20cc2f7834d073e0e9c44d84a9192d2abe55786e7016e104c0058001015a0a9410e92c70dce4bd46914aaf8dce02dc209800b000202b41528aaf043a0d349638cba98970d346654ac58f76)) (q (ReplayFast.packedGroup 6 0x42fc9e644158cfe399a110c22105230db438392a902da3fea122cb4b17ae2f3457586eb044a4b1a110c22106a62dcc5be86eb25ca08ae18792c684432d2c4888bd717b24d8c5e68bcf097a15c447492c70e22105420b828d04560884148887310f221c440d884b0ea2203c29f8ac10d5213f43308493048950169cf8ed5031645d4a02940f86a62dcc5be8b630dd612f42e38f86a80b062c8ba8bd726c62f342e384bd0e224fa6439886905f246ca76ac0011da94f461b6870722ea232c39d8185262f1a0c2d051b3831646ca819d033260d4bbe3279036a5cb1c544398807251a139c25f93d0a5c71be417d86c68bdf20fc3dc901887530ea42f7528997420d4c6115285a62e216a7fdc3031ff6256a38cc2e10e324c1a8fec6f1098a15f495c872ca2bf365ca0285a0879f02a41e74ccda3fa3332404c561031610944044001800247f48af5241869a327a8afc00119993efe1138fbea2b74a2439650f9906e4c1a84fcf1706a6349a78bcf1716c13abe2b6908c9a334a2c8c6928499f33abc5604bc3866e1c6a476c17f213d000629180008513171c3538289052223b45604b6d86a62f72000cbc302fe15b4846800119f234645b69081869a4d4a7ebc34f173d2db61a78fd727f22db41a68b509a333464801d41317b1346668c908116e62dd48018b7ca10334647a1835326ae39a4801c6f1222a19745564f4386a62f3a5b6c6f1222a20844478ddf22021ca41ac865d21022db25e1cbc327fd3a5e66b834d186d2f0e00086df1d2e4fa4000859f19f22f0c2b6908d1e860d641a282f9069a34641a98b6316e62dfc5ba8b7d0de6400a7a1d3e90002167c67c8bc30ada42341a68f429faf15cc8af4f43a8262a0468c85c70cba1cbc444888b10962b04136834905f20d4c5b18b7316ea1bcc262884497871b7c5e18e9786061c0429692e497874d542b6908d1e860d641a2834705f20c2414182bf05963f5c21e8e9706ba2f0a7ebcfd7179e2f5c5d98bd9179a400e2e393c1098a4bba7a1d3550ada42347348f43069e3a5a7ebc6f10de62eda74bc5c716a62d245ae8b510de63a5c6ef4f438b8e2f3c5d98bd9179a1bcc84e8e978cba1314444884b10d23d0c5604d198ae649025e1cbc30cba0b747eb4cf9a7d22b12560c5c70c55218e66b834f174d20b68ad865b187d00062b0818b0dbe000437f91651b9e13542b791ef07a610940da8809a82e4cc20dad2e31fdd00062b0818b27d2502c36986db069216f4000920d24f20cdc199816702ca06aa000c18b27d2502c36d8fef099e158474b834506b20d241368023097614d487b85570826000487c8421105a12e499981ab0252218c0da85610316155c094841323f2213440484e71582503a0dad003036a139c40588051092409c68c8c4a836b33e40da8cf490c741645408862a82f04f405481aea82b2d849428b50a81f300c5fe81b517f5502e0c591ef2462108490685a6a8070d3466953e9a1ee14d49f49403069a0d4c296940aa81b0e9c8885403a8060d3ca07852d169d500e296940ca7d31b7c81b856d0316500c8d986db27d247bc9188347012210fc2b7859906de06b41e981f101b5504e1a98b7ea8172df4a058b70a8234c7c354540f96b62d4c5a684bf1e3e2d5a9b5c48f26d5502e5ba8b6f28162de29f4c30906764fa2a06cbc917ae2f3c5e98bcb28170e9c25f8e38a813172437b865b280f090c3025405a112120c6cb51b38ada500c0148fef06920d1401182c906e246caa01c5970842155a749c47b0b41127624e8e92a80300c426f53cda79a4b129ffd0f721253b361a68ecc991f2f9c1a68c8ea7fb4fdc9fd5093a1263b345e953fb9fca2f229fcc34d16a54fde1a693cea7eb2a045eb53f39ede332a005cac100154fc65408e68a7df0d3466553ed954a2f2a849c34f21254b967f78349005a00c426f92e4a7d72e641a78cbaa7d342241658282a7cf0b3c9ac42338bea017411953e5891e227a900c6eb240142fe1cf90bea7c70b8444f486590ca16ba4ddc65913754f8616e82db162126de4158889136d4f7e16e82db16294f765cf834f197d4f4e353885d27a6216a9edc2db0d4d4f6626b86dca7af197491c53d5873e113a9e9c84b204e497a921d24320cd4f46656834f17254f3e1a78b4ca137426c88853cd903a202488849b78de215dc4db53cb8aee4952432c83110c92b6e1708adaa793015c0d753c7877e17d29e2c325068549e61a4927906894f0e413885aa78319743798728a77f0ddc83e53bd8ac2486a9ddc26d0c554ee643c88470c094ede243856f0b5d46260bf9188a76b0bfc17e9173a2e604ca9d9c68309461ac29d3c709274d4ec61678254a75f056c954426f8f7e09ba9d6c20b255d1f9e3a187e7075922ee1f088ba9e8709b47a153ab8c9a39029d4c64d0bf94e9e1f0861aa16f1bb485b91109df3056c77c53a58cba1a92953c6e10ba24a9a97cc4bf25f14e8e2c98dcea7430ecc2fd503994ea40e29cfcac127294e762b68653003a02a41e292bca7370b6c91c539986120d0a14ec6f305394e5e3748c3ea72b2d3c1a78bcaa41b0324906539388f6169a489c9131231007e046801f268d4e469988342a71b0f9430c4913869a25aa014c08d00523fba47ac8f5069e244a9c3c1031f954576000915c99071b9c37686e91905352e88a85711a954de623d847d1cc5) (q (ReplayFast.packedGroup 6 0x43e1448b6c80173bac7348f55001628dc000834d032a0d3c2e388f311ee2d4c25f8e391c8a0eac1d2851916a21bac38892c710e6201c43484e70402043c8b94b678106339c1488b669eab39a47758f5527ea3fbc5a5829127993fbe0008353179e12fc78f853117913d565e58ca516e208a47fd4eeb9cd2062c8d9834506b23bac7a7d08120053bae7a78eeb146d3d3e9fa8eeb9e1e2b1220bccc3197a32fc32e902b214e0d64439841706853b4e25f84bd195939a673490389d770c0c36d80010ace062c91885590b1202448834e698a660002722cf1f1699349e2c3923099df196c7a74ad7906e39121d4c3a9222103fe7758b4e8047193c000818b01fe008c7f740ff8ace062c07f8345069241e42c2858925692a06378857d098a4ae4394418586e206141a24a75895a1d5c2c680db01464d02422c36f0d0a1cea3abc567242e1ce2041c4bf010512be25f84c519dd09161b792ad06850886257849f01b500069ff8ccd00022a040008e68822b1b9c8ab8ad68003091428b8115048a1d5c00083030442211453a8f6f21fa15cc1a693cd1a4d29d61a98845822a09143ab8001060606544228ed3169d211608a82450eae088400082f914ea171c56286e70ae63d041a78bd9179612fc4229315103a0e7c1d38f5517911d5e28b92e4848b42fc00085c7022a0c0c88f8245217e000408a83030eae3aec5a94757848a42fc000811506061d5c53a4245848a42fc00085c7022a0c0c88fcf6f06a63c5a122c221217e00042e3811506060be40ca9355272a2b147a093531da615b49b18a75069e12fc5e688450d8e4c5440e8817048942fe08a92e50db6062c2b08559027e15ac27a843b035d1a5e38486dd0bb61a5a747c3591d1e14fa84cc18b06893d562b6915c951715f40124115822a33320dac3b109e904560da8a81022906d608a8001036a171c373915710270d341a98ad2836b2a2c28b8115036a00042e383531e2e2b148ba817f2402204a78bc813098a339c1a68b6290270d345b942898cba0a223ccc4bf004b21cc438881b204e009429f441784da212c56041159cd2045428b81b500022a2c3738573082e0d3c5a7888506b20d140bf90be882f15cc7a08bd90ada499c180cbcb097e20dc403881b266a1394122d3d1179104560da8001082e04548ba824502fe48045a841158626171c29c9355158a1b9c9ab8f17098a06548fe910102fe22244458fef10d2204c0fd811509fa0c043cc92b6848b0d3c1224417836a000420b87571d753c5e1ac83451def05fc9004ebb8ad62d445a485712046480443d817f106242642d847578dc64d8c1a78bcd0ae24bbc5ec87d90a562f2220bc1b50a7200040ca822115164e549aa8f551e824d4c2b6864f1da6104c9b1834f179a105c3ab817f223d3a8675085ea9d4f0abc07890c88d872e1c5b48b93097a339a21fcebb220106d60da843f27e6062c6e78561068a3fbc2ca859106d2008c75341b5836a1b0c7b7800103160d141ac83530dce0d3477b8b72836b06d4361cf170d85346698d88708d874fa46658725031615841a283590d862d445a7928b231a5052361c18b068a0d642b0834f26ae34645e5443f8d861c94906843f1de23dba21fd20d0d861c9421f8f6ea41b1b0c392920d19963bc60c58ef11b9d48363618725199610fe0c5856128160d1493c86cd241a07342ab81ad087e1c8a361ca8b280a503c3618f6ea81f50140daca8b036a3dbaa02ca8b27d2332c361c6c303164e8c77853e995163c5e0da8cca9983330460f41b5831606d2778c59524f106d61a286e3099e1b0ca0587350369349e5b88b671de2377a545c00104422a2c6938f171ff5349e1a98d271ff54f461cf915d8c9e12a48ae844f0ade4efe209853ca75f32ac1a78b90a5cb15840c582210db60c0ca0592310ab245942ca9107a77e034440450958c9e1162476c57325f2441c84e4221844243dc84a90f704420d3c4764f87869a2ef2476c35317a5088611093a3032a4e7c00088ed27a21c147c3834d275e4f327c3cb5316b612fc7c392e516913e1e2e386ed204621cc43482f9068a0d0c0bf826d1f0d4f461b68ed3069a4f365be8b7516c6171c25f8ce69da72d4c5ad88f711e62d2425f85c70dda408c439880710d2444427382fd05fe0e941d5917291db4e7c00082211da60d3c1a993a31e8612fc3828bd711da4b968ba912902fe09b47c38ef291db2f5c9d18f43097e1c145d986ed0b8e1c449638873051a21a44768f869da70d3c76944158c9e1052769c35300020db45d986ed17ae4b1c1128aea94eb0d3c7a14001800229d41a780011da529d653a8b5ea55319fc99e86b3232e1ac28ffc819258944563f287649d4320ec75050bfa3fe4b12144c28910ba20dc4259307051a2b02831c34f27d940ce1a98bca9ff740cc38b4f879036212c29f8ac11a9715bc32c874087a30aac1e84ce78dda3e1a474c26d0cb218aa110cccd04420d349cf822111d2339c6a591751dab05fc38b887310364d5c88a8cca9a974d8c673834f16a62d245a890230ae24b94439887b0252206c41891150b6215b48c44ce7869a39a40c5917526c6171c1a78b4916a2408c25e93e891d308840008a7519cd0886a02939f1daa000411093d1281e2d2c9b18bcd179e23a4209856d25de193c367841702fe418c19c8aeb044a37b220bc5711a96) (ReplayFast.packedGroup 6 0x25844ce83d30df61bfc4d0857712ed1c3645e870d0ade1b4c4d7896112fa15c4491c96b123f14844bb48bd869a1c342b789610da6246445e894d0e0a247c2b88923135f48c445948bd92c215dc454c521123d1c364b086e50da2034c067871510e621c440d90270e1a13dc45e870b0e0e169c454898f13423eac92a814f1326266432c86450c76104c80d842912f922a6383834d0dca1c5443d883127b21b54369894d115222141ac9231068a3bdc49148bd935e22f456644c98216132427e48bd92c21b9438a887b10621c344398807136222f4295891a917b1c3c0358069251a22f42d849b1869a26be38689610dca25ac4d7852b12e126be387871510e6201c0358069251a441445ec12911791c36475870d134f14844b5470d8e1a23ac38286e50e2a21c48138009134e14844ac49a79bbe14844d748bd83be3f72386c6e512c21c5443d883100121b4436980d3019e1c2c386870713ae272c4bb85a7134e053c331866d27b219644e889cd117a14ac3229231136218ec5d689c493af1c3438389d6a847104c31d47dd8226042c27343658fba0d92a10c4bd09f5346644283171a32397a79cc06b062e3ce2744c7f11d11507e4d38577135d283e507857713a926b629089ac8f3315cc3cc541d89aa164c288541b8d4e4aee95d8712a83301b403586d90da20cca001c4f90005505e1818990a82b2b0410e931b84da0a82929d0a724c621ca680c5c51112222c446883710721d44680520f9f8e09ec6d443d18cc61ba499285c90c5648dc91c84670c0a080c1e84fc78c96483a1e8c0f107a10ef61de93289dcf193c7e343cd8c2241a201fc03f07993aee322931a9c8702b475d46c38ac21b0a710c6571dcd038e32992528083038c0204d298c92390a3d7c0e11c41160e2ad85828e9b19546944721857a1eba103c063040d114e031874c88a3114c3908450a3af06dc8f547f187ee00f403a40038fe20fd482e8853001e000c8eb5413809e428aa07ca7500014fa62ad93e8a817176c1f254058df61ce41688d96a7ff20dc2f853f98e061a4c39d410f821e316a9fad2a9217948563419214a59b0b1496653e98b0e17029ecc1e30b613b5e76b86b0a7ab15cc84e53d18116024422b519d811a02442ac50fda10243f2194c3290db9007e046808f0192032c8ce801ea79b17541da85f48c1f183c36e50078e16186a694c5d7045e17da687d0071a1e34a29cbc56d24354e561a68bb8a71b00cc0c49346a6e70c0c7f453538e1a4f629a0c67d242e1ad293ec67d0c79160e2c1927ca66f0ed426884f4a63719dc31e44d98e121362979c08d011e0d228fec09123f94b962d284ef2573076c1a252b788ea169a956c0bf01960bb2945c4d5266d499e479938ca2cf459c2ab423381b208ca90bc2bf058a18f286cc34d26e542fe2e985f7241a42fa71ec0d521b108ce06382ec8087010c71e420d8db20834119520d80ba17d28fec38d006547ae085814aa367457419c518d992e45ce1a68bee865f0cbc8aec16d0669447e1668256a20f4e4c2ac4e6d85a21a7a4f5c9eb1cd933ce8e093610d6d2b361a68918895f12bc5668cf2830f061c2aa50138e16420436e4b0f961e0d345764c99807201d25f8cbf1069a3262806c28515893f668068fd9202543f638684d8a17f174c32091210bed42061829080a16b0314063869ea1030c1c01950799cb213e475b5069859e095a4a1c9431859343e2bb8d0e9a13139488884bd1a11418e7528fc504c63e92801caff069a2c827f7c56f029d3fa638690b49fcb02b49884f55a4b614da7a1c2e115e93c5e2b3917a823b046c08e86dc9dd7073c2d341ed83e207b275dc56d23a52f0e3808bc29cd30d344d04e5b848641a2722c3d51fd1351659982431a89339e3708a7499871c4c853939698430d345814b1f869a2c7a5c5c34d19152db639986dc96cf330c1a68c20969f1b84325903693531b844d44a758ace1c8a144c28924f528de1bc902a92034fe45ba48f991f2413a47ec45511f347ac20f905691eb10cc39148f38e12185a3abc34d1fc9002e00585270001105e13684168d87062c2ac4417882618ba180c0c501860dda08ac6e325dd00a61c583e88047171c314400ba7e24e7c005830305f239a40148115069a171c1a78b53169212fc011411580161b6c08a800080534e7c005830305f21b6c7348001005204566938eba805323d47a184bf06a6171c5d980238dda396a005d3f10052002c73481150602105c000802327f2159c2568ac50dce1c5432784bf10e60094403856f22223eec9ea4417869e0c060058115004600041808b75097e14c478f8b6e860339a4005802900463d0c0008567158a1b9c38a8353060221ca08ac5c7005239a49f6834f172204545a7429185860dda014c00b1cd21d5c01493f0821f0d345e04029852206148d980290002171c47986c3097e0d3c20b8ce71e2e23e40874417882e0002361c5c700020d3c5a98901021e1b0a479c291236623cc47ad3cd169523ce0c291b3005200041a9841791ea105a3abcb8b2366002c7348185005200042e39063170e23f45a7810f16cd105e977864f0d92211453a420186da42f2087c58b0e0a1d5a005cf4f1dd6002c734810f146e0d3c1a6820085134a6c560420196c23c3c1bc93d6821f105c9f684bf27ea043c5a58b830dce429c963830f25e5)))) (q (q (ReplayFast.packedGroup 6 0x3cc36586c91c5e36ac6e086ad10aa47048bf81590c2e3754108831323ca05dc6f5547da8fa0fdca42cd9128ff05ec70c547d87de51f4079947f2907388ca40c057286d51fe243944aa8fb194424386b107de1c7c36782eb1c4651f422a82a50c721e0c23e913d24063eeaa3ec71f0dc21b8c02e845528f70e341e44a0f8dfa19dc507400f801e0f5aa3ccf911f4a09847525477919e084475d400388c2000aa3ac34903a60d0a9bdcf2f26f63d9aa39c21d07f151c62d2916701b551be5758a09163151b690185a6a5074a0c8884877822221da758c3f507e23ac2a31c0fd00a3014403f4239879200c411c54258c8a469433c94251cc61ac42b785b707a52e1633f9462899b13345c2530d8ca24c32a35c0cb017e022c04782f5054551a6048808f230d2eb636b86d31759519e3299466a8cb12a4a3254678ad20f049e851998116023c8cc54658122022c1dc8450a8c71b845c7864d0d621acc22091a29ccf193c7335167819a0324048808d22cd5186493834d1301464e3259192a8bf1b5436c86149d8b465431f49bf937e3b1255bc08f011a0db455b519b811e02348cd44f389e60f22a08c7030bb25042782c6531e095176328917a9d6715a41e08eb301c5516e14b82c30692074c06d54598cae40da938c45908aa0e7c2099270a8af04fc94b5455a8a609dc9c85453806606449a34585884216142a95451811e02448c54ee58caa0f1c772544f8bae08bc07152738dc249caa25cd91289638baa26c47d22f1446688c884ea8870fd41fb94431c4d512e1fa8e26a89303ac0748e08a27344e430b5181867238625d0cbcd06a229125aacaf5184608945aa4b3180ba46041e44add95ba2cc45d05447853608d2a22c6e1009e08dc10582350e3a03cc82082a2a1a343442f454439c460174a1b544183fa092e156824a817706ec05d543f814a0a9aa1ed14100f150ee07587f0a4fb1b2c38e927ca873166c8de51658e3e1b8436586e30e3a023c00b802b011602448b2864107924af2a1bc6e10dc621baa1ac0d70e3a11d482a54338d9e4bcaa18c40701e550be2e286e922ad50b638f86cd019a46742d0542b8e160cd2a14c5d90c79501e37b9406a84b191433c94250d61509e32680f5284b46cc359541f9cd2233c35954159f4a3cec18b8fda93ab1764343863c8c3f0284153454b85a627521cbc6e3072d0e661cc854b08590cb636e861f21760cb2a08c6870c290cb6166832d04a94e6e166832526b14b4e32a85f6a1fb43f401952cd89064b32960c6871cc54aeea0885f0a5731c142ce873ca407075495c51e38e061a1c30b4a0ba3c6282c73f51e3a3c6098c1308f88a3c73e141328fa09cab018403180671ca90b8e7ee826505c538d63718e34a367398c8cb90888ce715cc33951178dd615c4837507fa5824cd27a5d067097a41fa529ca5306913b76325827b068e0d0c36c8123047e190275dc5d91d753b3e76e8f4b1d9d43d632985fca1df15ac27a50c9895a445a825c67723b93d3638f81aa9dbb0684767474588da1d1276dc0df00ed1dee0dc80ef0ef53766221869909061cf26cdc47307d536666cd8dd9034236626cdc19d032e366a768ced1033a065c76e4ed19da206847a64ec59db63b12785cf0903323c4276dcf1303323c2a767cedb032e3b3a7a5c19d1e952b9659b8aff04522b925a4c223044a30d24fcd2bb0d51252e4a58bbd04462daa4a5c227044a2d22486c9f9121a08a44a54fdd80763f723e3c03b00e9158e2b191c485c71f1c1714fdd84ca01ca15cc2b90ee10ffe1ff86949f5700dc03a4aab8caa17d2163ca5d1436090c555421184220b1c12a4fa3820a101c03f4f6b8cc63aa479cc2e110c13cce1629131207d3bde23784630b5d23be32388ee863f018c032831e9d4f10a48f74e898ab6161c2aa4e69859e096a68cc5710b612eb633f86148473017411c45db8bb60f8c30d4acd8cba2b5c9834a0f8bb2185a468c8d10cf618ea501c461038e3a9a4ffc8471119279675490f5251d0f4632e86e70b92429c815814f273621cc43c81c71096211c3a8860300ce0f424ebc0f108c243224eac5c710762124a0a85ea93a34b4c31449cd80ba47f24e5c06b268e047c01949c58c023faa44ec2ad113913ae41b88070be20c3c27549b184fe09cc00049ad8392023408190ee92cf0e1c0248012929b11941c483d6923738148f18856923318e473248ef8ba618f2475c6790d6522f633c863c912f03a403b470d92c2034c06785a7135a23ac386894d1cbe21c481391010aee053c15e8919112e21ec418880f10e6201c375806d00d2017c295891b097a4a3483391050b5e13f427d84c9036e03bc22f877508a61d7468c8e888e1b1c344d688eb117a25847348e5f10e2409c387806d22020d6419c8303236521ae0738857007221aa45ec0d3019e169c477896712c2397c43890271cd201b42bb88bd220123be036806b11dd26be2ec8fc6935b258400489ad135e0f4a4d6c947069a2672477c30306650bde0c582f6917b3ce47d1470d8e1a22f447783d3069a251a4b1c6d50da6062c901923091df1c344b088ef12c61bec37f89b092c726b44ea48ef938a1c344b084f7141e1c1c38189ff0da60ce44b189610ae227942b7806f11de48c4501904b1ed523be036806b09f223bc79949c592c213dc37d89b1801226be29a941e917b) (ReplayFast.packedGroup 6 0x35d46c48e551af635fc6b98045010e042c42b87870e8e0e141c48d870876362a0c1c06d064a1e9c2078d8282e307fc15a4159a07600747d1414b8dc24552059c021016635f40bd8df881670084059814b02ab05b46c1414b82d602ce14280b3029605540bd8dc923ca05cc0bd8db482ab05ec6d0414b8166008436486cf050a1e0c6ba8d71066647940ba8d72824f100c22c40b381661b3c365829b052e086c0108651024e1ac4a188d90824f194401080030d5a3644037808b0e3e012c079840300660e4c22740b3852e008409386ad029636447018dd51c5e389c0b88087056606dc077845f016637020a5c6c90d9e0ccc05a4127804219443588d91095203ca059c10b08a500860a580e71c321b7c19c8159064e0c941898127052e008400180b30f8e1d643c290e302aa09848658e0282ab1b8c6e2885721ca36c46ed81a70211052e70c86df0672056419281550626049c14b8021007637946f182612196438c3ac814a82b305546f581590dbe386419c816d02ea05541898127052e008401d8dc71b66379424b885682b3039c70e802103fe00ec14282b50f7e1d74203415582f238620a8c58d2379052e0598078824f02cc093414996320d3457b402181660084093cdab050a045e06f92f68213014c0a2407180b60512010c29b1be9004e37082eb0ca244ec89e808b25fd000e001817500e1000e0098021004e000c89d810901d6128470a410980e2045c6e480130dc223246f680030042009c89d816f1bce116c084802f00321b7c37182e90d42055470a89670792383c20583f70eb21d8c3c2880310a6126c27b85ab0a6d000e06b8071022e372408c8ddd0dc223246f680130042009c016871f0d9a0ba409381db1c76385c2aa8de701ce000c707840b02921d640fe87851bf24394189910a8007039c01780190dc21b8c1e48401095238440018e148293004c010802705d200b403881170dc223246f681191bba049c71d8de701ce37240de808500760184084802f08161d643af87850e8605243ca814b070e066470884f71c2636841f69061052e3aea0a4c1bd20ba1e5c3d0814b2372060a093cdc90d921b3c1988e0d04aa37e413081fd0f5901c600980710dc2232408486cf0dbe1b340ec81b302a2049c0e4817d06720c4c0ac8daf1b86378401c8149092f039c82e875f080f02cc03a415985d200b40ec86cf0d9a054409381d30d921b7c0098071039205f419c833504ae17fc18981d5021200ec0ac86ad0166101c3ac87c701ce37aa203c1b30f0a1fec0a48dd71b961c846e94159805a076436786cd02a2049c0e986c90dbe004c03881c902fa0ce419a831303aa06cc084871f0dc6194420385c1079a3d541f7815900ea4ba46e843cd879a1ac20acc1d90d9e1b340a881270026075435083ef02b1076600986e1119200b417481d902a6059c0b6811f04aa379c7a68ddd1bda36d46fc819704c20c3c50941d98dc2232400982e90042009c89d8155080e116c01780190d4207646f98daf00721e3c22d86e10dc60f246f783f7092e1fc20ecc6cd00260ba4010802722760554203845b0d921b7c37182eb0ca21a8401d84a512ce02cc0ec86b100ea12043b18511100644d429b4967802600ec22d86a10f1f0fbc03a84978ec6200c24b44a5802604241748021004e44ec0aa840705d619446e884a50eb21e143c78e250f2a0764716478f89021ac2252c013081702cc3e3440781d6039c6f481791c29055601080270d921b7c37186cd10aa453425184a502aa14da009c2eb0032364403f8021004e0ba432880130d62101c34080db02a206cc2ff83ef021238bc05a8dd5062605243c787f508161844713845f07b20e142068e2288171b2436786cd28560ccc0e98171024d101e1748d91005a1b243678257016a054c0bd83328027006403f86e10042009c01686cb0d921b8c35684070816128c30a80db04ae06cc0a88e230dc223240848df50d961b2430a8049016a38cc6ea8e271bfe0c4c0318149070a07f4300905d126e004a04bc0971ae11e361a68be68f071b7c19c8d8282b31b844648783007605623c1c0eb00ea1d8c4018e3108c2125a0ecc021004e1b3c366905503b207540934159807236ba059d47d1c5e1e3471186cb02b21b243568615016a0fbc17586510f06128422284ad109e02cc047913d02ae0fbc36486cf0dbe1b8c3668335232e3d52059c6e10dc60a940598fbc909f4bac97382a48f4f1b3c36f86e30d9a14dc7aa9165232e49420acc1590f1a51f41f782e9050a388c7178d91016a50dca4086ad00c210bc00b80351b5638cc715885501be11a40d987a706d60af470e478da8fa0a143c680611c5e02d41898e1902da05d40bc8dd51b8237ac085885723ca41746d582970536380c6fa8435010e07fc4b38e2a904711cc287815707ca00ac42a478da8fa0fbc36586c90d9e19447178d91016a1ab4a2280f302b2185415292eb02f605ac19940b58dbe4602059c031003a391a04bc78d10461e1c3b380d7019201bc38f82e90ca20a14350845908ae025c42786ad24ea0e4c05980b501c2364c2ff866f1af218848a581c925b10566a3e83ef05d60ba43288285288a03cc03f804d054a005c00e8158813701fc00e917f09ee00d402680f30d921b3c0bd817706620cfc6da8d99290e1da404d8da0a90f1e248f58dc882b3)) (q (ReplayFast.packedGroup 6 0x21cc403881b24ca3cfc29e839f17d6104c253844e99c715943918ecf0ca6195c0058c308d37120c34d48238a2615bc4428359214e1c945eb843d1d860c0c289856f068a062c60d8823004a303425f8e92951b198c81545258cae407c5ad45138a26147460645139d0614946208bd719c6144c43c8751151a1aa279ed3e315f5144e2898c450de21c52671c48719c53b3e52783570e46195c5ad4e9b8b8a501a289c5650a263a0e2998c428a273a0c2438e9b181a14648d888670a262fac1688bfd1ef21a447678f3d18713de649d893f268a36fa767c47d23aa306c888839f074e113c3298c309d371bac298852717d62ff43888873100e3cfc9198c309d073a0c4658bc09d073a0c32c86ed0a4a3a6c6204e838e72219c99d86d1181a30e485888790ff214c42938beb17fa405c1cf83a7254a30c272ac4770e4114962928f789c8f3c742a94a8d85c22bea47ec651151920562b28e828a4b12b429245b586e64d6a292ce550d621494621856f0cb216d42928c430ade161c2c5867f1836303461c84c51c8e21c440790a90a622faa2dac14f1889149628d8e550ade24ec49f8c0d0b6e14942978bfd17d616d49fa86b1188a196440a88051e7e419c618839f171d205637892928b6b30342928bfd097a14bc5f585b70ade30e437a83d52152204440a8807108e16d407a8f3f186116d661c85b50b6e395449d893f0cb23d546188ecf0d72161c2c7921501ee23f27aac5c50c053d3605288f89e63090c7d74ecf81ea120c76b4ec386a2293a749c51317f9395632893f09c8f429c622858b1cbe30326b7cb5b06ae00045274d6d9bc240741a1423980ba08e26b2c3c900ae413a6b0cd611aca19b46b54d618cba198c6b04d699ad235bc32d8d6c880711dc2014e2d995604c453b45958b2a0112712c3b927052b5e32e8ad72159385e320863b05961a72709d2850d4913ce02d84f29bf31b546f2c2111bc7096c16683429bc30b3412e4ddd903620ac0d185b09bb708745484dd78c9240da24bc647092d374e2c984d5248937462e186bb1e0e18f26e6c7a70dae3a9a6e5c235046e19448924dc7a2da461a6e2c5230671370e7c18f8b062e3cc20f4c1b703d11aae35587228af71b641838305077e4e0a244c4890af63e5a348c7030b1a1a4439c4db5877243d26d9c39507c910b622c855f085a11426d8c7030e7936be13290fa80a706b402981aa9b43018413182ad218d02fe05f80c903f136668a98e6d0685364e1ca83e89b1f19e48e74d4d9a1e35326c6cc8b069a2f8a338c6490ce1362e21491a69b1317843d34d858c9609ec1524d7f8ad242326bec6451b9a01748d44935926a3d947ce85ad1f3524d649a8d7904c23d9c2d68fb49af339e42d68ebe926b24d47d94d778cf21cea6bac71305c2443a0abc1570606450a6b9c677135d35c633e918e84770f0c11d47b38f664c1a692c657054d34362c588ca951f024403682cf151d2f9e253904c951734342bb8d2492cf075474948538cb61a92427c6550bf5208e2628a8a8fff49045fb47f183120d2414c81a88f7f0e7c2098e428f6348c4361920327251eb6325827b0c811e9e21491ac8f4b03049c38103139a11523c7c6490cae00023b1c6571fc91c8616892d08c27110c34e847d0c81183e211860d8c924772305c38b07c901de01e83f700ed0a1e15582868a1b084486182a4845b09840fe803b00ee08b43d2876085cb42ec12b4287850e0b92252c47d058a069a24dc45f07e244ba24bc5d30bf501e6082807888bb183430986dc88a7182c307440b8e16094430b440784c6225a03cc2c521fd001e3d890e30fea1d641ec800700f1100e35684b887db03a47ee43cd83aa4d721ccc5ff25d50ad622e83870835092616784810d3107661ca83e6837b1a8c3ff41a780d203f406d418783720abc3b8418388ee1cdc2db85a682e30924869807a82b30e44955407781d601da0aac47b0731044606d9215237a11d435a40b39d9e3b0a04dc50d0a0a1b7204bd02318fd012e2e28606808b15840c340218ada113a001c021000601146bc81790042360c022c17b000605dc6f340038006004e18980b48007077c01082850166012ca3f87831aea000c0be8d73064a479442b8d851ae21e1c14b829b21ce35fc0b88d7a80070084a3f804b1aea01146c68783016601b400186c90d9e0bac174865102ea0cc4009809b109e095c04b803108b60f9c29083ec813709441e640138d921b3c025802128fe1e0c0ba83311aea01146c680b300da000c1758d8908be025c059802128fe1e0c328884f008a01b40094097836e03bc371808b052e04240d38d7f032a35dc043811121ca114c3c482b70f3e364c0f490530b5a363a009c6b10d020dac009404b804205ac0aa40458166008436586c905d21ab4022804b0c2a096c0b5832b1b05012e287840502b2208c3c140458166077c01082e9008a012c04b8fa31b21025e36486cf00360954198817b1b21012e036847300261014175804b22a2417c04b814a809701b423980130366101401082eb05d2194414281830036095419280970096026c1524097880a00748bf84f7006a06cc0108d7502fa0534029805b012d060e7d18783064a360a022c6ad0166008436586c90d9e0bac17486510c2a4b9c42792eb04ae096c00d81fb008a0cc40c1853100fe3642022c17b02ea) (q (ReplayFast.packedGroup 6 0x22f606f8faa91270324a164037806e3b6a2edc7090bb5202623e89188ff3191445e401f8056007a3fac55d243d1fbe32391a88fcf1c14a1c47e18c8a412a3e5c06928251e7e23d92e48efb02444044207836e081a37fd3a31de11a6e8f392a8803f005c00f46958c8a4d02333c64d1a9119963108fba8b03416434a84548a0b11e493a90590a0a117493345258a9e259a289c0592145130e3698892876f128c326868107be35221adc6d10db2364a120c3b9089d0786166825a80eb144c613877d188601d460682410dd61c4443d88311a32306c0f08c411b7e44142b78fbb13e101d61ad81e1188201d46228705287209043be8c430a26309c49d893f0e2e35bc43d865110620dc42d9913b090e1ae21adc1e1188201d4622870504821df46218513184e42f439e8c390ade1ba488240758efa310c2898c270e4a01d41ad877d188609042898c272212429a1adc5730d3509062618beb0a26309c1db8bfd06b630c45eb81e3149e0784620877d188607941cf84a90481130e1db8bfd06b630c43be86ff18850ede5eb8513184e078c52781e118821b8c2b583b6887b16bc29e8487082600821adc513184e2f5c0f18a4f03c24e5c62042d786fe3d7a0f0c77d18860b5c1358f5d03c230e42898c270b66123c9048bea84d71df4621851306b6121c38b88731ade30c41358bfd24ca2a8c6df42d78efa310c5eb82d71e790d6e3be879f18850b5e5eb8513184e078c52781e118721df4621826b17fa123c5f59209186210f40f2ce770e2d07865eb8513184e130c0ef852503c20b5c0f2835a85af2f5c3be8c43216221e43a882d68a4b144c6138bd70efa310c1358bfd0986078c52790b110f620c443c8751108e1ba424686650a4a407c2d78b5b08d602b430186c11595130e3be8c430a26309c1358bfd216221ec41888730b66123c5f58667073e0ee49328c3087fb12f4565435b927224f405e87cb0eea1e043be8c430a26309c5eb826b17fa42c443d883110f21fe4439880706b62fac29b848f0b66078c2c084ed09ca0ff401c84c3026516063be8c430a26309c5eb826b17fa42c443c875117d6123c80f8b5b10f620c42d981e3149e21cc9978c310caa1ba43ec856f09ee21c481388070bfe0e7c94b80ad1c8604a45659275211e12ec92d85811c9a2f021adc77d1886144c613826b17fa42c443988070a4230341ad928d20ce15c4094839f18361f84333c513184e2f5c3be8c43216221ec41885b3090e0d3c8598b5a85af0b5c33386a68fc32f5c2898c2703be078c9be8a4e84d709ac28b8c0c84d71df462186eb1b7609ac527479f9e7a2f5a135c77d18861c4443d883110f21d442898c2717ae09ac80f85b316b6077ca2b426b8a26309c243848f04d62faa3cdc2d3090e1aa23bec5130dbe1d746df477b8aee4e123b8c651072d1d76a2c80008b9b1be41ea85c50486181a24dc5c50b9a1f9a1a0c1b7070a011c3cf879b0fde1e243a487710936215c12385cd0cce181200ac657068200549984743a212397a2cbc59723791bfe9978ef28d37306c6e78dbe8cdf1bf4738936d1c8210fe1678982887b144c243839f04810d6e5fe8c0d097a1bac2898c27127224f45eb8715220a21cc438887b03c607940f088070fa2203c418928d20ce13f427d84c90b5e011c1c2813308be1df43f587850e861dc424d8857048e0bf41ad43b78a2622846b740758ade311437380748733157c846426b876e090644d8d6e82af04a492e40758a2601d46138c45127224f41208c4102ae2fac1358c43087e397c0a7887110f619a4331866b101e20c42958bfd097a494c88285af09f61dec3fa849a84d7055c29a8bea82af0904620851300ea309c622848f0fb2310c0ab888f102e14b45fe415797ae310427b8c450a26309c9e5910118720d6421e86fd066e256c0ab82530b4e2bec063847505c20bd47e142418a2601d427b859f184e311449c893d0cde310c21f8e5f029e0e64439887110f60af45278807101e20c41208beb0a562ff425e9253220a4a342d78ef709fa06e4085804701de452405e42418a26309c6218e5f10f6311435093971862205c5fe84cf11ca0e7c2898c27127224f4120826a8cdf144c613853517862fac5e0852d17ae2ff4244d077102e223a1ccc513184e397c0a7887b0cb220c447e90910b5d01d66068523188601d43508c0d17ae144c6138c45127224f4853814f110a21ec15e8359087a20c42d885af1dee0c0c3bd8ef90fc20d0c1cc866e87c30c0c1a183aba5d63be2135d0a710f620c4442814f057a3e5c24485b1269e1dea03acc0d00ea30c41d58c431882311413592d7187109ae1d58c430e120f842e8936d04d618521f0cc410a26309c1f08f588757310462283ab1872495444788310a26309c28f90ab17d50eae37f85070ba24db48f0826b859e1a6a03acc0d15f601d428b8bfc8437094410d40758a26309c6208c4526d62fac749848d0926121c49c893d0a3e310c442814f214e35bc33586a310e621e443d880724ca1edc418839f074a0eac2d8889b0372293c3ba81a30eba139c03a84c304d209ac0fe90e09d27144c6138f970a3e310a289cdbf27e2144c62186df0ace4122741c2f910d1338e3318d0124a9208e19881d183a20d12289c513104631142c38c1b0b16303426286eb0ade1594671871d0dc61b845fe8c310e2a) (ReplayFast.packedGroup 6 0x39cc4bb86eb20f240d4a0d826511b5034e2e580d30cb6264c32c856f12d614844bb857112fa126e33886d72489034e4b5891f0bfe126c374871310f21d44439880701a6172e79e896081a71a8406880d30d3215bc2b8897d248a133c4b89067073e4b7c839449b8dd21c4c43c884710e6201c4b58009113201ac02f852112ee14ac4b8928d20ce011c7a4906709f21f7430185cb09353cf6298896a9247248c39284f712d614c438644dd8db61374797c28106913c9602d93c89467192c924924e944f28cc5138b56947328e41aa8b5c92bb1bac376895c912b15d475e889520113c5636c86d50db6186c9f3945e9d63104c80d45758aea3ac475b4ef7a5d6256a778c3b925493b86a0493c30d4d122e32f848b0d493b6e2eb82090bed3b3e1ba92b896ab1c1442291cf0d621acc39c837122992b761b68d7695672b745aa419d956606740cc8f1495673b1c0cb8ee0953b2a7454a857d15653b0e38e86b09cb73ddc7ad81971e4935069aa8d411829306e77781a11ee12fb61e486531c812f9e64a8a81869a2fb2474cbb105b23392459d35321f9216e32d8b428faf131464e47d58dba137626e84db00651cae32b8be68a37329c1a68bfe8a2b484c06c8d60867b209403885fa85670db489488e90e75027645689e7116609ec04e82b30db21b442e985d9249e51d419e8ef5234e19e428d873926f208fc89d88c907f10ace04e89e704f63f1c3fc868710b502764f38a3f04f648641598a3d06ba1bcc28a8fc70cb21cac44587d5013a51d417c87d71ae6293472d8a128faf279c13d85151f8e2a043258ef50fae184a04eca3f13ce14547e38a8124320acc51e86f306ba1964395888b0faa17e43d6827b115a22cc1bb80db06860d1c17c86cf06160c240c9842b28a61524509809d1cee396c3558ac90fae3bd2540c68b0cfa216e19e8ef48a2b0acc4f3827b0c961b642ec834328ea0cf41bb8ef505a20ba431f8e77086a1ad2159c9e704f6192c45688b30606075c1a1836905660fe46c280f701b617e42ec833d1dea35c428a863e8bf31eb423e8fc68567279c13d830306860d6490c885b1f8e0acc32c85f890b7279c13d81d70c9622b445985e10ba6176419e8ef510b618fc33d913b1cee294e02a823690b717642e989e704f60c0c1a18369249e075c32586350a3645ec2a48f728a372934748833d1dea279c13d864b115a22cc31f88ef1f8e292c36c94751bb614561fc842322750cf652689e704f6192c45688b30d420cf436c85d3068651d452585151d22146c32c86630c7e48641b78a91043a0fe46c280f70846036a28dce9113ce1ba4a0d8a9105a651ca28aca3f13ce09ec3508a4d067a1b641a183590ba6170c50982e10a2a1a9c42f885b1072409ca0392d5147a44a490c451593ce09eca3a8343249e192c45986590cc618fc90c937906de398c95f823f119202946c2433d947e279c3d68fc708fa1964526827b0c963bd445688b30a36292c28a86a710ba217c41b8875251e08741fc8d85242e40fc07b912901b628f41b8947521620d1c748818f067914564f387ad11660b4c73b83f900aa08745488e911d86145421593308faf28fc4f389af0d0e486432c87d7060628f473d888d0ea228fc60d86a68faf279c4d78687243219642ec827b06863b0c1ac85f9a0563a4228dc9e7147e09ec77a86e10ba635bc32c8a1305c21a9c42d851b204e1a1c90c8e7b147a0c0c0eb870b249e4a9c52990248a3728fc77a89e70bf2284c1708d6f08fa19642e980911166293428d842b0a2a3a44374941a8bf3361421d84968a3735bc2e986e104f608c41179331272200cc9279179024a2db228ac9e71d860be41a8834d056628f47e386590f5a09ec325833d068e0d64440851525821fe45268ef50dee284c12182e106361a9c3a887d68a2b0d441a68a47147a104c90c8e7b1112206c2fc8a49225a406c737851514890cf61a8834d148e0c2c209817f067a08fc6cb92191cf62a044448a45103648f428d8a489d870acc36f8fc70f5a09ec325924f068651d4168872306ee152437d90250db90ace36f87ad04f602dc380830303ae294c812924e84e3080c15982709d27192c2f082790c7939de13d9162938f023c4e3489d87ea227272ac0c301ae12e26a0cc2d0afa301a688cd111a81378e83993b7248936ee81190291cf536b6858920526dd364e0dd81c51e5d084e1098de2938b3fd44e28fa49ad3161c99d41bd88c606f2194d08106511dd639d92cd0e7901ce01c80e700e50aae04382ab0ee9358608284b897d735846b443bf8caa2fac3a683be9adf09ec4774d498daa1b6430b4d3b815a195c95e4d198e0e161c39e460d8852183243fc4c50ae221fa622c6ef0ae61cb2621d21724253106382838b06420f9a61cc6771ccd30c61dc87ee984f1a1c8ee484f843a213a5f5cbeb0be9306e1708a12981b2bbc5ff8f6b17f52ff6017801d02892fae91582310bf92f863a693c697af037c8c14bc1a04e4b525adc35515852bee669834d18650c862cd832095470d3403a4a4f99120d345f049679a1e34ea49fd33f20f924f60818e548ebb375c3ae418383b6060a49dc6f11b59133637184cc91a31914468469b8d3642f21adc6cb06b5100e082840292730a5c9a442498c220922252c091094906d62b481b48b0b156c2c249198c9e432247ec5d923c5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x324a004c871204e21cc425818b0ac2007c6ef856f246227a44f886db04da104c84c927923f207340298009154513ae37690a710e6206c1358c8b190e2f2425f82fb06a613ac4348b6f073e179c7d586be84d72a048538871204e39ec32c835d0dda393493d834d279e2fa44d7826a96cb162c5f84a3798ca162c63386e7189a0d3c5b28c61146e506a630c6590cc6197463089af18c53f9632791369fbb02b42b681ac92ef08744bb4fc38cba152a7d5c1291f4715b40cf4f978d121a2c06d4f8b8d124d7c23c91dc841f0a8c1078a529f0719e42c68e62928f363c4cc40d38ee21b8c2b580d28b1b16344a34f798cf21ac26eccdd90e752b0641a8841158125de1cf92c28b17162c4bb858b12e13dde34384c707ca50427afc0c520850ace38382b28b37166c06d4aed8b1e1cf256acad515d93d76181836d030a42648af458b8b164fec9fb858b8b1615ac37190488f371e6c44d4ad584522b527add291252d248e21489229eb336a41994f4d85420a947a4c0f705e928b6516835506ae2d32516ca4106a628b22f7c00113cd137611288e105b217ba004c00909b9271e00489c68fab00243ea4b5580122d52459c0091165144e00485128eeb00243ba43bf80120efa194c00906512f860048be0927b002449e4015801200526e3c0091b8d15ee004857a8d2f002434b4d71801235c20acc00902b1273600489cc80f3002403c472180121c82088c00902213cf6004945a9e5b0024a2a4f058012404a771c00928a53b2e004922a9d4f0024a384e9d801243b2740c009286939ce00491b29caf0024a134e5380124e4271dc0092429387e004938c83db00240f64ddd801247f2110c009044136a600490808efb00243be449d80121272693c009266133be0049346992f00247824c8d80124cca613c009227929fe00492b494c7002495f4a4f801238ea500c0092275275e00491f083eb00240fa49b58012452a4d6c00920a5269e0049196934b00248a649a18012415206dc00901b500ce0048032933b002481049998cf23f1c13d86d90da2469c1a485250e71264e328869a923f1c1c1b688cb136a4c5c39d47cf9096210a3abc567092249dc005458b923e1d5c4bb87cf0b16263e36f875c8f9f14cc2c5475792e2162c36f87570eb91e360c591748eaf162c36f856712d61e322c5c58b12ee25c42c5c56d0b161f3c9d1878f131e325c6468c8b097e2f240968756931f45cc2c587cf069a1e3c9d18be517c625049fb495f8d0e13a2433c70d1f8d162e00487cf23620dc41b7858b10ce323c4b5943304424d1423e868d0ec6002a3e7c97d0ada25f452787cf231a12f43c786eb0e22263c5e48c8d12be1d5a4c7c34d27ee257c5f247cf8f9e25f24c4c587248925f64b8897794c60d545e44971869a0d4452048f9992e0d4453f47cf8012323c4b586cd0e3a1b3c36492f3030a0914110897100161f3c0568d2711f125c6004822103e61f3c2c680db1f96028c8ec8455084e13ca4b5d0491bae002a4b0c6790b0e13f431a91610da61fe419f8e88835f002405692971136390c4d681ae92bf02b4565495d84da0b4c9914959844e257a4a3c009261212b4327858f22761ad433c8f4d2429067e0568e43035e104c8fa419b8ae2067c84790a1100a066c8ff419f833e377496249238c92309a48fcc87069a2f7a489c657015a0a922a5c7510a961a9a475c5070c311dde004815123f61dda473c4c90d620024383935b232e1ce246dc0090e064cec348873d0cb20b4496f9344915300b4a00489980123a9c0c892450852191419f8dc70c7e414c258809f1bf5220e13d8da90f590bde17b86c28fe71fcc19f8ea68fe7192421487a70c7e17648c247dda48a1b5c3bfc55f08521e9c19f85568c6b156c2c386d70da2154c31a84fc8ea71b74386c00922d9172e34389ae89fb161c39c44fb8abe220a264c64511d5130e343933a891b193c82640b981be239c3f980b925d10f4e0808e80853b1724677424193ae1a920d2d21b046904ce121829c81a749dc00040d18c9618f2067c653048103062ae926080d73d9473c82611ecd01a68718759080d00260358069001101be374806e80130024489406f8cb6506a02fc6591b75011e0568d248013002429a83388013011c02f80091401011e2958912801300240688947008e2584035c5311225011e02385ab00d3244c29089a50e19011e02380d11152244a023c06b00d2397c25e8873100e139c0949389097a397c439880709ce419c023812910f620c427b85ab01a2033c060806b00d2034c2d9806f28761d6c3bf817d03f2065470f81330216043476581a51e59034e4ae910480df01bc03580691ca613e474e406d8ea64a32004c06d00d600242619419016d03461a6805e80130f4c06880cf27160ddc00480d312b10f4e297851f27161c321a0c6ed2835079e2e293b881a701b4035941480bf25ac49189a100be26648f3898f0b96017c4cc896b00de01a40698ee31311034e46d89a712ee1bac2f285c51cae40d202fcf3d07a6269c069896b0a5625844ce89770dd61c4c438880f10f2211c43988071132017c4b884bd21724414833906f09fa13ec26481b701de12341a081a303cd0f4e069896b0a5e0f4a069c96b01a6172e29a899c81a7034c4c7892313421c0c2b7806f00da01ac034861926da186c32c89890b86) (ReplayFast.packedGroup 6 0x25ec2b686532436000405692570d8a12f418f8979191232dc245848f0d4a1aa433085b301da41ba4bdc195193625cc4b78c870ada486c4728ca6909f34ec0d8884f193e32bc25e86ed0e2221cc4039067073e2f442f782fb0caa173c9948cc6909f34ec37681b10e2221ec418884f0bde2a1c9119296909f1bb43888873100e04a409e81370bde2f849468f6d12f62f341cf8ecb109e2c7a5f0c65512ea3b2c5f04d3b9a761bb43888873109620dc66287c18b8e42b43e093069a771bb40d885ef0e2221cc4259105015a195c6508cb1097a495a66bcbcb251a2f32268c571087906c6295813f036213442b593370782030469d8ccc89a3134466241b18ad61b8c8b581b10dda1c4443d8831027e1344658800119ae15dc7ad41b18ad604fc0d89337078243760608d3b0bdd2396245848f0fb21a9435485b30af2198486e41b18dda1c4443d88310ad604fc2c584d1196200043b88cd3091e1f642d991170ade077c65d81b1018210ec3fa44d18dda15ac09f83dd073e239406084d11a76344286ccbcd06a62dca4efc35113bd270e4e18a6a959f43645678bb2a29741ac5d951498b8e089c7505143869a284a86dc5d1099941be2d9906f0376436a5cac2d9172944f65fb848f17bd44ee16d8b7287a7011c1e9891291b7161c46d5057a0ae3eea89bc3511425233e4678e690d6904ee0a1813b1d9508b6752822d1fe144d61218bd49bbb226c6ee8762a25f1bb43888873106e4c1c403912c917f0d5445f4a09941251bc1128b4aa25b089c1878b11251a2c4a3cdc79b008d3c3e1a8834d1479280e32e93d71e1e4a7450186a4a23729cc1aa8bd899b7123c429459da4be336a2cdc59d0b35443e1f98ea4a21343545e94315897a1bb418a5105a58e171c1ee90ff843a43f61cf8416a18f212c96385c707ba1f0610e839f0c0f105c00543158b92173c1ea8607062a1f0285fc35514cd25766d6895d00dd41f65e68bd5053a2f620c6c02703190f361b583cc92d715b44b5458d8b0e1632620cc410051338e3778ce29fc30fbca214c978a0a325a205c5dd08151236256848c86431c141904e53818e394a282c5d520f906d626881b487270e4c2824f3d80c2431a3d2c0a30f4936860748da0837b0ac40de4f2d81163cf243bc1bf10ed36be01d8dae8fe30c2c3f8418781da061a771d33f1dc50b8e07482e28e8b0aec3a249cba67e272a78fc647217d3a0699f8f2c9ca703347404dbba67e394a14ec6f5053934460059092959f0d4c5b144179226105c72146bd986e2ef46198dbb17a50e8e7f18feb07e23fc218cd07f0d7a3c7a17fd0a71f8621e2049c0ed260e42b4905804901260e8c18d831905fa0bfc03190e094c70dc41b78a628faf1f5c64d481390262b3a1cdcd111fc20e6a87dcf8718ad43d6604834d196143b69958bf89f470e7c7d150e9a11e49a48b792f8a1cf33141a68c22a1cb32c49468ca0a1a7197449d4dbb8cba36ea843c66d1b753b2632e924694db19746aa48d395920d5446942f785ee3b245364d498db61b549ac8d4898c7421c63150c986ba2ba2861c59d223542e618590aaa167063c85985570db6480a859c18f0ab142ae500829528e9063601780191ca633bc139818d01b53c563678f14a14719342548db50772389444390e90baa10b281fc371257131b63748c6c9a271b5c81f8eca95172a2c2b98d1294232b4c50883531425428635b90c30c310f7e1ef85a098db1bac3768c6c945b000451650918cae471a842c65123890a6e14d901689eb11140ba84f4a0ab444460e4a39947241541ab8a50a1030d5450a4ad386ae0d44569507d87664a92810d2eb204141e60528454a0e7015402c81b083db07b40d8506d8ba24db41c59226a0d31a0c3584abf86aa2afa821c3730d0a4d6a1dac3b5208541561a98a38a0a7170c92c4b1f8e2a21cc40387cd210a0c4257ecb1f15f9413632a8be0a097035406182f0a043408412b50438ba20f1c5b7503f827643ba814cb17069a2bd2811c25720d241b2810c2c1054129de53b834d187d29de53b835517b9407e57c8355143d405e22286b686631b641984fab878e3b2a106c6d904190cc63688330841b08342fb43338ae2351a198c3331f560cc2809c4b10942036a7d5cedb223d3d0606380d703f1392e2f1811c95db1c1c1ba8aec9a230d341cd4c958cb24d6a648c64511cf19e44734c8b88ea1ac2633c27b2645319650086b898c73444691459589aa1652630cfbf15e5169606180c70b492fc6512835516012fa637184cf0db92dbe371899d1e09128e25184b501b52a0632286770d6128de931888886d30da41b580da93e31c7435c49e996020d3459149a7934e1ac24b6c6190c2e11fca0549698542294c15146bf800638f234bc64f1c95179e373857320dd13ae7dd855289af076c06d436183ee1c820e8c1d106690d7e128900686830d3458c42f786a20d545e9426b895a011c3b1889b00ba51ea120c4d70d2d06be1ac8dd080a715b40d7400992fa00246478b65146e1bb41358c9512da25a45e4835316de014c1b0835f04820bdc649424186a6429c43c875110e620dc32e8f41245e09041a042f78c960e5a004cc8f16ca28dc2c584eb03161bb485388731096002464a8bc906a62dbc029835905ee0d1c209826d04f647e46494053a14e21c4813902b1d5249ec32c8c91135e)) (q (ReplayFast.packedGroup 6 0x3b415881a3116a22c483745638dc22d02249c56d24e50d962b69273063f017c18f86ed2212145c1b2431f80be147402f86ed0e2621cc4258837063e103424984a78b8e0f7487f93068927195c66289411975103626a86c30efa1bfa18fc517063e3282059c0b300be04ae28e85ee8167017c28e812b00be1bb428b9397138639bc388887310e2212c8138157016648641d28e4f097e19cc3cc86231d050e965e780bf86aa29a2059c70f272e145c3828b850fce40fc42288d30b920ce4088808d002e009c04588b7017e051405941118c9e280408890130d6a029432c93bb0545055e2af921a8257055c02f812b00be1bb488483659cde41fc290897c82af145c02f412b8dda145c28e812b0c9e1c4c4398157198a32ec4a08ca082af212c882412b8b2a4c348ea8a01008e0874376871310e620dc3e6880710964c1c5e990ed02ae04aa196c5c90cda501a0cfc6ed0e2621e4423819e863f2f2c7ef8b10862b3064579940918390b5e32a8e34836b4664500861f01b504ae328898d1542139c847821d09761b0465d85951b9e1b0c2c8841314024c6c317405f825607ac02f40938ace49ca02fc12b0126017c0da82d70dda1c4c43c88471dea0d44135ca4904de123c5209209149a502450941b580be06d4095809305ae17bc116c653045a2574387826b0a6d0bf65fb913d04dd09ae9048a8705fa2be2116cc29181e2ffc25e812c84572a0c54483d514f1017e0da870f0bde14dc09582d70456024c38782850e9a0ce4116826b171e2e1420484012432017c850426b8e1e0ce412c9137263a234a116c3ef0bca4eac7c893a904b21024206822d1f4908ae9cb812a836b149c16b812b0dda024c11581b504d50bf624393e284d70d444ef8ef504de123c2958a40836b0f042b4813f036a4372115c5cf025704ac049822b069a0bf2115c2d7025608ac18a86ed0e2621e43a88873100e34445fc893303e609ac61986bd252e25740948c2f211e236c60b426b8a6212b4135889b0ec6000c96743158256024c18a82d705fb39d4376871310e6212c2e383dd258e482c02486ed0e2621cc403887106a239bc45382fd14890c5609586ed01261c4c439880704560c5416b8c33184630245fc826f20ce3a546884315845604ac16b8c0917f2308c25e80010ca204b217ec4bd074a4a349da874a84571bb438990c710e506c609f81b08257149c2f7812b012608ac16b8c2318661bb42958009091e09ba16bc34d012508ae1a6822b1dea0d444ef8a1327c6123c295800884df0b5c4fc422b8dda066e963821d0e2621cc1ee839f0b8e212c20b412b8a4e066a049c12b03d6024a0cfc65f06aa213c5ec412f9da61f5a095c12f0126067c376871310e620dc88489e7025644bc3628bca82570a14376871310e6212c41b88710b8e482c1ee9307073e012418a822b147e2f344888bcb025615942538657097a0e94227874b08260bf48fc80230e920adc137422b8dda08aa18ac8070dda3222097c093033e279c32b8562812704bc0cf86ed0e2221cc43d880710620c54049832d063e28fc5e88bcd17922f2c5ec928d091e068c2d9432d8dc21bb438888790ea2211c18f8bd1179a2f245ec907d091e1f642e886a5222e3b242b78659179e2f743fa84cf0e0641641968740863f1bb438888710fa20bec18f871110f620c443c875112fa0d5445c8a67116a23945394093833e04bc18a800909261bb4388887b106221c43e888790ea2211c439884b106e2f445e6891512222f4c5ec848f0fb20a7424589f90d4a16cc764857901da198405e83650125124e376871110e21f4417d831f0e2221ec41888790ea2279c1aa88b906a60bdc32b8a67116a29cc8a4854b091e1f64245866113f216cc2bc90ce862b124c3a386ed0e2221c44078879108e21cc4038665179a2f245e59067062a0e7c5c78bd48ccb1bb417d864d0e22199443947478926173e2b4921a89271bb438888730336327c58f8bc917a641fc5e5419b8bde15a4842412f833e1bb40cd871310f2211c3a8812f0a5648243a38a3f17a22f345e58bd917aa12f41ab88531b5a01bca0485cf09260bf43de474785f639bc469835517c2173a32fca1514e65024537412f8dda1c4c43d883110e621e42958c9f0bde2c7c51f8bd1179a24544888bd317962f64097879d0256171c25e8657074a21a40d182fd0a961d0c2d987470cc2197c2bc84930ee5066e0cf819b0a561bb438888730c9a1c3c5328bcd17961e744bd839f13ce0be45c7874d1ada234c19c931d15d5299637682fb0ccb29944bd90be8337067c376864f095214ac3888873106e327c58f8a3f17a22f345e98bcb215a0e7c0cd81a3179e1d0c2af856f0cca113a58fcb1f21a9327e40391090b8e322666b82fb06aa21a47378be1897a299a58fc837061e4c1a532c35514c925ee40384bd20ce414c434484f95d650245ea46c5a66a2f220d8c1f3252d067e0cf81eb036107c610e879a8363067c0f98527036207c494b8d1083e31bb438988731096201c41b812921ca4a342e390ad260e43fc86c41b1833e149c65086ed0e2621cc41b9307100e44b45e5419f83621bb43888873100e206c69d884f0d8a327c657856d097a486c833928d073e04a4000856d252e067c44d8e4303e232e421084b88d8b213c69d86ed03621c4443d883110e21f4443c8751032a) (q (ReplayFast.packedGroup 6 0xe92558d3d50ce62a861ac8659241d2a2e325928095132aec1aa8c36950f37d46ff82611b210e8e44a817b07452a1604680910aad2a0e03a8227167529e629385ee8b3b337c2ce8ce494e71ea44e3424f849e4082536c659284529a6383830314cf0db49ad8e6b1bb12996383836d1dee44a252cce2d17b904ee36b813b21dd0c163318ac6823b047419e421b860a086a524c26d1b5929067cf825f1f6d28ee3238ce693db41545ff49c388ee454a4cbc997176926ce32a8e40932f0d5452c498996a60d5c52342c786aa0b1a4bdc67911dd25c621487ac92cf44645eb495d83aa036a4a0c7091d39093e975824f1e9924be97593c49223485c88e48e58c8a19dc67848db81422ac20aec70702b922ee44a84110b1522de45490ba9163280426443df8cfe0f7a456c5b704420dcc39e415d86ea057419a47a981864ce2138d0cb0f5209c2453d27526c218fa432cac1260d1a3e32887350e6e1dda346c68f0d1a036a30ac571033506d632881b487bf1c0c99d88bb0e7618540ed83de909f191497642c98ca20ba416482a3088e1ad2413c827150613145424827897e12f454947f98ff231bc37a8c808ff31bdc37c8d1a8feb191c76d8258842b096410882150ff11f5e0bc93e88fa30f5479847cd8c9a4ecc85147bd8442413a3ced0130d711dfe6ce84568efb501434c477384d6162a12eced11e163b1a088c25d1bc20442022c59900891d3e809844e8e831d04a34442b806610ac6e347478906385a3a0c6d7233918d62c3863513121dfc4f646c58c9240b20f7c1ef170207bc36246ff868651d41bb43fd86b60ff22d4c4830b5110ce8e585b70866154a332d2cb1b361ac2319ca9707aa2ad21cec5e1073915667a08fb8873b1c34319808f0739136e0c5856109b610ac2ac463781b24dd230fc61f22e233ea116c6db045918ce221870d0c6e18cc06586648c3f341c67f8d028c27187c30946c586a228ea35eceab1ff20fd47fe41ef86ae07ba314d1131a5d008e0118d530c5119962ef839d20b61a72330c4272359197e23d863e8c87196c5364555a20e155231ec6a719ed187e5458d350ae23472309ca8b1a8d045e08b8f028b9f343c6a689670ae234822e0c64d0bf516ce32483a48af3109c8c54311a01e0c4476043e387c63c52279c2c126b113667bf83f51ef5026e04d861a833326fc4f783f31da23b1c27981991e11090626c8241006513ce78883f31e25123601783c889170e9c92144719f263e9c1308eac87fb41641fe440d8ad2115a1fed2cb0c850e96309863c873b18f431f80910e19016e02d83c886cb1844965431f9f1a0fd47c74315852a4eb2188c3f520290bf67f88ea507ee3f8a135cea51fe20fd47f5422d8db20e720f9d29f2596398a0efc8271009068e32d874e83372194354414193664dc209cd4670782344a096c92f0e2504ae256858d0b8103061b68d1880db099479e40098012043c060806d0012017c0498ace82230b3c39d40c1801201b487d805f159e066c28e9301069a4d8a059d4671d66038c09c81411d9501b605980c10ca600242f7806d022204ac787834d176a10344a08bb882572ecc627835514ae10344a08c52822301b4329812b02223142095cf0f069a4e5c11641119766313c1aa84bd025a295a060c00901660f042b4805f0bde04fc721889b266e030423840b380121c5c439884b106e43ec2f785c7215a4c1c1cf821d082e017a036cc55069a2eea02fcf0f2295002602f800927e1017e02f80091b7d017e02f80091545017e00486ed00be337c0368517194a02cc0f9929700ea04a438982fb10e621e43e688070ea210341888cbd043a12fc925879a8167002402f8cdf00da145c6528cc90dda1c4443988790ea2195c0568acb0d8202cc2498cd0816720dc932819f0bd501b600486ed196a02cc66481f3252e04a409f871300da3292059c0090dda1c4432b80ad07fa3294004805f19be1bb4388887b106204fc29592971926077c89f405f80be1474004805f0a2e329432889970dda33243888873106e02b49cb8acb19a21b0425f8cbd0b2a47545009321008d017e3288009196a017c0f98ce70a6202b4256848d252e1d8c1c684f280bf194400486ed19921c44056877107fa3292004c05f0a3a17bc0958009022202cc0f586ed0e2621e44238351069a09ac77a412b8166017c0048517022210340f586ed0e2621cc1a6881b100e04ac0d18c1504df12fc847911103e304a47d141a38dda1c4c1a681a30cae21e4423894103e2482418a41f18cae2504137848f17c5068e32b8c2912823072095cbff12ba2fec90482fc8013068c09581110166017c376871310e620dc1a8834d14964cd42908008834704ac0f8805e8257017c059840d0dda0d340cd85170cae14740d14111825604449cb89e68223017c0959397022202ca0abc08f01160a92088c1f10dda1c4c439835110960d344568157148e42dc1cf8b8f11a617248438111243107c628b8e6e8257017c095805f016607c428b8e6f03e21bb41a8834d149641fc290897083e31bb41a6819b0a3a145c327840d03472fe46118941182d044638287e7207e2114088419f873e07c2059c05f0a3a17bc02f80b3063e145c1b281eb0dda39bc3898873100e270c88d8563074a423c0d1897d2412067a0d1c71310f620c443c8751091e122c4fc86a50b66) (ReplayFast.packedGroup 6 0x2d3c2bc46ab91921aac8d18caf10cd29ee13b8281001524ee13982a2893b195c24e8c9f1bb910ae0c8842a89af4a0c9ea43d997c60d5453d41f1897e397c439880710364a340f8906683cf15dc9c0893a8023445404a400d88ea135a003c6e903ce42c2002c46d0c02001c0068011000a50f41ec4dd9810e46825d2c5390b3d2d2611a8df515cb2b945d28b4920162d7a5d2cb3716922e923decdfb0f7a16921f1c02b07c6090224bc1eb06da45d4894878d03120f146ec828104ee00021e2c3c5092e4e726ecc6531d964e8470f48ef842223ba2bcc5d31c421b843ee827b1f8e1eb42bc8dbb1a4e51349279475158e40943f949838ba21bf4913898301b20b3c1f28e7083bb37645a781dc9d6700248958dac9d3f344c5b64b2d973e0b64596480184f62002699c231045e00ca26cc4d91cf1345e8a18a1495ab3f4c75b82631f5d097e156825f1d3d2826504946f17a6088c5bc49d193a22b52631cd3318e6090c59746298c52318c68b4eada6c247043584eab9d560dfc1bc8f749d573da41bd8fc89d2b0d545304e83a49e1b643d64e73995e08da735c6cf069139a632d854a96db1b843ee85d31ade09ec71085df1b76349c168924f28ea2f048128b6c9cbb2f141a68c5e9c6b0a5411a4e2d90e621c440d9027146132de1089266801f1e143f584f908d6003c3ca462998c618a247ac43111e92c9e0e681cf1b2d2b6606a80c305e926fe4df8ad916260b7459349bf937e44ec65b4de381b244c26f0c6ad1ce528d61218a34972b3e7475f82611f69123600c848c8203040417a49ef858642224dfc2e1172907860f08e69211106764f7819d07ea26fa6edd29f25961ce26e7c4770d390c1e183907a918b24b41aa88c4940f023c3138a06843709dc10d477d8efa398a0cec19d1ea206749788f0c992f4bac88f8342958315cc56045fb8e9a00cc1188c968baf19542eb822f0bf5371e36b8ee5133936a636f94589adb10a478f4d5b873e10f21adc6ef22b500a61ad80290be9354e2d7928724a935367d5813a9a7717d42fb805d116534d6027816b1eb134be809909487670ecc1e28da894cb198c6ad4201840229925a6c89b0ec60e7c2098fd093a3089c1128b4c8f7f2b5c3df89d09a43244c023839f057e484c44d4c61814a041a554cc611f7e08945a9456b8cda2aa494d8864828715ac0a18f2521dd33fe1d38cfe9a3b123c3bd4a37946e24ea67fc3d50dea419c7a5880b0ade211c67f873894cf0c0c6898a669a3712f437a931499bb15dc7a54581a0b2160422b4c3d99ba0d3461e4d19891e2b32689c30306da2642687c649248a10a43a34d0787620002681c799199533fe32c8f54941317945044c6584ee4e62456caed0e0e22b2395c6571d9e410c3f3901318c90eee05583bb0e5533ee464882499ef1b3c53a4cf1802e00ac1e493d099cf035406b869e99cb19e44278d770e72076c80945858aca46742c280da876319247fb83b113a9335e3878339002a38644b54c4f8ada313a1d8c6490762109c0104cb58792016c1e74caf8ada02a477e4c9f8ada02a477d4c9383120d223a3c7470c7509d62138032835b02b4324856d07a6244c0239297035a09d413c921302320bd4988935108b132260bc8175252d2fde324856d1e3a2fda627c13d0356313a641c4d51bc532061cf81e4895712ac7e541ab831204dc0d54c538c92108c23b802098a326743a9451397c2144a627c4c725660a04019413d827a0f3a5fbc4290d852f860188fce970b131427f49d5970a387a458c9d5042223f200ac009002a279c2e5805f1bb6234a02fc64904f6361405580a50bbe022c6938dbb28ea298c34684230c7d005600488b1002a017a55dc27b07f236142ef808b0156349c6dd86371575005690c86ed0e2621e43a889e7157209ec2ef8bc920561a9c1ac82d3132200541a34bc993ce196433189af11a52ac61aa834d14ad2a865d98351147922c600489e71542469413d81dd234e0dc421188b09543279c5e48be115620d344f38bc917c22a8455888b900121b8c2b48bf706b248644428573017d2fde13d85df241e26441a386ab00292ac672e871310e2409c90c800917ee02740048bcf15622eca5fbc009013a2f42550cbe11792279c0048d7319061c4c439887b10622fdc90c8c830e2621c4813834d001202fc7f385730ce62a844424bf79036201c7748009013a2f445e58bcf032e28fa5f0cbc900122e044f34bd781560f225e4c00913ce159413d88a124fa1b3c37f4bc184f61bfa5c2c2811b75126e2b7849a9703157c8b387dc9683195c2af842909f61b34365855323de19c40ea867d1ae2404c83c4a6d81560eec6944a318ce629b499347dd88521eb444186d70fb926264c483551462262258fca51183a2ffc6148197a11e4be40cb926895bb19c492286591fdd2b1e13d89af0d161bfa560c57715252aa69478bc1106902761a8809c913b19644d748998e0e2b723bbc70715da19e48d287768fe717647824777a0861ddc39c466195520d54611412b8aca04aa22fc26308bd0576183815c8437177410d45df8bbe19823bbc6510eed0cc62e8833083db470c0f647a58ada1e92013c02721711f7644c87f30fb9117e22f889c8ef71bc43bd4015811a005255dc0f71e59077613d8edd03b928961aa8a2495171b8c5454ab58c9609ec7e394751f2e)))) (q (q (ReplayFast.packedGroup 6 0x333457a82e100de506c4af80748bf7333429a8c2b21622a4443c821d0cae017c73480748b0f1bec533431f863e39f22c2c2350f1d156e37e86471f1621ba27ecf6b15e913ae1b69088898714d45f2449f85d224ea19ec11b0db2124c1e0833c886723a45a242dd85b60b745914361967a215c42d429d8a0a17ea110c6450cee283ca3b86b283ef260c72041cd844e20dc94741c98cc648e20b7c82d0d4d008e2c38023098605bc465800882df05bc2998e9082df05bc0118703260a1a4476d937c82df156c2c380231ad21a4c6d8930502de4fa40e681c90aad07360b793e9039a1b3447a41cd804635a434985871b624c1474481c983a60882011c63500464fa42c3855b102a127c0e486d30d9210ca0e4ced30d3213f2087cd910183389c1f98e2280470304011810f0392008c982868306c1043e4b085870ab6043c27e41c9804625842c3855b0e7a043e36984ea804707ac0e681f70b0e365c39f873d0da63a240e493050d1a00242ad8553151e46c495184130cb214c42c5802302f25052011cc3d021e3214637829d0f9e008a0e6c1f703d64c140e68721127a120429887d702ee1dca0e6c1cd06de13f436985848d3f002481c467d8cba079a2d4c15520ad165e90b8f488b1319444db45838422431415045558cda0cb44ff8e7a894b42ac359442ba41a17da0e8c30303a110962d491330d690a6606580cd0d3d027e06280c3013e34ba0d2cb0d16420d745a341558532157c0d2855f24360552210c94b15d22b441148b08842f427c59c8ba7044630da0c7cab303c628220aac155031e193c14c821713cd09f639182198d9e0d0a0c7c64f0abe10a43a08dcd1b12362c8d6863f0856063c36b867d1ae2404c2a9809f0f79085e0c58e6b281d05562cb842902aa153c7dd41558c9e0a642cb84290d8609f410c8217005a16f4210808f0abe3eec21281550d2e12b42c185891fca454c4e384a501ee42548f6861b200e1bf41bb816100120ce457294791b862c32212c64f0b32404c35887370689055614c85970852157c32784251f7605543618219042e16f421088810d723b5c46d93a72406155246dc219042e006c2af9203184e169c07b84cd17da4252440c2990b2e10a43278fbb0d8609f410b808f2406404a361c283255e36da2cbc64f0abe1c8c36686c313ce0a66327855f1102165c859921b0e464c340018299054e0a840528273138e404c35a42998b2e193c2af87230d9a1b0c90d930d0fba42cc440908d11b609cc14c8dfa91b7000c367930d0c9e0a8c1a180a5135a1ad4250836900123a422cbc8810c9e157c2a7842111b61c8c367800324060d141a48a7f014a12c42cb48db91021094210854f0122193c016801906163b8c901834914fe280405282a70abe486c46448818abe2a143ee8fbb0abe193c72345978c9e0a8c153909504ee27320e5c65103161584450917512c61b3c001859703964264531888111b61ad23dfc65d0ada195c3df49d1935e01d24d4c24312470ce47d241f19e9e07c42498ab8913f157c91981f0872f194c4d441f1957207c45fb8a3883e32f644918c0f072e2ffc60e834f16ba07c444f4923924614746144923924630ec858887b106221cc40d8807072e2f6451c89d118920d3c5ae8a51073e27b426a8d0f0d9613ea528c39717fe16ac5288c83163d27465ec839717fe30ec85888731036201c6e989ed073e0d3c56e8b5c92470e5c38b8873100e28e42ec8b3b073e27b426a892313a12cee51c839717fe1c5c439881b100e1c3c07f8add9572294613780ad1a52307251ccc330e2e21cc425883700ea171c98390ad043a0e7c55c84171e9d28ce25f8e2c93a32b74624495f8cb235ba1eec3dd00e9227e1a88a508567171c1594397872e30cc44f86e312d50e5e44f8653072d227e2b486e3209228e2437c5d10bea47b4337474fa0864d6c32783750e9d18161198e3d184d04b6374812d0c09215e59d8b3c8f8f029c151478fa83e3e12200c4010cdd149e2518a0124d910f62b08a32864f196c1708ee081ff0bbc11a80eb1e9e03fc1a98f8905ba0b6c57540ff81d63d3c8499039046a0bbc40980ff1f120b845488b7b169617bc2ec8e6116ee1c5c750887310f61b0440d93ff10620e7c66b8bf70f1e2dd421e8e2d0ade257c56240ffa12640e4293871710e64e7c997853127f903ae7a78a0901d60b8440940eb94120d3484980eb064e1474559903921263d3c44f848f0a422742075c7c720721bac3898873100e282484980eb0a5604a4946834d01fd1f1e81c8f4f21261bac4fc82ef13a23f14247833915660c4c293817502da05e40bd8f1b1e6e3da474c891b07ee0fd47768fcd1fa6015c437432795e208945a840eba0723d3c17782351f1203ac19c8fc481d727e41f78fc502f63c6c7e283131d3203ac3e383270eb23cdc3c2885702f23da2193c31306560c9c7d0930b1f913b6e0fa8ed38b0e13f4168873c9da3096c38193589d9700040f74b3b8cc6197459d49d9962a0d3457947c3818a0b1489c42e789061cdc736418785ce061c3e140ed81da451a3cac10b09f227643ca4ec982161e52763c29312cd144e97e85129d7f3b6c9d84e719b821c8a3dfc5c7015a49c424387be9cbf48446874dfba02637ea519c18b146534865fb8000993f17ac2f4821d1a411db644d839f0ed9219e1aa8a228af3) (ReplayFast.packedGroup 6 0xc0c66b4357850a09d41a9819f0042007c0008ed50287133c26d818b0f62050c693427599ae0d3c0108353033e0d5c1428a3f17ba2f2c85385ef17ee0c0c681402186a621fc34982850bde0d3c48b82850e2e21ec41888790ea21c3c66b870711320db489491750b1e0a040c480a9090e0ec40108c81273d02a63528d4b0b5d00862b6864900421164054827490ff0a144f3486f8c9e440a430c3511155216e047809101960334762420f841e0a82420d125054d20ee748882d802a0bda40bc8f1263a259213ac09104e920565908a2303c62cca3fcc86b1ba91f5e37083b30be622ca395cab720863b3c809860f0e5617ba1efc5d107bd1f3e63280008f7b0824529474f89ee2a742bb874e8f1f031489347738ee6285a3bac3c900ae349215cc06505711dce1aa8aee8edb2ef40988a5e8ec7293c3ba47538e0e45d41b6912911960754539873a8e9f15c455347419dce413a35ace3b01b61cec16186b486430b144f741d986420762225c44b233d1cb6328872185d21a1435946c3869a067a349c353033d1a4698380748c6b335461a46098a0a2f822bcc48f265e4cb22bac8e1263e4f6a27fc5e5044e08d47cc44898c6a15e2200c2e127ad01162e991b680532f0c57e852d0912193427b83790aea14d45878029080217d436b86d10e3605ec44a848709fe236457c8aef1602395c34293690ae2404c0228af289ff19342fa86d10e3605ec27b837918420bec44a864d0bea170c36b834d11be2c8c58d8e5710fe1a1458a8045202510061cf84f706f227a4a12840115d62c4458d8b03163a12f483385c9101a4b8a200c401069a2bba200d425073e2c3c25e906710162014423880f069a2ba446c8af900ea1be472b83d50b92196427f860926290de63268b8f08020de22bac53515fa12244f484f715fa19340148b0f271605e42ba8d1703c61a3e1aa8aea8aeb3dec1ea901e8913122427b853517860de2244cbc30a5a193424486f10aee26dc403868f0d2212f4833839f0bea170c36885d510d21c6c29a8ead05f605ec5878b0b0aea4da2348cb0506ba2c42347c6f10aee1cb44478691102e1a3a348c34d162112265748aeb0a5a2bbc244868f8a6a2c3a346d25d1a411a262bf8f7681db06e407645dd80463e0a08dc11b10490d7e2ee835e8c1f19147bc45fb98da1fe22c7c1f1188d15fe344860e80db00ec036457b8b1e1a3a2aac323125d0e762ec839c87c70d3445f42418ba21b8432a874d08562504120830307c5149e4b590f7191d01a601d806904bd13f61a68c4c89870c244b444a598ee351c1ae8cc687fb0a5435989c30d710f7631b8d9925e612921bad451169e2db218ccd4518f10b261b4941684df201c40d826e833f33345e8869106320dd4614868d18460b246128bd1199a277c38b88790ea221cc41b85cb00ea42b40cf8ffa876f218473d4375985a2f4418c8c29199a0dd403a89df09261efc6114375859230941ba86590d160c646148bd1199a277c24980ad035a09ec6118af522c6087417092130ed90dd61648c25135e333218ccccd059230946b98bd100ea0dd45f283b718561a4c3ff831913be4e5c61143b78dbe4bbc2bf4379a75614144c1437597a20dd475789de86eb24b466682c9184a264c61683b7180e1bc403a83751846171c5e8837918550ede03a83751846171c4968ccd059230944c98c2d17a2147c61586e706f3429c74383dd10e608741cf884b082e3ffa1bac3750a42301a1bac2c9184a333432883bd0ffe2e3c1cf83b7275624b44c98c2d09ee494c615886f081215ec855926c859317fc5e882c9185a0dd46158cc310e2409c1bc8bbb1cf6196466680091ade335c6114379999a0de461486510bfe0dd41648c2b198621cc4258c2d17a2130c03a83fd20561964666892d060609ec6b78fc7249e308c36b86cb0da22a4410e82a513be0624053875289871724336862b205609b47d643798bfe0dd41648c2b198621c48138873109630b475483fd0606497c03a4375859230b42ff8bd106ea30a42618e4d1d522eec1fe830300ea497c425885d06f205ba261c4c3111a1d441648375185217fc5e884fd00ea3d0c0b744fd985a2f441fe84fc89870dd461482c9185a2f446668bbb0986308c2498ffe89870d744468751111220dc66689e526e208741cf879b13bd0ff6666839986b2505a1bacbc30a6a2f946668651059230b42ff8bd117762bd4a0f855504863e9403a8dc504f6301c1fe87d085930dd426183750bf630a437d82c9180e0e646118cff1afe1ffa1ccc3751786149a164c5fb1852333449682c918461cac29342c986ea17ec6148ccd1afe0e643ff83a7182a12fc49686fb28ba0b2434cce3900e90b263f386791aee430c1648a0119c9149e2ff83750df633343a6811127160fbc5dd8af51b8a090c60381f326ed057682183bf02ba149a1bacc2b0dd21c4c43988370bf630a46668651125a15fc24994590ada02b46118003054e171466b821d06e91a4e5e88ccd0ee2277a1bad0430e0e17b4983839f00ea19e46bb8ce50e9e0dd42118a008bf717ec5f28bd1199a1a34611869300ea1a6499a90910ffd1a663498075199a20d441b884110ba4c944298413090e1d8c7ff4693999a017c10e928f107621e48588691985636a47ff468d999a124c2bf463589263a7a2fdc535185617ec61186e917a2)) (q (ReplayFast.packedGroup 6 0x19c5f1407f8b960022033cc1f23a2291c03387170a562fd46658873106e1a8432b80ad09262b2c60b86c1193d01f63e78e1e80cf14c40cf404d8a6a3632021d3df15b62dd201fc3c50272038a008c173002201f407d8f7101fa3f1406e80f31dde4b24791803f18361ebc3b4876b0f021e243d080ed1fb605ac79d810b23ca07a48eb8135062616ac27b84e106024e2c29b403f9f8a3bbc1428293051644847c84011802a03cc777807f22a201347c88f2300223fcc0218feb08d6019c3b4816b02ee3cec6c98f71021613e4070803f0f5e43ac7e2828505520bb2021c0111fe601fc0268f2300a23f8c00e80f31dde05ac0bb8f3b1ee2306c02183e520b240ec15c8fed1fe23b7c7ab404389ee00d68eb87870ece3812008c0f300fe013401a801102ee0f3a01acf2302ee306a008c07f003a010c0088feb0a0e0f92008c07f00a23f8c01a801901e63bbc1c281771ee2038404a8f5703aa064c11f85391fda11940088418812b00540798eef00fe006c0288fe3009a3c8c0bb8f7101c20e148a88f91006a04340b58f3b12360254189876510ee4b6c7ed92b11f49010e23f84751fd6010c7f840678f1205ac7648f3a808700540288fe3070a019c03f804d1e4645447c8803501e63bbc02183f10ed22c3c3f483ad02d63cec10f810b0e910ae600a845b1fc63bbc23c848108fe11cc7f68ff51fe63fc41c380e500861d943ed87e50836189c19f8fdb038e0d9c15c831304223e92205c70926d90ec67458eb70c023b021cbcfb51f62119c7da8f351ece3ebc78c8fb3038a16b43ca43958e061bec61e87070daa0ce46f2931c86af196c5d5432d987a318c18c857104eb31bc98e8b2884d332846558ce31945092697d8bf4844711d44ae4153896e19440528740828f15b432484932646244c00186aa81130cb442188471096223492f408784de2d34415922880cb01940308268802b0d5c00a8ef28103017c55d401582a60924040881b010e00541ab8089033e218428b843d1242050c49240899516021a042c6490846314c31d4081810a206c00a863f010e02043ee4085802a051c00a834f11ee0224042881b23ee240c043835517ee22920a3c34f11fd021e0438357028e4b849054087810e051e5518014810f0d5c9708147002a021c11183b0810f0d5c004814704ea24dc38580850112021c4fb8a0d0ba2429c439881b06064a9c1ca89e123ee15144e090db13a50e561ab84d5072e2fa44e988cd13823c0444f408786ae00240a38275126e0224043840b0b861aec3898873103611741ca86590c591176042808913f605544ed91f70a8a26e471f89c888170224043862e872b193c1ab80090e16020437085d127562e3c215840b0f460ecc3eb83ff0faa21fc18a86b684eb022404389f4828f0d5c004836d072a1b840a3893704ea21cc4258357002a021c22e834f1b5a24142a1872288bb1174044808713ea281222ec357001202bc461935b0e560f3432c891f1b7e022404387b0872b051c49b827510e6212c1ab80090112021c4f985c906da3254318432f84ee371a0a3c35700120db40a3827510e6005426d8015069a212c1ab800900ea487432c87a284930d3400a41538d2600520a3c88104920d5c00487070aa21b8c44083950796164c13a8871101e051c0a9845d22520cbc4ed89c90dd62e12197c35700121c1c04080b31a6616f4197488186ae0c0c004455186ae09d44398009112a2204181845d86ae00240428089113a0cac70c8f571fda154422e489d86ae0024383832e912b0d5c0048303049342f41ab8009285609249ad459384ea21cc1ab80090e0e056c181836d1df242f428b88810b26507412484e89103206c00a863f869a18fa43fc089010e41847e04851844e2bf23d8c5c90c6118fe04280890c7d150e40d85430abe27722a1c085011247dc2a184c5137a145c4e7463f923a47dc4924015922a26ac00a889484470d5c0448087240d005600a822313360d5c044808704ea21cc438884b204e18fc4d1924d132a505c1ac902b1d521ec231fc27510e6212c40d80150446266c1ab8081010a02241818d1322521e344ca8eb304ee25fc905893723ee262c4b98dc7254d09d638b8356802b24544d58357001200544c58b4f06aa22d200ac35712aa1bb40048085011200543898873103610f44bf91f70a8625cc262851712f1088e1ab8223015e262c66b89150446220445a8567010209d4322835311f649ac67b86cb0006234473b899101420da213ac915044602bc4c585ab110222d41ab8085011226541a9920b11f62134428877110ea20844b990a723ee09d2111c87f0446262c31f89148447220445a89150926237411188fa90ff21fc4ca889d1316220445a849300012276983926f241521fe4c28881116a0d5c43f898b19ae008447d8303113210f44c889a312fe0d64802487f922a220445a8b4f135518fe11388dc8a8f45d42a388ca8a9309ec325924f132215241ac8f070c7d0d5e1ab887f112b22d4440c355122921fe1ab834d10c11ec644e893686af0d5c4a48357069a267a1abc357131d1a4e1a789ab11ed136e1a68930899f076c753439d873a1eb21d8c34d129d0d5e46a8f1684eb25fc4d180231309050e900901b02fe104c74140218042403443f82750a2e008413a801f050a00040a183531a8222141ac8357068a) (q (ReplayFast.packedGroup 6 0xf0a12fc26919521ba4134825f195109a62ff83ab00fe40cc1e2425f80fe329ca0d83c1075601fc6538d131d663292096c3ab062601fc65385c517960f3c65487170dd22a448ab835310f21d44134812d0d4e1a94078825f055a1e2a134c26919562f2c03f8ca707560d4c5b8865b1a2632921e7c26919560eac1e7865909d50f3e1348cab075601fc65385ff162215d41e2c58716e109a603f8ca70bca17fc39283cf078a09a458843cf80fe329c377866325aa340458843c580fe329c33183c5079e1a921e2c07f194e198c1e286a7079f217441b8bcb245a2c421e2c461038e0eac189896f055e03c41e1d1db04290ee62498e6e87570ee4654837386e60eaa1e0d3e116e10dce1dc837319510ee69cf86df28b239ba1d6c5d111de185a1b9c37300110eae66b8ca0872719644d78ca480ff2c441d58ca1072601fa1d5d3971cdd0dce9cf8201969e39ba03fc37300fe335c654898f1cdd01fe03f8ca30b8a08045178ca884030eac652807f19460c0c100856b19550806181870100fe08041b6855522b90eae9cf807f19460eac65486df0b8a0dcc3ff85eb106a409c1818899282e228465583590dde31142a48c9c875701fc5488ca286e70dcc5884393844e2f2a1b9c373195202bc650807f194650bc5e54373a73e194436f8a751cdd01fe1d58bcb19520e4c0578ca112ea2c44113903316e201fc65590a710e635cc41b9307194901fe85e933d0af60dcc03f43ab8a660e4e4ba83930d3619449cf439397960eac6528d7315490c8e2ec87e11d7619dc36f9319141e47845408211064610141c943aba73e32ac5e583b91942171c1d583ad07810eae1d58b1087833a1c65443b992ea2c4412083ab057232a21d6c22716210eae9cf8cab17961ffc98c8651066e148c1bc8c9b194226dc11390f8870f14cc2918386839b171437b81cd0fa6210c84589bb280d0e1e7ae8e6e82130ce40844367a26a2eca196c27f01b638ec35982c30e750c7e0148af085e74104a3185fc84ff1a0c64591bc81c7027c071423b8e061bec61e87070e0a0ce446389c51f4a1cc41968ff2813f0bcc1e082f312f6174ca2885c1224201642b4823b04fe027c36982ed19c90bce17994510cf2395c2e980af0a6e4e0c204860e85e719e44bd85d30dc21c146c787390676140c9bf421b845e086a16ec70f0a6d0ae632991c705710b66a2794670ba21b847728dc7115e2dba15cc1eb0e1e482429b428b8caa17ba126c70f01fd061e077824c823b1b8408e4015802a061a13ac01522f901b600a806c84bb0054501424d802a437a124c0151b4106f600a81bc847f0054870421f802a3a8a05ec0150179085600a877883d300543a441d9802a09320e9c43305ba2e0c1708ae682ef3f8c8878fea82bb0f0c4ce410d815e486c2a38752821309d461e40c789063baa05fc66501b2031c17940518b9a077c79f404f8bca1c9402680bf07de013c0848235021a2aa4028410d8df61b7c99e90bd26320b0c038939b064a14b428188a904a901c633f933d11d60432028c04f1026042439280bf009e4ab4026815d00e24e2c6f0805109fd01c6392804d07de07cc038938b060637120aec10905a6013c392804d07de02fc4938c191bc24a3c41f87b9046638f457990191772410c0d383370a4607cc18f4109809e17940848bcf16a608d45548af305b23e22084c04f1edd01c637d86df03b207ca028cf9b02f60fd473f404f8e4a02fc37d812b009e014433c8d7703b6398a028cda90272014439280bf0dbe112c39280bf1afe014439280bf0ca236a4095869b0df6179436f80711c960422038c725017e36a4095804f026a2c9c7378725009a0e9c72d40518e4a02fc6d4812b009e04d459380d7009a17940288d7f027201c412e83a71cdd01c63288da91afe2ff42168de119f60a9a028c725017e36a4095804f026a2c9c06186510d3601341f785e5188251747ca8441091a01c4028819d027346bc523413583a607546cb412b8bca4c32027c725017e194402683ef0bca013c2509068809f04ac6d486fb026a1cb4500901301b631840528d25009e372a09aca010ca23d7c4eb901319ca3e541538be11f7a10b2095c6fb02a204ac2c685dd02a64c24593940501b5043637d933d0cfe25b207dc64f0f3903869a18c16817f038460e834d017d03862968249017e0d3405f80e1009a15e4299819e817f1b7c5e7896b017d03861708af280cf2cb465f404d809a019c04acb67009a0254070858b0a6a3302070cd8d1862518407080e3815e17ba070c0af07be1934070941f0a6a30f45978339263a31ca070c74d0c9a4ecc811815c812b043404a849301f6043404a849317ce278c90483b90912175c004870706da0c0c64b81d0812b04342c58095183a0384696409581c600242988094821b04342c593dd01c64fac005898881c71c3c61c8899042a335c19c80e2821b3d3c37092ef01f70f6461887cc81c731c4695931d165502568948ab706060db44c983ab0ea5019e69f8c1c809b2d9c0338095009a038c07d8b8b235e2d3c00485210ea503ee03386550dc229d48d740ed80121c1c576836d060645d49ad81d1204a114c53440e396ce025402680672686162c03380e199ae44a4139827722ea0c0c1b6933f01c246ba026c04d198103860c281890939025604a835300cd02563dd8067809a) (ReplayFast.packedGroup 6 0xa4285817d0052141c20580270a464e5c014856f015e0ce41f0835900ae22145f84057987a2ccc5a3881506b500a63a686550dc200a402b919b060634ec2ea85d1016e34cc0af85211d5902de3a686e10caa015c1818029233634ec2e885d50dae496c6da8eac80af00a43a680572562096499f824080af002401480270e9a195405b93ab1b6a4b4c2fe86d70da2175402b82e905e63ab4288844d0a4605b4a3c81a51fb5015e15082a719e609cc02b8511089a272a05bc0090052009c05b829f048204241398609053e08c401386551a4e0f746dd41098052009c00480b7053e090432a83fd005208c4013874d0dc2182404a40b784621d3405786550dc20ba414a86ff0db61b5436c8aab016e02541d7838b05e614440b6852302ce4e5c61e8fa5138a086c18c9003080627ac98e84fc812b1bfc36c86d5012a3a7205bc5db048202566dd80c906ed00a601380af0caa00a42fb8aab012a03ec05b906d0daa1bf4385810907160f94912917f01b21adc14a86fe82130ce400492f30bfe186432c868121563e940088fc51fd6418c752845f16662d1c0f38b28816f00a432a85f7004e02dc3048655085617dc1fe8dba816f02dc32a802908562aac2fb80270c6e39b4304810906ee0a4480b849e8213032469383dc816f02540148aab0caa009c0578109021a4f341c780b70a6d04361b58303233619542158aab0bee02bc3708d33021a0d240c48125023e0464194831105d642d414d82a2821b19541fe85f682130c0c32a80290bee009c1fe834281f71d3407d82590606325a07dc65508562aac3a680fb256208441a18dbb07163c5207dc6550bee2aac3a680af0dc2466c181870b254e0ed40ac8125068a417c98c8536812b3894014c0270caa1b642e8809506860ff46da93970db202541a182730ba2175436886d7004e195437080fb05ca0434084923f0e360ff40bd81790bfa110449a86a1063e0d34014410d801205540e841098e9a02bc32a8109046217f41e38536821330f41f489cb1d020cd42e783390212391447c40fb8baa17441f493970db202541a1827325e61b4436b80270e9a02bc32a86e105ca04344e58e81066a002408b923f0e360ff40bd85fd01f6110430984a50d7a33a208bcc3d19d62ccc68a87d118f1043600c829c81f702bc0cf835514fa286c54a87d114b900a60148b12812b009c04a863701ae036436c92f30caa043425186b101f636d2086c6e1012a009c31b8bc3114202bc2b4853681f7120423b80d90ba2175436892dd0be610440bd8d34812b174401386d91b324bcc32a86e111423b5c35990ab088217f2013c6550e42009c36c86d125e609fc04a873d06e203ea04ad2f30caa1c8490180fa804f0d8c08680090caa1c8405780271b8a40fc3f383a1012a045c414933f01f7280407d4117a716281c5aa4095821a37149c587e70e0a40fc32a87210e9a09542158aab0dc21cf499e8c3d102e0cb45008e9d24da0e4407c833b0545009e1b1810d001202bc32a839306e202547dd8026812b1cd413f85a0804f2aac37088a108824cf45558655015e043400483630bee0e4c11d827f22b20dc4390874d04aa1c9414286b905d6009c500910d14c60584046946505e6124c19e81f9118a0e5c1d581171f0213647be853b0129045e08b90111e8e402477f8ebd08ca081a08bcd790b5a3f6408b43ab9ec63d4c2d68f60847708ec39985a30d610e4e55586550bee1c8405790bd07261cfc39e868322b208ea1c9d33f0caa10ac2fb80af0f520e1c3048cee870f088c0ea89a086cf1acc39d89a70e710d8e370855f11410c7e05786a1063e067a19bc36715d50c665e2824315fd0c468a881f902f90b7e0aa85a91f76367420f9203261e1e7a10dc21b102909a6748871704bf21c481388731096234c90c925f1b7d094e175943e843730f418c824318be078c5304215a8a20a62100ccb3069a302a0c3c5ad030d043608680af0e55071e1a6807e825b086c2e8830323361b8415c8e21116503c60788461038e0f0a03fd3ed00fe0ee4650407f839232a438b8873106e4fb473780ad00fe0e7c2f890ad043a3614652407f80fe329c0e48ca90e2e21e43a88873106e4fb40968ca311361e6c243821d0d4a4c1c1c941c98a6a0eac19b83ab070e14cc0968ca3075632ac0e4825104a64fb4181807f1796329c5888c870dbe1c2c4ba87ff091e080465082271a3239bc65285d90c96493c3d6827b156a1b740928d9d12261e942b69073006508061d583030dbe4fb40968ca300fe329c4ba85d10caa122469d8ca50cfa326a0e4c533075604b4651870b12b60d641818c8700fe329c3ff8d1d1fd2326a096d39f00fe329c0e4865b194a04b41008ca083934e7c1d5830304be32ac03f812d1942329c4ba821525aa2224445888d109620e43a88489194a4f4c169812d194219540e48ca904be32ac377807f0bfe329c31085c926de110c13682a30c06214c1e584870a6a321c0798310842b0eac18183591322329413482af042909a603f8ca707560c0c12f93d3195508561d5831300fe329c12f8cab06060d644c88ca50b920d0c136862b1092223492a81c706c61f7c425885d12de1a9407884610429072612f8cab07560c4c03f8ca712de1c5c815887906b21d4418181c916e226441a18a491949072696b81c7039248dc15782df08c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c3c086811a823b1c3c689889901fd0436042810d28a212244f340fb810a03ec08e86871ade279a08ec0fb0046002409685ee8237045c41d40fb810a03ec08cc0090e2e21cc4258dbf05660bda07dc08501f6045e68989e681f71c3c042883a8153023c04891ac81470c247974085810a027e00480b51bad02160428899013d021604f870f1a2603fc04f9129004626c432385d30dc244a4140917503120c0c0c28ab706da01442b6849702b2021406d80a3270e025409e89d4813f03ec054809f025a29a2054c023013e03ec894827713621e348ba81890606061455b836d0e2e21ec41888790ea221cc24e858b022e02a428d8807106e503499a8d368153014499780a90ffd045e011809f01f62adc89489b1060606148ba818904ee12742c5878d06da1c5c43d883110f21d44439805101960444054c48f01510446a0181f081f7027c01181cb06da1d4c85e83e0813f17bc011c09f0046033e6448e1928b1020e1a78b688047008c66b809f0046002451d90928047033c04f80230e2e21cc403881b1a1a0db446591750ade05fc04180fb022214fc84b84bf19d90446686836d013e45d4465856f00461c5c4398807103605fc04180fb019e4f7207dc0510e7619640bf871710f21d44439881b00460d3c353812f0a7e4f7a041c725010601345c38b931e7e43dc5cc4083810614fa067c09f019e03ec8218aed00a205440578567036a1244986800303ea036c83980a11b95033e067800881f702bc04f88991a21027e04f89e6819f19e434b409f813e344c06740ed82f60042067c0cf013e2bb4011805101da34341b69175156e1b8439d81d1032614c41b2848d0b1622b41d140cf815e4c3404f904300a205443bb8aed0046054c06d409f905a00242e587f5013e00242e587f50e1e0ce47d2809d066d027e1a6870f067241ac1aa88d3263a2852028c09f00a102c64a98f2680a30144364902f0df61c1c34f409f80a21b24362405180a21c1c07d8373069a014437d80fb0dca1c5443d883110e6206c38383730ffe335c004870517e62fe404f858f01622fd42b8901b222e4f643ec8413090e290c5ef856d019d03ee383805119ae1c14372811101f612fc08b871510e621ec403881b106213941cf90e7097e0024324811c822f01443838cd7022203ec25f86e50e2a21cc40384e5073e045a07dc707001202c437d8119013e34fc2c7409f81f6027a08cc707001202c43648c1706aa375c54f41118e0e014400486490162335c38286e502221c54439887b100e206c418811909c613941cf811b023b43d426882f682371c1c0288cd701c1046637280510e2a21e43a88873100e0444383800901621c143928117073e44448338c05009a32b41aa92f51526124c5c9411180a21c1c00480b10e0a1b9438a8873100e34241cf8111022f014438387ef0011044666b90e6821317142e48d5881eb201418784e681631b4436986710e624912028c6fb0162300407a858f0212014407d8c3480a3194437d8aff0e0e1c0c61e83190e0a30445e2805117de12a4467892282131bec5af8703187a2bfc084883311c2038c61a41098df6067c40e8ecb0c9e1c1437d8c110da219e408840f58df61c1c3818c3d01620c6457f870518222f140cf86d101ea2d7c16d8109103a217c353865906ae1924088c6710c763ac460f410995fe0b6c61e88330f6a20e44708267281230d410e88c100e903d605886d10daa03d403a89910e663f1a07ac6fb15fe1c0c61e8707178a0c9c5ed40b181621a8407a86fb02125144244835521ee38da084c6fb02120d540008e36821303d438386fb09263a541ca8866816303d437d81091a0a02c4086c6791ade027a058c6fb002e02c2084c0f50df61c0c61e87070e0a1b940848c851a3e0bec25e810d1ad61724363880d09ce0d4c75a8493175d043637d8707190a2bf43818c3d0fea26a2084c0f501c603ee3828999002d03d637d80f5166e1c1c1ca8c7c81eb03ec07a86fb0e0630f43828959095e258c49584bd153103ee37d87070d921d7474a40f58df61b241aa896b144503ce00b80e2819b22dc08840cb9a4609bc3ff40c7a5fa195c0ab40b79f7a1dd204ac3910efd00ae5e18029015e17bc01580291afa193471e80e30522230410691210685015e3a78a9d15822a6a015c02901c619343598bc30a460de435c8477041a3664014864d0d661ae423b80e31786148c1bc802b231610bc3f7402ba2a618e478f40298dc2228401485d3002d00a65558017086e1eb200bc6e1015e1d340138029002e031c02b802b012a1b6418583bf01f502563a680af240651b495b847f0906199c64b402b8dc202bc3a6801700561b642e88c9680571d3432a85f704824bac12b8aaf118d005e04780170056032c8cd8095016d031e00f80c7207a4ef42dd40c7839e02bc06385a5272e07e2063c0c7039e02bc2c893bd140207e435b82412169031e0e780af018e4adc07a40578052009c057805702aa167a05bc0c9019a169a02bc029004e015c29186550a0e14840bd840b26e6002461e89c5042a339c85a848301b603cc24f40578a4600a401380570a0e142c28b840b272e02dc19c830304d102dea3c906302fa08c408d8d950f21015e29180290ade009c05786550a12141c285851708164e5c05b811d02ea0cc40048b0d16422d1c1ae8056816f) (ReplayFast.packedGroup 6 0x1e470680fd1b624fe47a4850d1f4a0c5c2858dc881fb037407b80031bc601e436789910e3e1b2c38e827d0422399447940f781ca1b7c19c86e10dc608d46f68ae5141210840118291042e0d7470640dd81ba039635f8ad881bb1b3c06e82c305823be206ec0dd0006342c84192ad0466069c28e852101ca447438f817503da279a072c0930dc208d43718de71c2a360c6f683f707ea063c7078e1109320e2c65a40dd82020c4c03c84f724260bd47a4879301ba029c29080931bd638bca258e190c220c941958e331c3a375423182bd043d029e29086df0dc203fc14280931c5e36ac6c88fe1150e259a04cc6e10dbe2d2203cc0a7286613dc3648de315b202d470c831302b6375404c87631bd606dc0a6905d0ebe039416280790f263d2407d8d911b560fbc45e40e5862613dc3648e330e761ce42da8325134a166c6ff8e2f01ba0aec231821e81331b7c053809920721b2c7998fc70dbe110c05ccbeb1c65026605380b901ee03f408f86cb0dc6008c38f871710e6201c04c8cfd0a32024c72f940d1a61026605380b901ee1b8c011871710f21d44365871d242e0e9407e89391b56047c2d592eb1bfe188416986a70d52049c04c80e516b22be4112812481cb1b8c01180a701721b2c38e921704f60e9204cc0e508c60aec1a9835501321da43b2876f0f561fec4018675092a1b9c746822726c9049e3718bfb06a6049a08fc6cb0dc6008c38e9217074a008408f812784f62e2208fc7170dc6008c38f86cb0e3a047c6b38d431466397c698411f8e2e21e43a886e300461b2c38e9217074a0b4c35484870e3e1c740f2839f1272116207ec0a7017203dc37180230dc21b2c38e86cd1aaa33d438b851d1a7a28cc6878d2a81ef03dc36586e30046029c05c871d242e0e9407e88091c664bac6ff86011c4e49d420286e30046202471986011c4e0aec370811f025e049a092c1251be904be12186e1025e198c59a412f8dc22ce2093cc7f0cc631ea08fce2f07de1c7c38e8313127236ac07281251bea047c0938d90824b1b8471a411f83fa09848da91c881fb1b843718023014e03dc37486cb0e3a02e490b862109ee0b4c3a38e171c5618ec22d86591b9e120471782051c4e0e2407e87110fda21cc43c87fd100e1d4420e82b5222218f207bc6cb0dc6008c05380b90e3a485c31084f701ee38cc6e7869d252a120423e845b040a389c715838901fa1fb43fe841a81fb389c4a6816b289503de37486cb0dc6008c05380b90e3a485c1d282d30e3e03dc8588873106e03f433189f926e2300c243839f06a6116414b8b9081fb1b8c36f858f06a62e3414a80fd1be903de779871d0d961ba43718023242e0e94169871f106e03dc14b82951bea03f44fc9371090e0e7c22c40fd8dbe21442c740f7900e20dc38e86cb0dc6008c38f86df01ee163c1a98bb1214e397c5cf8a33281a2e8c298809281ef1b8c01186e10cc6085c94740b98dc6008c05386e1088638cc05c83151bea03dc07e871710e620dc425811f00ea089c1b0411f8b8a09b438f871d0cda196c31790ad1892104c1cf822908ae0a5c5d840fd823e19b432d8d5c81ef1b8c01184431c661b8407b80fd1a9d03de18a8df504da1c7c38e871710e620dc4258a83215a47e41cf84131272115a05cc0a70dc6008c2218e330c3e50cc16986e11c0602e407b80751a9e358c6af83530dce27e45d4848706aa2af44898977113503de37180230dc203dc07ec6431aa103de37180230dbe1c5c43c875101fa03dc0b7858e81fb189438b8873106e17ac10e90ad073e212c30340f7957e0d540d140b98dc6008c37080b90cda196c6ae8c490e2e21cc41b922d15f902e63748e030dc6008c3708075023e171438b8873106e0d5409280fd01ee475405c40fd801201d41a983131c060b046ff915704e103de06d80fd01ee36aa092c6e3004601d41aa81250b2a02e2092c305158503f615b80db01ba21b494740b98dc21b8c011811f017212fc07e411f94ca355a07ec0750dd2171438b88710e960c3481a40b99a72198c69b40a78dc21b2c3718003014e023c045946925fa02e46fa8e031b56008c14782991216243c483866d1c65029e05380fd0e3e1c7435f8125023e069c61382c304f9047e06c8e53023e0812092c16b014d047e42a84811d8503ee7178d910126512c8a783f71c4502e600186e10dbe4bf44868df4814f02e405380030dc21b7c11a83390f063e946f68261102502e600186cf014e3be41618fe9223a1b8411a815b062605d46ff8d911b8237d46d58dd5021602e2053c003014e0b0412b801b0062148437086e30e3a024c1e48e231b223ab41f98e26814f0b0407e82ec810f15cc04340a190b61222049c0930dbe149c4be40938126028432593fc8143463438b8871204e21cc41b93fd023e1c944be8093003e09ec5a78c8f014e505c05083591b0a374499040a792fa024c9fe8b4f01f64632050c0a1014e505c1818369249e17e40c4870c823f25f404993fd169e2d92049c97d231a024c38b8873109620dc3e090cd00e9024e4be8093145a124c6474093991e4ff4049897c823709ec0a34119897e15cc6ad9110821b2134445828881f7335c6474023810a043401185e50231008e011811a81e70d443474023804604342f78051021a03cc00480fb06da0c0c12281dc8237021417b410d810a)) (q (ReplayFast.packedGroup 6 0x3e0078013001a153c23d81d5002a0014001871d0a4a1094259884f1dcd0036006808d002a004c00280030e3a1ae435984b50596088a006c6cf003a1b2c364800d0c36004c38e8641006e0b9c1a1400f8a420052006c00500061c743598005002a003c25984b5002611d438f86cf059e00c401d808f001900ee38f8013001e11d40028015096612d410c80318e6e0b44267401d801e101400acd91002a003c0098005095a1b7c37185070a6d005604980c100061b8437180151c0e003c2228da5003a259c1428293047237c200ec0031c0e099400e8df0802b1b84371871d0e3e33c40498013000a000c1fa803b095a16e4437803d1aca38a4018838308ca010400a8df280831b845f040159bd2000c704944900c2004c00286a104ca0fb400a87590ec2386c3f287c9135a0b4420d828718c218841418e00807b37a40018e0900261b84371838d0876016c7de8da7020e36f46f989ad034236bc70d403b801e1b7c37186e10e3a1c7c67880130a6e142c0028003096210bc22280490d66382c6ea8e2b135a119470e82af038601b400e8df48027003c00284ad1c3205e46f58e1902ea1c7c38e8e711c6206ec00986df0dc614dc27b8e1902da364401d80730eb21e148f58dd4807738640b68dd500261b7c371853709ee475c3c387890ece38146d5800f000610d47058e3103763644073806104c609946fa86e122461ef46fb8dfd08ce0aaa01bc003000a1c743594013800a12a4007c005000627c2003c76d18d100160018e0b007600dc0078007000a004c6c88e2f000651247f0871d00061b8411a896903f617fc03d875921c6092c6ff403b800e01046c882631bfd00de01b9123000a082c8ef805d0e3a1c7c22c40378006382c009cd91000e37fc0078007150e37d401d85ff000a51048718759080e0fbc04c8e2f017601dca41400f800e00140018d911c1638bc6ff826315fa1a8c71980fb07de003c01b80131be900de370823522460a146d59119006d003e0018e0b04c60ab4a248e03040602d41898170800f001400186e10dbe1c7411e803d25d636447058e2f00d2003c6fa82a104ca2b945718ae115be1a8c003400f80061b8438e8209001d01a63708285046a039201ec069007a01e204cc005289501e636f86e101fd01a602080050c2236447178e3300c21a8c57e82651c3237d47f0905f014e38740348dd4807b364401e8e2680d3070c0de403d808217fc00280030e3a38bca258093082200f41538df5087600ec0348e2b228243c2020c0031c1500f602e814a801b088c1a24005800a000c03c804107de1014204803d1c4636447058df51c4e01a43ac87eb001a13dc1ed91910bfe11ac2368e31230a38ca006c04107de36440028409007a000c7058df500d21d643f5826501d21014713807901b616dc0c188931c661d146ff82cd136a003407c8099052636aa06dc4051c4e1024711838507de38c423583d709f237540b68e1880d3099444b4013802601a205dc0030dc21b7c38e82a701fd01060498079000a000c38f86e10dc61c7405d8d9100c2382c6fa826501d200ec06f80c101d633c41f685ff08e6000c70587590eb6438c3b39441008237fc6d582cd0c2203e421a8e3301b638ac15881b323e503ae23980031c1646fc95083e724ea143c71880311c56364c88f8467049237fa06fc0031c1609942228ec71b5503760ed83768177059c05d40799b2201e470c80031c16387415786e10dbe05e46f580eb06fa0a1417140bb8dbe1b8c08190470b7e12e429b8473040901e60028df48093000c07480df1b3d00f601e8d87009235ea002c01d00f2101403c83ef1c321c7c38e8d9102ea39c4002816d1ba9029e00186e10e3a08241958211001f25a411a4005800a0c4c43581791bd5001671380a7000a231c6ff40058006382c0748c990eb2003c71887850216098c00291cd1c66461470e40a78d961b24795843f0c3501e6049810f1c32000c37086c90e3a11cc6c88e0b01d208d45f083e707ca17fc27b85070a1e38c46ea81c500f218446ff8263014e119c71584350546202430e833f0e79029e15681d90626371203cc1c50006382c07480610e3e1b2c364871d1c66185c158846f01ba02f4738905d23d5007602e80030dc21c7411a91df088a2102001d4850dc601e405386df017603dc1ff853708e6366c082905928661b2c364891900060bc482587c280071b8405d80a700f203dc8bf8be10dbe416437183ff0a6e24646fa871f0e3a160449c8e0303fe16fc6f580e70b6e38c40dd8e2b08ce1b2c320803d070600740178473020a0184a198e43028a39c40018e030dc61c740118e1902da375408581e9047e376415491951c6503de03c80a70176416438f871d01ee160205dce270176029c04983f51c5d02ee053809300f21c7c36f86e30e3a03042228dab1c3214dc2db85bf0b5605d47188deb017639c201ec03d007637ba07bd481089d0396701828d1be9037602c814a81731ecc13340998e3e1c746c88deb1b56386442c8175034239c2001c0e50d961b2436f809900060bd46f182c3058a1f0c39d80b8814f0fbc38f871d016a0c4c70c817b02f205d40b68d911bd61fe4738407981ba1b7c37180a701fa01e40118e5c814f037407b80031bc61c74a3580e50586069c9098f490a1a029a03cc0dd01ee000c38e86df0672) (q (ReplayFast.packedGroup 6 0x104c73783552376148402b40b582020f8c00c40978e2e21cc00c84a9212a0e7c9ff810107c500f653680b48033335c00585e5007a040400c803d001603945a08cd70202031c005803d025e145c011819f012e4862097ccd7007a0394063800b0cae239c095c021033e1c5c439881b0256025e1cc80968257050c60940c78092040401e80c719ad045613c8d88818f002c2f28019818e0062080c0cf001500f638b8873106e1a4410e884b00ea002c2e390ad073e105c32b803d03e20bfc774811500ea335c38b88790016195c01e81f10a9619640cf8873106e1a4410e884b215a0e7c01185690a56024c9f282d305420a9c13680a523f2104c8b4904509d100f601e8f95004500f608a8cd70e2e21cc41b8691043a212c03a800b0b8e42b41cf841702aa067c38b865700420c0c080921904be1e6480285730e1639bc1ac80250ad2103401e84bb09ea45a208ac03b00150396095800a803307c438b88790ea221cc41b800b04f60c0c55781d706921f7468985df1002409400c80e50b66170c2f5821d0f8a0b4c3538bc92431025e38b8871204e40ac85790050cb2025a04cc5530041002e4f3800b022a279c2b385e50e1e026208ac11500462b144f3939f19ae33342f7871706061e645fb8020822b279c2f2870f022a03fa04bc49b004101c637d931900e242f499e867f059a0c9404b80df0a062eb423f809e8133026407f4127a6fa0082092c0ad0cae21041538caf1192377208fd09121d9047600785f323361c1c007836d0276074208dcaaf1e99043e32a8303045e09dc1279312821b1594034410b869a0252083cb6116022f1c5ee84dd187d041651a8a2882071a6c0e68200812b2f3485f856d179a0d4c0518b728007000c04a40cd80060332080c00305bd026e001809a81fb000c62840fb8006083a07bc0031da103ae001830681d3000c17240e78006144a072c0030fe5038600184f281bf000c6a440db800625aa060c00309f502ee0018756816b000c3ea40a78006375a051c0032091027e0018db28133000c93b409780064e6a047c0030f950236001928a810b000c97740838006228203dc003206d01e600186dc80ef14fc8c485b080e7000c3ae4015802a18a452f8c7518d6315c0f1874280df000c8cf406d8c96466ca0b827b059226b432f404d80220132033c003239609aa026c04f038e0134036806f073e019c91a802080df024c2fa82fd02ee17542e891c080db0134323800880d3000c39140679d0a4442032c55f0041016e010802322221ffc33993ae809f01340228008809b335c018c031009a013c28b8cb0809f013462b86ed0126013c662871510e2203c439881b002a00c4004813f00b61a34010405b8ae2131480d90a90fb2104c66787e119a5013e8498031009a315c0d88014809b3e1c04f801480631c3c011800921da20ec849843d006200841378872806f10f40104031a14e025a014c18b004100163238ebf00090086010802900622f3c1a9849316e900860018021005200c40268093006e14cc65c848f25de32fa01bc029197600dc65f80290042016c0e48523009d016e2968020809f000c0148cad0042013c5b3804d012600c42458757197100de0148cbb0052008402680930a5a07241d38bcf00522c54010804f16ce2b5c65e86a10062089c95d82d318ce00da026c535004100fe79c8e7a8053000c9f7945900610086018803f00422d9c66081150109008601f80290042188400b80e10042330438b8873109620dc37384a7006100a600180210c4200fc0188eb9000100860148b9d000600c40148cc1007e191453a9397120200849f54029807e00c40148981023632f2014c031007e00a4986811b154500a6014803f809a00fc2498030807f01940268cc1007e1c5c439884b106e00c403a805b182e08742e390fd215901960268cc1007e1c5c439884b106e00c403280850a2e0d3465d8cbd195a1bac25340659a7e33045b386e7007e002438b8875069a32ec65e865d06060432026c0ff19964f7401f806516ce013401b8cc100122e7403793e506a62e6c5cb8d0d0571019601f93dd19822e7401b93d680b71a4460b403f93b201a401f8031179e0d4c5a78b74807f016c660806900ce00c40328b67010a00fc10e93950dda0d346ba823d048623f460c406580d2019c0188065169e020a032c05b05c23304853887d0fc621e43db806510e2409c3738031032a0d7473d8ddf070219a433581bb030e27e202dc069197e016c7eb406980ce038466b8cc080cf019c0708031169e4fca033c5e501fe019c10e81ad0061019e2f280ff0c96330438b8871204e21cc41b85eb023a09eca0b81af16cd01860018a7480b72d3c018404980063ae2021c3a7012501061fc805f04f6361455d8aaf1e9100f618188228077000c81740378086019a018c13906aa474200ec5e1005a0a0418480a30f4e058a00ac3131059004e001865728b21c8c2b28660801f000c181870722520cbc36e400d8bb215fc2638cb7256500161089428800738640bd800d002a004c00280030e3e1c7435c86b31ca6451425a8030801b1b3c1a280150026001400186c90e3a02340ea800d08f6153c007843b006e149421284b3003900de00a800509520034007843b0026153c23d81d5011a005400280030d921c7428c84ef003b213c35a84ab1b45) (ReplayFast.packedGroup 6 0x174c778809703d6002404b87ef1182279c3a685d31c42514400187d70015000e001870f06720132005c009012e011416e40058cf246941b3400393ce0024005800d001e0054525800303e2002c61b8933000a302400e87dd004100762be8399110900160058c371266145c5a08bf90092001401040038016003c00a8c37000630bc00689e700120e6454640158012174c4f38e2128a2003c0068015015e1d343f788c10ac61f5c0954015801e00244f380138c960282007c00d022e0022006c9e70012002c006800f12661f72007c00913ce174c4b8400d93ce008400681eb033e000c00489e7004200343fa80b30046015c387800f178e26a461f400f93ce0304004400d8016292c018852b00462fe401d8c37000b02f40cf40038012029c001800b000a289a001c0090bb2000c8c9800d135e1a2c3d684270fba003c6b98005001600c40208ac711921b6c36a83091a4e273407383bb00a60052007c0cf00121764002800b000600c400e93a70bb2084412a868b01a10036004864b1162000e181800d00121764385807909761c5c439881b000a002c001852b0046003c33b87e111ca0092001c0090bb2000c006870b00f21c5c439881b000a1c3c01e804f17d2004c07f802109764efc3f0404f807a003400485d90e1601e425d871710e6206c002800b0046003c33b87e1004b18342098025004100f6004800d0e16000c2ec8079000a00f400785650c9217640548677095a1834263886f0d2a137c71e8911091a34ba01ecf95001f000c002824c800700240078002804b18a429e40038012464c00685d90e1601e425d871710e6206c002857f0006134c2958be90ad2027c010835f01fa057400980ab277e474a009c0050012002c34486288007192c2ec870b00f212ec38b887b106221cc40d800b0046004c2b680ad0006009401086290196414403b40258c96000c2bf91930bb204542148d29007a1f840458d61016d004e8c985d90e1601e425d87170fba002c0118a89004218a4012400d801200342ec808d099a1c2c03c84bb00121764324802100461c5c438902710e6206c002800b019e2a245188012801f1764385903100f1003600486490bb20014266800b011a1c2c03c84bb001a003c0308a26801f002c944400d801219242ec802100461c5c002800b1c5a218a002c0090c8e514400282b90e16176446087ef08561f5c1d982510135001600487ef073e0014904804f0e2e21c48138873100e003432c800f1ada016a007c009001e514424440058e1e0ce402b92090012001400780930c8e1fbc00890630a3a378c3058066801f002432385d927563aec2158d732241002600480a50122005c2f74009801e024402b80b5018e124c004812d243236fc1e888d2818f024405a800f00121c5c438902710e6212c0f8834d025a0c0c2ce40b5814a17ba059c52b009d02960f58091812e003c0058e9700ae0214048800b0222100455140918dce0214004871710e2409c43c87510626002c02b8cd1130e334c9eb93a524f64a7416a80f0801f002c0078023014a02443b890928123008c052800f01221c3c07f81b10016439a052c097001f0024011800f0a2e0ae405280b2801f279c004802306060db455b8345031235340078a788123008c86b8090814b08bc1818ab705ae325c08e40918046024400584e1023d025e00582f6812316ac2f740579026015c04b8c31012e015c5a7809117e2008c689804e812f015c0488017014a14ac027830305b2043c64b809716861c1c1b6849305ae074204bc0a50a56013c38b88790ea2015c16c8093002e2bf404b8cdb15f20d542498a1e814b015c04880231602124c052409180ae02442b180b500ae024432a86e70e4a025c01085730182005c0a78afd10ae19743ec8b25077a024a060c0210ae635bc32c814e816b025c8538871204e21e43a88091050a1c942d580b506aa235c05e802102aa2e0457e807506a2097205ed0a710f620c4439881b100e065a05ac0570122124c04b90a710f620c4438902710e6206c40388a3016a00842b98e4f21d24be42f3867324d242bc2348797037e0af407780bc816b015c04884931426228c04b90a710e2409c43c8751050a1c942d5815517022bf4510834d04b9024604b85ab012200846908a10812302d404b857315a6015c2d590a70bce22140a7887310f6121c23183590cb20af440d883124d203bc0dc80c10826024429e8541099606043cb80bd11c6341c45140c1a0ea36040008a16816b025c02b8653214e21cc43d8807103620c408c8a10814b008c512409781e6345c00581492052159c939881280af002c0a440198c960a842cb82a48017002c02b809300321c5c439932f038d002e848800a8117195c22a8bd7089d01b632b919b1ae609ec164806d0bbe229c211867b0942121202bc08b012e002c02b80ab0202335c32b85e504f6007411b811a8117025c00580570202335c2f2808b0cae09ec00e8968811702940458657052e0b2421191aa812f02d4080871710e620dc072405780ae030404b81010a56008c0058657018d03969838dbe818f486417f8dbe818303040058cd7020214ac01185e5060609ec6c28aaf28ea3dca04bc10100321c5c439883715fa089c9838b5a80af025c25481010a56008c00c871710e6206c2b2855f004202d49ff839f08a2)))) (q (q (ReplayFast.packedGroup 6 0x4405b807f018a038e0038094818b010c2e28d1a80230d4c05785c505f619b433186590022399c06240d7812a12f4071807e80231bbc18d87d30eaa21a444880d1012a440425e8010818b0d6466f920f16fd02be1a9866d0cc619641a68725015e00ac66f801316fd02be189872519a626346688b79015719149078fc704f602ac31b86d70db21b4485580fa81570fe49078fc704f60a4436c9474800f371400340a982d2001a053c17b000d02460ba8006811b05b4003406d80da279a039c179000d01b606d909280931414080402d81223962008c0e901c61ffa007c47701d5001e07980d500da023400880bd005a05ac0b280b7005601cc0078f23000e0124041823528f1003e039806d011a004405e802d1f4a4a8c0b3816502d6039c05b802b00062e9405381a9000e3c8400780a8814f51e4a23906280e7034c042806d817a004406a80e700da39540b0812101564a8c93c406d80220354046807300da05ac008407387d20fac01780d702c1012e9ab835101060124522401b8092020a008c0e700e602dc025802b1572039c02580d301aa00ac046801102e6006c7f8851520c61e3c12d401b81aa015c494401181ce0354046801b00223e947f88057058e067a008c0e7009603540158559002205f2025c0e7011a035405e80c501a602a40558e6f0096042c25e88d312b20bda025c19f0096029c73a804309da2014813880f174241dc2bb80af17a9012e61f8c13186e090c37b8053251a077c02540a9932e2ac45df80a91779031606a808d0252006c06980079f4a03144cb8007008603b47f18b3128f103161218ac9069a044200dc0e704b609640628f5f003636e208bcad90521045603a834d19b1026682c929f0131044603f813114dd043e79481751fe1034e069913715d50056190801482130c8c00a402b80560052081c55b002904060fb801481ff088400a4025804a005207ec9830029009e013801481ef078400a40f3a4fe0052078c1f3002903be337801481d7398c00a40e98a5e0052073c5330029039637e801481c714a400a40d981b60f8a06ac5350029034e1a6908081a3147c00a40cd981a01fa065d0c915d501f64ea807c819323b401440c7941624d40ed8290818701fc1ae8bb481832f0c00a40bd8a46005205bc52d002902d61a8809481670d4403f40af80a65082055d38b002902a60218140814f1bbc3788200814b015c2b886f500a64d9ca10406f80ca01ba050c04324c9027602b8d52813715f42b98a94812f402402f8ebc80db01b47f54093815a3612016c25b04b203540168160811b4c6400a400f84860232004c009001e2cfa048cf4500b63d1a047c5710ae6304a00ec4bd0de21d2a00ac01d00290236100857d066501b60368ea48117015c0cd401d819e007203cc571012900860148049004101de7bf8f7b00b639e2038c3010c6e12e2036c05b1fe1019e23a843880c70fec049406187e2024a02fc3f30125016e1fa809280af123c049405387aa024a010c557004101462148020809f064401040498ac2008201ec55d004100ee2e58ac680630d3404e402780061df2012c533131d008e0318274802f02a4627400f8bfe0d82004c72510ad001620780ec8007001400486510106016c35886b90d0628041b880030aba166402740038012016c00286510d621a0c35c8a01207e183c0138083004a000c00784f1117614ac332400f800a002402d86510d621a0c35c8a01207e000c024875306e20bac32c8ed90c1e009c012805100621d8c00b82f90ade0e1c1a3826d052e008c38d853502ea024c6ed8da9033a209c0078dbf271e234a007ca97148a28640818a5a80070124004805b000a194435886830d72280481f875306e20bac32c8ed90c1e009c0128f9500a200c400b817b05f20e1c38d8347001e09b40014031802e480c71d40178e721cf41b88e3a80130124002860f0bdd00160128049002e001400487072086038c55b836d06063244465834500020f3402b854d01d1002600b80250012211412d4009802e00946fc4005802e194439080050da61c1c07b400580621944390805b002e0094002836700121ab480e8449054100c632887210106005c01280490ac2034c028827f006240fc96e81b4806301443a980cc802f021400b4023801e000e0188003007a17ec0118cf8802f00ec32891c70092017c1b8803b128e020c21880d70186063400b8651207e0354064802500a21cec39e86590d5a073c1119203068e1b6c1368887088e1104153809307d608b410e808f104a066402988651b7d00ee02f837101860354064803b0d5e1ab41b3873f0daa088c302834a8077017c1b880d5099200ec09a893e80770124264803a80bf012402f80d90d0a21141b787050e7e05542d0405f80be404a02bc193204a048c02b405f809246942f7805ba34a009c98640578bc601e2029ca1d0c662b52022c6510bdd009620a8071008a1054038806f0ada0092027c0510e7901361858c92808b033c00a40418ca2094c02f806d1575003e551800e8007000c31a403d8006042201dc0031d9500c60018c3c804b000c0f74023800612ba00ec003207100560018e90801f000c670400d9032409c747909c80131c1c1b688c3079a42f41818345004e020c4fe854701d6064a001c009014e000a005c21104260962001c009012e) (ReplayFast.packedGroup 6 0xf48384021802e0d640608aa1003200540058505016e279c118817f267e39bc6998dbb009e09ec2b992f91b7e208444793c0802f02dc2d5800b003203040108235273e43049818acf0bde1fbc02e917700fa0d6400b40239ed604cc5d9402180320054060800f004e032c010803102fe00a497c8573103e20843a8888f24aa008c01287290de642945d94031801e002c304801e804f02dc00c80150182009c5d98ae9176a3dac5df8073004a3f740bf802925f215cc410888f0e5d009e05b800f002a002c00c8027003e005c57780cd004a00fc03f401fa0ca007a013c6090015007e00f805900aa01cc0d4401f803e03040198e1f026e1fc402683010c6e323200bc17f0191002e0058f4f1572005c2498afa802f002c55c8f4f0ada011c1e98913027a06ac15f921314f63772005c0190182009c01a834d002e01d432e800b0bca1c6401f894b0f7e2a8200bc0350062009c049803100320304567835d007e3dac32c839b00e6176400b40358016179403680cf004e002c00c80c10cae043404080731b7e3f0c4468035044e2ac445c8f65159a16b49e040359b7e00640cf8a3f21a602f405a400b804e0064060800f006a002c0678035a126279c46080e70001002e17b88c113664b4c2218dbf0016234c36c865d14824f4a013c0d31026009c01a834d09262c6201ac49315ed009e013881301a600643df81ad1639009e2f28813003203041a680cb15d2009c002802515f1009e379881301a6384c1db848705a60492012c6590cba2742011cbbf06ba2f5200cc0350046003c01380c12432006408b80468033003c90c8035004a27a45ee801901822f1c07380730f9e3aac885803906f601ac054937a8073029c2384035804a003c0738023004e01cc4a8802d2431008e012800f0182008c5e34019801e006456280c106e900660078025189227a461b80270c962f740608bc7002209ec32c90a510be0d4441c8a551d3630fc01d85d90612130c00c8c431ce500b65f080c1001e195c94b80ad027a47a403e81171081009e007802c804b00940078027005b0bbc0e98235042e3e22013c0cf004d00960128493004f003c90c4025801e312a011c00f018202f406a808d014e039c4a186530a0a01241f4802305de074c79b8e991fa6016c7ea80710f1e3f2412d83171f41008e05b80bd01aa1414060865300920fa4039809113d2033c3a68a7704b2090c7d78f191ece014c52c81e31535008605b80c3180500762b785730041003e06a80bd0046003c00a802d006a0d3417d80e7012a1be400e8355004a29aa00ec0b7012a131403f8057004e0d4c052857125322de4667801d0b9620ac4178cd110d21d4431186a4806b02dc073819f00ae011401a8aef15ee00e45784045816e025403f8bd3007315c4021909a806b039c0cf82e1006a30242b8808a806b02dc02b808b0d5215c442e80a117e500b600a8023017a039c060802d033e2ba45d98bb700ae0b8430a402d816e071c00a800f004602f407380c1005a0d3462a402d86a6009c62b8b6b06a2033c52f402780ae010c1a68079213500560128ab8801f003c87b8ab8801f011401c802300e6029c04680bd01ce030432990f7009203c402582e1069e014402b8351001e01dc04b802d1faa426c00a8f490ae23bfc01a810e801f030407b8023017a039c72a8515001e019c25c8fa1004e03e473b810480a3039c4ef404b9252025405288d2808b43dc0694039817a011487b8038808b039c05e80c10092040c1454039816e1dcc0608997016603c407b890904563cc2011c02300ca028c4f3402380e60244093401d80ae16ba007c067001d001e00e86590046039c07f80d5000e02dc01c805106ba0d340cf804517e6010c26b804a808b1dec24380450d61014604a807f008612f4833880d100e1a6497183530b8e2df42c48cc88073193c03d82f68047001404288d2803b43ec00e865901ce035405e80b70c9e036c3588997090e010c8a586c306a2490c52d401d8cb24d3432e801d000a31641a68bbe803b007403a89af159d0076567872500220d3462d40119d26192c13d801d241d00160608039000a19647334005816e19642ff80390016004402f8997000a193c358844100d1001632c85ff017a008c0158051000a010c3b680b080bf021401c40058cb2180402f80611f6600141d84051a00218047d4403d8ae6014201cc0c10022198c9a580110cc600e405b80d5002202f401586ef012a014c03f80c101ce315c62a804319b900e60608c5c8047366c05f83ea8023008c008866317b219b403a865900562f4c3228917062617fc3928aeb066e00e40558b4a807300ac18985ff050a08942c24023802219b4331865906261c9403a8031004600e43258031128a483c13d8fc7009a1b643868bc105861f1a01cc02b261a02aa011c0851e9d007608b896880230d340088601015e171417d83130dde17fc00e8727062e008c43488110a02038a011c02300fe12f407140238976145c04a80d7098a00f404c808d1e8900761a680110c02091c05780eb0fa61fdc44486ef05f60c7484e81c5016e01fc00e809501d2036408984c1107a0344406804300c613b401c802281d3171437780e921a100762e282fb0dde12f400e80f521e503ae057883701b3036494740e98a2e0344021807e80230d3405782fb0626)) (q (ReplayFast.packedGroup 5 0x14983883d0bde20c4328800b05a60dfc91086b88017042403a80030bca17bc0419307106a02f407280b9047a002c5f092270db202dc0028351017a030406780651c9228f452a84bf01360032005c003018204242f78083014e02f40cf8073000a3d947c4837b05d211c406e8b95011e0192002c0050006003a002caeb00222f745e98015001204245ea8005002e2bac5e9810917aa1714009880b108e002a00bc0b700fe03540214015816e2f4c03a80d500fe010c856883d101a004e05b807f20ce0082005d407001500460158000801703045d94009803a034c004801d01ce005c00c80150016003c008834d1026009c5f080250cb219744d78b1c8023005c00e80c11841002605b801d01ce005c00c800b0182003c00880090026034c0118be1004a2c1c5858b050dde007a012c0b70de60d3403f801f162d008e00e80d30926004e00e88128023007400780110026204a008c00b0182003c11a88c90021007600580c1001e000411a88c9003a008c008c64b04f600447998e77098601541a1944d0739008e05b80230182002c00e88c700022f8411a80e7002e00640078443004a0d34469807f18b2331c379801e804b02dc06086ef1f6e0d34121807f18aa007c5584023803a002c0008235002a0064060800f0cb2001432e8011022900760058001046a4bf40738015003201cc00e86590cba26bc0168dbe803b039c0058073000208d497e801d005a24a200ec01700320d3400e8577004302f404a401d803a006400a86f3006241c200fc01f005205fc2b98aad25f1007603980c10002002c11a92fd01ce005c0168ab0800302dc00e802701ca039c00b801901820d4c1a6807f247600043f783ad017a0e7c32c8a3701290006073801700020d54515401d802e006400a801d00420d4c1a6813300490086019801d002e006400a800b0182003c0028ea91ed622344ab875127b62d8c00982310c12124c6938020803b03041ac8023006a00e456780c112ae039c62a801700320054005865504620d5452b807d005e17540e0904d003a027201cc34d002d00d60118033802e03041a68c588047005c00c835d06a6008c012cb7b06aa124c5374023816e01fc060800b118e039c00b8019001e00141218fb708863ccc00987ef1f4248ec05e839f146e26fa010cab11b7e234c04480d2802f005c073819e802f005400c80c1002e279c0698aa10de6008401188d3004a00c470940278016030432a932901de51ac1c58241241203f2010c01713ce002c1ac8027046200842828cee804f0d6400c80c1002e2a8437980150016087417b80270063035402b402793ce2b346df8bc91106) (q (ReplayFast.packedGroup 4 0x354021835514e20ea403740018002002c469400d81a6002e06d800480030034067800b00560004007400b80160bda007c00b000600240158340801b204c00580112125002e05b8003038e002c06080031562033c567400b81aa000c00580bd0215002e00182fb018900160018ecd019e0bda001c009000a000c0698005005602ec57b4003800a204c002800901a602dc0028aef033e000c4f480870035001e0158008800b00440038005069e39d40678b56800f002405b800d0006002c0038c3f0b8a03546018043001e42b42f68075043a0102007c0b70006001c06a800d1806010c41e880d2222006c90c400d8006001c00580c1020d001e06080b7001a1794003800501aa002c0078e7b1112222c41b880710723a6c5fd8043215a01d405b8bfb000a44441a880371499003e05b8bbf176a17140218aa10bd2006c41e880d222100362f2806c8017035407381090bde1944005821d014e03040398005001a3aac2c18a0a801b001406080a700160874039800d001e0dec001819f01ca0ba400986db01be038435680c708e1004e00280c1014e002c10e8073001a003c1bd8003017a067c072801308e218dc063809f1ca1004e174800304221bfa007c00300e603947b4806b05d2084407086db0dfd0036132837f1cf1002e0cf810900ea) (ReplayFast.packedGroup 0 0xe000c1a680b7000601fc002800d044e000400481090016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33946 : (runProg 6 (evenMask 217) (s33946,get4 s33946 0) p33946).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h84 h90 h93 h96 h102 h108 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33946 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,(R (R Z7801 u52 52) u116 116),(R u1 Z4 1)⟩,⟨(R u1 Z819 1),Z4706,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u108 Z1846 108),(R Z5380 u90 90),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2632,Z6474,Z2632,Z2632⟩⟩,⟨⟨Z194,Z3868,Z194,Z194⟩,⟨(R u93 Z1067 93),Z5001,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2022 71),Z5501,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2857,Z6807,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z368 71),Z4222,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1256 u29 29),(R (R Z5087 u84 84) u90 90),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨Z2215,Z5783,Z2215,Z2215⟩,⟨(R u121 Z3048 121),Z7030,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4440 u96 96),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5245 u96 96),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2427,Z5986,Z2427,Z2427⟩,⟨Z3415,(R (R Z7486 u52 52) u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z871,(R Z4917 u84 84),Z871,Z871⟩,⟨(R u102 Z1899 102),(R Z5396 u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2719,Z6610,Z2719,Z2719⟩⟩,⟨⟨Z287,Z3963,Z287,Z287⟩,⟨(R Z1124 u94 94),Z5032,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u102 Z2059 102),(R Z5611 u96 96),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2878,(R Z6843 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z427 65),(R Z4279 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1366 u28 28),(R (R Z5125 u84 84) u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5816,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u126 Z3207 126),(R Z7134 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z663,(R Z4466 u96 96),Z663,Z663⟩,⟨Z1714,Z5292,Z1714,Z1714⟩,⟨Z2449,(R Z6062 u28 28),Z2449,Z2449⟩,⟨Z3472,(R (R Z7586 u52 52) u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3784,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z922,(R Z4940 u90 90),Z922,Z922⟩,⟨(R u102 Z1961 102),(R Z5412 u90 90),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2770 u125 125),Z6724,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4094,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),Z5050,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2091 57),(R Z5630 u96 96),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2945 57),(R (R Z6883 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4302 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u93 Z1490 93),(R Z5187 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5842,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R Z3263 u125 125),Z7273,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z720 7),Z4579,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u102 Z1755 102),(R Z5323 u90 90),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2504 u128 128),(R (R Z6162 u52 52) u116 116),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3524,(R (R Z7676 u52 52) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3829,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,Z4964,Z973,Z973⟩,⟨(R u7 Z1986 7),Z5449,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2829,Z6773,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z336 7),(R Z4142 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1200,(R Z5068 u84 84),Z1200,Z1200⟩,⟨Z2136,(R Z5648 u96 96),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6941,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z545,Z4350,Z545,Z545⟩,⟨Z1572,(R Z5207 u90 90),Z1572,Z1572⟩,⟨(R u126 Z2384 126),Z5864,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3357,(R (R Z7390 u52 52) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z768,Z4639,Z768,Z768⟩,⟨Z1799,(R Z5354 u90 90),Z1799,Z1799⟩,⟨(R u121 Z2551 121),Z6294,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3613,(R Z7745 u28 28),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3710,(R (R Z7825 u52 52) u116 116),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),Z4719,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 Z1855 108),(R Z5384 u90 90),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2639,Z6514,Z2639,Z2639⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3882,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u30 Z1078 30),Z5016,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2035,(R Z5589 u96 96),Z2035,Z2035⟩,⟨Z2863,Z6815,Z2863,Z2863⟩⟩,⟨⟨Z387,Z4239,Z387,Z387⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5096 u84 84),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u108 Z2221 108),Z5789,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u121 Z3058 121),Z7060,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4446 u96 96),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u1 Z1672 1),Z5272,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2431,Z6002,Z2431,Z2431⟩,⟨Z3425,(R (R Z7520 u52 52) u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z882,Z4922,Z882,Z882⟩,⟨(R u102 Z1905 102),(R Z5400 u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6654,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4058 u90 90),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1129,Z5036,Z1129,Z1129⟩,⟨(R u102 Z2068 102),(R Z5615 u96 96),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6849,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z440,(R Z4286 u90 90),Z440,Z440⟩,⟨Z1374,(R Z5163 u84 84),Z1374,Z1374⟩,⟨(R u108 Z2282 108),Z5821,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7165 u52 52) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z699 u94 94),Z4486,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1727,Z5303,Z1727,Z1727⟩,⟨Z2453,Z6090,Z2453,Z2453⟩,⟨Z3500,(R (R Z7610 u52 52) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3801,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z938,(R Z4945 u90 90),Z938,Z938⟩,⟨(R u102 Z1966 102),(R Z5416 u90 90),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6732,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4102,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),Z5054,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2099 57),(R Z5634 u96 96),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2949 121),Z6901,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4307 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5193 u90 90),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2330,Z5848,Z2330,Z2330⟩,⟨Z3321,(R (R Z7292 u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z733 71),Z4599,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1762,(R (R Z5340 u90 90) u96 96),Z1762,Z1762⟩,⟨(R u57 Z2518 57),(R Z6194 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,(R (R Z7703 u52 52) u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3835,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4983 u96 96),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u7 Z1993 7),Z5467,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2833,Z6781,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z340 7),(R Z4162 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1212,(R (R Z5073 u84 84) u90 90),Z1212,Z1212⟩,⟨(R (R Z2160 u44 44) u58 58),Z5688,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u57 Z3020 57),(R (R Z6969 u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4421 u96 96),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u93 Z1590 93),Z5214,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z5868,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3375,(R (R Z7442 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z780 u12 12),Z4650,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1815,(R Z5358 u90 90),Z1815,Z1815⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6330,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3635,(R Z7751 u28 28),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3718,(R (R Z7835 u52 52) u116 116),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R Z4904 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1867 u116 116),(R Z5388 u90 90),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2658,(R Z6542 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3886,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u30 Z1087 30),Z5020,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2048,(R Z5593 u96 96),Z2048,Z2048⟩,⟨Z2868,Z6823,Z2868,Z2868⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4261 u90 90) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5117 u84 84) u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2241,Z5796,Z2241,Z2241⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7074,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4451 u96 96),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1695 65),Z5276,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2438,(R (R Z6022 u52 52) u116 116),Z2438,Z2438⟩,⟨Z3441,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z909,Z4929,Z909,Z909⟩,⟨(R u102 Z1952 102),(R Z5404 u90 90),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z2745 u61 61),(R (R Z6702 u52 52) u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4069 u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1139 7),Z5040,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z2072 102),(R Z5619 u96 96),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R (R Z2925 u116 116) u128 128),(R (R Z6861 u52 52) u116 116),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z459,(R Z4291 u90 90),Z459,Z459⟩,⟨Z1390,(R Z5172 u84 84),Z1390,Z1390⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5829,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3254,(R Z7205 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R Z704 u94 94),Z4554,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u102 Z1743 102),Z5311,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6118,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3506,(R (R Z7621 u52 52) u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3808,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z958,(R Z4949 u90 90),Z958,Z958⟩,⟨(R u102 Z1972 102),(R Z5434 u96 96),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u126 Z2813 126),(R (R Z6746 u52 52) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4117,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),(R Z5058 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),(R Z5639 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2955 121),Z6924,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4312 u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5199 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2339,Z5854,Z2339,Z2339⟩,⟨Z3335,Z7302,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z742 71),Z4610,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1770,(R (R Z5345 u90 90) u96 96),Z1770,Z1770⟩,⟨(R u121 Z2535 121),Z6214,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3572,Z7715,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,⟨Z1046,(R Z4987 u96 96),Z1046,Z1046⟩,⟨(R u71 Z2007 71),Z5482,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2849,Z6785,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z344 7),(R Z4184 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1231 u84 84),(R (R Z5079 u84 84) u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u108 Z2173 108),Z5765,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u57 Z3030 57),Z7004,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4430 u96 96),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u93 Z1595 93),(R Z5237 u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2402,Z5954,Z2402,Z2402⟩,⟨Z3382,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z795 76),Z4666,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1819,(R Z5362 u90 90),Z1819,Z1819⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6374,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3647,(R (R (R Z7761 u28 28) u52 52) u116 116),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R Z4912 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1893 u38 38),(R Z5392 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2662 u116 116),(R (R (R Z6562 u28 28) u52 52) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z271 u38 38),(R Z3923 u96 96),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1108,Z5027,Z1108,Z1108⟩,⟨(R Z2054 u38 38),(R Z5597 u96 96),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2874,(R (R Z6837 u52 52) u116 116),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z418 65),(R Z4266 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1362 u28 28),(R (R Z5121 u84 84) u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 Z2273 108),Z5808,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u108 Z3107 108),(R (R Z7105 u52 52) u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z654,(R Z4458 u96 96),Z654,Z654⟩,⟨(R u65 Z1703 65),Z5286,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2443,Z6038,Z2443,Z2443⟩,⟨Z3447,(R (R Z7550 u52 52) u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3778,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z915 u90 90),Z4934,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 Z1956 102),(R Z5408 u90 90),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2761,Z6716,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z314 7),Z4082,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),Z5045,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2081,(R Z5625 u96 96),Z2081,Z2081⟩,⟨(R (R Z2930 u116 116) u128 128),Z6868,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4297 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5182 u84 84),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2295,Z5834,Z2295,Z2295⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7254 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),Z4567,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u102 Z1750 102),(R Z5319 u90 90),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u108 Z2487 108),Z6138,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3515,Z7636,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z967 u84 84),Z4956,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1976 102),(R Z5438 u96 96),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2825,(R (R Z6762 u52 52) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4128 u84 84) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1193,(R Z5064 u84 84),Z1193,Z1193⟩,⟨(R u121 Z2125 121),(R Z5643 u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2962 121),Z6931,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z526 76),Z4322,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1553,(R Z5203 u90 90),Z1553,Z1553⟩,⟨(R Z2346 u125 125),Z5858,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3351,Z7370,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z749 71),Z4622,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,(R (R Z5349 u90 90) u96 96),Z1788,Z1788⟩,⟨(R u121 Z2544 121),Z6234,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3579,(R Z7738 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3862,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1056,Z4992,Z1056,Z1056⟩,⟨(R u71 Z2016 71),Z5492,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2853,(R (R Z6791 u52 52) u116 116),Z2853,Z2853⟩⟩,⟨⟨(R u71 Z364 71),Z4194,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1235,(R (R Z5083 u84 84) u90 90),Z1235,Z1235⟩,⟨Z2207,Z5778,Z2207,Z2207⟩,⟨(R u57 Z3034 57),Z7019,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z4435 u96 96),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u30 Z1608 30),(R Z5241 u96 96),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2408,Z5970,Z2408,Z2408⟩,⟨Z3388,Z7471,Z3388,Z3388⟩⟩,⟨⟨(R Z808 u96 96),Z4688,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5376 u90 90),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2610 u116 116),(R Z6410 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3656,Z7779,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,(R (R Z7810 u52 52) u116 116),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),Z4710,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1848,(R Z5381 u90 90),Z1848,Z1848⟩,⟨(R Z2634 u52 52),(R (R Z6486 u52 52) u116 116),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3875,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1072,Z5012,Z1072,Z1072⟩,⟨(R u71 Z2023 71),Z5502,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2859,Z6810,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z369 71),Z4223,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5089 u84 84) u96 96),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u108 Z2216 108),Z5785,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u121 Z3055 121),(R (R Z7034 u52 52) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z621,(R Z4442 u96 96),Z621,Z621⟩,⟨Z1659,(R Z5246 u96 96),Z1659,Z1659⟩,⟨Z2428,(R Z5990 u28 28),Z2428,Z2428⟩,⟨Z3417,(R Z7491 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3754,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z875,(R Z4919 u84 84),Z875,Z875⟩,⟨(R u102 Z1900 102),(R Z5397 u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2731,(R (R Z6622 u52 52) u116 116),Z2731,Z2731⟩⟩,⟨⟨(R u102 Z288 102),(R Z4049 u84 84),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1126 u94 94),Z5033,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2062,(R Z5612 u96 96),Z2062,Z2062⟩,⟨Z2888,(R Z6845 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z430 65),(R Z4282 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1369,(R (R Z5126 u84 84) u96 96),Z1369,Z1369⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5817,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R (R Z7135 u28 28) u52 52) u116 116),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u30 Z664 30),(R Z4467 u96 96),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1715,Z5295,Z1715,Z1715⟩,⟨Z2450,Z6066,Z2450,Z2450⟩,⟨Z3475,(R Z7594 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3786,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,(R Z4942 u90 90),Z926,Z926⟩,⟨(R u102 Z1962 102),(R Z5413 u90 90),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2771 u125 125),Z6725,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4095,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),Z5051,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2093 57),(R Z5631 u96 96),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2946 57),(R Z6891 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z484,(R Z4303 u90 90),Z484,Z484⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5189 u84 84),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5844,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3317,Z7275,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z722 7),Z4587,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u102 Z1756 102),(R Z5324 u90 90),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2507,Z6178,Z2507,Z2507⟩,⟨Z3545,(R Z7692 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z976,(R Z4979 u96 96),Z976,Z976⟩,⟨(R u7 Z1987 7),Z5450,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2830,(R (R Z6777 u52 52) u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z337 7),(R Z4149 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1203,(R Z5070 u84 84),Z1203,Z1203⟩,⟨Z2145,(R Z5649 u96 96),Z2145,Z2145⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6954,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z573 76),Z4362,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1574 u29 29),(R Z5209 u96 96),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u126 Z2386 126),Z5865,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3359,(R (R Z7395 u52 52) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z774,Z4640,Z774,Z774⟩,⟨Z1805,(R Z5355 u90 90),Z1805,Z1805⟩,⟨Z2556,Z6298,Z2556,Z2556⟩,⟨Z3619,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3712,Z7826,(R u1 Z14 1)⟩,⟨(R u65 Z843 65),Z4722,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1857,(R Z5385 u90 90),Z1857,Z1857⟩,⟨Z2652,(R (R Z6526 u52 52) u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3883,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,Z5017,Z1079,Z1079⟩,⟨Z2036,(R Z5590 u96 96),Z2036,Z2036⟩,⟨Z2864,(R (R Z6816 u52 52) u116 116),Z2864,Z2864⟩⟩,⟨⟨(R u1 Z389 1),Z4240,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5097 u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u108 Z2222 108),Z5790,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u121 Z3059 121),Z7061,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4447 u96 96),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1689 65),Z5273,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2433,Z6006,Z2433,Z2433⟩,⟨Z3427,(R Z7522 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z883,(R Z4924 u96 96),Z883,Z883⟩,⟨Z1914,(R Z5401 u90 90),Z1914,Z1914⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6666 u52 52) u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4059 u90 90),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1132 7),Z5037,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z2069 102),(R Z5616 u96 96),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z2908,Z6853,Z2908,Z2908⟩⟩,⟨⟨Z447,(R Z4287 u90 90),Z447,Z447⟩,⟨Z1375,(R Z5166 u84 84),Z1375,Z1375⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5823,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7170 u52 52) u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z701 u94 94),Z4494,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1732,Z5308,Z1732,Z1732⟩,⟨Z2454,(R (R Z6094 u52 52) u116 116),Z2454,Z2454⟩,⟨Z3501,Z7613,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3803,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z940,(R Z4946 u90 90),Z940,Z940⟩,⟨(R u102 Z1968 102),(R Z5417 u90 90),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u126 Z2807 126),Z6733,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4107,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),Z5055,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2102 57),(R Z5636 u96 96),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2951 121),(R Z6907 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4308 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5195 u90 90) u96 96),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2332,Z5849,Z2332,Z2332⟩,⟨Z3323,(R Z7297 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z736 71),Z4602,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1765,(R (R Z5342 u90 90) u96 96),Z1765,Z1765⟩,⟨(R u57 Z2521 57),Z6198,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3560,Z7706,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3837,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4984 u96 96),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1995 7),Z5475,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2834,Z6782,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z341 7),(R Z4166 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1224,(R (R (R Z5075 u84 84) u90 90) u96 96),Z1224,Z1224⟩,⟨(R (R Z2161 u46 46) u58 58),Z5691,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3021 57),Z6984,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z4422 u96 96),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u93 Z1591 93),Z5216,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u126 Z2393 126),Z5869,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3376,(R Z7446 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z783 u12 12),Z4654,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1816,(R Z5359 u90 90),Z1816,Z1816⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6342 u52 52) u116 116),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3642,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R (R Z7846 u52 52) u116 116),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R (R Z4905 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z5389 u90 90),Z1871,Z1871⟩,⟨Z2659,(R Z6546 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z268,Z3899,Z268,Z268⟩,⟨Z1088,Z5021,Z1088,Z1088⟩,⟨Z2050,(R Z5594 u96 96),Z2050,Z2050⟩,⟨Z2869,Z6830,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4262 u90 90) u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1341,(R (R Z5118 u84 84) u96 96),Z1341,Z1341⟩,⟨(R u108 Z2269 108),Z5797,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7075,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z647,(R Z4454 u96 96),Z647,Z647⟩,⟨(R u65 Z1698 65),Z5277,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2439,Z6026,Z2439,Z2439⟩,⟨Z3443,(R (R Z7537 u52 52) u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4931,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1953 102),(R Z5405 u90 90),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2746,(R (R Z6710 u52 52) u116 116),Z2746,Z2746⟩⟩,⟨⟨(R u7 Z305 7),(R Z4070 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),Z5041,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2073,(R Z5620 u96 96),Z2073,Z2073⟩,⟨(R (R Z2926 u116 116) u128 128),Z6863,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4292 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1391,(R Z5176 u84 84),Z1391,Z1391⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5830,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3255,(R Z7217 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z705,Z4559,Z705,Z705⟩,⟨(R u102 Z1744 102),(R (R Z5314 u90 90) u96 96),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6122,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3509,(R (R Z7625 u52 52) u116 116),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3818,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z961,(R Z4950 u90 90),Z961,Z961⟩,⟨(R u102 Z1973 102),(R Z5435 u96 96),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z6754 u28 28),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4119,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,(R (R Z5060 u84 84) u96 96),Z1182,Z1182⟩,⟨(R u121 Z2119 121),(R Z5640 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2956 121),Z6925,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4318 u96 96),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5200 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2342 u125 125),Z5855,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3337,(R (R Z7305 u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z745 71),Z4611,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1771,(R (R Z5346 u90 90) u96 96),Z1771,Z1771⟩,⟨(R u121 Z2538 121),Z6222,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3574,(R (R Z7716 u52 52) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3859,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1051 93),(R Z4988 u96 96),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2010 71),Z5486,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2850,Z6786,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z361 71),(R Z4189 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1232 u96 96),(R (R Z5080 u84 84) u90 90),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u108 Z2177 108),Z5766,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u57 Z3031 57),Z7009,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4431 u96 96),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1597,(R Z5238 u96 96),Z1597,Z1597⟩,⟨Z2404,Z5958,Z2404,Z2404⟩,⟨Z3384,Z7458,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z797 76),Z4679,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1822,(R Z5373 u90 90),Z1822,Z1822⟩,⟨Z2596,Z6382,Z2596,Z2596⟩,⟨Z3649,(R (R (R Z7766 u28 28) u52 52) u116 116),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,(R Z4914 u84 84),Z859,Z859⟩,⟨(R Z1894 u38 38),(R Z5393 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2663 u116 116),Z6582,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R Z272 u38 38),Z3939,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1114,Z5028,Z1114,Z1114⟩,⟨Z2055,(R Z5608 u96 96),Z2055,Z2055⟩,⟨Z2875,(R Z6840 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z421 65),(R Z4274 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),(R (R Z5122 u84 84) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2274 108),Z5809,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z7126 u52 52) u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u30 Z655 30),(R Z4459 u96 96),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u65 Z1704 65),Z5287,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2444,Z6042,Z2444,Z2444⟩,⟨Z3469,(R (R Z7559 u52 52) u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3780,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4935,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u102 Z1957 102),(R Z5409 u90 90),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2766 u125 125),Z6718,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z4083,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),Z5046,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R Z5626 u96 96),Z2083,Z2083⟩,⟨(R u57 Z2939 57),(R (R Z6872 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z473,(R Z4298 u90 90),Z473,Z473⟩,⟨(R u93 Z1484 93),(R Z5183 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2310,Z5837,Z2310,Z2310⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R (R Z7255 u28 28) u52 52) u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z4570,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u102 Z1751 102),(R Z5320 u90 90),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2489,Z6142,Z2489,Z2489⟩,⟨Z3517,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z968 u84 84),Z4957,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1977,(R Z5439 u96 96),Z1977,Z1977⟩,⟨Z2826,Z6764,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4138 u84 84) u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1195,(R Z5065 u84 84),Z1195,Z1195⟩,⟨(R u121 Z2126 121),(R Z5644 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2963 121),(R Z6936 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z529 76),Z4330,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1558,(R Z5204 u90 90),Z1558,Z1558⟩,⟨(R u126 Z2377 126),Z5859,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3352,(R (R Z7375 u52 52) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z751 71),Z4627,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1789,(R (R Z5350 u90 90) u96 96),Z1789,Z1789⟩,⟨(R u121 Z2547 121),Z6242,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3606,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3863,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1058 93),Z4994,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2018 71),Z5496,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2854,Z6795,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z365 71),(R Z4203 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1239 57),(R (R Z5084 u84 84) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2210 u44 44),Z5779,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z3045 121),(R (R Z7020 u52 52) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z4436 u96 96),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u30 Z1609 30),(R Z5242 u96 96),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2409,Z5974,Z2409,Z2409⟩,⟨Z3390,(R (R Z7472 u52 52) u116 116),Z3390,Z3390⟩⟩,⟨⟨Z811,Z4691,Z811,Z811⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5377 u90 90),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2611,Z6422,Z2611,Z2611⟩,⟨Z3661,(R (R Z7780 u52 52) u116 116),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3707,(R (R Z7815 u52 52) u116 116),(R u1 Z6 1)⟩,⟨(R u1 Z825 1),Z4711,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u108 Z1849 108),(R Z5382 u90 90),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2635 u52 52),Z6502,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3880,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,Z5013,Z1076,Z1076⟩,⟨Z2024,Z5506,Z2024,Z2024⟩,⟨Z2860,Z6811,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z370 71),Z4231,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1276 121),(R Z5092 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2217 108),Z5786,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u121 Z3056 121),Z7035,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4443 u96 96),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u1 Z1663 1),Z5268,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2429,Z5994,Z2429,Z2429⟩,⟨Z3422,(R (R Z7499 u52 52) u116 116),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z877,(R Z4920 u84 84),Z877,Z877⟩,⟨(R u102 Z1902 102),(R Z5398 u90 90),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2732,Z6634,Z2732,Z2732⟩⟩,⟨⟨(R u102 Z289 102),Z4055,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1127 u94 94),Z5034,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2064,(R Z5613 u96 96),Z2064,Z2064⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z6846 u28 28) u52 52) u116 116),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4283 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1372,(R Z5153 u84 84),Z1372,Z1372⟩,⟨(R u108 Z2280 108),Z5818,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3211,(R (R Z7150 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z680,Z4474,Z680,Z680⟩,⟨Z1720,Z5301,Z1720,Z1720⟩,⟨Z2451,Z6074,Z2451,Z2451⟩,⟨Z3495,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3787,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z928,(R Z4943 u90 90),Z928,Z928⟩,⟨(R u102 Z1963 102),(R Z5414 u90 90),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u126 Z2800 126),Z6728,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4096,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),Z5052,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),(R Z5632 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2947 57),Z6894,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4304 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5191 u84 84),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2321 u61 61),Z5845,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3318,(R (R Z7276 u52 52) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z723 7),Z4590,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u102 Z1757 102),(R Z5325 u90 90),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u57 Z2509 57),Z6182,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3546,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3831,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,(R Z4981 u96 96),Z982,Z982⟩,⟨(R u7 Z1990 7),Z5451,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2831,Z6779,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z338 7),(R Z4150 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1205,(R Z5071 u84 84),Z1205,Z1205⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5651 u96 96),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3018,Z6964,Z3018,Z3018⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4364,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R Z1577 u29 29),Z5210,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z5866,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3372,(R (R Z7409 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z778,Z4642,Z778,Z778⟩,⟨Z1813,(R Z5356 u90 90),Z1813,Z1813⟩,⟨Z2560,Z6302,Z2560,Z2560⟩,⟨Z3620,(R Z7748 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3713,(R (R Z7830 u52 52) u116 116),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),Z4727,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 Z1859 108),(R Z5386 u90 90),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2655,(R Z6534 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3884,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u30 Z1081 30),Z5018,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2038,(R Z5591 u96 96),Z2038,Z2038⟩,⟨Z2865,Z6818,Z2865,Z2865⟩⟩,⟨⟨(R u1 Z392 1),Z4248,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1293 30),(R Z5100 u84 84),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u108 Z2223 108),Z5791,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u121 Z3060 121),Z7063,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u93 Z637 93),(R Z4448 u96 96),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u65 Z1692 65),Z5274,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2435,Z6010,Z2435,Z2435⟩,⟨Z3428,(R Z7524 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z887,Z4925,Z887,Z887⟩,⟨Z1923,(R Z5402 u90 90),Z1923,Z1923⟩,⟨(R (R Z2743 u54 54) u61 61),Z6678,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4060 u90 90),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u7 Z1135 7),Z5038,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z2070 102),(R Z5617 u96 96),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2914,(R (R Z6854 u52 52) u116 116),Z2914,Z2914⟩⟩,⟨⟨Z450,(R Z4288 u90 90),Z450,Z450⟩,⟨Z1378,(R Z5169 u84 84),Z1378,Z1378⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5825,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7178 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),Z4506,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1735 u38 38),Z5309,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2463,Z6098,Z2463,Z2463⟩,⟨Z3503,Z7615,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3805,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z942,(R Z4947 u90 90),Z942,Z942⟩,⟨(R u102 Z1969 102),(R Z5431 u96 96),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u126 Z2809 126),(R Z6738 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4111,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),Z5056,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2112 121),(R Z5637 u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2952 121),Z6921,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4310 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5196 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2334,Z5852,Z2334,Z2334⟩,⟨Z3324,Z7299,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z739 71),Z4606,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1767,(R (R Z5343 u90 90) u96 96),Z1767,Z1767⟩,⟨(R u57 Z2522 57),Z6202,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3564,(R (R Z7710 u52 52) u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3840,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,(R Z4985 u96 96),Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z5476,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2836,(R Z6783 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z342 7),(R Z4170 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5076 u84 84) u90 90),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5758,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3022 57),(R (R Z6990 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z4423 u96 96),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u93 Z1592 93),Z5218,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z5871,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3378,(R Z7448 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z785 76),Z4659,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1817,(R Z5360 u90 90),Z1817,Z1817⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6362 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3644,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3721,(R (R Z7848 u52 52) u116 116),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R (R Z4908 u84 84) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1885,(R Z5390 u90 90),Z1885,Z1885⟩,⟨(R Z2660 u116 116),(R Z6550 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R Z269 u38 38),(R Z3903 u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1103,Z5022,Z1103,Z1103⟩,⟨(R Z2052 u38 38),(R Z5595 u96 96),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2872,Z6831,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4263 u90 90) u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1355,(R (R Z5119 u84 84) u96 96),Z1355,Z1355⟩,⟨(R u108 Z2271 108),Z5800,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7077,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z652,(R Z4455 u96 96),Z652,Z652⟩,⟨(R u65 Z1700 65),Z5282,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2440,Z6030,Z2440,Z2440⟩,⟨Z3445,Z7547,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z35,Z3775,Z35,Z35⟩,⟨(R (R Z912 u84 84) u90 90),Z4932,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u102 Z1954 102),(R Z5406 u90 90),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2757,Z6713,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z306 7),(R Z4071 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),Z5042,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2075,(R Z5621 u96 96),Z2075,Z2075⟩,⟨(R Z2928 u128 128),Z6866,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4294 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1393,(R Z5180 u84 84),Z1393,Z1393⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5831,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3256,(R (R Z7225 u52 52) u116 116),Z3256,Z3256⟩⟩,⟨⟨(R u7 Z707 7),Z4562,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1746,(R Z5317 u90 90),Z1746,Z1746⟩,⟨(R u108 Z2481 108),(R Z6130 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3510,(R (R Z7630 u52 52) u116 116),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z964 u84 84),(R Z4951 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1974 102),(R Z5436 u96 96),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u126 Z2816 126),Z6757,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4123 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1189,(R Z5061 u84 84),Z1189,Z1189⟩,⟨(R u121 Z2121 121),(R Z5641 u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2957 121),Z6927,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4319 u96 96),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5201 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2344 u125 125),Z5856,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3339,(R Z7355 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z746 71),Z4614,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1773,(R (R Z5347 u90 90) u96 96),Z1773,Z1773⟩,⟨(R u121 Z2541 121),(R (R Z6226 u52 52) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,(R (R Z7725 u52 52) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3860,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1053,(R Z4989 u96 96),Z1053,Z1053⟩,⟨(R u71 Z2012 71),Z5488,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2851,Z6787,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z362 71),(R Z4190 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5081 u84 84) u90 90),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2187,Z5774,Z2187,Z2187⟩,⟨(R u57 Z3032 57),(R (R Z7014 u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z4432 u96 96),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1598,(R Z5239 u96 96),Z1598,Z1598⟩,⟨Z2406,Z5962,Z2406,Z2406⟩,⟨Z3385,(R (R Z7459 u52 52) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z799,Z4682,Z799,Z799⟩,⟨Z1825,(R Z5374 u90 90),Z1825,Z1825⟩,⟨(R Z2607 u116 116),(R (R Z6394 u52 52) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3651,(R (R (R Z7768 u28 28) u52 52) u116 116),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,(R Z4915 u84 84),Z864,Z864⟩,⟨Z1897,(R Z5394 u90 90),Z1897,Z1897⟩,⟨(R Z2664 u116 116),(R (R Z6594 u52 52) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z285,Z3947,Z285,Z285⟩,⟨Z1121,Z5029,Z1121,Z1121⟩,⟨(R u102 Z2057 102),(R Z5609 u96 96),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z2876,(R Z6841 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z422 65),(R Z4275 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R (R Z5123 u84 84) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5810,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u126 Z3204 126),(R Z7130 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z657,(R Z4462 u96 96),Z657,Z657⟩,⟨Z1706,Z5288,Z1706,Z1706⟩,⟨Z2446,Z6050,Z2446,Z2446⟩,⟨Z3470,(R (R Z7564 u52 52) u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3782,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,(R Z4937 u90 90),Z917,Z917⟩,⟨(R u102 Z1959 102),(R Z5410 u90 90),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2767 u125 125),Z6720,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z4086,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),Z5047,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),(R Z5628 u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2940 57),(R (R Z6876 u52 52) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4299 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u93 Z1485 93),(R Z5184 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5838,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7265,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4575,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1752,(R Z5321 u90 90),Z1752,Z1752⟩,⟨(R u108 Z2491 108),Z6150,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3519,Z7668,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3827,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z969,Z4959,Z969,Z969⟩,⟨(R u7 Z1981 7),(R Z5440 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2827,(R Z6769 u28 28),Z2827,Z2827⟩⟩,⟨⟨Z334,(R (R Z4139 u84 84) u96 96),Z334,Z334⟩,⟨Z1197,(R Z5066 u84 84),Z1197,Z1197⟩,⟨(R u121 Z2128 121),(R Z5645 u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6938,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z531,Z4334,Z531,Z531⟩,⟨Z1560,(R Z5205 u90 90),Z1560,Z1560⟩,⟨(R u126 Z2380 126),Z5861,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3353,Z7378,Z3353,Z3353⟩⟩,⟨⟨Z754,Z4635,Z754,Z754⟩,⟨Z1791,(R (R Z5351 u90 90) u96 96),Z1791,Z1791⟩,⟨(R u121 Z2548 121),(R Z6254 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3610,(R Z7741 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3864,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u93 Z1060 93),Z4995,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2019 71),Z5497,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2855,(R Z6796 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z366 71),Z4214,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1250 57),(R (R Z5085 u84 84) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2212 u44 44),Z5780,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z3046 121),Z7028,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4438 u96 96),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1614,(R Z5243 u96 96),Z1614,Z1614⟩,⟨Z2413,Z5978,Z2413,Z2413⟩,⟨Z3412,(R (R Z7477 u52 52) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z814 1),Z4698,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5378 u90 90),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2612 u116 116),Z6426,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3663,Z7788,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3708,(R (R Z7817 u52 52) u116 116),(R u1 Z7 1)⟩,⟨(R u1 Z827 1),Z4716,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1851,(R Z5383 u90 90),Z1851,Z1851⟩,⟨(R Z2637 u52 52),Z6506,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3881,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,Z5014,Z1077,Z1077⟩,⟨Z2030,(R Z5588 u96 96),Z2030,Z2030⟩,⟨Z2862,Z6812,Z2862,Z2862⟩⟩,⟨⟨Z386,Z4236,Z386,Z386⟩,⟨(R u121 Z1277 121),(R Z5095 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2220 108),Z5787,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u121 Z3057 121),(R Z7058 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z629,(R Z4445 u96 96),Z629,Z629⟩,⟨(R u1 Z1666 1),Z5269,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2430,Z5998,Z2430,Z2430⟩,⟨Z3424,Z7514,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3757,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z879,(R Z4921 u90 90),Z879,Z879⟩,⟨(R u102 Z1903 102),(R Z5399 u90 90),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2735,(R (R Z6646 u52 52) u116 116),Z2735,Z2735⟩⟩,⟨⟨Z290,(R Z4057 u90 90),Z290,Z290⟩,⟨(R Z1128 u94 94),Z5035,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u102 Z2067 102),(R Z5614 u96 96),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6848,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z436,(R Z4284 u90 90),Z436,Z436⟩,⟨Z1373,(R Z5162 u84 84),Z1373,Z1373⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5820,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3231,(R (R Z7156 u52 52) u116 116),Z3231,Z3231⟩⟩,⟨⟨Z683,Z4478,Z683,Z683⟩,⟨Z1726,Z5302,Z1726,Z1726⟩,⟨Z2452,Z6082,Z2452,Z2452⟩,⟨Z3498,(R (R Z7603 u52 52) u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z932,(R Z4944 u90 90),Z932,Z932⟩,⟨(R u102 Z1965 102),(R Z5415 u90 90),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u126 Z2803 126),(R (R Z6729 u52 52) u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4098,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),Z5053,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2097 57),(R Z5633 u96 96),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6899 u52 52) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z493,(R Z4306 u90 90),Z493,Z493⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5192 u84 84),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2325,Z5846,Z2325,Z2325⟩,⟨Z3319,(R (R Z7285 u52 52) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z725 7),Z4594,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,(R Z5326 u90 90),Z1758,Z1758⟩,⟨(R u57 Z2512 57),Z6186,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3547,Z7698,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3833,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4982 u96 96),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1992 7),Z5453,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2832,Z6780,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z339 7),(R Z4154 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1207,(R Z5072 u84 84),Z1207,Z1207⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5652 u96 96),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3019 57),Z6966,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4366,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R Z1579 u29 29),Z5212,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u126 Z2390 126),Z5867,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3373,(R (R Z7421 u52 52) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R Z779 u12 12),Z4647,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1814,(R Z5357 u90 90),Z1814,Z1814⟩,⟨Z2570,(R Z6310 u28 28),Z2570,Z2570⟩,⟨Z3632,(R Z7749 u28 28),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3716,(R (R Z7832 u52 52) u116 116),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),Z4730,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 Z1862 108),(R Z5387 u90 90),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2657,(R Z6538 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3885,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,Z5019,Z1082,Z1082⟩,⟨Z2047,(R Z5592 u96 96),Z2047,Z2047⟩,⟨Z2866,Z6822,Z2866,Z2866⟩⟩,⟨⟨(R u1 Z395 1),Z4252,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u30 Z1305 30),(R (R Z5115 u84 84) u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u108 Z2224 108),Z5794,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3071,(R Z7072 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u93 Z641 93),(R Z4450 u96 96),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1694 65),Z5275,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2437,Z6018,Z2437,Z2437⟩,⟨Z3430,(R Z7526 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,Z4927,Z897,Z897⟩,⟨(R u102 Z1951 102),(R Z5403 u90 90),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6682 u52 52) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z294,Z4062,Z294,Z294⟩,⟨(R u7 Z1137 7),Z5039,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z2071 102),(R Z5618 u96 96),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2920,Z6857,Z2920,Z2920⟩⟩,⟨⟨Z458,(R Z4290 u90 90),Z458,Z458⟩,⟨Z1389,(R Z5170 u84 84),Z1389,Z1389⟩,⟨(R u108 Z2285 108),Z5827,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7200 u52 52) u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z703 u94 94),Z4510,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1741,Z5310,Z1741,Z1741⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6114,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3505,(R (R Z7616 u52 52) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3806,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z954,(R Z4948 u90 90),Z954,Z954⟩,⟨(R u102 Z1971 102),(R Z5433 u96 96),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6741,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4114,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),(R (R Z5057 u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),(R Z5638 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2953 121),(R Z6922 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z519,(R Z4311 u90 90),Z519,Z519⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5198 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2336,Z5853,Z2336,Z2336⟩,⟨Z3326,Z7300,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z740 71),Z4607,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1768,(R (R Z5344 u90 90) u96 96),Z1768,Z1768⟩,⟨(R u57 Z2525 57),Z6206,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3568,Z7713,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3854,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1044 u29 29),(R Z4986 u96 96),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1997 7),Z5479,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2848,Z6784,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z343 7),(R Z4182 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5078 u84 84) u90 90),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u108 Z2164 108),Z5759,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u57 Z3029 57),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z4429 u96 96),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u93 Z1594 93),(R Z5235 u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2401,Z5872,Z2401,Z2401⟩,⟨Z3380,(R Z7450 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z788,Z4662,Z788,Z788⟩,⟨Z1818,(R Z5361 u90 90),Z1818,Z1818⟩,⟨(R (R Z2585 u54 54) u58 58),Z6370,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3645,(R Z7760 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R Z4911 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1888,(R Z5391 u90 90),Z1888,Z1888⟩,⟨(R Z2661 u116 116),(R Z6558 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R Z270 u38 38),(R Z3911 u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1105,Z5023,Z1105,Z1105⟩,⟨(R Z2053 u38 38),(R Z5596 u96 96),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2873,Z6833,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4264 u90 90) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R (R Z5120 u84 84) u96 96),Z1358,Z1358⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5806,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7079,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z653,(R Z4456 u96 96),Z653,Z653⟩,⟨(R u65 Z1701 65),Z5285,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2441,Z6034,Z2441,Z2441⟩,⟨Z3446,Z7549,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4933,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1955 102),(R Z5407 u90 90),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2758,Z6715,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z310 7),(R Z4072 u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1145 7),Z5044,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2076,(R Z5622 u96 96),Z2076,Z2076⟩,⟨(R (R Z2929 u116 116) u128 128),(R (R Z6867 u52 52) u116 116),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4295 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u76 Z1430 76),(R Z5181 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u108 Z2289 108),Z5832,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3257,(R (R Z7246 u52 52) u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z710 7),Z4563,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u102 Z1749 102),(R Z5318 u90 90),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u108 Z2485 108),Z6134,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3512,(R (R Z7632 u52 52) u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z966 u84 84),(R Z4953 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1975 102),(R Z5437 u96 96),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6761,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4125 u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1191,(R Z5063 u84 84),Z1191,Z1191⟩,⟨(R u121 Z2123 121),(R Z5642 u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2961 121),Z6929,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4320 u96 96),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5202 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2345 u125 125),Z5857,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3341,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z748 71),Z4618,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1787,(R (R Z5348 u90 90) u96 96),Z1787,Z1787⟩,⟨(R u121 Z2542 121),Z6230,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3577,Z7731,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z164,Z3861,Z164,Z164⟩,⟨(R u93 Z1054 93),(R Z4990 u96 96),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2013 71),Z5489,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2852,Z6790,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z363 71),(R Z4191 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5082 u84 84) u90 90),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2189,Z5776,Z2189,Z2189⟩,⟨(R u57 Z3033 57),Z7017,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z4434 u96 96),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R Z1604 u96 96),(R Z5240 u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2407,Z5966,Z2407,Z2407⟩,⟨Z3386,(R (R Z7466 u52 52) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z802 76),Z4683,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1831,(R Z5375 u90 90),Z1831,Z1831⟩,⟨(R Z2608 u116 116),Z6402,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3653,Z7777,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z868,(R Z4916 u84 84),Z868,Z868⟩,⟨(R u102 Z1898 102),(R Z5395 u90 90),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2665,Z6602,Z2665,Z2665⟩⟩,⟨⟨(R u102 Z286 102),Z3955,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1123 u94 94),Z5030,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u102 Z2058 102),(R Z5610 u96 96),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2877,(R Z6842 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z424 65),(R Z4278 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),(R (R Z5124 u84 84) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2276 108),Z5814,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u126 Z3205 126),(R Z7132 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u30 Z658 30),(R Z4463 u96 96),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1712,Z5289,Z1712,Z1712⟩,⟨Z2448,Z6058,Z2448,Z2448⟩,⟨Z3471,(R (R Z7566 u52 52) u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3783,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z919,(R (R Z4939 u90 90) u96 96),Z919,Z919⟩,⟨(R u102 Z1960 102),(R Z5411 u90 90),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2769 u125 125),Z6723,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4091,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),Z5048,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),(R Z5629 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2941 57),(R (R Z6881 u52 52) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4300 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u93 Z1487 93),(R Z5186 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5841,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7270 u52 52) u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4578,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1754,(R Z5322 u90 90),Z1754,Z1754⟩,⟨(R u108 Z2498 108),Z6158,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3521,(R (R Z7671 u52 52) u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z88,Z3828,Z88,Z88⟩,⟨Z971,Z4960,Z971,Z971⟩,⟨(R u7 Z1984 7),(R Z5441 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2828,Z6772,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4140 u84 84) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1198,(R Z5067 u84 84),Z1198,Z1198⟩,⟨Z2131,(R Z5647 u96 96),Z2131,Z2131⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6939,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z535,Z4342,Z535,Z535⟩,⟨Z1571,(R Z5206 u90 90),Z1571,Z1571⟩,⟨(R u126 (R u102 Z2382 102) 126),Z5863,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3355,Z7380,Z3355,Z3355⟩⟩,⟨⟨Z758,Z4638,Z758,Z758⟩,⟨Z1797,(R Z5353 u90 90),Z1797,Z1797⟩,⟨(R u121 Z2550 121),Z6266,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3611,(R Z7743 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3866,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1064 93),Z5000,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2021 71),Z5498,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2856,(R (R Z6804 u52 52) u116 116),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z367 71),Z4215,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1251 57),(R (R Z5086 u84 84) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2213 u44 44),Z5782,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u121 Z3047 121),(R (R Z7029 u52 52) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z599,(R Z4439 u96 96),Z599,Z599⟩,⟨(R u30 Z1620 30),(R Z5244 u96 96),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2426,Z5982,Z2426,Z2426⟩,⟨Z3413,(R (R Z7481 u52 52) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z817 1),Z4702,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1845,(R Z5379 u90 90),Z1845,Z1845⟩,⟨Z2613,(R (R Z6442 u52 52) u116 116),Z2613,Z2613⟩,⟨Z3689,Z7800,Z3689,Z3689⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33946 ok33946)
