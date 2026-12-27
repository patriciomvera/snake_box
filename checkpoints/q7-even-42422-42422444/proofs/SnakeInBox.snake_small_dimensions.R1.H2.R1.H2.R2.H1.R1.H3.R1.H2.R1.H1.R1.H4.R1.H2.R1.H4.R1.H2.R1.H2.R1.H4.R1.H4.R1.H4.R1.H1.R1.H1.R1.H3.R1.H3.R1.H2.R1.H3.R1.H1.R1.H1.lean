import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s36220 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277083) (lf 104460584681534) (lf 90117)) (node (lf 1008911880453030032) (lf 1053965467167572064) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 12953559213) (lf 8855419034664868462636) (lf 12953559213) (lf 12953559213)) (node (lf 12913153249393756520478) (lf 8855491115348650704982) (lf 12913153249393756520478) (lf 12913153249393756520478))) (node (node (lf 221195) (lf 3178833) (lf 221195) (lf 221195)) (node (lf 11879620745) (lf 864774696439644184) (lf 11879620745) (lf 11879620745)) (node (lf 55530236715013) (lf 8633913996089433210934) (lf 55530236715013) (lf 55530236715013)) (node (lf 131407143297191) (lf 891813890416492552) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7748434236364146507923) (lf 1026904286984699928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 837768490630152220) (lf 16040452263) (lf 16040452263)) (node (lf 58829979623499) (lf 8412697184591615311930) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194287) (lf 792710506137124876) (lf 16175194287) (lf 16175194287))) (node (node (lf 85232590957989897410068490) (lf 1008906381149601846) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638307581975) (lf 1080981565829988380) (lf 34638307581975) (lf 34638307581975)) (node (lf 12470404365078690807826) (lf 9150548940839411433544) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 17181909238) (lf 82470352125974) (lf 17181909238) (lf 17181909238)))) (node (node (node (lf 1335431) (lf 3162411) (lf 111057654448202) (lf 1335431)) (node (lf 8338730055520019054755) (lf 1117024658043895920) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691372719) (lf 8412553066105004310580) (lf 106115691372719) (lf 106115691372719)) (node (lf 140752589553824) (lf 8855464099248444571744) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 385031) (lf 3424613) (lf 385031) (lf 385031)) (node (lf 129204361732267) (lf 9150485864056349065240) (lf 129204361732267) (lf 129204361732267)) (node (lf 98531217821732469624815622) (lf 981884780365316150) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738633) (lf 74773770731528) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 30238650343447) (lf 123154362794012) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953460909) (lf 1008906378532012060) (lf 12953460909) (lf 12953460909)) (node (lf 42336231399437) (lf 7896107289032050409536) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792259289136) (lf 675621314945531924) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 2214830101) (lf 105558217064459) (lf 2214830101) (lf 2214830101)) (node (lf 105015642841239) (lf 1117018059967332380) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106587207) (lf 8855473093253559795784) (lf 48934106587207) (lf 48934106587207)) (node (lf 17181819070) (lf 101165807894560) (lf 17181819070) (lf 17181819070)))) (node (node (node (lf 10000343173) (lf 3424565) (lf 10000343173) (lf 10000343173)) (node (lf 12148121765) (lf 7379472332187444281368) (lf 12148121765) (lf 12148121765)) (node (lf 106115691421881) (lf 963869282075770932) (lf 106115691421881) (lf 106115691421881)) (node (lf 15772442787) (lf 6272523563778688778248) (lf 15772442787) (lf 15772442787))) (node (node (lf 1187857) (lf 3408241) (lf 1187857) (lf 1187857)) (node (lf 1351106279510458380) (lf 8265123213309972791320) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535120453701) (lf 8634058111277509328950) (lf 44535120453701) (lf 44535120453701)) (node (lf 129207851638955) (lf 666609716570521612) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7896026205551489900678) (lf 94563100622859) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3691405347) (lf 900825483422728220) (lf 3691405347) (lf 3691405347)) (node (lf 14027448523) (lf 8634040102376557953088) (lf 14027448523) (lf 14027448523)) (node (lf 811059) (lf 693636812966674454) (lf 811059) (lf 811059))) (node (node (lf 12819112095) (lf 1053952273028038728) (lf 12819112095) (lf 12819112095)) (node (lf 12416639129) (lf 7896044227642150830124) (lf 12416639129) (lf 12416639129)) (node (lf 1108003719927611542) (lf 1026943867054456908) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260675) (lf 891803992664358950) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1237127) (lf 3408193) (lf 1237127) (lf 1237127)) (node (lf 10847144912193109417990) (lf 8855247886883911794712) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5033730115) (lf 8855419039062914973748) (lf 5033730115) (lf 5033730115)) (node (lf 1062975421309026468) (lf 675614716802023432) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 14027202705) (lf 3187075) (lf 14027202705) (lf 14027202705)) (node (lf 4228259887) (lf 8855473066865280729112) (lf 4228259887) (lf 4228259887)) (node (lf 57730333810761) (lf 8855301948771138011194) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129856897103) (lf 693631315408535564) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 88520954929301) (lf 963869285364187188) (lf 88520954929301) (lf 88520954929301)) (node (lf 169328347742228) (lf 1053952271081603100) (lf 169328347742228) (lf 169328347742228)) (node (lf 132505178595529) (lf 9150620994035402981440) (lf 132505178595529) (lf 132505178595529)) (node (lf 7986667575) (lf 7453250300183650320406) (lf 7986667575) (lf 7986667575))) (node (node (lf 87045020344130017658339344) (lf 1026938371845161046) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1414162721943142426) (lf 1026915279751970860) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909840411) (lf 8486484176279750525014) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 96764003287088) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 155659) (lf 3211553) (lf 936856480538820676) (lf 155659)) (node (lf 2886000675) (lf 1117015861950873696) (lf 2886000675) (lf 2886000675)) (node (lf 35738356244535) (lf 8486529189186280128556) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 8634085152666482901082) (lf 1843297) (lf 1843297))) (node (node (lf 42334217805837) (lf 3277139) (lf 42334217805837) (lf 42334217805837)) (node (lf 101166882275492) (lf 8412580072309605793816) (lf 101166882275492) (lf 101166882275492)) (node (lf 125907571876035) (lf 8412580088802280210486) (lf 125907571876035) (lf 125907571876035)) (node (lf 1071983720075411622) (lf 101164197412872) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 29139004465171) (lf 1080947482513244184) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416605713) (lf 963869282075574300) (lf 35737416605713) (lf 35737416605713)) (node (lf 129206509461699) (lf 9150566947541339553850) (lf 129206509461699) (lf 129206509461699)) (node (lf 16040943791) (lf 855760900920426508) (lf 16040943791) (lf 16040943791))) (node (node (lf 102265185853586) (lf 1035927978913873974) (lf 102265185853586) (lf 102265185853586)) (node (lf 11437512784544503578646) (lf 1035947767908483100) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728659) (lf 8634058121173113978952) (lf 1728659) (lf 1728659)) (node (lf 17181909176) (lf 7305631313796454940698) (lf 17181909176) (lf 17181909176)))) (node (node (node (lf 1597603) (lf 3375405) (lf 6980091992) (lf 1597603)) (node (lf 55528894275619) (lf 837753097467166744) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953575583) (lf 7896071253637961613364) (lf 12953575583) (lf 12953575583)) (node (lf 7181475939) (lf 8634112179761805312100) (lf 7181475939) (lf 7181475939))) (node (node (lf 81605370723245044590002182) (lf 3408231) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129205167022243) (lf 1026904284635693080) (lf 129205167022243) (lf 129205167022243)) (node (lf 127007083520195) (lf 1053942375476985910) (lf 127007083520195) (lf 127007083520195)) (node (lf 61030076604459) (lf 5682263784414951669772) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 84023517546408279848181766) (lf 128649974218759) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 132504104607917) (lf 1080963973643681820) (lf 132504104607917) (lf 132504104607917)) (node (lf 5167947789) (lf 963875879145537600) (lf 5167947789) (lf 5167947789)) (node (lf 132507191877809) (lf 828750302298767380) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214846491) (lf 1035933474257108999) (lf 2214846491) (lf 2214846491)) (node (lf 135801968320663) (lf 1080992560946429980) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641470535) (lf 1008923970718318668) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105569) (lf 87967910264864) (lf 2105569) (lf 2105569)))) (node (node (node (lf 11074117765) (lf 3408183) (lf 11074117765) (lf 11074117765)) (node (lf 15369412773) (lf 8412490000317058220056) (lf 15369412773) (lf 15369412773)) (node (lf 141300197744825) (lf 1035926877187440692) (lf 141300197744825) (lf 141300197744825)) (node (lf 55531981545509) (lf 5534689829625983565832) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 3288604689) (lf 3539313) (lf 3288604689) (lf 3288604689)) (node (lf 130304007577771) (lf 8855419023669752184856) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933703852103) (lf 8486511180285328752694) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071985919098699946) (lf 5903633720499123699724) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 13745439023113) (lf 1008900880973791243) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148170915) (lf 1008911876090232860) (lf 12148170915) (lf 12148170915)) (node (lf 16040714443) (lf 8412697187890150195264) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 720658409657204758) (lf 2023635) (lf 2023635))) (node (node (lf 855771900802187414) (lf 123151745384459) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12416622745) (lf 864785691555921964) (lf 12416622745) (lf 12416622745)) (node (lf 66526963769431) (lf 1117015860944044108) (lf 66526963769431) (lf 66526963769431)) (node (lf 3482023) (lf 91266445148198) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40133852209157) (lf 3547567) (lf 40133852209157) (lf 40133852209157)) (node (lf 12282355879) (lf 8264961083723387158552) (lf 12282355879) (lf 12282355879)) (node (lf 13624713411) (lf 8634085131775761973300) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 693629115311538184) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5570207763) (lf 117656804573195) (lf 5570207763) (lf 5570207763)) (node (lf 7449468971) (lf 864785690750451740) (lf 7449468971) (lf 7449468971)) (node (lf 99135754527527676485877828) (lf 9150485882748046737466) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13503521126143666995246) (lf 720652912099065868) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 101715094462601) (lf 1026919677798285323) (lf 101715094462601) (lf 101715094462601)) (node (lf 99517816152213) (lf 119852807847964) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178546321) (lf 1008916274136842312) (lf 132505178546321) (lf 132505178546321)) (node (lf 16712130743) (lf 855785094336987158) (lf 16712130743) (lf 16712130743))) (node (node (lf 106113677910169) (lf 1080981567373705302) (lf 106113677910169) (lf 106113677910169)) (node (lf 105015911276699) (lf 1116987273641558060) (lf 105015911276699) (lf 105015911276699)) (node (lf 14698496154) (lf 8412724221582542372950) (lf 14698496154) (lf 14698496154)) (node (lf 3178773) (lf 104465953521726) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548883) (lf 3195173) (lf 909835983359918150) (lf 548883)) (node (lf 11476967587) (lf 1053967664244621323) (lf 11476967587) (lf 11476967587)) (node (lf 96111964126363120197550110) (lf 8634112148975479734316) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510288977) (lf 8855464095949909688410) (lf 6510288977) (lf 6510288977))) (node (node (lf 11543904397) (lf 3195229) (lf 11543904397) (lf 11543904397)) (node (lf 101166882259080) (lf 900803493458673688) (lf 101166882259080) (lf 101166882259080)) (node (lf 125907571875973) (lf 900819986133090358) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129454243941) (lf 882780300735184904) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 99516071190675) (lf 98965106622492) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124826914795126800) (lf 1035926877187244060) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 128656686538946) (lf 8486529196882861523002) (lf 128656686538946) (lf 128656686538946)) (node (lf 1974385) (lf 8781541968785162420236) (lf 1974385) (lf 1974385))) (node (node (lf 981886983952621714) (lf 1008908580172857402) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 101717107957927) (lf 1026943867054456860) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698569923) (lf 8486511190180933402696) (lf 14698569923) (lf 14698569923)) (node (lf 17181802684) (lf 7453232287984164061210) (lf 17181802684) (lf 17181802684)))) (node (node (node (lf 1409359877) (lf 3522861) (lf 1409359877) (lf 1409359877)) (node (lf 10773132750418740527108) (lf 963853888912588824) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819292335) (lf 8486367063997741006900) (lf 12819292335) (lf 12819292335)) (node (lf 15504023779) (lf 9150666049822886068324) (lf 15504023779) (lf 15504023779))) (node (node (lf 1695889) (lf 3391851) (lf 1695889) (lf 1695889)) (node (lf 1053944578930204834) (lf 1116976278525280280) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 127008023044291) (lf 8265105215404137693238) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545428901930) (lf 6272559594774731063308) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 100615985504407) (lf 136348502523932) (lf 100615985504407) (lf 100615985504407)) (node (lf 16174686353) (lf 963872580610506780) (lf 16174686353) (lf 16174686353)) (node (lf 6376005711) (lf 1035933474257207360) (lf 6376005711) (lf 6376005711)) (node (lf 1153054011731837104) (lf 720657311219318804) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 2080595991) (lf 1116998269764829248) (lf 2080595991) (lf 2080595991)) (node (lf 9076626847213796245654) (lf 8043591158634331406380) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151126) (lf 1080981565829988428) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249018049) (lf 792723701350400036) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221798021) (lf 3440955) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565637) (lf 9150359763266782461976) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115288670369) (lf 8265105214304626065460) (lf 106115288670369) (lf 106115288670369)) (node (lf 13134550210374361710628) (lf 7305577260705321746440) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 10805715085) (lf 3252619) (lf 10805715085) (lf 10805715085)) (node (lf 8707709976289488486564) (lf 8634085116382599184408) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933166964745) (lf 9150611981338590085174) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177957) (lf 828744804203675660) (lf 16175177957) (lf 16175177957))) (node (node (lf 48929945346057) (lf 1080958476085461003) (lf 48929945346057) (lf 48929945346057)) (node (lf 12282388627) (lf 1080969471201902620) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395977) (lf 9150566950839874437184) (lf 53331750395977) (lf 53331750395977)) (node (lf 1728691) (lf 7305649325995941199894) (lf 1728691) (lf 1728691))) (node (node (lf 53328528793625) (lf 126450682920971) (lf 53328528793625) (lf 53328528793625)) (node (lf 16711622809) (lf 900814488574951468) (lf 16711622809) (lf 16711622809)) (node (lf 66526426882073) (lf 1117018059967332428) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178761) (lf 101166479114282) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740205143286557491204) (lf 3211591) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8486322024707295297670) (lf 8855256894083166552088) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14161600707) (lf 9150611980239078457396) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 720650714149552136) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403094675) (lf 810731504870522904) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 981879282806915100) (lf 11879702699) (lf 11879702699)) (node (lf 114912455598217) (lf 1035930175722324026) (lf 114912455598217) (lf 114912455598217)) (node (lf 13503516619794991923246) (lf 7305658327697637818380) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 6789122479188201341064) (lf 837769590141796363) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103915996881045) (lf 128649974611996) (lf 103915996881045) (lf 103915996881045)) (node (lf 1080978823360086160) (lf 1080973869248512072) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16577781975) (lf 101165136936982) (lf 16577781975) (lf 16577781975))) (node (node (lf 123705863905425) (lf 1026940570868416602) (lf 123705863905425) (lf 123705863905425)) (node (lf 855787295844221082) (lf 8486466138791496826924) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 745501) (lf 9150593984532266614870) (lf 745501) (lf 745501)) (node (lf 3227927) (lf 936857586492899398) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 108857960104006) (lf 1204357)) (node (lf 12013854883) (lf 1080990363466727526) (lf 12013854883) (lf 12013854883)) (node (lf 106115691405495) (lf 8264961099116549947444) (lf 106115691405495) (lf 106115691405495)) (node (lf 141302345375905) (lf 9150639022727563657306) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 647185) (lf 3318163) (lf 647185) (lf 647185)) (node (lf 58827831861283) (lf 8412616101106624823320) (lf 58827831861283) (lf 58827831861283)) (node (lf 56630687899719) (lf 8633977046484216512566) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243913) (lf 891787499989942280) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10268876933) (lf 105557411463179) (lf 10268876933) (lf 10268876933)) (node (lf 132503030849709) (lf 900819985864507420) (lf 132503030849709) (lf 132503030849709)) (node (lf 44535388921925) (lf 8634112156672061128762) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129454063665) (lf 5903633724897170210836) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 15944730714125) (lf 1080966172666970123) (lf 15944730714125) (lf 15944730714125)) (node (lf 101717107859607) (lf 1117015860944044060) (lf 101717107859607) (lf 101717107859607)) (node (lf 1720468) (lf 8486529204579442917448) (lf 1720468) (lf 1720468)) (node (lf 16577847487) (lf 7674611231267590848538) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 2483200005) (lf 3309873) (lf 2483200005) (lf 2483200005)) (node (lf 15369281699) (lf 1035911484024258584) (lf 15369281699) (lf 15369281699)) (node (lf 35738356162593) (lf 8043681235024925491252) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772475619) (lf 5460866824533992112136) (lf 15772475619) (lf 15772475619))) (node (node (lf 1433759) (lf 3244399) (lf 1433759) (lf 1433759)) (node (lf 26941055131661) (lf 8486466127796380549144) (lf 26941055131661) (lf 26941055131661)) (node (lf 8486466154191170060422) (lf 8855401025763917086774) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407546245291) (lf 7231790286609372577804) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 118209782210711) (lf 900814492534374444) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691421747) (lf 1035930175722176540) (lf 3691421747) (lf 3691421747)) (node (lf 7449731147) (lf 8043744292016778559552) (lf 7449731147) (lf 7449731147)) (node (lf 1153054011597390000) (lf 891794097059708948) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 6375596055) (lf 1008916276754251848) (lf 6375596055) (lf 6375596055)) (node (lf 12416639157) (lf 8043600165833586163756) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 1035947767908483148) (lf 135804116066455) (lf 135804116066455)) (node (lf 3187075) (lf 101166210547750) (lf 3187075) (lf 3187075)))) (node (node (node (lf 188423) (lf 3277119) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 7896017195049270280216) (lf 56628540203047) (lf 56628540203047)) (node (lf 9445602264933595480224) (lf 8265123228703135580212) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 130307497435301) (lf 5903633718300100444168) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11879456905) (lf 3449251) (lf 11879456905) (lf 11879456905)) (node (lf 8707709976289488437388) (lf 8634103130781108699160) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535120437257) (lf 864793388137316410) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 6051225687487578062860) (lf 1957999) (lf 1957999))) (node (node (lf 10330573015638421454868) (lf 900818890580885556) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1482805) (lf 981894675969933340) (lf 1482805) (lf 1482805)) (node (lf 101553310987325458780586000) (lf 8634103152771341254720) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147479) (lf 7305658333195195957270) (lf 8121147479) (lf 8121147479))) (node (node (lf 53330676293661) (lf 136348502523980) (lf 53330676293661) (lf 53330676293661)) (node (lf 34638576050203) (lf 8633977040986658373676) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426767385) (lf 1080992560946430028) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293449) (lf 101166881767472) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13490069641) (lf 3342663) (lf 13490069641) (lf 13490069641)) (node (lf 12416589991) (lf 8264979098121896673304) (lf 12416589991) (lf 12416589991)) (node (lf 8338874188302428700867) (lf 837769591349788726) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526567) (lf 747672311913824264) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 12013723795) (lf 83571944030232) (lf 12013723795) (lf 12013723795)) (node (lf 11745452199) (lf 1053936877918584860) (lf 11745452199) (lf 11745452199)) (node (lf 110514207752328) (lf 8265105217603160948794) (lf 110514207752328) (lf 110514207752328)) (node (lf 132507192090799) (lf 8781397853597086302220) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 828750302635262088) (lf 100060658843659) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 846776247694688404) (lf 1008923970718318620) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728595) (lf 8412679177889687191624) (lf 1728595) (lf 1728595)) (node (lf 1693419988264484952) (lf 891795195497594902) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1008894837821472912) (lf 1117012562409111563) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12953559227) (lf 8265123224305089069100) (lf 12953559227) (lf 12953559227)) (node (lf 1567305452923486236) (lf 9150611998930776129622) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3490073) (lf 114361558040656) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 155653) (lf 3293467) (lf 7674737355146901635140) (lf 155653)) (node (lf 1335331) (lf 1053965465221333003) (lf 1335331) (lf 1335331)) (node (lf 12685058221) (lf 9150566939844758159404) (lf 12685058221) (lf 12685058221)) (node (lf 12913153249393756454942) (lf 9150639020528540401750) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 352267) (lf 3211601) (lf 352267) (lf 352267)) (node (lf 12416491657) (lf 7896071238244798824472) (lf 12416491657) (lf 12416491657)) (node (lf 11953832472922519257092) (lf 7379562420672666271798) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 135805189808295) (lf 936849886690279432) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1220629) (lf 1026904284635267083) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 864790088797028380) (lf 16040583343) (lf 16040583343)) (node (lf 99739700883462732043010058) (lf 8486484160886587736122) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943847) (lf 792710507210866700) (lf 16040943847) (lf 16040943847))) (node (node (lf 102815008776339) (lf 1008906378532012043) (lf 102815008776339) (lf 102815008776339)) (node (lf 65424633159703) (lf 1117010363385823260) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761491) (lf 8265123239698251857992) (lf 1761491) (lf 1761491)) (node (lf 140754200477880) (lf 82470352175126) (lf 140754200477880) (lf 140754200477880)))) (node (node (node (lf 1597575) (lf 3195179) (lf 1071967769371410506) (lf 1597575)) (node (lf 1351717) (lf 774702701744455704) (lf 1351717) (lf 1351717)) (node (lf 106115691372703) (lf 8486340042399976734772) (lf 106115691372703) (lf 106115691372703)) (node (lf 140752589553824) (lf 9150612004428334268512) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 385055) (lf 3457381) (lf 385055) (lf 385055)) (node (lf 102815948431523) (lf 963853888912982040) (lf 102815948431523) (lf 102815948431523)) (node (lf 98531217821735768226848774) (lf 1008906378532192310) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642313) (lf 1071931485487562760) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 47832447000599) (lf 125351036682251) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879686289) (lf 1026920777309929500) (lf 11879686289) (lf 11879686289)) (node (lf 5436448837) (lf 8043681241621995257920) (lf 5436448837) (lf 5436448837)) (node (lf 132507192107217) (lf 6051225691885624573972) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2214830093) (lf 963875882433953856) (lf 2214830093) (lf 2214830093)) (node (lf 105015642742935) (lf 1053968763756265500) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232775721031) (lf 9150620998433449492552) (lf 52232775721031) (lf 52232775721031)) (node (lf 16510730430) (lf 101165808025632) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 11074084997) (lf 3473717) (lf 11074084997) (lf 11074084997)) (node (lf 11611185285) (lf 774702703892070424) (lf 11611185285) (lf 11611185285)) (node (lf 106115691421857) (lf 981883680853688372) (lf 106115691421857) (lf 106115691421857)) (node (lf 8634112179769926238370) (lf 6493884492663606050824) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 2214731785) (lf 3441009) (lf 2214731785) (lf 2214731785)) (node (lf 1351104630041640972) (lf 8412697165899917639704) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48933166964805) (lf 8855419040162426601526) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071986469458690250) (lf 666609716973174796) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 7896026205551422750854) (lf 963864884028997643) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691405331) (lf 105558217064476) (lf 3691405331) (lf 3691405331)) (node (lf 14027448519) (lf 8855401031261475225664) (lf 14027448519) (lf 14027448519)) (node (lf 679987) (lf 828750302432985110) (lf 679987) (lf 679987))) (node (node (lf 10671579287) (lf 1080973870792310856) (lf 10671579287) (lf 10671579287)) (node (lf 12953526453) (lf 8043618180232095678508) (lf 12953526453) (lf 12953526453)) (node (lf 135254360244374) (lf 1035951066443415628) (lf 135254360244374) (lf 135254360244374)) (node (lf 3318163) (lf 909818391173873702) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1368199) (lf 3440961) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 6863008534118911098904) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5570601027) (lf 9150566944242804670516) (lf 5570601027) (lf 5570601027)) (node (lf 129757741613220) (lf 675614717875765256) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 7674638256168252833928) (lf 3219847) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449485359) (lf 9150620972045170425880) (lf 7449485359) (lf 7449485359)) (node (lf 48933703852041) (lf 9150449853951027707962) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856897071) (lf 6051252709085342334988) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 101715094462613) (lf 981883680853491719) (lf 101715094462613) (lf 101715094462613)) (node (lf 101716973740181) (lf 1080973869248479260) (lf 101716973740181) (lf 101716973740181)) (node (lf 132506252353743) (lf 9150639008433912496192) (lf 132506252353743) (lf 132506252353743)) (node (lf 2040055) (lf 765694407004733462) (lf 2040055) (lf 2040055))) (node (node (lf 87046200935750735069642768) (lf 1026938369496236043) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105016045559979) (lf 1035922479140929580) (lf 105016045559979) (lf 105016045559979)) (node (lf 120410684874907) (lf 8634058128869695373398) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260687) (lf 1071953475720118320) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 286731) (lf 3244321) (lf 936856481612562500) (lf 286731)) (node (lf 3422871587) (lf 1117015860944044043) (lf 3422871587) (lf 3422871587)) (node (lf 35738356244511) (lf 8634103141776224976940) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332690018385) (lf 8855446081551400173658) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 94567664820356) (lf 3359063) (lf 94567664820356) (lf 94567664820356)) (node (lf 96768164659336) (lf 8486367048604578218008) (lf 96768164659336) (lf 96768164659336)) (node (lf 15369543875) (lf 8633941017687197483062) (lf 15369543875) (lf 15369543875)) (node (lf 1108012517094375590) (lf 7305793433487435923464) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 29139004497941) (lf 1116976279532273688) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446957) (lf 981883680853491740) (lf 62126769446957) (lf 62126769446957)) (node (lf 129207314800843) (lf 8412724206189379584058) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 882782499758440460) (lf 16040911055) (lf 16040911055))) (node (node (lf 119857371898002) (lf 1080963973643681803) (lf 119857371898002) (lf 119857371898002)) (node (lf 11437512780695877238806) (lf 1053962166686400540) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14698602707) (lf 8855419050058031251528) (lf 14698602707) (lf 14698602707)) (node (lf 2105581) (lf 720660609754202138) (lf 2105581) (lf 2105581)))) (node (node (node (lf 873787397950718084) (lf 3391789) (lf 130849266532440) (lf 873787397950718084)) (node (lf 55528894341157) (lf 864774695634042904) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325111) (lf 8043645206227906461748) (lf 12819325111) (lf 12819325111)) (node (lf 6778806339) (lf 8855473108646722584676) (lf 6778806339) (lf 6778806339))) (node (node (lf 1187975) (lf 3457383) (lf 1187975) (lf 1187975)) (node (lf 837765199746654370) (lf 1035911484024651800) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 127007486189767) (lf 1080963973643862070) (lf 127007486189767) (lf 127007486189767)) (node (lf 58830516477995) (lf 5903624713299868942348) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 84023517546408279781031942) (lf 128649974218763) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132503030833297) (lf 1116992771199516700) (lf 132503030833297) (lf 132503030833297)) (node (lf 1695823) (lf 981890277923455040) (lf 1695823) (lf 1695823)) (node (lf 132507057660081) (lf 7231844334202947633172) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214846487) (lf 1035933476472012864) (lf 2214846487) (lf 2214846487)) (node (lf 7010591510958326464662) (lf 1117021358502264860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65427317907527) (lf 1026938369496236108) (lf 65427317907527) (lf 65427317907527)) (node (lf 2105537) (lf 765702102512386084) (lf 2105537) (lf 2105537)))) (node (node (node (lf 13221601413) (lf 3522871) (lf 13221601413) (lf 13221601413)) (node (lf 15369281669) (lf 8486276976612030644248) (lf 15369281669) (lf 15369281669)) (node (lf 106115691323553) (lf 1053941275965358132) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731139018789) (lf 5682263782215928414216) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5436088337) (lf 3359091) (lf 5436088337) (lf 5436088337)) (node (lf 103915460059301) (lf 9150566928849641881624) (lf 103915460059301) (lf 103915460059301)) (node (lf 57729796874311) (lf 8486529194683838267446) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175177963) (lf 6051207673089068548108) (lf 16175177963) (lf 16175177963))) (node (node (lf 48929945346069) (lf 1026915282100977708) (lf 48929945346069) (lf 48929945346069)) (node (lf 12148170899) (lf 1026926274868150300) (lf 12148170899) (lf 12148170899)) (node (lf 16040714439) (lf 8486484164185122619456) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 720658410730946582) (lf 2023603) (lf 2023603))) (node (node (lf 1318945) (lf 125353386082380) (lf 1318945) (lf 1318945)) (node (lf 16711622837) (lf 8412580083304722071596) (lf 16711622837) (lf 16711622837)) (node (lf 53332287348761) (lf 1035953265466703948) (lf 53332287348761) (lf 53332287348761)) (node (lf 3514795) (lf 792726998811541546) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9739988966106397196292) (lf 3227973) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503581351) (lf 8412535036313332006936) (lf 15503581351) (lf 15503581351)) (node (lf 14161584323) (lf 8855446060660679245876) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 828750301493461000) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812127763) (lf 123154362793995) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 900814488306286620) (lf 4228243495) (lf 4228243495)) (node (lf 114912455614661) (lf 963872580610654266) (lf 114912455614661) (lf 114912455614661)) (node (lf 110620845065368920025317422) (lf 738667310608580620) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 88520954912905) (lf 1035926879402246196) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916265447589) (lf 123151745384476) (lf 103916265447589) (lf 103916265447589)) (node (lf 132506252353681) (lf 1026930672914759752) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023655) (lf 891813891356016662) (lf 2023655) (lf 2023655))) (node (node (lf 123705863954585) (lf 1117010364392734806) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015911211163) (lf 8043744281021662281772) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410617757850) (lf 8486511197877514797142) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195157) (lf 891820490707484740) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548899) (lf 3260709) (lf 8781560015069509140550) (lf 548899)) (node (lf 12013838499) (lf 1080989263955099748) (lf 12013838499) (lf 12013838499)) (node (lf 11732417495893935505438) (lf 8855473077860397006892) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510288929) (lf 9150612001129799385178) (lf 6510288929) (lf 6510288929))) (node (node (lf 11543879812) (lf 3162463) (lf 11543879812) (lf 11543879812)) (node (lf 1400875) (lf 7896107267041817853976) (lf 1400875) (lf 1400875)) (node (lf 15369543813) (lf 7896107283534492270646) (lf 15369543813) (lf 15369543813)) (node (lf 66527500755045) (lf 7674737322161552801800) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10268876947) (lf 98959536390155) (lf 10268876947) (lf 10268876947)) (node (lf 11216124835161333678096) (lf 1080962874132037660) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 128657491869899) (lf 8634103149472806371386) (lf 128657491869899) (lf 128657491869899)) (node (lf 62129856913489) (lf 909804097522712588) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 18143888236565) (lf 1026922978682372154) (lf 18143888236565) (lf 18143888236565)) (node (lf 101717107957911) (lf 1035951066443415580) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569875) (lf 8634085142770878251080) (lf 14698569875) (lf 14698569875)) (node (lf 17249001711) (lf 7231889373497756303386) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 2483101701) (lf 3178801) (lf 2483101701) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 981868287690506264) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12819292319) (lf 8855301945472603127860) (lf 12819292319) (lf 12819292319)) (node (lf 15772459235) (lf 8855491124144743727206) (lf 15772459235) (lf 15772459235))) (node (node (lf 1302663) (lf 3441003) (lf 1302663) (lf 1302663)) (node (lf 1053944579064422562) (lf 8043744270026546003992) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 127008023109831) (lf 8412679167994082541622) (lf 127008023109831) (lf 127008023109831)) (node (lf 1630361895557480490) (lf 6493920523659648335884) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 118208171548823) (lf 810742494416699403) (lf 118208171548823) (lf 118208171548823)) (node (lf 132504104607889) (lf 981886979388424220) (lf 132504104607889) (lf 132504104607889)) (node (lf 7449747535) (lf 1053947873035124800) (lf 7449747535) (lf 7449747535)) (node (lf 1085498367919390896) (lf 101165002588180) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 4228112411) (lf 109960223096904) (lf 4228112411) (lf 4228112411)) (node (lf 9076653869361651826838) (lf 8855247897879028072492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511405016791359471638) (lf 1117010363385823308) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17248952545) (lf 90166933520420) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 7231862348606289805445) (lf 3473723) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229436549) (lf 6862999526919656341528) (lf 125906229436549) (lf 125906229436549)) (node (lf 7121298999747529801888) (lf 8412679166894570913844) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1603336999258325028) (lf 666607517547266056) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 11879456909) (lf 3375481) (lf 11879456909) (lf 11879456909)) (node (lf 8707655931444491223180) (lf 8855446045267516456984) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259986953) (lf 8634112154473037873206) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175177901) (lf 7453160222693544607756) (lf 16175177901) (lf 16175177901))) (node (node (lf 18143619751945) (lf 1116987274648551468) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550824099) (lf 1116998268757737500) (lf 12550824099) (lf 12550824099)) (node (lf 62127843418185) (lf 8412724209487914467392) (lf 62127843418185) (lf 62127843418185)) (node (lf 135255098540210) (lf 738672808166719510) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 18143888220177) (lf 128649974611979) (lf 18143888220177) (lf 18143888220177)) (node (lf 9150449853405433594008) (lf 7896107278036934131756) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 66526963769417) (lf 1053968763756265548) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211529) (lf 891806191687614506) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740205143287027277830) (lf 3227975) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879637157) (lf 837753098675372056) (lf 11879637157) (lf 11879637157)) (node (lf 15235342531) (lf 8855473082258443518004) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798886) (lf 6272631650169745866760) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 12013707411) (lf 819738704125280280) (lf 12013707411) (lf 12013707411)) (node (lf 11879702695) (lf 1008900880973791260) (lf 11879702695) (lf 11879702695)) (node (lf 114362699792580) (lf 1053944574500241466) (lf 114362699792580) (lf 114362699792580)) (node (lf 132507192090855) (lf 7453232280287582666764) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 720660063086346376) (lf 864791193073483830) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 846777897163571364) (lf 131948912148508) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1080987069898670224) (lf 1117002666804346952) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577781943) (lf 7305766419586253045782) (lf 16577781943) (lf 16577781943))) (node (node (lf 123708011454617) (lf 1026940568519524363) (lf 123708011454617) (lf 123708011454617)) (node (lf 855787295844155546) (lf 8634040091381441675308) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 794701) (lf 8486529212276024311894) (lf 794701) (lf 794701)) (node (lf 3277079) (lf 108863999901766) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335429) (lf 3260711) (lf 108858631192646) (lf 1335429)) (node (lf 15235080355) (lf 1117019160485757030) (lf 15235080355) (lf 15235080355)) (node (lf 106115691405487) (lf 8412535051706494795828) (lf 106115691405487) (lf 106115691405487)) (node (lf 17181712592) (lf 9150666044325327929434) (lf 17181712592) (lf 17181712592))) (node (node (lf 253963) (lf 3342687) (lf 253963) (lf 253963)) (node (lf 90067113590792198824411146) (lf 8486403077401597247512) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 56630687948871) (lf 8855337975369133785142) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755017) (lf 936823495189987336) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 12147957909) (lf 109960223064092) (lf 12147957909) (lf 12147957909)) (node (lf 12953460911) (lf 100060658843676) (lf 12953460911) (lf 12953460911)) (node (lf 5436448843) (lf 9150620990736868098106) (lf 5436448843) (lf 5436448843)) (node (lf 1657386792662138960) (lf 828744804740546580) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1946378261) (lf 1116994971229945914) (lf 1946378261) (lf 1946378261)) (node (lf 135802102669479) (lf 1035953265466703900) (lf 135802102669479) (lf 135802102669479)) (node (lf 14094467220) (lf 8855464086054305038408) (lf 14094467220) (lf 14094467220)) (node (lf 17181884654) (lf 765696606027989018) (lf 17181884654) (lf 17181884654)))) (node (node (node (lf 4630683653) (lf 3326257) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499043) (lf 1053925882802176024) (lf 99517413499043) (lf 99517413499043)) (node (lf 175926223028272) (lf 8265042163909842763828) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 5682227753418909384712) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695903) (lf 3285391) (lf 1695903) (lf 1695903)) (node (lf 24741897609229) (lf 8634040080386325397528) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486466157489772093574) (lf 8265123229802647207990) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407411962059) (lf 7305577262904345001996) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 6715326495144419672198) (lf 900814488306286603) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3959857203) (lf 1053944574500093980) (lf 3959857203) (lf 3959857203)) (node (lf 6375989319) (lf 8265105220901695832128) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 7674755343157132083220) (lf 974947) (lf 974947))) (node (node (lf 6375858207) (lf 1026930675263766600) (lf 6375858207) (lf 6375858207)) (node (lf 101717107974297) (lf 8855256905078282829868) (lf 101717107974297) (lf 101717107974297)) (node (lf 135254360342726) (lf 1053962166686400588) (lf 135254360342726) (lf 135254360342726)) (node (lf 3195139) (lf 101166210678822) (lf 3195139) (lf 3195139)))) (node (node (node (lf 319495) (lf 3309887) (lf 319495) (lf 319495)) (node (lf 10846928735012479320070) (lf 8264952076524132401176) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 9445602264933327044768) (lf 8412697181293080428596) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 129757741859012) (lf 6493929528659879837704) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 14026940553) (lf 3473785) (lf 14026940553) (lf 14026940553)) (node (lf 1433647) (lf 8855464059666025971736) (lf 1433647) (lf 1433647)) (node (lf 57730333745221) (lf 7896071256936496496698) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856929895) (lf 7231817308207136849932) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10330573011789929414664) (lf 900818886352863243) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 169328347856932) (lf 1008916274136809500) (lf 169328347856932) (lf 169328347856932)) (node (lf 101553901283135817486237712) (lf 8855464081656258527296) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147447) (lf 747680007421476886) (lf 8121147447) (lf 8121147447))) (node (node (lf 35736342700049) (lf 136347495530507) (lf 35736342700049) (lf 35736342700049)) (node (lf 1414164371814629418) (lf 963864884029259820) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12691792317210438467608) (lf 1117024657037197388) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3326217) (lf 891809489148756016) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13490135177) (lf 3457353) (lf 13490135177) (lf 13490135177)) (node (lf 11879637129) (lf 8412553050711841521688) (lf 11879637129) (lf 11879637129)) (node (lf 1613893) (lf 8043618185729653817398) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 6494019600652427411464) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14161207443) (lf 963853892201398296) (lf 14161207443) (lf 14161207443)) (node (lf 12819226795) (lf 1080958476085461020) (lf 12819226795) (lf 12819226795)) (node (lf 114362699792520) (lf 8634040099078023069754) (lf 114362699792520) (lf 114362699792520)) (node (lf 16175194343) (lf 7305676342096147333132) (lf 16175194343) (lf 16175194343))) (node (node (lf 1269787) (lf 963870384875814966) (lf 1269787) (lf 1269787)) (node (lf 846777897163456660) (lf 1026938369496236060) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 6107619411) (lf 8486466154184659615816) (lf 6107619411) (lf 6107619411)) (node (lf 206716307161192) (lf 891795196571336726) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1008911880453079192) (lf 1026943869403299936) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12685107381) (lf 8412697176895033917484) (lf 12685107381) (lf 12685107381)) (node (lf 53332690034775) (lf 8634112172065223917654) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162395) (lf 114361558171728) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 286725) (lf 3326235) (lf 891820484265033796) (lf 286725)) (node (lf 2617548835) (lf 1080987064931844192) (lf 2617548835) (lf 2617548835)) (node (lf 864795044787683500) (lf 8412724198492798189612) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 12913153249393488019486) (lf 8412724223781565628506) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 614411) (lf 3244369) (lf 614411) (lf 614411)) (node (lf 12416589961) (lf 8043645190834743672856) (lf 12416589961) (lf 12416589961)) (node (lf 97926681079912863791333380) (lf 864791189114060854) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108016365720846534) (lf 101164197281800) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 15944596496403) (lf 1035911486239457304) (lf 15944596496403) (lf 15944596496403)) (node (lf 1450033) (lf 900818886352863260) (lf 1450033) (lf 1450033)) (node (lf 99740291179273090748661770) (lf 8634058113476532584506) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411994831) (lf 101164465717260) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 120409073901723) (lf 1026920779659116598) (lf 120409073901723) (lf 120409073901723)) (node (lf 11437260579116744491030) (lf 1008926169741606940) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1794259) (lf 8412697192288196706376) (lf 1794259) (lf 1794259)) (node (lf 140754200477880) (lf 6051252716781923729434) (lf 140754200477880) (lf 140754200477880)))) (node (node (node (lf 1335443) (lf 3260715) (lf 114356189331536) (lf 1335443)) (node (lf 29140078338083) (lf 810731499300290584) (lf 29140078338083) (lf 29140078338083)) (node (lf 12953575607) (lf 8855274923874838855732) (lf 12953575607) (lf 12953575607)) (node (lf 1859683) (lf 8634112177562782056544) (lf 1859683) (lf 1859683))) (node (node (lf 647199) (lf 3539301) (lf 647199) (lf 647199)) (node (lf 129204227498147) (lf 981868287690899480) (lf 129204227498147) (lf 129204227498147)) (node (lf 98531217821735768159698950) (lf 1026920777310109750) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282160193960349040712) (lf 74773770780680) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 84022336846697872777953286) (lf 126452897726492) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174686381) (lf 1035927976698888220) (lf 16174686381) (lf 16174686381)) (node (lf 44535388872717) (lf 8265042170506912530496) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192107185) (lf 7305604288900155785236) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1946329101) (lf 1008911878707740736) (lf 1946329101) (lf 1946329101)) (node (lf 135802505322663) (lf 1080990361923141660) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232775720983) (lf 9150666034429723279432) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105593) (lf 7453367399271520305184) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13221568645) (lf 3522869) (lf 13221568645) (lf 13221568645)) (node (lf 15369347237) (lf 7895981166252251250712) (lf 15369347237) (lf 15369347237)) (node (lf 106115691389105) (lf 1008905279020564532) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 7305541231908302716936) (lf 1876069) (lf 1876069))) (node (node (lf 3288473609) (lf 3457393) (lf 3288473609) (lf 3288473609)) (node (lf 1351106279510409228) (lf 8486484142194890063896) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 57729259987013) (lf 9150566945342316298294) (lf 57729259987013) (lf 57729259987013)) (node (lf 1071986469458690218) (lf 666609717644263436) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1253401) (lf 981879282806915083) (lf 1253401) (lf 1253401)) (node (lf 12282405043) (lf 963875879145439260) (lf 12282405043) (lf 12282405043)) (node (lf 16040730831) (lf 9150548936441364922432) (lf 16040730831) (lf 16040730831)) (node (lf 1666396739890462770) (lf 7231844335302459260950) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12819095707) (lf 1117002667811340360) (lf 12819095707) (lf 12819095707)) (node (lf 106115288703129) (lf 8633913990591875072044) (lf 106115288703129) (lf 106115288703129)) (node (lf 1108003719927611542) (lf 1053965465221333068) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326211) (lf 8781559997477323096102) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1630343) (lf 3473729) (lf 1630343) (lf 1630343)) (node (lf 12282290339) (lf 819738700165857304) (lf 12282290339) (lf 12282290339)) (node (lf 5033746499) (lf 8412724202890844700724) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 5903651732698609958920) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 8855491081263790243864) (lf 3154468903) (lf 3154468903)) (node (lf 57729796874249) (lf 900822185156345914) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076833871) (lf 7231844329804901122060) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 88520954929289) (lf 1008905281637974068) (lf 88520954929289) (lf 88520954929289)) (node (lf 103915996995749) (lf 1117002666804314140) (lf 103915996995749) (lf 103915996995749)) (node (lf 132506252353737) (lf 963880277192048712) (lf 132506252353737) (lf 132506252353737)) (node (lf 16712130791) (lf 7305703369191469744150) (lf 16712130791) (lf 16712130791))) (node (node (lf 87046201075363972919820304) (lf 1035945571099918422) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 103916399648939) (lf 1053936877918847020) (lf 103916399648939) (lf 103916399648939)) (node (lf 14698561738) (lf 8855419057754612645974) (lf 14698561738) (lf 14698561738)) (node (lf 3293455) (lf 891817192172601406) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548875) (lf 3277089) (lf 107759119564868) (lf 548875)) (node (lf 6644097059) (lf 1035953267681312868) (lf 6644097059) (lf 6644097059)) (node (lf 35738356211759) (lf 8855464070661142249516) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690018337) (lf 9150593986731289870426) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 9664831620) (lf 3342681) (lf 9664831620) (lf 9664831620)) (node (lf 101166211170440) (lf 8633941001194523066392) (lf 101166211170440) (lf 101166211170440)) (node (lf 15369576645) (lf 8855301946572114755638) (lf 15369576645) (lf 15369576645)) (node (lf 1108016365720617126) (lf 7674728314962298044424) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 29139004465157) (lf 94560953008139) (lf 29139004465157) (lf 29139004465157)) (node (lf 62126769446929) (lf 1008905279020367900) (lf 62126769446929) (lf 62126769446929)) (node (lf 129207314768067) (lf 8486511182484352008250) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040911023) (lf 7453376395475658784780) (lf 16040911023) (lf 16040911023))) (node (node (lf 119859250970779) (lf 1116992772206690358) (lf 119859250970779) (lf 119859250970779)) (node (lf 11437512784544503480342) (lf 1080983764853276700) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14430134467) (lf 9150566955237920948296) (lf 14430134467) (lf 14430134467)) (node (lf 2105533) (lf 7453223280784909303834) (lf 2105533) (lf 2105533)))) (node (node (node (lf 1089541) (lf 3440941) (lf 1089541) (lf 1089541)) (node (lf 55528357404677) (lf 900803493189877784) (lf 55528357404677) (lf 55528357404677)) (node (lf 12819325103) (lf 8265006135112823734324) (lf 12819325103) (lf 12819325103)) (node (lf 7181492323) (lf 9150621013826612281444) (lf 7181492323) (lf 7181492323))) (node (node (lf 1302673) (lf 3342697) (lf 1302673) (lf 1302673)) (node (lf 1053937981860438178) (lf 1053925882802569240) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 127008023060679) (lf 1116992771199696950) (lf 127008023060679) (lf 127008023060679)) (node (lf 1630363545429098570) (lf 6051198665889813790732) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 100615582834835) (lf 131950455947292) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953460881) (lf 900822184887795740) (lf 12953460881) (lf 12953460881)) (node (lf 5436465227) (lf 1008911876090331200) (lf 5436465227) (lf 5436465227)) (node (lf 141303419117745) (lf 7305631310497920057364) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 4228128799) (lf 1080969471201902599) (lf 4228128799) (lf 4228128799)) (node (lf 9076653869361651925158) (lf 1117024657037197340) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232641372183) (lf 1035945568885194828) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018097) (lf 765702103586127908) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11074183301) (lf 3359035) (lf 11074183301) (lf 11074183301)) (node (lf 99517413499013) (lf 8633850929201975492632) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115557171361) (lf 1080962874132234292) (lf 106115557171361) (lf 106115557171361)) (node (lf 1603338648727339076) (lf 5903624711100845686792) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 5436219409) (lf 3391859) (lf 5436219409) (lf 5436219409)) (node (lf 95119232770189) (lf 8412724187497681911832) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120453641) (lf 8634103147273783115830) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726117) (lf 6272568601973985820684) (lf 15906726117) (lf 15906726117))) (node (node (lf 18143619768329) (lf 1026915279751708683) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550856883) (lf 1035933474257109020) (lf 12550856883) (lf 12550856883)) (node (lf 1712209) (lf 8634058116775067467840) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 6272631657866327261206) (lf 1859795) (lf 1859795))) (node (node (lf 18144022470681) (lf 125351037075467) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953526425) (lf 8855301941074556616748) (lf 12953526425) (lf 12953526425)) (node (lf 66526426882121) (lf 1053967664244621388) (lf 66526426882121) (lf 66526426882121)) (node (lf 3547567) (lf 792726999885283370) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760533807327459983364) (lf 3342661) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15503646887) (lf 8486322012608304431128) (lf 15503646887) (lf 15503646887)) (node (lf 15235326147) (lf 8486529193584326639668) (lf 15235326147) (lf 15235326147)) (node (lf 56631493189671) (lf 7305631303900850290696) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 5570256915) (lf 83571943637016) (lf 5570256915) (lf 5570256915)) (node (lf 7449468967) (lf 94563100622876) (lf 7449468967) (lf 7449468967)) (node (lf 110514274869385) (lf 981886979388571706) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503521126143666798638) (lf 738667311682322444) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 101715631349909) (lf 1080962874132037643) (lf 101715631349909) (lf 101715631349909)) (node (lf 103916265447573) (lf 125351037075484) (lf 103916265447573) (lf 103916265447573)) (node (lf 1080987069898670280) (lf 1035937872303718472) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2023639) (lf 101165136805910) (lf 2023639) (lf 2023639))) (node (node (lf 123708011454623) (lf 1008926172358901850) (lf 123708011454623) (lf 123708011454623)) (node (lf 102816351084699) (lf 8265105209906579554348) (lf 102816351084699) (lf 102816351084699)) (node (lf 794715) (lf 8634085150467459645526) (lf 794715) (lf 794715)) (node (lf 3277077) (lf 936856486981271620) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 936857580050448454) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 1080989262411497483) (lf 15235063971) (lf 15235063971)) (node (lf 11732417495893667069982) (lf 819754093328646196) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510223393) (lf 9150621008329054142554) (lf 6510223393) (lf 6510223393))) (node (node (lf 253969) (lf 3211615) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 8043681219631762702360) (lf 58827831877675) (lf 58827831877675)) (node (lf 1026930679425286276) (lf 8043681236124437119030) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273498697) (lf 891787498916200456) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 12147925139) (lf 100064618266652) (lf 12147925139) (lf 12147925139)) (node (lf 11216124835161333661712) (lf 837769590141796380) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 128657491845314) (lf 8855464078357723643962) (lf 128657491845314) (lf 128657491845314)) (node (lf 62129856913457) (lf 76972793987084) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 18143888236557) (lf 1026922976333217803) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015777091751) (lf 1053965465221333020) (lf 105015777091751) (lf 105015777091751)) (node (lf 14161584277) (lf 8855446071655795523656) (lf 14161584277) (lf 14161584277)) (node (lf 17249001663) (lf 7305676349792728727578) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 4630585349) (lf 3211569) (lf 4630585349) (lf 4630585349)) (node (lf 11611185315) (lf 1008889885857382424) (lf 11611185315) (lf 11611185315)) (node (lf 7084410014100092207262) (lf 900818886621462580) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15369789635) (lf 9150639029324633423974) (lf 15369789635) (lf 15369789635))) (node (node (lf 1433735) (lf 3457387) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 8265105198911463276568) (lf 1417261) (lf 1417261)) (node (lf 7896134315035445444742) (lf 8486466144289054965814) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13355938164155175485482) (lf 828743704692031500) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 118209782161559) (lf 819749693805658123) (lf 118209782161559) (lf 118209782161559)) (node (lf 8855301943827497320592) (lf 1008908577555300380) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5302214727) (lf 1080969471202000960) (lf 5302214727) (lf 5302214727)) (node (lf 9445818464107209818288) (lf 101165002719252) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 6375596059) (lf 963880280480464968) (lf 6375596059) (lf 6375596059)) (node (lf 9076653868811560468630) (lf 7379517379178834346028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215052822) (lf 1008926169741606988) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17248952513) (lf 7453250308979743342630) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1105927) (lf 3162431) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 7379508360984463310872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933595545776) (lf 8486466143189543338036) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1603338648727093284) (lf 666607517949919240) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 14026940557) (lf 3408249) (lf 14026940557) (lf 14026940557)) (node (lf 8707709976289488486540) (lf 9150593950447406153752) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933703852101) (lf 8855473083357955145782) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676909) (lf 675616915825278988) (lf 15906676909) (lf 15906676909))) (node (node (lf 48929945329673) (lf 819754091852234763) (lf 48929945329673) (lf 48929945329673)) (node (lf 12550824083) (lf 109956263641116) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192781) (lf 8634085138372831739968) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023543) (lf 738672809240461334) (lf 2023543) (lf 2023543))) (node (node (lf 35736342732825) (lf 131950455947340) (lf 35736342732825) (lf 35736342732825)) (node (lf 1531963) (lf 8043681230626878980140) (lf 1531963) (lf 1531963)) (node (lf 53332287234073) (lf 1080990361923141708) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227913) (lf 909820590197129258) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13490004101) (lf 3260743) (lf 13490004101) (lf 13490004101)) (node (lf 12416508069) (lf 7896044216647034552344) (lf 12416508069) (lf 12416508069)) (node (lf 14161633475) (lf 9150620987438333214772) (lf 14161633475) (lf 14161633475)) (node (lf 108203214755541699262988326) (lf 6493992579054663139336) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14161191059) (lf 864774700399067160) (lf 14161191059) (lf 14161191059)) (node (lf 12819243183) (lf 1026915279751708700) (lf 12819243183) (lf 12819243183)) (node (lf 936859236700815496) (lf 1080966172667117626) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175194347) (lf 747674509863337996) (lf 16175194347) (lf 16175194347))) (node (node (lf 828746454143238280) (lf 900819990092513334) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 846777897163571348) (lf 136347495530524) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 8855446076609906933904) (lf 8043744296414825070664) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16577650871) (lf 855766399552307222) (lf 16577650871) (lf 16577650871))) (node (node (lf 123708011454609) (lf 1053962166686400523) (lf 123708011454609) (lf 123708011454609)) (node (lf 846779546229620890) (lf 8855401020266358947884) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 794653) (lf 8634103164865969160278) (lf 794653) (lf 794653)) (node (lf 3293463) (lf 108863999950918) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 108858631241798) (lf 1597573)) (node (lf 12013887651) (lf 1080992562489983082) (lf 12013887651) (lf 12013887651)) (node (lf 106115691405471) (lf 8855256909476329340980) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101198496) (lf 8486529217773582450784) (lf 15101198496) (lf 15101198496))) (node (node (lf 385035) (lf 3375461) (lf 385035) (lf 385035)) (node (lf 90068884478223274941366282) (lf 8633977029991542095896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98530627489893313900199942) (lf 9150485880549023481910) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642341) (lf 936823496263729160) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12147925125) (lf 9060319260) (lf 12147925125) (lf 12147925125)) (node (lf 16174686383) (lf 963870381587218460) (lf 16174686383) (lf 16174686383)) (node (lf 44535388921869) (lf 8855491099955487916090) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792662138928) (lf 7305586274501646270484) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1946378253) (lf 900825487650652224) (lf 1946378253) (lf 1946378253)) (node (lf 135802102669463) (lf 1053967664244621340) (lf 135802102669463) (lf 135802102669463)) (node (lf 1605780) (lf 9150611991234194735176) (lf 1605780) (lf 1605780)) (node (lf 140753999085758) (lf 84669375381530) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 4630814725) (lf 3375413) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565667) (lf 1080947480969052184) (lf 125905692565667) (lf 125905692565667)) (node (lf 175926223028256) (lf 8855337974269622157364) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007331) (lf 5903588682303826657288) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695919) (lf 3309935) (lf 1695919) (lf 1695919)) (node (lf 26941055082509) (lf 8855401009271242670104) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466157489704943750) (lf 8412697182392592056374) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407411962027) (lf 7453151215494289850380) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7895918115861830975622) (lf 94563100622855) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3557187603) (lf 1080966172666970140) (lf 3557187603) (lf 3557187603)) (node (lf 7449731143) (lf 8412679173491640680512) (lf 7449731143) (lf 7449731143)) (node (lf 974899) (lf 81370169409556) (lf 974899) (lf 974899))) (node (node (lf 10805829787) (lf 1026930672914726923) (lf 10805829787) (lf 10805829787)) (node (lf 12953526455) (lf 9150404810258172526636) (lf 12953526455) (lf 12953526455)) (node (lf 118211594469526) (lf 1080983764853276748) (lf 118211594469526) (lf 118211594469526)) (node (lf 3227907) (lf 7453376409769309945894) (lf 3227907) (lf 3227907)))) (node (node (node (lf 581639) (lf 3350935) (lf 581639) (lf 581639)) (node (lf 10847144907794593103878) (lf 8412526029114077249560) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9445602263833815416992) (lf 8486484157588052852788) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 129757741858980) (lf 828744803935240200) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 11879587985) (lf 3506553) (lf 11879587985) (lf 11879587985)) (node (lf 3288719403) (lf 9150611964845915668504) (lf 3288719403) (lf 3288719403)) (node (lf 48933166948361) (lf 8043645209526441345082) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856929871) (lf 7305604284502109274124) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10330573015638421454856) (lf 98965106819124) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 169328347856916) (lf 1026930672914726940) (lf 169328347856916) (lf 169328347856916)) (node (lf 101553901350691461298454544) (lf 9150611986836148224064) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986798679) (lf 747680007824130070) (lf 7986798679) (lf 7986798679))) (node (node (lf 53328528744465) (lf 981902375571374166) (lf 53328528744465) (lf 53328528744465)) (node (lf 1414164371814629402) (lf 981879282807177260) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1794139) (lf 8265123247394833252438) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 891809490222497840) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7379382255801213173892) (lf 3195211) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416508041) (lf 8486340027006813945880) (lf 12416508041) (lf 12416508041)) (node (lf 55530236715075) (lf 8264979114614571089974) (lf 55530236715075) (lf 55530236715075)) (node (lf 135805726941383) (lf 792708307113869320) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 12013756563) (lf 981868290710913048) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 1116987273641295900) (lf 16040452267) (lf 16040452267)) (node (lf 114362699776136) (lf 8855401027962940342330) (lf 114362699776136) (lf 114362699776136)) (node (lf 132507192058031) (lf 765688908372852748) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 50031738724379) (lf 963870381587218443) (lf 50031738724379) (lf 50031738724379)) (node (lf 1499191) (lf 1035945568885194780) (lf 1499191) (lf 1499191)) (node (lf 5839151171) (lf 8634040106774604464200) (lf 5839151171) (lf 5839151171)) (node (lf 206716307161176) (lf 936831191771381782) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1008911880453079184) (lf 1026943867054456843) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12685107373) (lf 8486484153190006341676) (lf 12685107373) (lf 12685107373)) (node (lf 52232909938767) (lf 8855473100950141190230) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195163) (lf 12348801112) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 548869) (lf 3178785) (lf 891820485338775620) (lf 548869)) (node (lf 2885984291) (lf 1080987063388209163) (lf 2885984291) (lf 2885984291)) (node (lf 1564735) (lf 8486511174787770613804) (lf 1564735) (lf 1564735)) (node (lf 12913148743045081579550) (lf 8486511200076538052698) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1155085) (lf 3342673) (lf 1155085) (lf 1155085)) (node (lf 828759099600830600) (lf 8265006119719660945432) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13490495683) (lf 8043645207327418089526) (lf 13490495683) (lf 13490495683)) (node (lf 1108016365720846502) (lf 101164197330952) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 29138736029715) (lf 1053925884748972056) (lf 29138736029715) (lf 29138736029715)) (node (lf 62126769446959) (lf 98961147199516) (lf 62126769446959) (lf 62126769446959)) (node (lf 99740291233317385788735498) (lf 8855419042361449857082) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 101164465848332) (lf 16040943823) (lf 16040943823))) (node (node (lf 120409073868947) (lf 1026920777309929483) (lf 120409073868947) (lf 120409073868947)) (node (lf 11437512784544503578662) (lf 1026940568519524380) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728707) (lf 8486484168583169130568) (lf 1728707) (lf 1728707)) (node (lf 16712122552) (lf 7231844337501482516506) (lf 16712122552) (lf 16712122552)))) (node (node (node (lf 1597587) (lf 3309867) (lf 1071971067906162768) (lf 1597587)) (node (lf 55528357404707) (lf 819738698689249304) (lf 55528357404707) (lf 55528357404707)) (node (lf 12953575599) (lf 864790089602433076) (lf 12953575599) (lf 12953575599)) (node (lf 6913040483) (lf 9150621011627589025888) (lf 6913040483) (lf 6913040483))) (node (node (lf 647215) (lf 3359079) (lf 647215) (lf 647215)) (node (lf 129205167038635) (lf 1008889885857775640) (lf 129205167038635) (lf 129205167038635)) (node (lf 113812943986883) (lf 1035927976699068470) (lf 113812943986883) (lf 113812943986883)) (node (lf 1925227) (lf 5534689831825006821388) (lf 1925227) (lf 1925227))) (node (node (lf 84023517438318590189256710) (lf 126450682527755) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106114751766673) (lf 1053942375476805660) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436448781) (lf 8633977051981774651456) (lf 5436448781) (lf 5436448781)) (node (lf 141303419363505) (lf 6051252713483388846100) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1302559) (lf 1026926277217255488) (lf 1302559) (lf 1302559)) (node (lf 135802505322647) (lf 1117019159478976540) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106488855) (lf 981902372551442508) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105585) (lf 891800693055733792) (lf 2105585) (lf 2105585)))) (node (node (node (lf 10000375941) (lf 3359031) (lf 10000375941) (lf 10000375941)) (node (lf 12148056197) (lf 8264916047727113371672) (lf 12148056197) (lf 12148056197)) (node (lf 106115691389089) (lf 1026919677798481972) (lf 106115691389089) (lf 106115691389089)) (node (lf 57731139264549) (lf 630578720528236552) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 5435957257) (lf 3482023) (lf 5435957257) (lf 5435957257)) (node (lf 97318390292645) (lf 8634058094784834912280) (lf 97318390292645) (lf 97318390292645)) (node (lf 40136939708425) (lf 8412724203990356328502) (lf 40136939708425) (lf 40136939708425)) (node (lf 1062978719843958954) (lf 8781316788803793485836) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 18143619768341) (lf 1008900883591462956) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550840499) (lf 981890277923356700) (lf 12550840499) (lf 12550840499)) (node (lf 13893198023) (lf 8265123235300205346880) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 7305631311597431685142) (lf 2023651) (lf 2023651))) (node (node (lf 12819095703) (lf 119852807847947) (lf 12819095703) (lf 12819095703)) (node (lf 136902151184565) (lf 8855274919476792344620) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332287348809) (lf 1080987063388209228) (lf 53332287348809) (lf 53332287348809)) (node (lf 3449251) (lf 91265774059558) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122313) (lf 3522881) (lf 1122313) (lf 1122313)) (node (lf 15503515811) (lf 7896026202248525037592) (lf 15503515811) (lf 15503515811)) (node (lf 13356277955) (lf 8486511179185817124916) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 7305604282303086018568) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1543675923) (lf 3383707) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 810742494416699420) (lf 4228243499) (lf 4228243499)) (node (lf 57730333745161) (lf 8043681238323460374586) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030076833839) (lf 7305631306099873546252) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 101715631349911) (lf 1026919680147488820) (lf 101715631349911) (lf 101715631349911)) (node (lf 103915996995733) (lf 117653516156956) (lf 103915996995733) (lf 103915996995733)) (node (lf 123709085524113) (lf 981894675969966152) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130775) (lf 792716003695263766) (lf 16712130775) (lf 16712130775))) (node (node (lf 87046201075363972919787536) (lf 1053959969609433174) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 105015911276715) (lf 1080958476085723180) (lf 105015911276715) (lf 105015911276715)) (node (lf 14698561690) (lf 9150566962934502342742) (lf 14698561690) (lf 14698561690)) (node (lf 3326223) (lf 104465953390654) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 286739) (lf 3178789) (lf 909835982286176326) (lf 286739)) (node (lf 11208532131) (lf 1053967666190827620) (lf 11208532131) (lf 11208532131)) (node (lf 35738356211743) (lf 9150611975841031946284) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332689952801) (lf 8486529214475047567450) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 94567664820356) (lf 3178845) (lf 94567664820356) (lf 94567664820356)) (node (lf 101166882275464) (lf 8855301930079440338968) (lf 101166882275464) (lf 101166882275464)) (node (lf 13490495621) (lf 9150449851752004452406) (lf 13490495621) (lf 13490495621)) (node (lf 9076870067985174806694) (lf 882780299661443080) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10182728842672787832836) (lf 98959536390151) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11215908654132681342992) (lf 1026919677798285340) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119860593516738) (lf 8634085135074296856634) (lf 119860593516738) (lf 119860593516738)) (node (lf 8855513644349823500462) (lf 891789699013197836) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 119859250946194) (lf 981886979388424203) (lf 119859250946194) (lf 119859250946194)) (node (lf 105015777091763) (lf 1117012562409111580) (lf 105015777091763) (lf 105015777091763)) (node (lf 14430134419) (lf 8412724213885960978504) (lf 14430134419) (lf 14430134419)) (node (lf 1941693) (lf 6272640667264605274138) (lf 1941693) (lf 1941693)))) (node (node (node (lf 872488965) (lf 3457325) (lf 872488965) (lf 872488965)) (node (lf 55528894275589) (lf 83567984214040) (lf 55528894275589) (lf 55528894275589)) (node (lf 12819325087) (lf 8412580087702768582708) (lf 12819325087) (lf 12819325087)) (node (lf 7181459523) (lf 8855491123045232099428) (lf 7181459523) (lf 7181459523))) (node (node (lf 1433745) (lf 3359083) (lf 1433745) (lf 1433745)) (node (lf 1053944579064430763) (lf 1080947480969445400) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 127007486173379) (lf 8043744286519220420662) (lf 127007486173379) (lf 127007486173379)) (node (lf 1630363545429098538) (lf 6124985642184786214924) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 118207768879251) (lf 131948911755275) (lf 118207768879251) (lf 118207768879251)) (node (lf 16174817457) (lf 102259682131996) (lf 16174817457) (lf 16174817457)) (node (lf 5436465223) (lf 1026926274868248640) (lf 5436465223) (lf 5436465223)) (node (lf 1153054011731837136) (lf 720657310145576980) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 6375612447) (lf 1080969472745799744) (lf 6375612447) (lf 6375612447)) (node (lf 9076653869361651925142) (lf 810742496027377708) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151174) (lf 1053959967663112268) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249018081) (lf 792723700276658212) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221666949) (lf 3391803) (lf 13221666949) (lf 13221666949)) (node (lf 125906229502117) (lf 8855211858086892765208) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557105825) (lf 8043744285419708792884) (lf 106115557105825) (lf 106115557105825)) (node (lf 1603338648727339044) (lf 828743704423596040) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 9731940489) (lf 3424627) (lf 9731940489) (lf 9731940489)) (node (lf 6936768500368374268044) (lf 8486511163792654336024) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57730333745223) (lf 8855464076158700388406) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726061) (lf 6493929530858903093260) (lf 15906726061) (lf 15906726061))) (node (node (lf 48930482233367) (lf 1053936877918584843) (lf 48930482233367) (lf 48930482233367)) (node (lf 12282388643) (lf 1053947873035026460) (lf 12282388643) (lf 12282388643)) (node (lf 62127843434569) (lf 8855419045659984740416) (lf 62127843434569) (lf 62127843434569)) (node (lf 1859763) (lf 6493992586751244533782) (lf 1859763) (lf 1859763))) (node (node (lf 35736342749209) (lf 126452897726540) (lf 35736342749209) (lf 35736342749209)) (node (lf 16711688377) (lf 9150449846254446313516) (lf 16711688377) (lf 16711688377)) (node (lf 48934106505241) (lf 1080989262411497548) (lf 48934106505241) (lf 48934106505241)) (node (lf 3383707) (lf 101166478983210) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205138888510980100) (lf 3162439) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 127005875298467) (lf 8633895965198249279512) (lf 127005875298467) (lf 127005875298467)) (node (lf 13624729795) (lf 8855464075059188760628) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 720650713075810312) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10134659219) (lf 774702707851493400) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 963864884028997660) (lf 7449600047) (lf 7449600047)) (node (lf 114912455614601) (lf 1008908577555447866) (lf 114912455614601) (lf 114912455614601)) (node (lf 13503521126143398363182) (lf 6272640659568023879692) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 101715631349897) (lf 1116991672695062580) (lf 101715631349897) (lf 101715631349897)) (node (lf 101716973625493) (lf 126450682920988) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008921229322158224) (lf 1053952271081635912) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023607) (lf 101165136855062) (lf 2023607) (lf 2023607))) (node (node (lf 106113677861009) (lf 1026940568519524359) (lf 106113677861009) (lf 106113677861009)) (node (lf 855787295844221098) (lf 8412679162496524402732) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 745549) (lf 8855446079352376918102) (lf 745549) (lf 745549)) (node (lf 3162391) (lf 107764488405060) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 936857581124190278) (lf 1106053)) (node (lf 11476983971) (lf 1117018060974129252) (lf 11476983971) (lf 11476983971)) (node (lf 11732412989545260630046) (lf 8043600170231632674868) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332287299617) (lf 8855491117547673960538) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 385041) (lf 3277151) (lf 385041) (lf 385041)) (node (lf 58827831894059) (lf 8265042148516679974936) (lf 58827831894059) (lf 58827831894059)) (node (lf 1630279) (lf 8265042165009354391606) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 891787499318853640) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 99516071190661) (lf 100059182235659) (lf 99516071190661) (lf 99516071190661)) (node (lf 11879702701) (lf 864791188308672540) (lf 11879702701) (lf 11879702701)) (node (lf 1053962173398212802) (lf 9150611983537613340730) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129856716849) (lf 1071933684510949388) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214830107) (lf 1053944574500093963) (lf 2214830107) (lf 2214830107)) (node (lf 105015777091735) (lf 1080987063388209180) (lf 105015777091735) (lf 105015777091735)) (node (lf 1720516) (lf 9150593976835685220424) (lf 1720516) (lf 1720516)) (node (lf 17248936127) (lf 7453250302382673575962) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 1409392645) (lf 3244337) (lf 1409392645) (lf 1409392645)) (node (lf 12148056227) (lf 1026904284635299864) (lf 12148056227) (lf 12148056227)) (node (lf 1581121) (lf 7896107282434980642868) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 9150666050922397696102) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695879) (lf 3162479) (lf 1695879) (lf 1695879)) (node (lf 26941055131685) (lf 8412679151501408124952) (lf 26941055131685) (lf 26941055131685)) (node (lf 8486430125394151096454) (lf 8634040096878999814198) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407546245323) (lf 7010429357724455305228) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 118209782145171) (lf 837764092583575563) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466419) (lf 1026922976333217820) (lf 1466419) (lf 1466419)) (node (lf 6375989323) (lf 1116998268757835840) (lf 6375989323) (lf 6375989323)) (node (lf 1153054011731607728) (lf 891794095985967124) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 4228112407) (lf 981894678989979720) (lf 4228112407) (lf 4228112407)) (node (lf 106115288719541) (lf 819749695282135084) (lf 106115288719541) (lf 106115288719541)) (node (lf 118211661586583) (lf 1026940568519524428) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248821441) (lf 891813892429758502) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 73735) (lf 3244351) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 810731500911099928) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545760) (lf 8855401024664405458996) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 125909316706469) (lf 666607518621007880) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10805715081) (lf 3424633) (lf 10805715081) (lf 10805715081)) (node (lf 8707709974640019669132) (lf 8486529178191163850776) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874309) (lf 9150620988537844842550) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080994218402152620) (lf 675616916899020812) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 48930482233353) (lf 837768490630152203) (lf 48930482233353) (lf 48930482233353)) (node (lf 6863008549520194945170) (lf 963880277192015900) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62128917192777) (lf 8486529200181396406336) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147495) (lf 828753600967917590) (lf 8121147495) (lf 8121147495))) (node (node (lf 53328528777241) (lf 131948912148491) (lf 53328528777241) (lf 53328528777241)) (node (lf 34638576115755) (lf 8486403088396713525292) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526963769369) (lf 1117019159478976588) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260681) (lf 93465468403754) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10268844169) (lf 3293511) (lf 10268844169) (lf 10268844169)) (node (lf 11208532105) (lf 8043618169236979400728) (lf 11208532105) (lf 11208532105)) (node (lf 15235375299) (lf 9150666023434607001652) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526599) (lf 747672310840082440) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10403111059) (lf 900803497418096664) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 1035922479140667420) (lf 16040468655) (lf 16040468655)) (node (lf 936859236700815496) (lf 8043744288718243676218) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507192090831) (lf 747674510937079820) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 828750302635278472) (lf 100064618446902) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 828761849185206420) (lf 981902372551442460) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1080987069898621072) (lf 8265105225299742343240) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2039929) (lf 882787996242837526) (lf 2039929) (lf 2039929))) (node (node (lf 864779649745617040) (lf 1117012563415990362) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 855786745484361882) (lf 9150548925446248644652) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 630813) (lf 8855464093750886432854) (lf 630813) (lf 630813)) (node (lf 3326231) (lf 108864000032838) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1204359) (lf 3326247) (lf 111056983359562) (lf 1204359)) (node (lf 15235113123) (lf 1080992560946429963) (lf 15235113123) (lf 15235113123)) (node (lf 12953575611) (lf 8043618184630142189620) (lf 12953575611) (lf 12953575611)) (node (lf 17181712544) (lf 8634103170363527299168) (lf 17181712544) (lf 17181712544))) (node (node (lf 647179) (lf 3391845) (lf 647179) (lf 647179)) (node (lf 90068884532267569981440010) (lf 8855337958876459368472) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 98531217785703672605851654) (lf 963870381587398710) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227529) (lf 74773099642888) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 810731505810817156) (lf 117656804573212) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 132504104607919) (lf 981884780365135900) (lf 132504104607919) (lf 132504104607919)) (node (lf 5167996997) (lf 900825483691229248) (lf 5167996997) (lf 5167996997)) (node (lf 1657386792661942320) (lf 675621313871790100) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 18143888187405) (lf 105562176585792) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015642841255) (lf 1080989262411497500) (lf 105015642841255) (lf 105015642841255)) (node (lf 1761367) (lf 8634112164368642523208) (lf 1761367) (lf 1761367)) (node (lf 17181884606) (lf 747685504979615776) (lf 17181884606) (lf 17181884606)))) (node (node (node (lf 9463472261) (lf 3391797) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436579) (lf 1116976278524887064) (lf 125906229436579) (lf 125906229436579)) (node (lf 175926222913568) (lf 9150485879449511854132) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772442819) (lf 6051162634893771505672) (lf 15772442819) (lf 15772442819))) (node (node (lf 927837191354318982) (lf 3342703) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1351106279510458404) (lf 9150548914451132366872) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1646665) (lf 8486484158687564480566) (lf 1646665) (lf 1646665)) (node (lf 131407411765419) (lf 7674512144379207122956) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7896026202252887867526) (lf 94567060308012) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3959873587) (lf 1116994970222805020) (lf 3959873587) (lf 3959873587)) (node (lf 7449862223) (lf 8486466149786613104704) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 81370840498196) (lf 811091) (lf 811091))) (node (node (lf 10805829783) (lf 1035937874518523976) (lf 10805829783) (lf 10805829783)) (node (lf 136902151184567) (lf 837764093791649836) (lf 136902151184567) (lf 136902151184567)) (node (lf 135254360342678) (lf 1117012562409111628) (lf 135254360342678) (lf 135254360342678)) (node (lf 3252619) (lf 891803991590617126) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122439) (lf 3375425) (lf 1122439) (lf 1122439)) (node (lf 10847144912192639614982) (lf 8486313005409049673752) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4765294659) (lf 8634058110177997701172) (lf 4765294659) (lf 4765294659)) (node (lf 125909249589412) (lf 7305586267904576503816) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 14027071633) (lf 3539321) (lf 14027071633) (lf 14027071633)) (node (lf 3288719399) (lf 8634112137980363456536) (lf 3288719399) (lf 3288719399)) (node (lf 57729259970569) (lf 8412580091001303466042) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856929839) (lf 7453178237092054122508) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10330573015638421438472) (lf 98961147199499) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1387137825643986964) (lf 1035937872303685660) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709085573321) (lf 8634112159970596012096) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986798647) (lf 6494019608349008805910) (lf 7986798647) (lf 7986798647))) (node (node (lf 53330676293657) (lf 1008923973335646294) (lf 53330676293657) (lf 53330676293657)) (node (lf 1414164371814563866) (lf 1008900880974053420) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6376087635) (lf 8412697199984778100822) (lf 6376087635) (lf 6376087635)) (node (lf 3211535) (lf 936845485422542896) (lf 3211535) (lf 3211535)))) (node (node (node (lf 106507) (lf 3342667) (lf 106507) (lf 106507)) (node (lf 12416589989) (lf 8633913979596758794264) (lf 12416589989) (lf 12416589989)) (node (lf 55530505183301) (lf 8412553067204515938358) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726941351) (lf 882806691161735176) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14161240211) (lf 1008889888475185176) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 819754091852234780) (lf 12819226791) (lf 12819226791)) (node (lf 1663051) (lf 8265123232001670463546) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 765688909446594572) (lf 16175194319) (lf 16175194319))) (node (node (lf 85232590831888008332066826) (lf 981884780365135883) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 30239992635415) (lf 1053959967663112220) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839151123) (lf 8855401035659521736776) (lf 5839151123) (lf 5839151123)) (node (lf 206716307046488) (lf 82469681037334) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 8265006124671624741008) (lf 1035951068658057312) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953559221) (lf 8634058105779951190060) (lf 12953559221) (lf 12953559221)) (node (lf 105784551419033653416149022) (lf 9150621006130030886998) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244315) (lf 12348883032) (lf 3244315) (lf 3244315)))))))
set_option maxRecDepth 524288 in
private def p36220 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x420a8cbc0f10055465603181bf073204ea8c9c1bf017d44d60968100a0ab44d414f47e3808a415212ec05b04b902a63f180a8a323016c1c09102a31f03848c6c543017d462e18d80bea3130c7405f47ed91761fb28c3c7170ab5461643787d0919323244348867087d460e3fe8870a3030f041d648a9919a22a23efc0a910fa1f7a881d103015145fe17290dea2fb03848bc517b90e221f6471887ca2f30bc405f47dd80ae02a43ee88e10fa201bc00290e286570cac05f510581524414093517780c60bcc05f5173836602048b95175870243aa8b9c0eb070244aa8b8c6090c0945be062853522b945ae296805708ca45aa8b6c05722d7133424f5169818a14ec335915ca2cf22042ad47e78fce02a28b2c0a90fba23843e8806ea2c7015c0a68126a2c31aa4283515f8c1e452a8aec4d30f7f015c3df515b8fba02a2871d0e304b9233647288cd0e89455e02b9156a2b31f5441b407380ae01ca8abc03300d545560a680c305be43aa8a9c057006a137c036515188720c4a8a7c60f0ab943ae02b910d1132207412d800f000a43aa886c0570fb21fd48865103a206098242cc8bb10b143c600a80a921e21eea413c899104d21ae468886a90f3217443c48039132200a8a6c7df0151418e05490630ab1452e054855d20c7418c3ee512fa17a10fa0f0d12f03c1452607581248537020c14d484f91ca213a8a3c8bb104942f646b8862909b42f442648d791b2235a3f2c7e50151420619d835c90432084840830ea28b040c2cc47cf88761f3c426514384e60eb28a0d0c906b544fe19d835aa27b189c89dc693209144e62a280be90e7033c439513780c2071c1cb813aa2530cec8945135815243c4411513391c22082898c8d1103144be40587d591a21f52018c05b006144b60a681e0a25701640549105025544a61ad90b707b9449e473884ca24b0d6c891d0c90ef54486411910b062141ce0209072806300c4035511fa1961dea86dd0db0621439e3a290e71139447623d8596a223020c02d820922220a7440b911b91c6208a881d1031031446602480d5011d43fe02d911090e700fc045481595ee2c441158b9a8f87150428947b9902a20743dc87c30fa221dc87f47e18fc202a23dfc0a90fba1f843dc87bf0fa221cc87fd0ff00dd445e4688872a22b207444c8876a22720e4188511184120972887c4650b5a1292886c06b00060492885c8e3106944262a080bea20f44140545101a20202a23f8c8d10fe144163f8910391a21f82880c7e320de049241cc7c3107143fe003849e8fdf23843f750fd80b200cc061814d118b01ac05488c50fa143ee45d8800a107420c18748099012205287cc1b1024943de47088148ffb238c3fe50f584220aca437c8e110dd43ce05487fd21e3238c3ef50ef900e078a876c0ef02751fce3f988bb103543ae092806b21d31fbc404c8e10fa11fae40488e30fd5439e47388caa1cb1f0c40e48b191ca22c2871c81d01521f0c3f250e185f60aba86fc20904b5437607b8190a1b702a441988c591c21f723e4c7c9118943662468596a1af0924846484b8f4e1bec3ce47cd8f9a212a85bd0b71099435610c821b0ea5434e09a83b0a1a31d5c34d8778a15342a442650cf867643363be90cb86ba432646a883f91ca20fa863c569017d1f1e46b87c710c610ea862c3050875430e1a28374a183040c1ae485f842600aa3e7c7cf10bd42fe0ef843ca17b1f3c42f843ca17710f41c490b990be211e4738846a16b0fec85a4841908210f43e38862a16f239c41e50b5879242ba859c33906b942c603d84faa15f0d1c08d8374a15b048c1c450ab8bea2bd2467c8cf0e891fe607f80fd0ea51f2e3e587f8a153239c469488b91ce222a853c3f107e60d4c15650a591b22102851c333063e02fa850c025004e190a84fc21f05fa0ab22d8c7610b96048c2d8509d85f60aaa84dc30d03b610fa3d7c2f9055915de3d787808adb15b40588576a1330fc41fa8211212f0bec15642cb84220b2c1555095883e0fc2849c36901e6047a848c40107f22efa830c46f20c1423e2a3846f0a2d42361e1908b87fe0dca844d0891bb7376c348869d1bad376e6ed86931ba942266e88dcf0d2e372a843d0871d36132c74a5087a0ee3a742678e92a10b0c44841c81521032384419507f87fa0fd242ac8e110a941f63d5907b88021e4283cc0b1017607e283bc4e109923a6283ac065096e1dc425a507380be035c0b5807ca0e321d4837c8bb0fe541b61fd834706e541ae05b802a8427084c10a87528b7b1dc42de80650a8e12da834c0650a8e12d2449c7b10f111e1e3b287868403238444941fd815602cc0fe41fb840202b40fd50678ec61e12832c0dd0669418e4708880a0c3151c28745c38b861d242de46198c321e4282fc2490cc541762df85bd0ee2416282dc46920a541662a1806509d6119c25b505780be150c27784b6a0ab017c06d84f100f9414e2a0850ea0a3150c27784b4a09f1d6c2eb877ca09b0bf4157504b842e0aaa824c77b0c9e411e46a889f91ca227a822c6812065410e2af8567017d41063ac85d10ef940fe07f818aa07b1d6c3be503b8b0e162401550398efa1cf41ad503786161c8281ac33f08120f6a819c21705f209c22a8c5c70aa213a2818d0311926174c65850318b92173464b502f86160afa816c5530aae3722274c49909d1) (ReplayFast.packedGroup 6 0x199c24f529f838603dc0a152858a8e4a12883c1ab220e04a294ec1c507d60bec21a529b87d6427294cd0a510c54a5e0f9861ea52b189c3275293879e224a948c24106e50f1608d83c506e94a3e2c585e6a51b03c40c4528b8b0a165a944c2fd05954a1e3658790a50b11bc25b52838e92165a940c6d10e7149fe3c087470cb949f6422835aa4f716142cd527980fe020c4e852778b0a166293ac24f06f149ce3ba85c4a4e31ed41978730a4df160c2cd526d891a1672935c3ff04920dea934c7b30f21499e3d985650c4549962c18598a4c70ffc3c85261868a0dda92fc3ff06e9497642890a52101496e153907ea4b318cc36152578eea04d42df525580f613f2929c7b5065e1172928c8d50ef9493e31b863500551ac62c285e48657021404186b086330c64195524d87fa1e42925c701017d492685e843ca48f03740fb49d186160b02493c9d10bee249a922c2a70d89490e15383eea4830cec1f0523f84220ab291ec085010648da91dc8d7116548e61908454a46f18a435952358a921c3a919c76d0f4548c602d8877222e43943f0800b04b948be06880be915322a4339522d81aa48ae025808ca45311942699227893e46168c2806ea44b01642d688cf20e204aa208c2e108721042911c035018a137c03752218c721b0a90fc2e108721f9440c8410a43b00d4263849f24374614036519f81ee467a90cc1c301ee062290bc7130cce1baa90ac0fd068e0622909c3c1028548460db83810249483e2c585e4a41b03c4905c1bd0311474e36691d2a41306240c680ff0bc9448615b82072241023e025808ea40f06fc22581fea40b169409551a78c82469a901c6770cfa1d4a900c76f0f3547fe23984710ea547f643c849ca0ab020c17383d920a947ee269866b00e247e6404825ca2930e048a487f304b547de2c18596a3eb1e9c3c851f38dfe1e6a8f8c5fb03c547be3a38782a3db0d141b951eb80c2071c05f51e98eda479e3d4879ea3cb0134077836f02c6047a8f1c16703ed478685c843aa3bf1c1c3cd51dd888a10d28edc01701194766319865aa32701848c9472d8e5a1cac3c851a98bba060220ec41d017d07860e38061235100be017819503c1475e1be8260a3ab0b7c33487150dd5474e31986c6a3a30cec1ed4f0d9e1a19ac78951cf8332043a8e6c5430969472e1ad883f10c210ea8e4c5430add11262248790a38f00a424a508585be19a438a908504b91fa609387ef0fd147162d6812aa1df22b48775167915a459a8d6d1ad0869470e3f687c0a383119c25e51bf841243dc899825b053e0df48dec3d5086946ee2cf91b98cca12f28dbc21304a946d63ea806ea367152c23384b6a3631d1441e51af8ec61e028d6c3030f35465622f849ea31f150c25e51738c4e41228b7c5650e7145b618182d38a9602fa167c2d30f1e0b3a890c2dd22420a728b4c7ef21f1458e1ea84370869458602380929043020c15b8207104111ae236846b0ea5456e03590e921f1419e3d29066a2ab1ea48a8c76d0f35453e423883ca223037c2b743b3829a43e21d5c3ab0e960eca887c261222a127a841c05b2105208616e8820a1c7016c871510380b6440a87ec08522dd41de16f91688f7301743dc48e7835643f22dec5bd0b7d116e02d845a91cb14c48a748e385c24542470c08522c1236629f860691a30bac8b948cf8a6e443a465c065231d231e0d59162917f06ac8aa48bd8a5e45b245dc2e5222122de271907680df015c037406b80ae01aa038c05700e101b602b806c84b7016c12d429d81060a720bfc08102fd0606040818089430174250449f80ba127a282c0850a09127602e849c894b017425244a380ba128a12fc05b04bd098e02d826284c3016c130412b80b204aa093c059024d04a602c8128824b01640924503810a140a14fc083053d141e0428506916b059c8ca48af91b2233a450c8d9114120ae472882a8f7b23443de48ad91c2456a434c8e1116d219e4348866908b21a4422483190d220c2455c8c71169229e46388aa90f7231c43d48a3918e228a3a2c8e70e89226e47388ae9133239c453485d90ba22fa44bc85d1159224642e889a911b2174446488790ba221a436c85d10d9223e44c88bc8b0322ec2c048899176225a406c8bb10191f1647187c48f77238c3dd481191c620423a2c8cb0e8917e644785f88f8b22442fc45819112160200ac7c500291f063e080148f7b1ef400a47bb8f7600520f0c0c300ae07828bfc05b22fd43e6075805921f142be1fd90aea1270134849505180ca4142822c063208909c60318270896f019425b413b80c204ea0a0c0610281050e030814280fb017c03e413f80c204fa09ec061027912e603284b88977019425d44b580ca12d2834c46f20d140ce0319032a3571ea43c851a9860644e2410c821053943b603081bf02ce04ea0f0c1e100d505860df806102c243b28d3c63f005546961618843105f231c41751a3808e0232018c0c50061468620082d0a33f01840df81650275467607780fb0b31466e3b38780a2170b840648439061d208e8858822a29306cc02d83812291466601f80cf011912f603284bca28f1fc442b50df8dea216e3d387a09003451c400481da21a206644c885a9007200c40e445b85d606cc1ec90df082e2064468885688a7116c3c6845290ff217443f47fb91c21fea841d0df052a)) (q (ReplayFast.packedGroup 6 0x20fc85953d1897e02dc055806500be15bc9ec93d1202e3a4a9ecc4bf016e02ac2b7806500be405c74a53d180ca017c45b5017a02e138c272901aa02f40542739016a797173479ed2bb13bd395672a805f00ca394479ccf3909ce3cda72ace5509a23cf272ac05f1ca94e7e3a288d29f1318249e587811f124f4425f805f273e3a6a9ebc6310cb94f563a687470b814f4e1759174a7a3174c9e7c5f512614e9e3b893a6a79312fc05b80ab09a24f229e5cf89097e01949e593cf09ce4e7c80a53cf897e02dc05580650ade405a9e6c7b526994f2e26884bf09a602dc0558f89279315bc812468d907e0d82344c68d0e8e1a229e0d3c109ce4f1e2688ff6a7833fcc2698ffe9fdb131c7f653bd897e4e7a8edc00d09493e26032805f277a4f0474084e31fe53b9e05591da9dbb3b747c481991dcd3b760cf81931db94f069e084e509c64ef4032901a8b5f1d0c39e85aea78b1fbc0924f1f829a3c7a9e1c38105d6441a9e0d3bd0f02019402f93c10ba6175430b85c713d6242c736816d24c94f069de805f00ca3a529dfc20527114ef626684cb0992017c75053bb8046005c3688494a7331dac9cc47df8fbe140a977c1b125dd3996059801f0315392e41f835a9c7738ec7268e39032a392a71dce3b1c7a06647324e3b833e064c71d53b9845619529dbc6cb0a214ed63c28e80a44f004c00292269fd71b4432d4f2980c2017c7944785899a13647f547698daa41f21dfc769077e1e129d9c6d50f214ec60a68fa6a3970ce48e5521d88be48729d7d1b106b54eb693e92949d47019402f8ea30cde3a529d5d15906211e063b18780a753018c030805f1cee3d6c0a68f9ea74f019403092c0a74b3a140a78e5c9e533ca49d28e4f00c2017c0a38e5ca74b0184794805f1cd53ca6794814d02a63c6a794cf2902923d0a9d1c2630fe604aa9d0c0b3015607e29cfc0b7015615ba9cec223060a0a2a9cdc9b911ee077c4ce539980ca018c37d868ca72f018c030842b069a0ed29cac06300c20d141d8539380ca018c9c8c6310d154e3e0318061084a0eaa9c6c7d710ea133424e800700d94e2e35f86c10d0910460d68410a7130b7c87147b98f72097285dc1b1036642ea9c3d0b908794e163a6875104414e0e15982ad069a4e061fe83f0a6ff2dec2e48b90a6fb08149bdc2ed04b946d62ac91b5110900fe01f80cf00f94de600e802300524dde81d859aa6eb41ac25b53738a9612da8f9c7a723e54dc6234850ea6df1dbc3ce536d8bc2060220bc1bb05de105a9b5c1b101d604aa9b4c05903721f929b3c447089a0fba9b2c4770ea51cde17282628e671ccc3c58736a6c703ec2db8142a6c306dc095535f89260134330535d83be4d6e924877ea6b34d5c3a95355a6aa1d5498e53578a921aec23b8510a63b45548f487a924ca187c98e861b02c20e842c185bb0b2e416433b8752a6ab1ea43ab87590eb61d5465c8dfd26aa37943cf879b080e10ac36c870319fa38042c2873d0e76179c2f2817b09fe0f7442986aca6ab1d642f78db0a6a705f497f535189fe1ab29a7c8d5113e19329a6c3f90f214d2e37d93498ed61e6a9a3c7570ef14d162c187750ea54d0e3db907aa31f13e48c784fca6831d041af533f8c52193299ec7750b7d4cee3b7842526094ce62c585e5250a171299bc47f0d42193299ac5850bce483493b533383824ac21e7c3cf0f094a2631991d325121b0a998c6310cb54cbe3ba85baa65b0d2c08a837889231b6c31686ac89131224248802aa657012c04953299142230a3b2c7650f0949f693e88a4a64f0904167532584820dea991c48d09f147e68fc806e9fb33f4478382b91fb1212e3b5884aa643101c3ce531f8aa61c6a017c1a9005d4c762c1876d0b7d4c6e0f9845ca6331b643d053178da21e4298ac6f30e614c4e2bc911ca623228c421530f8672042c1ae530d8a721bbc44787e4a617429489f53099e4e065475650ad8c52193a3b0c76121594c1e31482950a021aca982c7ab0f3d4c0e3e4871aa6031b3c83e52ff852a0f8435788539156214a97ec54d09f548a629a9228a5ef0e2497b877aa5f31d6c97c52978f564a5a97dc84f10914be61c4877d25ef1f3446f514f8eb60cfc1ae914f07111ec624691f68f0b1ec43c2421fa1d2049210ec21d043e1d4a97ac08305ba1f928bdc53508ca12948bd8506a5e714e4232866f09494bc633784a2a5df03ac88252eda51e145a975c0850a6e22b2974c2eb03761f82973c60b0c094b960e283eb03114b8e06e92e1838202fa96fc54b09754b7617882c725b708441555039887a2184431883f11ae40e296cc04300f94b5e0e081f69b431a8434e8da09b371a5c34d86931b354b568158fc90cde406a969c69d0caa4b46823877aa59f1ea430d52bb80c24aea966c6290ca54b2e819828a8a3b147428c8eb8a59348ec35752c78e3a4b163e488daa587492481e52c18b06170290dd21b09394afe76081511d4d4af628786c8a57701942e152b98a961e6a8c2c0df01a23afa1c6c52f099a46142514385870a1cf41c652b78d5244827bbc4e309b23dda95ac68104e14ace23385968f031e943c0403b8076043a376c6a90dd94ac617d80bea55f039c0758ea8a55b1eec3e9510580b24412955c05100554aa63d4879aa54f18ec952c7730ea5208e16e830f10460a6a951c2dd040e0adc14e52a18a7a) (q (ReplayFast.packedGroup 6 0x1a4494a52b586024ad2a14c0d5011949ae1e1926aa12b0fe484a54178f56505aa0ac34728294966366925885970bec165534b8f4e4d2a84fc6bd213d412e17c904a8a27144c288858508d2166aa13d4231329509633787b8a84702040419240a8431d2c1f7541f84560b0aa0ed41d129a1b344a7541d8daa1b3c508541b82060d82997c34d0759257e99781609227257c2fb8912a833107c3ce5417884a4dbaa0ac3fb07dd504e1f883f707fa427a91dd23b0ef950463a7868aa81f18cc366865ca81b1c84962877ea81703143dc54098ea20ec2a03d0e900d94b5e22392d6a80b0d1c1fd83f0a807117c250540181aa02429ffc2b72215489e2a482fd0d7e1c3a3dcd2270f711cde1048736a7fb1db42c585baa7f74a5432786291ba538b634f86990d4638b29fcc6310d09421e80b9086a7df0fd41639098916f405c74e88b71d41405e9f790169b371a4434f869d1b4536666ce8d9b1b314fde27186170ab94fce3f98128a7e30814175825aa7db16142f353eb8ea611ac9f1c63d00554f7e23391cca7931ed439a53c18d7e4bb23d7c2170f5d121601e84d70c9612129bdd20108694d3e07b9136a5eb11a42cb51cf841e09c28a5c2a705a142f617080cd0e32452a807c811102d3f6e3ab8627269e1dea7e0c6270d263efe9cf877a870719bc9bd403180c20e0c0188fbf09a2134c7c04fbf80c2017c73084cf1cc53dee2f385169dcf205c12e42cb87c60b2a74bc29b104e4bd2733c37d2539277605a80ab079a0cd21c1c3831cce182401889dd0292039c74b81b90a7616b472287f71122181274bc03109a613448144e6780624f244eec3831cce00c42d381032576247c93b85f113b939a63d486229ccf00c49f184bf016e02ac1c180311cce15bc07380b30156017c00f80170c124aec74f81b90a7616b472287f71122247c2ff85dd031639a40cc808d1c8d399e1c181031cce1672743c1030b39399e01884bf0706399c0a2805f028e39bc9f180b301564fac9d089df03ed399e1c1805f1cce3a1c0a4814b1d093a1e018806100be39742688f6c9ccf4fb401883830206018402f92651d0a05d474385a311f539160dc80558b5a049a01bd0bd0efd00c601b8065278200dc1c180651c8a3f6c7338383006e3a5c0a480c5020601940318055202e3dec7df84e71f82404416f80310fa23b9c80e4fbf82920314032806300aa3efc80782df00621f4477390189ef749dc82d4ee783724baa74bc06500c23dea733c03700ca4f92732c30b087d391672284bf00ca4f7c80b4e4580ca040c25f8023002e4f9424a85990e9a09fc32e403780ca017c1c18e97006e3a523f4c08304121eea01bc05f00ca018472f814b020649dc01b8ee71c8900de02f806500c2397c0738e651cce06c43f48037239d4f9e23d927aa7c31d242cc4e9780be01940308e5f1d2e169474a53bd8e9a166a7eec66b05be032491884a5001a004c9c44f89870222fa751c7d100d539de46d877e9cab081412d4e51852a40d2474c06500c24f522bac7590ef90e0e7c480611ca20e0c26984d11f0212fc72a85751ca23a8c9de8383098e134c2688fdd2576403479f8fe127d639dc4748619029a3ea27eec0631f910e0e728806500c60e0c7df84e71f810e0e728806500c20e0c7bdcf7909ce3dea1c1c5751ca201941c18fdb9fb6139c7ee43839ca23a8c9de84bf00ca0e0c0a8814d1e6e3e9c73b93df0c310e0e16f8e51018a39540dc8ea3277a4aec875838306fe4f8427385a511f60f441e489eb223e25829f0c4bf00ca3cdc73b87a90f224f7e9f593e491d314ec02a81b90b5a23a479cc0c505be22b488287d1000601aa751d3ed1ca3019402f93f1277a019402f8ea31d2a394473b84bf1d42131479c8e8e9d47394473b84bf1d463ce69f591aa9d47019402f93df099e136c7454e778f1a39b69f0861e9ca3019402f8e5093bf1edc3c8844d0c3d15d6032805f0aea277c728ce511ca6133c72b49df8aea277c26984d11e7d277e0328f388aeb39549f38f8900ca15d49e0878d097e02dc05593e10c3e15ba2bac78d257612fc05b80ab00ca018402f93f327c2187c2ba87291cee3a5472f8e6d0b4a18344ef4e7780c6019434492bb00c2017c9fb8e611cee3a8c2d689e4a7ef017c2d184cf13be183473853f380ca017c9f8ce811d0a133c74453ed80ca4f027fcc4cd1ff14f9e9f38f88a7c7019402f93ef27c54f9e25f80b701561cb42b853e5a7ca40142739006a7cb137426f901aa7a3131c26984d120193e26032805f1f1222dc9e893e51d254f4626784d11d393e267c493ed27c93e26032805f210e3a8272ace551f124f449f393f109a21ea49f9861ea7eb082487153f3a7c23ff2988d3110ca94fc63d493ef09a2134c26384bf0f224fac80653ef89a24fb626984cd20494f9e9f393d0a1ff0b9487f53eb816e02ac9dd8570a7d3288418589b0a7cf019480c84e720394f960329016a7c7421c750806500be421c2648e9ca7c305b400f801706da047a41ac81110694f7e032805f1d333a642618e90a7bb1d6c9edd12321654f4602f80651d2e3a7c2678ea4a7971b3c28853978ede4e5a7c4d3d11f124f2626684d327913e267c487811412017c9ed89ff0d364f2c75053db8f02282425f80b70156019402f93a713be173475093990aea421a9e5cf890f024f2c50453d991aa) (ReplayFast.packedGroup 6 0x4b243bd53478eae18b49cf9346aab70ce43ad8386a0bb058482e55598c5a1b6ca655557806223daaaac4b50d11554e31686db0d5d55462f98c4aaa9b17cc6264a5baa9a296c2e88c50aa9f115c13f8458aa9b175c2e48a589527175c2e485d31525552e2c19484956b2ad42e885d91aed2ad654b85cd156955263c5865caa8f0d4c1aa802aa14f0fc43a590a6a93f527ca9c5545883e115a9f4d3e912a5550e2f985ed1549550617882aca14f1eac20f90a707e654fe17e879caa7b1d643ad8cb0aa770fbc84f87528fd7043c3f581e2aa731eac20f879eaa6f1b448fa553588d21442a99c3530c6e1d4aa98c5f31b7954be3b9826d0c621a1a860c5790e864302a5cc77329714c0e46d85530d464c0aa96c5790b2d54ae13795298d161a1ca93c54b0969549608190cca18343042cd4bf997f217bc5ef5523880e1e82a90c34d08560fc2a8fc34d08560fba9f5c76b27d55476015835327d553362348514a4830fe492087ab299943268648360aa3708e481d4e4ba09223543a08e4aa4fb1cf493e54d190562352704ce090bea5342704ce090be22e52a8cc10b28fd5436a868b94aa2f1b643985515a83649daa89c6d3249954466e2950f8bea54362f98b709b8b37142fb8b949afb17242e98d7caa1717cc2f68db6aa131dcc706c63d0ea52e66a848e0d0be22e62a84c5ed0bea2e3aa82c7af07dd425e1fa909707e13166a828b0d0be23162a82c5ed0bea2c2a858c3392199351e85895049a5b542469685ef1a8d54262f685f31a55541e6e085ef1c09541628a846908ea165aa81d03b0b2d54061a69344a9ff17346f454e9a14a22841af94e90ca553f623d859aa9f7165ca7cc47b25a153de8238778a9eb013c24a54f3820642caa59c5850b2e11a424a804f0b3142c685886d10f4e52caa78c63704721972a77c5f317251a363be82230d194cc63689330a163528485854ed8ee21d4aa75c3c1295d42c6a4885850b2e49dc234804f0a22125408f8541216153a623d94e78206166a616cb030bea30b26e4cdc916ea17cc5cc4dc98bee17d46e454e5a9c642caa6dd4db0be617d45b654e3820649daa70d4df1a5a17dc5a454df8be617d45a154dd8da61e9c92654db9b8217dc5c854d98ee64faa622d4d9188a17dc58654d98be617d458354d7988e17dc58754d58b0a0144026859aa8bb1b44a2e5447a88e0ab23e3c7c70ef5534e1a683f6a5a34b4499f54d18bda2e2aa23c637288d40e60e59038a4a30ce44669250a95f09b4a57513d84561d7c89e54cf8b5a3b0aa66c41f2841532e24c869b0b9a532a0c2c185085e179c3a4879ea997532c3be48999132234aa65c8db114e19c28d8c6270ebe46c2a64c22b2277189c3ab913aa98f0ce43af8744a98b0cc439c50c5880e4312a61c32f08a9530613483aaa97f1dcc1d854bd817207daa44d4892079450619c91410ef946261989188a97707640ea8a5aa97309b48c0549b8eae526aa59d45d29661442024c049012552de11594b586720d6a9b2c47526c952ce2a085490e5d52c62b2872ea95f1dcc99754ad80920232a55c5410c3511de23b8642a9531b64203885aa94f0a44a52d19905b1528e2a085490e6952862c981870bcd527e3a59094a93b1504288549b8d261deaa4cc42b292f1dbc3cf54958aca51aaa49c7710d09524623785470a21523e279804509f55086a10879ea91b41fc1f781c50315522e01889b8a9130ce48a0548788ea03fc835851692bf257c2e154858eda1d4aa41c1d903aa2b32a40c7710d1d51162009444a8ff1a343be547d8e821aca864d0c90efd30f634e86a1187951ee34e86a116c544d60899134a86f50dc5a55479a8f2363c2ec8acca8f3174c2eb8a98a8ef076451d51978b2e16642349196a8eb483430f54738ba617346f652c388124b0aa38c03113892676018899c938300c44e0546f804a0642a36c407070d44be897877ca8d71ecc30d546984da1a22a33c4770a2d51862159460a8cb186c2a6871aa8c71eac3cd4fbf8c5a1d5c7df54618ede1e8aa2dc54905fa516aa2fc76b0d1d517623b84690cb5516e15980290a2d48ee3ab923b09214d1e34b9346a3630ce48d890b2a8b31a8c3bc5457838603dc0c55455a2821dfa420c8412165490620f9240a8a71a7438e4037806e10fa346c68d11a951460158355210f163c3a948b7a10e22daa27d0b3253210fa8b3c0cd22cd51363d98620a89712b49fe542f8d3a4122920c7ab285d42de92090b7227d512624c8670915f22bc45986b2a88f0844330544586420b62a21c84506b94f669ec903ca8830944330543f837a02fa883c059220d25660188958a87b0914331543b96ca1a745b15439848a1972a1bc1d71511246e018891aa86b077c512543385fa1cc2a18c21705f20acaa17c7a10f3e1dac913542d89da0a2a9d6c691275946d606391b4a6bb175c9ae5055836641529fbc0c727ed4f062a493c09fb71a4c7ed538d818e4e32a09c58b24ad4ba602d92e8a5cf14c4973438d818e0e32912c1b92449485e29e9216a2930bac8a453e58e9e504a8a5c6cf2295481e06e92068fd3016c3f453d1a7a24f92944c78f25114db60da936ca40b06e490252f18a7a4bc26d0c6931b414b8e17a92e2a2df1ecc8b748e581962392471c0c911c5238629c88e091b306ec46c48cf80ba233a98ec76d26390f161ff83c4a857)))) (q (q (ReplayFast.packedGroup 6 0x814a4d825c8b431f343c08a090eb202dc055806500be3d6401889b912420f041e4898112ca0ce47ad85a11eba040c1ae884511be1dec33584fb13fe4e642b94f5d8f0200c44dc8a0900ca018c2cc926d0e921d344fd8fc10d1627fa7adcf5912420f244b283c113020ce41e689a50f0205143e68a090eb2018402f8e6122824be41028033081a47ec7c049219eb21e04504806111fe17449d08f491eb60f0c4d281d5124126469cb89909eb71e0450488ff0ba2017c03093a11ca6005c00f811e9eb31e0450480611eb223fc2e88f6c9eb3018402f8175020605dc3e6878114121d640328063023625940fe938f13020ce48598f6d107a16843a286250cda27fc3b5868a8f9b018c0308f571eb6018403280631eb21e04504875907820f244c0896506720e2c3e688df0efa168c7ae4f5b80c2018c3c08a0911fe17447ad52ada55a01bab37c5ad002159b63d3936eacd70cfc2048386acd31bd492c56678da61ed41948730accb023416c5663891a3faa921c3fd2485598636a93bda77a1982922c6cf2489597e246928aacbb0bf410e9382aa8b1eacaa24fab8d963eaaaddc7a72b75494e1ff9252acb71b44aae545b8d7e516ab0ac6d52879452e1fe914aab8f1b54b0a53c387f6571a9c6c05b27854c36042930ca203016488050bb835242ea90fc1ad243d46fe17291bea1070a5c841521b90361f5c035800504b900460a6938d099a41bc46380110006486a977c08125dd59663798510acaf010403e529188064a42b2ac76b0e1a1e72b29c7a90c3d594632d94f10911593e2018790ac9b0d2c1ba564b83820c0c30d964981be44e21f9c3f301fa062ab23c0df0c3559160fa963aac871b4432e5249a4921deab20c33b219b042c866524b8dfe492ab1fcb272c7b17dc654563b8852109c05f554587f25512799cf331d0a05247b656398d8a412c34755fba7a23a3cafd8ea0ac6f04dc9ea5635826e16fab19c3af04ea0ed27fecffd0b5a3fcab18c12d076158be3a4874b020158b63b9826d2a5158ae31a848b0cb558a6368962789265572b12c265069e0882b11c265044158863a68596ac3f1ff43e9561d8cfe1d4ab0dc775026a1702b0cc7730d15585e0998176ac2b18dc11e865cac271bcc37e82b2ac230d440c8458d8b1a11e2a37c39d0ea50afe14a82be9f970adc21d4faf89164de267fcfaf19fe17bc6774faf8bda17cc6764fab8de61b1277ed46f05553bae7758fcb1e020aec7d74eeb9dd60adc15e8efc9dd73bac15c8faaabb31a24aec9068ac1f0bc41575555abb25552b06d2dd0d89582e17882aaac130a541ed5607838604f2b02c2110561571e1a38374a947070c07b813a9e5f07140c84e039bce571c7014f1f88d200aa737c4692946143a729ce6f1e5e3c7c7295603824e00244564e6f9cde39840a98f489cdf051c0a48e6eac030bec159447588ea143aaffc3b1075a071c09e48bf9f523a847f08f81117e3f22afec5ad25dd57ee2628e948adf1ce42b78730abf31dccaf78752956b119caf84a9395262ad2afbc3b12beb03ec3a955f38996139474050878eea421a37cc6c70df20aaaaf8c349069600aaaf7c34f2bdd15be2a2856eabdf0d440154f3980b63ce2af6d32d06f20d2401555eb8eea163c1a88752abd3154c2745273827249caaf3c0f301ea1d4aaf2c0b1017607faaf1c351075931f619d833918f9578607c85c0a0ab082482a441d883610729a1c6cf2685577e2c88510abbb53e42ce55af8eb656baaedc7510b2d57663b88686a6234c441ad4bbd82462ef2645cc8b151a048c6a055d788f64cfaaeacc390bde30d2ae9c629266d31ce349869d18e5574621f81cb1cd124e60188938811f03540474acb959617bc55851af8f5246baae7c46709711a7e63b869f187d573631486ac9c6f1a5471b55cb8bde26daae4c56509f5571e2808db2ab8b1ea4ac052538786494aae1c7b70dae498aae0c1231ed956fead38372ab7b11ec7ed54498db65122418c831058956ee21687010f3954fe216953f07dd56e656685d11bd156d62e495b4ab6f11ec27c55b58bae2adaad9c5f3188d56562f69594a4fb49f432755b18ee21d4c9f1c63b27c555c631e95709cef39dc32754c38f6a530aad7c22b275e15e4115833906b6210c451911d0ca556b618590370c2a10faad5c47b0b3956a6215876f2a09569e11b8247005556963b9826d0c7612a434550d38eea434aad1c82b10c156862c692a6a73f1a749cf559f80f613e273bc8a31ced411e823877e9d2f0b7474b52518eb64942acec2930db21abaacdc3310ad21ccaaccc779208f411c856559789fe48daa82c34d2a0a4cba9d7c339275d53a62bc94e8ab2b17cc5ee5593a6524cfaab0c30b2ac1564631486ae906320c4452558fa1822332464c8c90e414a6694c835c85a70194169558d8be635aaac5c891002956262358494ab0f0ce49d655858796419aac1d1ff0979560636b8790aab31d64aac557f89fe1242abec7ab0f4155ee3b5879caaf31dac34255778b1a52122fdc2490cbd16c62bd85fb0b6155d6185871ca14f107c85355738dfe1584397557184ce1a2a869c3c121a555be13b84f8aadb0844aa0556b8c62197aab4c4ad2925558e3b99562aacf1b449eb55658da2198aab1c4ad0d1555860ef843eaabf1db4a9c52a58c624a92aaec24b0cc54e7e18587c6a593) (ReplayFast.packedGroup 6 0x1a4c37d8be2883b1e1c0b881e9127a1e045f491ef17b6290c5e4904111be219c46e87cb097e1c44a8d81df217e10fc170841d0b36040c0af8033127f03149d5806e883b161420e493d8f022fa48f78bdb0f062ebca8d87591d0e51fa20ec5ed17b907a63c18baf0f022fa43c3951b23de2f6c49f832f0f6a07a45f086d11fd649c433187390e9a1d3c3a382230ac215a42ba88d5107e44fc5df9091083a54ea0f4c32f0f062ebc3c08be902e2290c8f78bdb127e1a4c5f1904111aa20fc0f48bb7077a09b43b995a5051e0a2402182232bde44fc1d68419177d07a63c08be90d261e0c5d781e9045e08a432391ef17b6048c3c18baf06721e045f4951b0eb2250449e904125f2234c423838b05d6097440b92510afa15fc3dd41e98f062ebca8d878129122fa20b8c7872a361e045f48783175e24fc03d817117920cbc1e6828f0522088c0f48be10d262f8c1369489176d07a6197807b079a0a4414793310da249c40f490398602473a0b8d51b0f062ebc8f78bdb0f022fa43c3857511aa20fc0b88bb706723a1c1ae4171aa361e0c5d791ef17b61e045f4878700f615d446f886711aa20fc3ac893f078205c45f0869317c61dcc136828d051e088c182913f08762efc203932e82e30f0403d86d11fd6596ca7886630e9e1d1c31a802b044604b4a3f83af0206101c81c817083d301ec1e086d1065e1ed49388739051e07a41808561218d1e1e3c08be926962f8c3498786aadf579c08f551ba3de2f6c3c08be90b922f7c2e88a430b9a2f4449f949517ce1a7434b8be117c618c4246926d0cbe165c08c951aaa93159430d51ef8f022fa48f787470ee22f8c349869b0d2e2f845e8966317cd47be8f7878117d22f443518be70d364d2c5f151ef8f022fa48f78be70d2e2f8c256869d17c218c434595492ade197aaa4c78117d247bc5f3869717c612b434e8be10c6255c449f84890b1e57843a9455b8a5a156a8f7c78117d247bc5f186930f622f828f7c4ad23de1d342dd51ef895a1bec34247ad80a209523c4c10324c91e1e2468be08f0759dc5f483cb0f062f843c487ad17ce1a443c38be28f1359dc5f483cb0f111e0e1e582490f060dcc3c7878d23de19723c1c74b0e9e55243c15677acf259daadbc3c92b6d59e6b3e9678ad070fec1bc5681822a1662b3fd03b0ea559f612486310cbe559c5f3967b8d4612345e85677acee2f8ab3ccbe10d3a4d2c5f356778d261a6c34b8be117a22f9c12496758da2123433156738bea2f7ab38c56509f956de368824929e2417c32e837708da013c088802aaa4b1d342f35329a6521932a45c631091a197aa1cc305051d108e31c868683d307a42118452a79f0ffc9e7540b876e430a9e7c3b723d94e8620083290f6a11629cac0511e3d4e3e36993cca58b0b7ca0551fb837a037c8845187819a461a8b2c05722c9121628c8484a38b0be405f50c98a6a119424e4fc18362049a7b2c1b923893d76367863328713d6e31986c49eb31bd43984f518dea1b127a4cfb907023f9a7a3c6d320f93cf6062806e9cf301940308f490b5a3e9a738c759219d282636c806500c61a22502c63924892806204898093ff17cc4cf49fb84b219ca4f6c3392a4926e635f8510923b16842fa85f31239269605b80b50d9e1b4c38749919fb624024c0c33b07b925962eb90cc928f01841c08f6e91ff4f3c2d048eb8be6273a2d0c5a11e7919b6962877a8b43018c2d089ff00ca1e04504803113721a2433689fb0eb2017c9cc8703140a2804346c69d2b6e4b42336c06500be00c499189b88b431e04504868d130226443368965067200c44dc85a113f627b47df8a010f9b18cc366848d0cb516863c08a090eb2264434689810cda25943bd88df10ce236c3e483390b4223ac031805f224a088c115828d0516251c3e68305064a269421f8a050f8e10341c0871d1cf21b84473466d932216843468981024623fc3c08a0900ca018c02f83c9051a088c1248fbb1fee27ec2d3866d1ced26463c08a090d3626e434989fb0b3e19944c849ed8af6597c4f6499180be008c246918e8d1b16843c08a090eb2018c030805f1e8e0f041de83b9006223fc4d289651372174482088df10ce2644738869313f6598c3a78747076a101c21d843d060a051c346828a9ce326447a3878114120f0447f904111be219c46a883f077a26941dc89650ba200c44dc80ab016607fc2d0875900c6018402f8f510292101c864835d04460cdc14583b5064a1d1c4a39663045627ea4c8cf470f0228241e088ff2082235441f83bd0772259405580b303fe168402f8a050d2e05248408990829305240a38e709ea3018c02f87c7087a0c140a3828b044643227a3c78114121d64031806100be0a3c1d58305080e4e3c4d28f47140a1a5c3e34f479e8e018c02f828d051e005c01083251ea209543b793949ea3598ca454f4780c601843a7874707613c7619d87449cbf018c03083b9068a1dbc1d84921907e0cec860874489eb11ec2a684f48f9b16841e683bd11fe048c4c045a18f02282403280610b423de42e888ff0b9a1f343ac8f6b07820f244c089650672248408192771eba15ec4f6492191fe01840328f6b079225941e0898106720f344d287811372017c72f8a091e3a0d740b6883d108a3d1c42388df01860e24039840d08721f447b284f921ee09fc2468f5113f6)) (q (ReplayFast.packedGroup 6 0x1c5c17180cd2e3e0c4415a8667099614bc3ea913100de097471c8eaf04ee3ab415b8eb10f5e1a9c90b88691102461ab8fc66705c61c5c29788332e3b21a437757199d660b8c06684cd20223abcb8c971b84ea3ad2b8cceb3099a1c5c29780cd1d5a00cc03787db110e461e8c385f30ab95c5e76084cf1d895c5675a971382d25c4671c970f89a23b02b86d7051d5643b4b85c0f72e133aa4b83c1b51d855c160d78ec2ae070e0c75d550582d23ad2a6fc7130e2a3afc75982f51195260610382b704620a6c92e8980a67b0cc439c80db052144b63b787a708560fec3ce86f52a0941fe83f8e8f099a402283fc4c1098e3a6a7a7c5f11b6d2fa636983252db92266a4d889917d12a1ea6f8a869e87473c1484e6b9f4239ac0a88f4297d3189c5f44f1982a205540ab8f189e77030c8964ecf87fa41fa765cecb05760adc7674ecb9d960ae47a745258b721d4a09cc139267914862928f3b0a423afa292c5250a323af2b80c4710b2d5bfe3d396a2adfb0f6414f56fb8356169c09448138a5e185c264855c8fdb1fb4409455b8a32156ab7cc2ed0fb947c60d8906f21f6203409391f102fd1bb617486ec88471bcc211507fa0fe07141f74f2b83d6187a76dcedb1e555bde07e8188acaf036cb2b56f5993e17dc58e56f3ab4e0ddab78cc910bee2c62b77c6d90a9a5a82a76c58329d94d4e3169352a75f18a4984c75b275d484e0bc921302e542a6136828e9f0b40f485490349e4f1d442cc4f238f6e498a771c47b23ed3b763a5874f0d0939d69848f2283333b8c7c281991e4d390e3d38730832b3b740ca4e418da24f3271fce411cea38fc15b8e429ceb0ae415d8e74a8231d2ca0856ed856e3aca325cead0c963ae291cc42b29a5460e20092389cf709b4345874f075939ce467918326d939067208e73057a39eab54c76b0c725aa2b75c029004e0d5ab09c26d064a1b4c144828b078200fc16c82cf0f1a1ce439880db2c26006c03e56e9822604bc0ba56e787fe4cb2706c76b1c19510e99f92d1114a1cf4a2156e58d421d64a7bd4f7267d5b8e2f985f716695b863198027054e0d5492291d320fe15240c3850ea8831b542499440adbf0a9c1fe914b011b0b5c069808cadbb100c12082d0867b0cf4084835cadb7035c96c56d98d262b82639cc7318da1a5c637420b840a082c1ad425f840a097ab6bc75b224652d2915c74106b5439e873864c819f13e4067922aadab492c8aa52498eb64922b69c56b2d995b4656b869715b55b3e38087308dfb15a439c40d58dfa5922067c0d5019e13eab66c1f10c455b2e3b983b4ad930cecb63c29507c13eee7dd8f7107023fa2964c62d0db61a5c96456c58786530aa4fc1bd293d5b0e31c87030d895b0631496b9ad721deab5fd5e700555af613696b38e0618e4b5956bb88f64302b5cc8d511a64b44b5bc47b12415ad61d683b1038e57dc9a2813cad671dac34347e98f561004212923881db03b43f456b1883e1152b57c5f7154d5ab621d93218db24c82b55c22b0839524e31c84ad0e06524ab54c7030d09471e00d91c6ad4f1c0ca0b56a5954e17dc51a56a38eda1e7ab50c6d10e5d5a7e144828b00f60f4ab4ed5ef29b15a6e2c58474a8931a64a245699818a0b741038033056e0c3c41a8230a343031438c91a0ad2f015c06282dd015145668ac9156a26b16141a681872269586e2c1961a8fd717bc5b340e781ce06ac3f552578b06495ab4ad2652d27013c2cb4fab8c723eaab48c0f101ea179a8f6c3b923d95a3e3799220a84b0bf4b2453a585d60982887c66b217d408e33582eb221d3e6e04180811f35404e35f82aca02314f4a124fc585fa0aca7e1c54309751f3e81a84090f9d3ef63d5963b0f3d3e1e23f864c8e871d0c2d94f2d8c36037c30f4f259e4a3f0c808866f20453c967928fbd0cce3f12792c66b0cd2404a76dcedb0332064c7724edb9db6067c7c341959d763cb40ca8f249f17067c0cc8f8a8cdb19b43904f67806601b273ed3a502ae05347b64e5b9cb6055c0a68f669cb7396c0a78e7cad1b009408f568b8bde2bc2b44c0eb024d5a1e10e82aaa2b34564187568588ca14d424f567d8eb61d64649567b815a02ec2b856798f6e187ab3bc5412a69598e0448a50acb706249d5c01927550f7619f83dcac0f2ecc8408bc6abc33ca4476553b80a200ac24587acaa37195c3d64823840e0adc41154ab85ca1fa2410ceb31d5a20847584cad9b66048c65653ab804e125293ecb1f0bde2c6a8f7c1471d69468616e83129fcb072c30f4fb79f6e0e047f25141972628e40ef8b4ca18f03dcb0348978a8e11bc25e46a58cd24df440f88970d4942fe918849f2123003400990e295072a0c0ef81d914612a0e54181d716893d6e36892709dcf1b347ad4e878a7e1bc2725c05900b60e2a3f4c7e91dcd2fa6349867497cf00fc1434be18da646820b1c163127b03bc09f4787a95617923c1c11b06f5107620e873b24f91076725877a83d31d5c8b941718f022fa40b88be70d3a1a5c5f08be30c6207a432f8223127907a63c08be902e22f9c34e967b17c105c6a8d878117d247bc5ed87590f062ebc0b88bd10d421a6c5f08be30da218c4ab3822322822edcb15962c82e31e045f491ef17b605c452181e91792410446f8867083a2f7c3c38305087e072c9334787883a2f7c2b2878117d245bc39986d117c2) (q (ReplayFast.packedGroup 6 0x20d613d97431d6520460b786a584fa3ad20b7cec10d4a3abc76280d700be4e8c75c84db10223afc2a2816f1d76117c41a8eb126660bf475b91931d863a9c29d8381204520d67578ec502de3aec33593a31d72136c87f881f10f25d34a01416f90223afc277816e90234e8c3528eaf1d8a035c02f90bd1d76152c72a8eb1102202fc8c981c1037a3a9c75b8ea90702116a408c6a51d5e3b1417b8eb3019a1c64b90820905ca3ae4756864b007a0adcb9e8835046505be75786a51caa3ac41048ec52746035c0b792d900fa3ab4325801d005a4dcc33290ff102e204475a8233050a5bb2352c6a5274705bc76080451d8a035c03e87e309da3afc85e8eba8d4b3b147578ec71d724e8c76084db2e421a929d1cec50e2a5d22352cead0c961a92902c4bf09be12dc2338eb89cab152c06b805f26660bf475b80bf23260bac0de8ea71d860e0495792050fea439472a976ca40b4814760516d8cd619a475d916d1d8d4e260db805907024dac3f0912b2262003c131536b8012002c9d15167810608249c44f6785b60bcc17a8eaf1d6e08241c082630fe64daa473c71722cd204e0d581ad10133a9c3e9c3a31d6d0e363408ebb1d8a030405880ad015e0e3471c80db01ae484c75f8eab1d661c6416e82b7062220ec44388131d810e3610382230d023aec7628665018202c401984d300de48a43e887d31d7a44cc1c688111d660adc95182330d4e54d4325438d81c23afc1c6852f0a663aec3408ec6871b037475580e11d7e030405680330cca020c4048ebb071a167c47382e705d23adc76386790cfe3d9c94fd4cf1d4d3d9e1d1814301f257d2473c05711ce22b475381a9035a3aa475b83a3253d202606e8eab01c23afc0198ec509ca5d3c33287d10fb643dc44388091d5e1a047638ec50e264fdc7604809840e0b9412e439f901201ba008c0e11d7e5d9c06080d91c72038475f80dd1d565dfc757814d035600cc04180b1015e004475d8f6704e20df403588e70fa20b9c3f78eb702520e7c1d2859f2b05004606e8eab01b238e40708ebf0182533c0084f678182036471c80e11d7e03747558029029a06ac05884b7097a12fc2cf8ec11ece3b0c30b87d104021812bbfc08305ca5d9c473577d828a053409d8ea6aebb3b0430b8ec30a6206bc302516385ba0adc8ac916305355d662cf85ad2eb1467e0dc81b5035e3a9c7548eab233e5d7471c577b90de5ccc82290331d761994b8784a2aef3139c06287d1110201cc0ab8eab230a14c43059744a2bf14c48af5777897e030475f918501b63aac71c8ec12eeb055c03957738a663afa8eed1dd1d695dc675a82751d595dbe35382b29303017c40b881b223620448378129024e0e0400180eb255e3ad475b8283038a4ac475680bf1d620bd44c08eb2aedb5c84756576b90ea21dc83790e5024e5da6007825cac07221444087f12c05484e02f80d9017d47361ea8188a2fb06b417088ac874f020c17387e0826304c48e683a182ce3ad20b2c2df05ca3acc8be8eb0826304d40b297671d7e04c475b83a1074e484ca82d7551d75484e8ff9050a39b05e41cc8eaf1c7204d40a2837d013214ac7608179073a0e4c1cb8eb702623afc29784e31d7601ccac187d10cca5daa098c135025a04c48e680db2425473609a813100c205141be80990a563b04a828e3902f20e641ce83931d5e5da475d958323fe19948e684eb1d723b148a987d12ed743dc9d257698132029c29584d10a7a3b1c05f82fd1d62082412d880900e55d9e2988ec2aecb3ad41cc8eaea55711ac955576380c6455c0358ead005a083c01a802b08d63ae2bb0ceb507323a9abafc66b1d895d76ba08eb3019a00cc03787d110de5c6476385491d863af4b9c90c8aeb7035c8c28e392e8200ccba7575982863a9ababc5331d8d5d5629d8ec2aea7114475a5751ae723b0aba7c0c700dd5d2e1708eb682df05bc75a50bd81ae5d0402f852f00ba5d3c00684651d7a5d44ba585492ea619ac7578301017e069c0e08ec31d6e182c85e9748aea75d04297974d09455d4676391872e915d3eba0852f2e961274ba6c5a31d855d2e88b88852e8214bc761860b2e8a5d267599747850a3ad2ba2c0cd0e321572ba1d1871d895d062648ec0ae7f0bf42a486bf244e14443d380290566544c156573d856e0c42b9dc3991d6945ee33386a922f65ce62d18ec0ae6f560c75d5735837a3aaab99c3951d695cc602d87e721c621fc0098506ae5f0f9c05882cb05f60b1c9f783350d4e1c1c38886e91d8d4fd604193f4ae5b3ac494e8ea89d47098488190f700023a8ab95c01307055ca6b3b8eb8ae4f1c5433482030016082475882fb05660fac7548ec30a7e06d494d57258e2a19a416f86e88dd71c5433482df2536020c040800b1d623aa4842825d07d60bec15a881f055e217435386eaa5370b7c02d90e30fca4efc86d82030412223c75682b51d621bac165929b213a1a9c1f39096adf319a48fc96f8ae47151c03287150cd20b7c9588eb121fe207c42e86eb0d4e5242b90c2831d695c26b8f97091d6d5c7e0dd8ec2ae131c5416f97090cd2029476181b91d4e03dc9728eb121fe207c42e86eea69f4d3c75a51f98002002c8fc5217810a14b43ee51759d4e4afc8ba51878cce132c38b80cd0a5e485c24f9117230d485e38b80cd099614bc90b9187910a461a90bc013000e) (ReplayFast.packedGroup 6 0x22340df8ebb05d23abc02d81a708e2225c2cf84850152222483085dd0bfe3b0a242c1bf1d7611bc1748eaf05d60b9475b8eb1038a4f02238c64b1d7e0ba4757805b034e02e475e852108c215644428883110221ac43e88ad090a141417282df1d5a1a9c7588eb304220b1c156413390223aac0df8ebb0c963afc1748eaf017602b425b84bb250a007423384710b3e3af403e80850a3a05140998ea7271a3adc0e28ea90bd63b0c2f08d6684b323441748eaf05d6096475b978d2f1e54d2468cec12efe3b14bc4800125dd2236041808501023ac475e8ea9112e489c0e296fe837f192c75f852f111a3a9c0e18ea90102069c1748eaf00b606fc75580cb038e3adc17580a911123b0c76085a325cd2236760864b1d7e14bc1748eaf0b4e2234755816f037a070471c8ea91d6e031c468488d8b4e192c75f84c90c2e053c4c085db8fee22342ed4981829e0ba475796fb2f164a7a325c64b1d6643e4ba38e388c973b1487c8e3910223aac1748eaf034e0b7c064864b097e13bc75d866b2eaa42fa325d67b21f238e44088eab01920ba475782df1d8a016c0d380ad0e225c84756910b040a26043f1807d0c96559400e89bd15323f0441b8833226222b412e97550cca415c75d4fc19d5603241748eaf05be0c4c0ea8b5c93030ba475790f91c723b14b908ead040a0c1414488111d56032416f805b034e02ec056814502d23b047538fc1106e238c75b81c51d523b0c04085a50fc22604baa853704ba3aec75e866525093f061748eaf05be02ec3f8913104b609741c086650cd63adc75d81c509763aa4957859f1f81442e762910b1d82133c75d926527bd442e7628eb909b63b0287ccec505d23abc88580c31d5606fc0de81c11d4e3aa475b83812efe43e48a487f520de001487287d72f0619949d2510ba2160ba475781a72cb23aec33584d3217e0bac75b978d2f165e3e8748072acb35dfcb2c578d8382071c755814d1d4d5966b2c8ebd010a442c760978985d23abc76184e700e61f443ea87ef25d23adc0e381c51d4e3aa42d292af1f8159661748eaf2216069cb2c84bf09d63ae401a97871d8e4bbc1728eb10d7e5242977d77f05d23abc02d81a7118a020475481c3038a4bbabc3c2ed2df15cd610e82b2acb34994834510b817602b4b7e8ec71d8614ec29b8ebb1d7a11bc88584bf250a59642b8510badfa3b1c04c8ec30a763aec88587d12efe01cab7ec53f1d854bbe8ba8eb6a53f0e0475b510ba1ee1fec3f780a705d23abc885866521fe09741308eb10406003c94f8ea707023adc0e08eab25de3b0a94fc1a7017602e40e18ea91d8614dc75e846f0d7e46a6159851707aa46a2885c7ef22664a7c75b910b1d854a7e0e081c7038a3aac75392af1d86231c29b859f112e3af2885c099014e0ba475781a7017614dc75e846f112e45d40e18ea925da4f043538eb104125bf2809d2bf1c71201e272880685d35d34bbf972305d217f606480c5082b3aac4088e3885d35e240d380b91d6a09f413a8e391d8a3ab402b97870fb23b0c41c929f1d6e0b849758ebd05d23a9c0df8eab08724ffc88593f71d620ad4763821720250ba675a827d253e3adc1708e392f0e1f6441c8ec51d861f5402b973504ea3ab4bc487fb0fde0ba420a8ec71d5606f42fe92af061e391415b8ebb208a3ac294fd7890fde5cd40d381c7038a5e2c75392af1d760ba40938ec7253e4ad22fec1a7037e06f40e090f91d4e3aa49578eb7081a10240938081030217f43f0578b834e071c0e28ea7255e015602a8ec2af131f44bc3974ca7ef0b8c9fb57879d8a5c8c06280732f0b139c7605735ae365cd2bc1c06b00e2031c26f84d31d7e3ae482c8ebaae6b3ab4b9a9722a1f306fc0de8ea721f23aa2b9ac6a51c7200cc1be80c500d61f443f795351d6a0e647628ea722b61054b9a8ea8aa6b07040e381c51d5654d4753517dae663ada403c53122c90796760977f1c72069c4088eab029e18347538eb5038609f41428ea91d5e3acc040805b087203248be8807032e0792bc0c88910e95dfe76092bf02ae06fc75556ed8b5a128a174d6ed03823aac174814d2e9b1a9471c56ed8d4a38e4ba680811d5206f4755814d2dd95d3671c8eb705de069c75a827904ea3acc7628ead1d86031438a80330a7e4da48b2888f09a6137c27286ef1d763ae475f866520b15c8e40e8eb2addb105476242e98d4a3b0c29f81c51d5238e406182e92561105640e8414aa6b0ecc7544415aa6a3b1c71c8eb7034e02e475982e12bea0df420a55f59c723adc21c82e101865c6c756803322b20ad415b8eb1042e411481982ad1d76199435f92291d7954d671c80c31d6e2074759871511c620dcb8d87d522ae3ab240ec2791d6910560618439103a10529fbc71506250ba605d80ad016638e404b82e905de0b8c7588eb71d664ccc0e381c51d563a9c9578ec3029a09cc756803300d61f443f792efa3aa231a958d2ef23ab1694760516d80ca02fc95882db05fe0bd47588eaf1d6608248b6825d103e21748ea86a92e463af29d1c2ed0a561bba94fd3a30d024a7a9d1c59f0052464c94fd4cf1d75464e2a584bc80230ba476382dd1d660e34008502389a6029c04b82db08ca408c3328271239e0094756803300de1f44437849d0b3e4a7c85ec1c70285408e04b922900665dc20f1c5550bee078a72ac0dd2325))))) (q (q (q (ReplayFast.packedGroup 6 0x3b1c29e86650102028212cc0fb01f2009413883e31d8e007c09980bf04b238e441a80db1d7d096600f8133017e030407d80f9004a09c41f18ec70a7a199407b8ea90102025cb8380a1ae1e1efa04bc02505b602843de8ec7210e09c404b8ea701f203ec1f1409785b6007c09982590f7a3b1c01280a1210e09c438280bf1d8a1bcc33288051d76029c05180e5012e4a7c9578e3909a60154091814d09463ad4755887904ea1f6cbad8eaca55f204413e827b01b601e403b8eab1d663afc8f7871909962a7a94fd4cf0255025e16d801f026609643de8ec7004a028484382710e0a02fc7628665100a3aec05380970fee41bc43c87d722fa47c62659191a99e128a8becebf230a036c7558e39029a134c03950878142207475982e122f9201612c80a1100a3af483887bd1d8d41c60138025256a1a0435d835120e11ef63de80a0900b0284402917d06a20964050802705de0b9c7638eb10d021af4838d087232526f600f80db2319201627f825901420b6c0138019003e009413892b50c72488434186c90d9e0aacaa3967e84b3028412c8ec70f7b0b8cb914679900a04aa12cc0a105b6039401282590a8a152c2a48ebf1d763b0c75e867904e20df4ba087bd1d4e16b47b28805a0e243223dec02501420b6c33c827101ee03ec1d483a31d6e59744de46798e16096605082db003e009409980bf04b20acc75882dd1d6617fc1c697708bff0cc4387425985b6007c09980bf0142009c00c80252a8e09641f182710e1e0cc4215974b1d650f8e33c961c84b3009c1ea80a105b6039401280fb0b2603fc75385171d523af412c86650d023aec7398ec2864f4e043d783f684b309c4215938329a5028604b82db01ca009c00c801f004a04cc75782ed05d60b7c1728ec71d6e3acc75880a125c6484c7558e3904b20f54aa383eb07c63aa419382ad27de0c64756870f00663b0c3cc85ff01f6164c7538517029a3af48ab961f26d917fe33280970ea6480c75d8ec524524d5c75e43279d863abc1728eb105da3b1c35f8ebd0d4e0bac75b825907d63aa41ea82df1d6604cc16d80a1242638e400f92e31d56059475f80a701460394013860f0bc24db43ff88050faa21fc44885070bfe001c232859f1d76549c76084bf0a09096675782df1d6604cc16d80a1242638e41758eb7003e4b8c75580bf02ca3afc1728eb105da3b1c0538097004e0094159909d0d7a0c9c21a8351210e46443818ec301f6464c753966f1d75028675782ed1d8e152475e854b1d761194761801f02ca3afc1728eb105be3acc1758eb7014e028c050809d05b603940128707055a0acc16383d507d63ab475482050bc24db43ff88050f7a224401986031c72183c12c416585da3b1c099854502c946463cc86bd0ea545263cd87470d85441e2a486bb25d922560a280570a62031c0998ec1257e055c8838eb51d563aa41cb8447226e02040a0802701ca167c96b80af01ba10d475983d525ce225444487fd01525a5c9b682e31d623af49e08ec6a21706ecb8683971d6d441e0a2934e90bb19a4176825d103e21749d150f98c7a1b640148025026643e4753814326c612cc3b884ad21aa555287cc66521f2099c75750f9a1b6031c101802102660bb487c8083010a3ac475e82f10422151c7569213017e38e406e8eab04ba053487b87d122ad43e61768533018e080c87150db83723b0a82bc5330a7a3afc4658eba9f8303940c492ae937b0b9c7584981836e016406387d1001222b417582e12e463aba45ec6650d0222f475d48d18066225e1398eac911b0d4407d946e910712fc30b8ec30a6221aeba28ec48c97152c09982f72425176e75782051d760e0c40f88792ea214f433797170945148617b91388a0b030c0ab806c892f1b6424b8688890b207c87b88790fa2127c003807088e3020c15b90da882b119c9bc42e98a6606ac02c80c70c2e1c4c27096030ab907961c093f3274906fe93284b4826704cc76141a790221214755413383ca38e409984bf0c963afc05681a7028a01f40228eb909ae3b120d3c64b1d7e079471c88111d56183c29880c705d23abc02d81a7037e3a9c0e381c31d6e3aa417580810152203429081e6837f192c75f853103ca38e44088eab026612fc06381bf1d760ba475780bb082a071475b82eb0702141433284bb250a167c75e8085220d10560f28e3905d23abc20a82df2e911056754864b1d7e14c406392b083cb04cc3258ebf02df138c76041338c963afcbb3864b1d7e069c0b78eab02663adc0e381c51d4e4abc761860f090a3b042d285db024d04ce3258ebf018e04cc20a8e3908e205bc75582e91d5e016c0d382eb01522034761860f0a4207940f34559803a01f2290c4392e9107960f28ec28a0b0ba4757864b1d7e031c23881a705d64642242c14f1d8111c63258ebf018e0ba47578081013a3aa40e181c51d4e3adc76191d5271110560b78eab0c963afc06382e91d5e1054040800100123aa40e181c51d4e3adc0a69407242110560b78eab0c963afc063813305d23abc0d387dd1d860bac75b81c7038a5e347538ea9255e01cc3eb819723e105be3258ebf018e04cc1748eaf034e05bc0de81c11c723aa475b808105d61f72063c0c70196105212cc8111d5504ce33281bf1d76192c75f82e91d5e096471c88111d5604cc2768ec51d723b0433486171d8e) (ReplayFast.packedGroup 6 0x141cbaf825c8a0f02840978ec706023abc02d80f71d520c0c75b82fd1d620f6410482f71d6617f4b8580bd0102025c0728027102e44c488d87fd0fc20a7c0c085350d4e141a2f5c0a1025e3b1c1808eaf05fa3ac410482f71d6617f41818eb7017a03dc75480fb01f2025c33292031d764154401825c825f02840978eb305e20bcc7588eaf0bd6205c378866521fd1bc62f58817014204bc75982f31d5e0bc475882092e0602840978eb305ea1b6405e8027246612f22f5c0f71d5202840978eb305ea3adc1788eb107b20bcc75782092e1602f404b80e5004e446c3fe829f03021a9c35485078bba145c75e412f8f7a3aec2838eaf0bd638e402b80f71d5202842fe970b017a02bc0408097004e04cc13596fd097a12dc3f287e1025e12fc41c87d51d8201cc3788157086e07dc75547bd8a0e3abc2f58e3900ae03dc75480a105fe3adc2fe970b015e020404b81330a7a1f9441c86f1086e10e475591e31d691bc62fe93f71d8917ae07b8ea90142141c75782ff1d6e0be475883d91d6e204475584390bfa208c13b8eac8a0f17f4b8580f71d520204761853f0a0e38e441285fd0bd51af62fe866f0bd74efcbb64507ae16125c281d7851d89125ebc38ec4836712fc3ee40a9826645b476240a181423abc24b85031d8e02a47558e551d6606ccb848ec48367007c0998497017e02a475591850a063b1c72a8eb30e2e14cc06081b31d6e028475780f71d5202042f5929a8153140c76396fd01ee3aa40d485eb0a0e3af42818ec7003e04cc24b80bf01820284757805b0102025c0728027004a02a43f290fb111e4fd43788eb10d4e46a22f5c5031d8e02844128eae8a0f140c763801f0266125c05f80c101423abc07b8ea9012e14e42f58ebb0cde1af475581a90a0d1af60608811230a5d048088e388bd7140c7638539003e04cc24b80bf018206cc75b80a11d5e016c07b8ea901f603e404b80270bd612f4332876b0ea618e476294df261a1bbc0d488b91d5644c472a825d2e4e3aca2f5c5031d8e14e400f8133092e02fc06080a11d5e016c07b8ea90102025c2cf8ec3036a178405488890c0d141eb8b90be8a07007c0998497017e03040d98eb701423abc02d80f71d52020407d80f9012e039401380250f321d4c76181b50a063af429b92eb0bc202a43f287e7106643ec44490e510fe4db430383d50b3e141c1598eb127ea45fc332837d0e1e10d4388843721460c4c75945078d4e18e4283919308ca3aea281c6bb1ef513b61cb8eb4892f0284757849709da3ac4104852b01ee3aa404080970a063aec2a58ec31d8e06d441290e28a070284757849709da3ac4295805b01ee3aa4040809701ca17ac76385491d863af40da85e108ca02a43f390fb10fe05fc2fb85028bd714ac07b8ea9012e3b0c33781b527e9125e0d98eb701423abc07b8ea901f6031c41a8ebf1d8e150c2a08ebb1d8617ac75e866f0bc21af471c80c501863acc7558ec10b46134424b8de11b0e04bc2af92068d7b3b1c4088eab01923acc0638ebf0a860a042ed8eac89db06cc75b84ed1d6a0e5cb8644ed8a560284757805b01ee3aa4040809701521f943f087e721f6439488b887f0d7a3b1c27685470a823aec75f866f2e5614acba0849e89db03dc7548081012e14ac0508eaf00b602a487d87e710fe1af40d98eb701ca009475e84ed05660f549b68ec289db3af42958081012e016c3f3887f0fc21f54353925909da178476144ed8a56009c00c850708ca118475d8eb90a8612547618ebf097e13b471c889500e51af629580e5004a152c2a48ebb1d863af42f0936d08ca1ef20d9c0a11d5e016c07b8ea9010203e404b80e5004a101c0d98805106a3a1c87d86bd0a56152c2a487e71d763b0c75e887f0bc24db423283d910e2141a35ece8721f6201441a80f71d5206cc20380a11d5e020407d80f9012e009435e866524063aec82a8eb10f7e1a9c35f8ec31d7a14ec2f09730a0ab06cc04b80e5004e08241ec93f521fe060429a88170bba3af488d85170d4e0a7a35ec805106a03dc7548081012e06cc0508eaf00b6009c07c80fb210e1f9c43f8e8721f6101c07280251d86415475e85e126da0f6475887bf0d7a1a9c3a9850708ca3aec2dc9192a0ab3aa47bd805b0d4e1afc82a8eb0a10f3b0c29d85371d763af4292d193220e1492743c805106a03dc75481b301423abc02d808101f603e404b8027003e04cc3eb80a90a5602fc76185310a763aec901977726e520d600f81330182031c05f85451d7d201607b8ea901423abc00f81331d8e201406080c7017e3afc2a185411d763b0c75e85e12e7220d2438c6a70f7e3ac241ad2f32f022362402cec701ee3aa4040809703660284757805b2dfa1f944478ec3100a20963348ec4900b025c74386a701ee3aa40d9840701423abc02d80f9012e00943df8eb104120f64402829f0d523af49fa80270a561442402c081012e0394412911b21f645340c0853d0a72177475d908f1d791efe159938105590286b9d80a08d0714f441a8e39099a1efc33dc6671d89028607d80f9004a09c40508ebb04b319ec3418752814303ec07c802504e20f8c763866501ee3aa404b82590d4a38e440297070141201629e80e5004a031c75f85411d7a3b0c76284650bc2134c24f917b10e23ac43fe887d26da1ef628383d52edd02861f186a51c72)) (q (ReplayFast.packedGroup 6 0x181c2ee85e11d7a1afc28b418182423aecbaa8eb30bfa06ca097c5fd034e3b1c02a8eaf01423a9c0d881211d76025c0728027017a0c0c17e8eb71d620e041ec812f0366060429a85dd1d7a1c2428b41a780aa3abc0508ea70362048475d80970cde14f40d382591d6617f40df83810a5a3ada12cc1a702423aec02a8eaf0cde028475382f11d62533c7b341a782423aec02a8eaf0cde028475380e5003e04cc0d382590182031c2fe812b017e3afc75983810a823adc75a8ec31d7a11148de8e7284b3048475d853d00aa3abc33780a11d4e06c40408059012e1f943f390e510f206fc12c8eb30d7a0e0c71c8013000a129409188c484b3028475380551d5e3ad40908ebb0a7a06c404b808100b21f94872866f04fe4df475641bf82423aec29e80a11d4e06c404b808100aa3abc3379102834f048475d853d00aa3abc33780a11d4e06c4040809706fa440c095c1211d76028475380e5003e04cc06080c7017e3afc2a08ec3244a3af202ac1211d76028475380e5003e009409980550256030406385fd1d7e3acc17991770a4209c42a08ec71d860df475e8ec50cce4892095c10101423a9c0d8808102423aec04b812b1d8e3ad413e8ec51c72199c8ae412b8102028475381b1012e015408081211d760394012830104e20df40d341018242541202ac17b0142048408082591d7e05ec09582ff037e028475381b102423aec072801f02661514b248ec5017e3aac8be80db0fa238e43f7814d00a909660bd812b05fe06fc33280a11d4e06c404081211d76016404b852f0fce21e48f88ec4837f04840508835020104ae0958ec48367048475d80a11d4e02040d880e5012e069ea67912a825705ec0908ebb01423a9c00f813302020c0441a812b0a5614bc05f8ebf230a45f407080db1d561f447598e390fde0ecc0a6837d2be904ae050812102f6040418088350cca028475381b10102048475d80971d6a09f48ae8e38820358bc76e86850e9a0402090c0a11d4e016404b81a70cca06fc0908eaf0d023b1c762812b1d5202040d881b30fca223c40e8eb30e2a1bba0d9c1a702423abc135801f0266030406380bf0a863afa095c0fd01fe0962090c4ef1c72069c332812b06fa0284753838103663adc75a8095035606c40908eab1d52111c94e8eb121fe43dc3e884bc8367009c00f801901423a9c09583811d6e025c0d38665037e13bc71c852d06fa04cc75a81b31d66111421a954711963afc063805927ea3ac494e8ea9020202042c790e30fba1f9410284bf111e3ab4b9784b483670284753812b1d6a0e0475b84ef1c7206fc0d38665012e039401385fd0c96152c0d984471d56053490d906f024e167c25a84bf23f21f720d9c1a70c9619dc33e854b012e17f40df866509de38e49fa8eb101423a9c09583811d6e14b41be80270032007c0128133086a4a74a288ea9096a02040d9464b8bfa06fc0508ea702560e0475b8ec70dd63b12296c2f505f63acc75885fd27e913be09580a11d4e14b42818133034e06fc0508ea710223aac0d584ef137a3afc06386651d6a0a141418eb31d5a3b149df86eb01023b1c754867d0cee1fe2277c66505ea09ac17d8eb31d5e3ac42fe9166837f06fc71c812b01423a9c277852d9d6e0e04281c6a51d5d13be0df8e390a56009c00f813309de02fc18192651d8e4144bb944ef81b60ba20dfc0a1257e06fc04c84bd8a0601ca174d7671d7d06fe07280a501423a9c3e887ef037e049a0d3c0270a5a12dc0d38ebf09de38e42758eb9006a028495f84bf097a167c75380e51d8606e4093906f0fae01c20d3c0270a5a12dc0508ea7003e069c71c92bf05d202940d581b71d563adc9718eb31c723b0406384bf1d8a01cc38c87db110e18442ae42e9804e14b425e80a1034e38e495f80c7096e12fc2cf8ea701ca5e3c09341a7804e14b425e8ec1096e167c0508ea7012e039440881a71d563b140d582e9024e3b1c3fb864b110e220c7594737812e40cc758808322c914b60508ea7012e039429585470a863b0c75e8ebf03720214063852d220a1bc63788ea68a5b028475381bfa3aa3b0a095c0a11d4e025c072812b0a56151c2a18ec31d7a3afc0dc8085018e4754895412b804e06fc05084bf0a5a41bc3eb87bf1c721cdc757812b1d664afc2fe80728a0f13ac95f8ec522a63ae2095c13302560bcc8bb88cb20ae141c75f47378f7e38e4296906f0fae1fd487284bf012e1ef439b8eb3013204aa3dfc52d0fee221c40884ef1d563afc76088831d6604ac32597568e6f12fc04b873700dd1ef679e8737800a096a296c52d01423a9c07281250de3069c80945eba3f2440a095c0a11d4e016404b80e5004e17ac17b82f305ea0bc47638eaf1d6e3ac40db808302561f840638ebf0de23b14334873721ca13bc3fa8e39257e4842378c4b5096e167c33293610bff1fcc39b45eb81423a9c04b80e5003e04cc05f88cb2426030406e8ebf1c723aac0a681ab024a440483780010fae05bc036452d8142436c7534525903a3aba283c52d1d8e3af434090710bfd04ae3f89131025646ec39b412f8ffe44c410480f98702096a050c09701ca009c07b80f901f63aa404080a12e1604bc76382f706060bf41808eb31d6e3ac475785fd07b2016c2f585071d763b0c2928ebd26da14dc8794507814204bc76383011d5e0bf47588209012e) (q (ReplayFast.packedGroup 6 0x69e2fe8eb301865d4c75540959c7217f4759809900aa04cc17b82f305e23b1c7578eb10cd243fc40f8879012a3aec26992f1090a167c0a2813d257d025671c85fd1d660bcc75782f71d8e19a41788eb121fe206c444885905ea3adc0618eab012a0e84097c055026604f409d859f06fa3b0c20b88d908b60f542ee812e812b3a9c95f85fd1d660bcc75782f51d6e0e0417b8ec70cd20bc475890ff21ee1f4440d906f018e3afc04a81e5024a167c0018071097e137c9ef8eb8832304cc06080c71d7e17f475985211d8e232c05f8ebb0a8204ac2328ebc8303015c81991cf1d623ab404182e7006623120abc6cf05b104be0c88ea88257134c95041018266018c8e28eb10fa221a405f917706023acc76387150a721bb2029cec509d63ae471c805700ca01540998eaf02ca014c75e81011d8e0394759828f24461f4487b812f1d6e04ac75594251d6245fc1be838121da3a9a095c5fd00ae04aa097c13300ca039475985fd06065924755812b9d8604860d792ea8203014c75e80651d5e059471c84eb1d7212fc2a1854d026614e408080bf0182461424b97051d5504067628eaf0cd214e42308e39006a04cc057916d1d6e040475882f11d660a3c2fe9223092e1f440db90f71d4e09841be970c820304cc10490ff0d52205c87b911b10fa1f4414f88e100e20f541ec85dd257e4374754405380ca3abc0b28e3909d63ae401a8ec11d8a12fc02a813309fe014c7638669020202bc0908eb305e20c6c75890ff103643dc44487d10a0a01bc0388eab012a02640a292bf027a07fc761859f22e104867628eaf0cd238e418285fd24461c5414587d10fb2088c87b8869107243fc12e8311041a0b0c414889b0d661ba2080c4eb1d7200d476284bf0a86019409980bf11960304759949100de1a9c3e888692e49014e237806502ca3b142758eb91c72150c02a813301ca014c75995a724461f4489990f70a1e52449ab86a70d7e3ac410490ff22fe0a7c332837d07aa464c2c5876d290a084c1ab40ff8c1a10e40f340fd8266019429f8ec701ca3acc29b8ebd013213ac75c8035097e01bc3eb880d0fa2029476096491d5652440ab860d0d4e1afc0f38eb1086e10e48df8eb680a711bc03280e509d6150c14580530d0200ac8c9821b04325a6ca4240e581c21482050d3d31d5d01560908ebb2eaa01547614097aebe040202ac12f1d5e01542fe972280ab015475481a702560df4012812f1d5e0bfc13880ff01fa0f8c0df8eb101063b1c33280a11d4e06e40908ebb0b5a016404b80e5003e44143f3868310f23afcb7688cf03023af48f791fb1d5506fe94e81b38f564d22095c12f1d5e069c17f80a11d4e06e40908ebb0b5a015475480ff01fa025c07280251eca1fdc43c812b2256020c042800d1d623af425283eb0cca50c413886c1074a1d4a095c1211d7620d409541a7825e3abc0908ebb003e04cc0d381b30182031c2fe8ebf1d661484179812b9d8e19ec09541b39d6e06cc0908ebb01ca028475381a71eca1fdc43c87f1025e3abc0dc85ad00aa3aa407e8059012e009489583a7001a3ac425282f90cca09c43b783ae8367069c0908ebb01ca02847538f650fee21e40978eaf037216b404b827903023acc24e85fd001a44aa0d3c12f1d5e028475381b902423aec2d6809706fa20747598eb50bfa09f413a81811c723ab4019806f0fb61cdc8b288790cca476a0c0c27d2e2104be0d98eab025e3acc0908ebb03023b1c33780a11d4e025c75a81bf0186069a0dfc1b90b5a04020d9c12f1d66048475d81811d8e19bc12c80a11d4e04cc0df81b302560df41c091dd1d6d09660908ebb01423a9c07282f105ea3ac475b83810bfe3d920dfc1811d8e04bc75981211d76028475380e507aa06fc17a8eb70702105c8a38f64837f04bc75980dd02423aec0c08ec70cde028475381b90b5a01547548097003e04cc0d980c702563afc1c091fb1d6e3ad475e8445119e07dc0a2976a8367048475d81811d8e19bc0508ea7037216b404b8100830304bc75980a11d4e06e40908ebb0b5a025c072813305ee20d40c09105225606cc0a283811d563adc2259246830301547548027004a020c0428eb103023af20d9c12f1d660bdc41a80a11d4e06e40908ebb0b5a025c0729105029a47bc0d3c2851c7104be0508ea70372048475d85ad025e38e44088eab1fba3b12097c5fd01423a9c0dc81211d7616b402a8ea9012e009c01281010cde3b1c0978083010a3ac475e82fd0303152435f82b3030e145a097c0a11d4e025c0dc81211d7616b407292bf2209040691890910949015602a81a71d8e0284753808102423aec04b801f02660bdc41a8101017e484c06e80e11c723aac75f814d0a5e57f47614101834e3b1c0508ea7036202040908ebb00b2025c29585490a8a1f9c75e8ec31d7e21e40974055834e3b1c0508ea7036202040908ebb00b2025c75985fd02021f9c43c80550a92151475e8ec31d7e04be23285ad2e82127202aceb30bfa028475381b1012e020402c81010fce22448a6911b00aa3abc0c08eb507023adc1be812f1d8606cc75880551d5e08240908ebb01423a9c2d681a71d8e06c404b802702661e5c30385dd0bc23af428b86a70d6e0a7c1ea843508821e420d9c1211d76028475381a71d8e3acc76185ad0bfa06c404b808100b204043f38891004e) (ReplayFast.packedGroup 6 0x16c71c805d06023b1c0808ebf013e5c6475d409f813e01741808ec700e2040475f82ff1d6e0be475882db0bfa016c71c8ec509ca04ac1358ead250a039204fc05d06023b1c03881011d7e1c5c29982f91d62020c17f8eb705b6018c2fe805b1c7212fc0958ead041e5d0c75d8ec51d86016c71c805700aa06ec40388ad005a220404f412b8106015c01982b7040e01bc3e887d9226620e4951829b02560c3c20586dd1159040602e82f91d620c0476380710bfa016c71c8ec50e2a5c6c756912102561a9c35488371d7a1f54b3b92231d710396107807100b638e402e82f91d620c0476380bd00c6015475e86a90202488c75c80510056119c2368ebb0d92134c333826b1b3d0176031813300ba3afc8848ebd025e039475d412f80ba3afc031813323190396761805d1d7e018c762807100b638e409980bf0a8a3b1c33382e321fa031e0728eb480bb018c038830500b638e40998ec509ca02fc06382e71d76461c763805d0a9209c47618ebd06fa0984bb085ad0cf2432400188790fb6030a063c05b1c723b1403885fd00aa04cc0978ebb0d02151c2598ec71d863af413682670286031c12c412f8cca14ac02d8e3909ca01c438c85fd0266461c76385490e0a3b0c75e916b10ee445c43c8839110a1f6cba288e500e61824755814503fe10dc8d083151d620ad43d7412b85ba5cf2072d10b018f06e4753407180e23aca061c4cd2e9d01c60388ec481335df475540718a4a01c409986690cd63b1c75d82f705a501c602d8e3900e2018403180651d4e02647578ebb09a63ad413f8ead040a00cc03787d110de43dc12e80a72321025612f8033073d01c60728ec700b638e409980711d5e030c8bc80bf1d62025417a90ff1d6e206c87b885911121f44097805b2f0a38e2038c19101ca3b1c02d8e3900aa04cc8bb826f1d76134c0638ebf0a823af4232812b10f21f6c13682731d5a00cc0da80710132051409d40c7818e06d444b426f8a560bcc02a8133119612bc75f8ec305e200b4835826f21f10bc602d8e3905e604cc4658ebf09ca1c4c063974f0fb6221c2ae860b1d8106460c88524836b016c71c84d3006614ac02a813300de1f444378ec309465bb4bb0975883230394763805b1c7204cc17680c322f202fc758809505ea43fc75b881b21ee216444487d103223aec29e81688323016c71c920500b638e4097c073028a04bc95f40c385da016c71c8133017a14ac06181691d76232c2a38ebf1d863af438984e5242e21740da81bb04123aa475b8eb107d64b741028eac82d3134c3dc40c380b638e402a8133013206440618877028a43948eb813a81cb016c71c813301ca0bdc75f80bf018e14ac2a585491d763af4761916b010a21dc88b90e5245200cc75682731d5e4ba487f8eb71d621c1c96e82cb07d60f9c9f7409f8056119c2378eb91d7a135c2ad405bae925c840b48ec700be016c75f80db0266027c2a180bf1d5a140c762871505b617f44088eab0cd2081412e908522620adc41b8eb111c60bec75b416980be016c75f80db0266027c2a180bf0bfa0c144088eab00aa0c0417e83031d5e3ac475b84392e423ab414488211046420c1be83811d4e05a409d421b8436062204fc05b1d7e036c4088eab00be04cc75d809f05e23b1c2a280bf06020bf41818eaf1d623adc87f9131106e4ffcbb642f1ae423ab435285da813f036c762805f026619ac3338eaf1d8e0c0489c405b8a063b1438c88111d56016c753809f1076221c76084e111ca3b0a04fc8111d5601544718eb71d6a05a489b405b85be17f476288111d5606ac02d8ebb0a5e132c887405b85e23b0404f88111d5606ac16f805b1d8a1c642fe84e122be3b0a04fc8111d5606ac16f805b0bfa3b14042809f00163af423785471d8213840a79745110a580c898859f23720972178c8111d56185c76042038a5e13048ca405d860a3b1c2a48ebd1d865d04232808504060174063852b00aa04cc12b820f042e3ab475882dd056e0bc423887e50fc23a5c38c8827222e4a8c24e849f0d565d642d585a90b5a22a475383d70fa50bc6130919e85cf3acc38c85fd0a96151c7638ebd05ce083c10b8ead256e3ac2173c5471d7a3b0c2a58ec70bfa015413882612e9a0966272825884c306e40dd880884b3015c04282e30a56239c8b2851d005a119c835421b87aa10420c0c18110260df475985fd00aa04ccb998eb704363ad41cc839b07223a9cbb18fc1043d086e0c0881306fa17f402a83d5069a104442b88190faa4434bb183a91d4d06060a69760825309d475687d910721f44899805504363adc0948ea7073222d40c081ad1d5504a63e8913304363adc13a8ead0fb220e43f780b1036e06041be839b072204a42cf85a72e6d060606080af030240ccbb38eb1230a4ffc755421b815e09d475680c102660e5413890330406458c758421980aa04cc2cf85a71d4e0e8c0a1420d85be17f402a81330faa44c403987bd028a4afc1be813a83cb3a9c0db9174837f18cc33041a7a5ca3aa2061c0c31d560e842fe8eb3018e3afc0998067012a232c75d84d3018201842908ec70cce030c7558e5500aa04f409d81a72bca1dd42dd90430e9a1a1454d40999d864afc75385fd1d66031c75f813300ce02544658ebb09a602640df81912dda018c3358eae837f134c43a887920de1f6c722800300e1)))) (q (q (ReplayFast.packedGroup 6 0x44c4002859f00e6097425f84990cca12ec75d4013800e3a9c02e80c100b638e4041808101363ac47548e6721d5003e00480071d4e0174060805b1c72037475581ab21d63ad41be8445001a020c040972c801b001c753805d01ba3aac0d580e11d7e030402d8e3900ae22b43e880128013001c753805d0182016c71c8eb7036e002475980dd1d560534050972300130174060805b1c72015c0038ea71d6e06dc00687e122621fc445687d1001202c40368eb900de3abc1c093d322061ef407c80e50cca01a400780c326c23aec2cf91c080df00240038ea71d6e06dc02d8e3900ae0174060800d115a1f440368eb900de00b40198ead0133083c02e80af0156016c71c805504e219940158f1f08ce3af475d90fd1d8901be00480071d4e3adc0db805b1c72015c02e80c1001a22b43e8805502662314bbe8eab01fe4612036c05b1c7200d4036400d80123adc0038ea700ba02ac02a8083010a00040058eb11d7a00347568211272a3ae403687d121ee03e4b8d8eae80db0174060805b1c72015409980a900d6461404c400d800e3adc02e80c100b638e400681e51d5d003602e8eb7001201b4755918500b638e40418eb1001a000406090330cca3b1438c84e500de1f444378869117a1bbc763406d80b638e40408ea9000e3a9c0db805d01820154099814d0872455c3e8818910aa0f5420940099d6e027c75780c700da3ae402a80831d62085c0428ebd00ba02ac9ca8ead00120df40038ea7036e030402d8e39257e03f207fc05b1c720174060816f00dd03f609290e922ad01b6063800900020df40038ea7036e0174060805b1c7203f475980e101ba3afc75584d9029a087c03640fd818e0204754800906fa001c75381b700ba016c71c8055026603f48c28eab029a04943fa8819043503f6182837d000e3a9c02e80c100b638e42a684d901c603f43f78125028a03fc3ec87db1072221c76287192e8a0c4c304843703f503fe02d80a91c7103f602d8e390fa202a2063c37d000e3a9c0db805d0182016c71c8057115a1f843e887f101ca031c0548eb881cb001c753805d0182016c71c805700aa04cc75f918501c23aac75983b3243e473475440c7800e3a9c0db805b1c72017406080ab00aa3ad41c8839b018e3ab4019816f22c9031e10792aa813f001c7538eb7036e0174060805b1c724f4c04bc6f1000f025c100805d000e037475580e11d7e027c2cf975c812f1f4402e800701ba3aac0708ebf0182016c71c80139d82138cbba400780ba016c71c8eb31d823b0c00397791d89001e760805b1c72004c27180071d7d004e7618ec100b638e475980c71d5e083444280071d7e14c4305886a800f080404f80071d763b0c7608eb3018e3abc16f805b1c72167c02e80c1015e015c06f8eab035e18340908ebd0c0a180429f80fd0bba3b1c9428703211d001e75980c71d5e0b7c04f859f000e1f4443790f72e2e5d7c12e80130941001e02d8e3900ba030402a8133000e04ec0a2971500e5001e75980c71d5e027c2cf837d1d860b7c02d8e3900ba14ec04b81af1d564614ba080c30f7a001c8fe881e812f01740608096818f015409980c72e7604ea063ceb3013e0174057805b1c7204d40638ebb0b6e16e476090d51d8609c495a86651d8e3b1429f82e32ef21c54b8e40c7828a0174060805b1c72031c3e8970f00e5031e04f81451d66167c02e80c100b638e402a886f1d6a22d4b89827501c643247608ead1d7a455c09486650946500c29e8eb91d8e59dc1c686bf1d61027e02a813302865d9404f8ebb2ebe031c75982df00b638e404f8ebb00aa04cc0a1813d0262017406097150f71031e02a81330286031c2768eb6818f027c75d80550266050c09e813106fa031c757975f00ba030402d8e3905d6037475581ad01c23afc26685ea818f0154099973b0285027e02a8133028604f4098814506fa017406080b100b638e404f8ebf230a038475581791d660e641cb839d07263abc75b958305be06b43328ea2813f3b0402a8133028604f4098837d00ba0304058805b1c72138c04f8eb301ba3aac0bc8279072e0e741c98eaf1d6e560c17581ad0cca17aa04fc05b0a9a0154099813d00ba0c141d080e280e3031c761405d813e3afc072805d1d5e01c402d8e391d823b0c271860b041a221443540a9806a1364ba7409f81ca027c75d806500e2017475782df00b638e42fe80570266150c0548ec5017e0bf4758808301fe1f849fa87d50cca488c82c8eb881ff02a404f8ebb00ca150c09980bf06065c7c75b40a980ba01c476380a91d6e039475782df00b638e42fe8ec11d8606ec76284e72df102a604f8ebb0a8602a4072cec300e2017475782df0bfa016c71c80e503ca3adc04f8ebb00ca04cc298853f0a6e3afc7638ebd06064422072c09f1d76019402d8e3900e2017475780550266039409d813d06fa16dc7608ec30a6214fc29b8ebf1d8e3af4762846f2212139c17e8eb122fe43dc3e88f3d244600b475c95ef29b24162072c0a500b638e4038805d1d5e17f40a28ec11d8614c429f8ebf1d8e3b1427381e1041a3adc4058eb502ce03fc755409f81ca029404f40e580ba3abcbaf807105be016c71c85fd2e1e1ee204fc07100ba3abc16f805b1c7217f404f86651d8a5d540b4409f80e20174757805b1c723b14335892720ee3b0a02ec071060a) (q (ReplayFast.packedGroup 6 0x1b8c38e4465a7fa5244358446188120f8a22dc7492a711116091812488731ed419984138da21bf2208c4fd238213ea101c8790405102e08c848f0b350f9e1d9955118d10f8e19f876087b3467409e43d7890e165a1ddd2c70ef50ece3d483b2876f13041d140c7895a1dc406343b38c36312c2f78c5f075f4a2cb3b86b0801f151400743a98ba257021c1d2650b060e0c2cb43a7acd60e9645d90348747189c34a86708743048c768439f8d2a1264803409f813e40521cecf2d0ae2186a1cdc31520660fba1ccc7571fb611eca4d88d51242234a1cbc70324421b24367904a872b1dbcaff43938c7218f4159438d85b20b3c1fe8fc4810f021c7658ecc870f1614932928f241e5a5407892bb08d259dc2de861d02c248644af834d29b24a121c1c61b20ba187a1afc2a904410d5e19d835e863b0a1c18ac2ff04e10c4e10494aa81cb109407243118b0649942cb804f092a119c2dd430fa1720e1a0f7c1ef05cd06fe36681be86071eac1fc96b085f30cfc466416f845605ba17bc22b05e3227c41f922b0c9d016602c805702b90ba62e4857485cf0cb422e42e38e4e1c943c842db8152190c850801b023d0b4e19d9310857b58ecb7f42b98ed60a6e385879a84df1a4c3ab912484d7019455a4087810e3b2c7a682bd1ebd09868ff84b484bf02bca5e40d181a2024212cc0d72665087e3b5879e843746b43cf4219852a554a10bc3c9023616643a885870b125bca106c3fd054e5b84a4641e78d5e214c1ed406da49e093c03641e58806093caf641e381e206f40c541e1a3fe12e20dcc7b3250d06de37a876d0f4e1e720dac6c7035715249b84005800a38b40d586a10d3638aa0d5ce2d035638c20d7c07b052106ae3228e2d1c6d069e418864e83231b3c15383fd05ad06062aa871a82df227c41f93410c9d05a637a879c82cf10240ea924882cb160c2c3962c82ab1e9c18e96ce82875944a78924f0912557209ac65f0cc61d3c3c7837882670ffc9e7804d2815045e1a283bb022e0dda098c58324ca586c2cb8119022612c4b4e412f83aa4d6a095c323051504a62569468824b1dfc0ac87cb11b9048631d84b10d090406256939081ff100c93a40fd880609048f640f981820372072c3ff068a4f3c1db914308a903765c285f71b69031e2c185ba818707c430e40c18eb24c745bb85f71b4d02a6013801d023d00260048f031dda0adc77f40a78f161e3c22a40a5869a5842051cf3301463c6c0aa8e5c814705440a58e4e8143062c0788598813f41fc26c8e9481331ea48f996d3017d025e73e8e6a80e711eca7b407186724332037c6db0d321c6a036c6d50cc101ae36c8ee680d3122c2cb405d8d9a0aa424491d880b73f241c08f8080ab1b3c15386c680a70474a6a800c806b093408e8378805b06f477e93c3002703c40c540118daa09149eb400f86064b82004c0091f9a0aec7d84009857a0ae47d6400787fe502a002cd991b42366c6d240038006003c75780051d6e0b84b914005801e3abc40e801106fa003c75780071d4e016c71c80091d56053400180a700ba030475980e305c60b740028ec71d623aec76290332046199433f8ebd243a4e2cb944011800e3a9c02d8e3900123aac0a6800300ba030402a80111d660b7417080051d623adc75d8ec509a601cc97287d122d23aa2008c00f1d5e000c0038ea700ba004c7588011112d004e0098eb7001e3abc0038ea700b638e40048eab029a0174060805525ca3aa4468915a802701740708ebf001e3abc0038ea700b638e40048eab029a000c05380a30182234403587d113024f12007ceb50006017405581651d7e001c753805b1c720024755814d014e028c060800f1d5a00cc8ab87d70fb620344438ec509ca3b0c30788e503c646d2007c00305be09fc75940098006017406e8eb305c23adc16e8eb105c63b1c16f8eaf014e016c71c80051d7600243e8977b04323b02004c05d01ba3acc0028ebb00060b7c757975b2ee1001600182e11d6e0b7475882e31d8e0b7c75797332089000e02e800500065d9c8c24003800a016c009805d01c6003c75e8eab2eaa3aec0038ea71c72002475780030fa21fbc87b805320d24a142cf86652ed2231a007c5371d85000e75580091d5e001c753805b1c720534009805d01c6003c00297551d760304035806d0a0e000c75c905927be19942cf921b20de231a004d771000e3a9c02d8e39029a004c759800f00ba0304057813322ae1f443ec9133107200b475893ff00123ada016c7d910721f4443480131d66003c00297551d7601740609033208a19947638ec50e2a0c4415a87af0d4e1ba2009c00500ba0384174400f800a0df40078eaf014a001c753805d0182016c71c92bf21d5003e02e805b1c725d9c75f918501c20604755400d868e5a0a002c09700e20012004c20722c5001600480051d5e003c0068eb3000e3a9c02e80c100b638e402b88c5005a000c01a803322023ae4756837d0131003e02a80830102069c7584005800e016c71c92bf0012001c753805d0182016c71c8013086e00143eb8069101a3aac0d58f3b0bea079a002c05d0182016c71c806b001e00040024069888e3ad2009c009000e3a9c00990db0009003e02e80071d4e06ac75591850182016c71c816f00e500160078eb3000e3a9c02e80c10162016c71c8057115a1f844628f390fa2) (ReplayFast.packedGroup 6 0x3dca0c0c99d03021f4483389b08fa31f444d787e113561a5c0c080b501560194031805f0fb60a3c1118305066a09144d3942b113e230497e87208fc31f444d78181016a02ac032806300c2017c34494110db20a3c18283350022269c83389b10fc252fc4b947e18d3a1f763ad83ba8fb70604031805f05191f66369964e8f7f019403192d48b8b101c03180611f7506063df899d030217144d747d78db61c6a3eac06500c240a480e85a71f0506060c089b10aef1d8c2bb891c870b019403186390e06517a0c0c18113561dac1c2806500c6017c34493910d161b644d3862511d2268c3ac9049273a0eea1c2c06500c61a749c889a683031d5c34b877b11a6211c0c086d913fe16843d491550f36268c3a487d50db21ea43cd876f12e61e8420391551346019403087d711ea048c1c2866f1ef11f5e3d4879b0e921f4a3eac7a90ba223d43e9c59902da187a0c0c7570d2e1dec46d87c903021d5c34b877b11b61f243d49464830316840c0899e8fa31efc4ce85c58aca17123dfc9ff0b41171602f85c48f7b161481f47b98eb21d6c4bd4797a9fa19520f7c3cd03dd05d602f806102e90f1608d8f2707891d9e36186c705fa5a1a39bc1db225e03140af4727867e0cec60c454f8dba153c38d45198db6146438d4725aa6651422e0d5e70b2a128a098c76d0262170238ec4332dfd1c663d3879a8e2b10ac0b44157859e049c0ab94308333066473a47138e261c647f141998332067c0c98ed88e0b518c21a46fd80fe021476f46f987fa0fba378c6d322dd1bbe3d496548ddb1d4c375c5930b2200aa0f4c7a923ce592c30f40cd8eae1b6ca4d86e903d20eec46d88230f92033438d451f913e22c499f851f09211ba63ab92c88dc701542a492448d8317642e68abc853b0824172829c8d7b100c99246b7a09643841d6458b8b162dcc2fa8dc68d5315244dc43e9838a0fa4b7b45198a321ab2352c41f0d3f0fe41f746859a8e1ac2341c05f00825afa340cd6b0bee2d7233fd0270e2a3f7a2e5c1c70275167e2cf8a931b2e172c550467b810601fc77d46798f6e029cb22845c8cef1e9c7ac466195262afc6c085d51be1192e2a68e688c2f1a543138f868c1f1dbc8f3460d82f6179a303c5490a2104b62f78b8e80ef14143b9826d078246041d88433086204b405f85bd064601dc14344b78f1a1e3c25b430f861e10f225bc325048a503c25b87308b1f17c463043118ece0c4225bc78d0f1e0914a1e92812b8e06c2093c127263a163c25b8b988bfb1024426855c896f1e348cd4127a63a163c20081271a5904c63b68467257212da093c60d0bfa0cec3c4858f026217d40938607223d049e3c4860d0bfa185c09885f500620ad42cf8127263a1a8c34d86a10c9617643308e1d19922b3cae3860e8cc34d2c0088e208c97163c3c4860d0bfa04c42fa90cf0c0f17c407c41318c1a1e242fe9081108a237c30b8031056a167c093833b263a192c3038b21223e1dfc3ab85d9172604c451a464b8c1a1e242fe9081108a237c30b858f0ba61dfc86886a30bda2e249a58b8c8c2f163c30b86058bea1812093d081108a237c093903c8c2f185c98e864b0be21ec45ad464b8c2e4c742c787b11b05185e98e858f2a0e18342fe833b0f124c742c78617223e03e42ffc5f10bfd185e3498617172617c470346178c2e2d6c2f88d828c2f160c3b885a123ee4994243848f095a55c42e080ef0055183e2c192652c364acc1cb460da63a163c2018c588c171c0c91046078d421a6c5c88011172518162f685f316d118062f98b6e8bff17bc5b545fd8b1e0ff498e8cfe8bd72d44619810b151d0e368e98ee70a92143a16fc245064a559439895c7281e4a040d8d22d0719049e3ad8409067e453c1ae911f107a20fc423912710c2556c1ee843d08760b7c85d80eb029e032409381b10fea1a5c88945e3829e39222f0d199059d176e2ed8b470bde2d0a2edc5f10bee34aa2e2c06509f626722dfc0051ffd16f611a8243005516e60e096a28b6f3cb40fb861e8a5f14bc93245ab8eae22622d4d6e319de17d4597458f87fa14c22c5c5f30bee2e5a2aec40907b9156e61e869e8a973cc40a48f4a8a63162c3c691510a6e14c22a1c58b251e1db490c85be8a83071410d453fa756166a0ebc1d71aaa2e540ea8ad08a7b2b4c54781d9147914ee5168b4103be2d6a29bd3570bc914c62c5928f0eda1e7ca4281c52ded14bea3a928e8a5b162c8a8928f0eda1ac490c85c526721c0ca48452b8dea4542292c74b0ea25cd2290d47b173d06c61ee83db03621fcc87f451d8e9e1d2c3a8821d28623f1434343978226046401540df8c720e5a007c0df001d030e2b380c284b3017c12c41698f4e05a2090c771024100d620180348a2f0ef43f44215842a546a194c32917c1141e3658f508a0b1ea415c45038d9a4762277c76d23e513b6365968e89d7160cb4a41c383864372268c3512bed132e36586f889931d64a6544c387f2429a25ec7a72ae50d3e1a79508896b178ca4344b39e860a3a257cfdb1711129627591c88947013442f44a1823e013c94541b183625a2224fc2fd0d7e48fa24ec7492811027e04f907f09a213242618e8c813f027c24e84dd09aa3a4a24ed00309c63a2a04fc09f2009125e9da8ff0890b1d1c3a781e083af12140eb81df169d1216a3b8a8c88e3046c9324307860e))) (q (ReplayFast.packedGroup 6 0x7fe0118385016e14444ec876b00ca018c345874d0a69021e71f8eeb02a2021a0c0c6db2ae905d6387879a82db1a5c1e840b58ea2166a04ac2d3016a05b4018806500c6018402f81ff0d121b641c2876b27261a2c9ea857302ea13ecaab89c3136a27044dd85d10eb21a74acc8f811f923a841dd8123018a02520bac57300ca018403181ff05a61dac34593d50c4a0e149c986890db200c402f854d02ea06042d089b513ce27842d184f90e3611ecac945a182da019402f87590b42555c483868d120116862a6904111aa236c45887c90e361a7450786ad075e272c28089f0830305b405980ab121227a40c085d103ee39e20bac57300ca018403181ff016a0b4c3b5868b27aa18941c293930d121b640b6803100be16840ba89c313d2287427c90410ba259dc46a8f7f1f8e406480f88b102465a14357911522fd05d60b682d303fe1dac9c9806500c2018c34593d50ae6168438f81750b451c7e030805f20523e0c0a88ea482eb05b416981ff016a1dac9c9806500c2018c34593d50ae616842a68625070a1a2436c803100be1f5482085d10d3a235446d8e9f1f8e406450788b10f921ab40ba871e8b43242447d89010d3a1f520c0c1cb02da060448481df2ca616822b9c06503fe0e143c0803100be271427c84fb2cee1e044ec86b10fdd14d62f287ee83ff0b4c05a816d120a1e0450d85350ba207fa29ac5350f523f940b680b3015607dc3c0806500be00c44df84f914323ea43f8848d141914d602f8065006226fc3f084fa85a702d40189399137e201c47585a083ff4aec4f241758a6a4b1205ac7810ae607fc0b68031030202d4055806100be27144858a1702ea1f9c0ef85a1100e0cd49f48e5a82eb017c03281750062271427d854d09f211ec313866502da018c390828b044609041e9896f0fee19943f882d3272e266a390c305064a28843f893290e411f9e50b862700be00c44e280b50156018c402828b0fce0cd2402ca1712a6017c0328031138a13e423d81810446194c45288671cca1fde51087e7900e23fa0a5c06100be3c6472c814b1c9915ce032805f264607fc3c0947083ff05b40ba80310eae1f9c0ff88050d2e1dec46f88670ae6555c4dd87f704fe091440489388fef1a5c031805f281e0a2c3fb89c090130604030805f0616396c73247bf8d9e46aa2b9c75703021f9c0ff88050d2e1dec46d87c9016e02ac032805f09f6153481b88090b4a15cc38d86d90f7e45542e889e090131a5c0b6806300be24044778f5d048a241c14587f7860a0f420ffc7e7006207fc3fb89bb2c423faa0ffc7e702da07fcaab848d120107fe0b68181016602ac032880b100e16840ff85d703be20249d4480b82ea00c49dd89b310161ecc93485ef136e39b493b480b82da00c405980ab00ca018c2d0939b03fe175c7cf88099f4e19ac7d4480780ca017cae448058062019402f89c32646284a401c4091f9640d23fcc5d103aa11123f3d49b11aa227c313869300621fe4326847b0fee1f9a3fcd5bd006226cc3fbc06500be13e23f3d28b2b951f8605b80ab0ae505b60ba83c102d90f463ab83d082db05b43f047d3a28a42ca1e8c6db077505b63f3806502da05d402f84f9015602dc27d85730fb6088c1e483d10b4a11ec3fb85a70f521f4a3fbc7f90eb61ffc3fb92d30d2e5b5c4b347ff94324b4c50647f992de288450b958714351f9e00b8175079205b401085a504aa09fc378891c8b4b019402f932282db05d4031805f0b4a05b414589dd02e71b54246943c82db05b42d287db02ea0f241e8806100be05cc08187e70ff224c42fb89d88ffb11ec94547f98eb61dec46a883f216624442fb895c8fcf040c032806300be0a2c27d83050a9a1f9c49685f713a91f9e03280630fce42cc42187c90e3e1b6434487f1142e1fd634b8a0c8fe31a743488a1a8fcf25bc34e896682db16943ed8175039605b493b859924da167423d87510166007c0c5817507a2169c3f8818100c6017c3f3828b060a10fc43188d70fea286434e8a0c8feb1a5ca4d8a128fcf1d6c0c092490ef6101c20488df10ce1f9c3fa87f79fb6284a3fac1811cca3f6c4a5938113251f9e49285f7139d169e3a6874900ca018c34545a580ca017c27d8565123913d634b806500be3f6c27a866c8b471a749c989e083fb1ea4abd41758fce05d40fe928b11fa17bc47c41fda0ce1f9c0ba890b0fc207f447d875908f612344808fdb120a4e641c28909120e1a74968449d91f217dc47641fda3ee4e9c3d8847b132224120bac1fd0b46169402f806102ee05d4081849c8b4b1f840ba811b12c21ec48fb93a712ce11ec7ed896a8b4701942d185a51ff9168e03280611ed63db42d18f6e8b4b01942d385a51fe912760c081cb00c6018424e83ab0ede101c1d8843d066e4a6224ec49d0fb724542fb8976893b06040e587da83fb419c032806300c2017c0ba81770236072c4b781fd13d612744c687f5080e1f447b58f571eda168c4a347f58206060483388411319127649880b300c6018424e9397251a179c2f889f683fb017c0308177263a07f23f9d73f0bc91f6e031805f0fb51fc64ec87ef8bde27da3f4c06100be028a3f3c145016602ac0fb806100be025a3f0c031123617dc4d947dba872513a3e8c7d100ca018c7db83810b4e3ee23e8c0610fa23da42d38fe68fa3019403180611f6e) (q (ReplayFast.packedGroup 6 0x2dc2c48587049a08ec01548d9965a17dc67248d1968217c469148cf8bee35c2465cb5d0be23612463c7a103824dea462cd730bee2d92460cb41117b17dc68f48bb8ed61c0c3d148b9816202ec0fb48b58f56112c3cf46c988a21b22456c70f0f410a6e3b6829a915330fc52a85d1186d22966ce8a990ba235e244ccd730bde363244bc47b112b430492848919b1a2a542e88d748ddf10c4377488fa5f60f8a444c40903be4e1c1f148879ae617cc6cb48858be630d2441d58d1b1d2206133938490ff1ffc133952890f30a3443c828890fb0a34144804510f3036403e48779b2217246bd48418b0e165a0b2c74d02c90af627782bc88b7116c92085e48b830cb442042d383ea188a016c097083e5014169834707860c0caa29291063600b2069c0d30121000e00185c090eb000c9bb4871800650fa376c0030dd91bae00186ea8e4b000c39244a38006128a03bc00300ed16f600185bc872f000c1cb400f8006003a437c0032311085e001821680bb000c02e41e580060792036c00300d921ae00195b690d3000c9f1485f800656c204cc00301310af600182bc90bb000c884485980064aaa42bc0032729215600195f8909b000c92748418006462a41dc0031f7920e6001953a906f000ca8140d58006035241ac0032da920ce001963a9063000cb2248298006492a0a1c0030285209600195f09047000caf64821800657ba40ec0032b4d206e00193ea9027000ca8e48118006465a244c0030911203600193329017000c971431980060c62404c003245d201e00190a2817f000c05f48058006410a015c00300551ffe001903a8ff71bd43cd47f78dea1e9c92287f58e8e1e6a3f9cda3236232723f8c42b23d11fbe31f95768fd31144922464b8396192a3f3c5e72bbe17a23f0d4010122034c9e4468fa0d21a3a3eec7a7250d1f5637a87a721be1e6c3a487470fa91f6e37a92a90b3e437c3a487d58ede141c94e85e68fa348242f447b9867e157420492f9217610f4075819702fe1fec2fc47ad83d20e743a487868e431dbc0f4471f80061dac2828fbc8d771d2c3a7834902d2427428342fb85663f1417d879c8d731e9c3ec46af8812472a346d0692c7119de1e183ff0642090433b40e58ede039233cc6cb0dea1e9c8a446778d7a0a44839845c81bf5aa4b59906101bd11d63a491df08e919862f98d828bc71e3c1b945c580061e3c7de832d0cf1169e2fb85f11acd1696249935f0b35168e049932b008e166a2d0c1030019167e3a687470bca1aec95445778d721e8229acb0504562d7227ac42b29d512763a984518006469a1f5c76b07d60fb49ac87a283ff000ca5086b10eda16142cb93fd009e11a40ff4445800616143d48f2d0bce07a43c386b10c36465c3a383af0ae20aa428341e9800607a495441ffaa3a4a120d3c7031409052e00195be8167167c330406b852601aa055c6cb0ced025ea9c87490f56107c10f87a107f21fcca1040958e064d22045c3cd08a5019608d927680c71b3c3c8405f8ed6087c3cd84070db20f6c3a086ae806318e438186c50f164d22011c7b3296100869819458800715dc001401f8c5a512200bc5d11ce1000e95d805f002e007c0188023023e1fa400180310046008404a8321065e242447788f12aae169448080618d3a5aaa02fc031093a000c04a83bd0f7200842288017003e00c4011811f00be018c4bd405f80c2017c031891f12c201c4085814a80c717440ff4003802e007c0188023023e02ac01080950642022c4858953126225bc08584450005008e0108095065e00c4032806300c20f0c04b800724d6497ca088023121628844f5898d142e3ca409187f1089617147ba4023804202541e183ff012e0dec031806524be50440599215044649ac00387b90046069c2258fe90b8a26148b98988834f008404a832100620c1479495e111de24044828627034e3e2c0d18f30812f397c0188017012a0f0c05580210642022c03080971216254c49889eb131a048c76884458112276204bc031012a0f0c010832f060a1ee422285a1012e24242d2890109ea1a744828a090a69025e01885a100420254197806300c2017c2e8809712f627a422585a513c21a747dd44458f721df446e87cb0fb600c400b8095078602ac01083210116111447688fb012a01847b68f050fa2112c0d18fa0888b040c04a83c30042018402f8097012a018c0e5844b1e9205621c2c5d1088907fe04a806100be028c2288e52806302541e683851239008e1248095065e00c401187f500631a4c34e8a1880470254197824914250086010809500c6017c1e6828e8043018c02f828f012a0ef4010898d123a019402f803100c60a2c11184f9091a285c2d18807144207fc2f140218062168c48e8095077a201c032805f09f211ec031828b0446007c00b8021091a1eb434680230d9e047c93b92650b321ee42d387ff134a44ec79289cb13e2140450740318b460254031805f003e005c145828f04460ef4018947112b225d4a4485a1023e4992356c7b525011a3683e80948d17040c2bc85988bc7286cac3896e8b470254031805f07860a3a2d0c5a10bb2173447d45a191ee17444da45739e4e0dd205bc0b506f1008e05b8023279514d648588f30fba242227dcf2706f10f46085911e870b0254030805f03e605da0a5cf190bc6052a169c3470d49) (ReplayFast.packedGroup 6 0x187a1d0c7b726350c9e3479220843b087415842e3864e0ed2137d3ab10e901de3c0807681330a5431493070a0222cca7488ae80ef231404c826f00ee0e8447083f9012e06e426182e3207e062c009853e85c7107c1fc87a7293e1e841718458874301dc04c938f04df2384340809911b20f6c1ee933b00ee115c2948535067e0e841d9833f04560d6c137883d224e169c3b586fb2551169e6cf8d872d92161430643b38766221c61c43a19e8e4c7434685a7074230da2d3c33f045609bc2d38d868d1b1b2c37a876b0c721a3427645a78b0a179c86f817b080e44a21d0c1b90d961bd47a38c390b0a179c94b90df24321f8461a8a55088202241d0453591fa3252294c077160a14d419d826f26962d7a22bcf4711fa2f521eec09926761a0446c83db00ee02647a3931d0a52169c1ee85f1160a2d5c29a8b610af64eba1eec8d900ee1a0498e83db01323d1c29485a7067e17c403b86cb0dea2c145ab85350af64c24137862510122d7a1edc07701323d1c98e87a707fe0f1407281b90fb20f7422b833f11960f6c429c5f71ac90f6e19f8f470f4e03941ff81b907ba4c74b3e88cf052a214c19f8a95112223a46c3884b080e1d8497d83da91d30ffc349877911aa213c1ed84072d89233e1ff81b90bee35ba465cb6116b2221e14a88538b0a179c358817b09fe0f84429923687bb4c74b3e8a4117aa2f4c5ec8bb50ba216142f3934b0d6205ec5eb84ff0d261de446a884f11620f74a5495cc8fe71b6442d47d98f4e3d1c072967d0a52169c3ec85f116ad1f6619f857b0be22d545b085010c520a5445745a78bde3242294c5ef17a102663ec85a71b3a14a45508077119e30fc443931d088a232c6c08d8d0132040c2bd876f0ed61fca467c7d90b4e14a485a8aa0919716643a480988fb31f642d388868fb3169c47e889881331e9c79580988b4f2384474807711961f6485a87a72a261114aea85a7119d232e4748529153211144654099ab760262474c8e111fa239e2d388f08733189c1cc47d98a5228b42fb8a908a53238429485f71ae601dc3d387d92a2614a42f8931d0c12051447388e91b0a2f5461c80f9112208aca8c48e98fb61a12473c0770f4e544c2fb931d07f606e434085a717a235bc6b28d1f0ba21d6482081d526961ac446a912f1ada13fc458913b056e48da3ecc5290bee35cc29485f7263a01dc3d388e70fb2005a473c52911ce17dc98e86811aca410446a88b10bee169c6728bd11ade0a54acb86b091cf01dc3ed85a691cb1bd4397401799ca30d46b2810b002d14a629488e0911f0a54ac8452980ee1e9c98e852916ca2d745a08b0516ae223ca8988cfa6962baca648b5e911f4104469884711aa20fc3ac8b0516ba01dc596913f08c2088c29a8b1915d6584c47748838c5256ba294d31d028a01dc3d387d916ca2d745a08b572082235446988b1108e220c58c812308c22cb45aa85ef16b216142f380532696431c0498b5f0d263f6c2948ed6910701dc3d387d929321dbc5758b5d00ee2cb40ff8b61052a564436c92a883ff1e9c3fd407780ee4a4c0ff851f919e2d8a0ffc68100ee223c0ff851f0bee239403b8681111e07fc28f85f71ae64a5c98e85f111fe1d6c61c8a95112201c228fcb6528762c143ad83390ef65aac46a8aeb107e41f43678b610c524b44b5d88cc83ff238403b81ff1106169a0ffc68100ee0f140ff869d111e4c745168b570246147c5ac80970b0a179c90c83c31ee1223e22b80769107025c47e4457a676115c2fb8c9088af4cec58c41ffa63a36045508b6500ee1eac1ff933b193a048c44781ff19d2220c1e1930508ae1d2c3b581ed06ea00140a0928d1e81223e03b933b193a4c746c08aa116ca101c20f8ce91106223c1ee488382f605f49f68d8c9013182c3b5868c8bfb0f348c143eb90120b3a0ffc02d00ef01dc0ff8b410bea17c46928d23088a06120ffc1ff00ee0fac47084450b4d14eeb6680be888b49dc08c844487d723843d487ad11e107fe47091af07d614ec476807707d614ec44181fb0bea17c46cb8a971b061a740ea927703fe02cc7d4453b910607eca1d853b120a3ea21f5c077030a1a041f5890100ee1a041f581850be217f434e8d8c830b1ea40c285b68bfb17dc2f8931d00ee22446c6877f11ea23e21f5d31d0f522d945b1943b145a2d5c2e88fe507d501de03b8b410bfa23aa468c58310bd17f647e88d080ef1e0403b419b8ffe166203bc8fb11c223f403b890116c501de47e8609120e24242f888e71b1a03e434e877b11aa20fc10b8c392d5642045ea81030342066c2cc859d0bfa1d442c3847b11d23f6c03b8d86921323f4478490791fa232a482cb65145a175c5ad48fb91f62382480c5f11b1523f63d4858524ee51d42f348fb91fa23ea47fd2772d22128247ec7a90f5a169a47dd31d165a2d945ab8a2d2082234c42384610e422c6247cc8df10ce2a445e888f783aa399247ac5f70be21ea41fe8d731522359c09786b1080e087ca10973f0f4123ce3d4949891e32d6428fc5ef16a90fae5b287a90efe237c43388d526b639942038aeb07fa49345aa86cf0bde2d845ac851f0b0a179c3588b5f07d65082477cb5f0c4e5adc7ed48ed8bea3652475c5f51a4923a658c85f11929239e59685f119cd238647085f711cb17d46b448e38d3a162a470cb5b0be62d52126c4030b36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bae14a8f8483632074006405180a21dbc0d886330d9a140cb15849310421d4ca7887fe836301440d886eb0472092c3ff90d88dd701440d88413891a26220d8c76f03d201443758985048a1b543d38413064a06c494046eb80a21dbc375824b04721ffc2cc85970916195c00146eb92de01444e5860f0856438437586372c491bae02889cf1372215430784310ede1bac47386a30d3625dc5d249cf80a2124c4c449cb930a25be028896f0da258a4b1594f100561ffc99d86d1136a53c4156859901e254dc91c84048dd74aa437592350bc9271686380a5814a0ed24e1d0c72c65187645c861c8a6f1d3429b92a89383529414549bf9a421a8c6a149bd8e0e143a4ddc6312722119ca9444138f4e4802198c331082526e62c180511372124c2458821268a25ac42649b9934601424dbc56b250126d621887012cd925ee245897a92df09244b74135849204d24d9cdad0bee2df24d8c5f7155526be2fb8b5e935736c42fb8b80934f17dc6ea49a5891a268e2cb8989133f161c2c48990933b123403d88419082463a4cdc78f0285264e12491ec92df25bc3c791ec9323092c11c802a931b1ffc3784989ac42197a09ac65f026a18d431b86fa90ab18c43b9956b0926122ca95885488931104224498591c22606351858a92f718c4249885483cb1bec0f249778be217dc6dc4975880a49a2171c0ef01e20b8a4b9cc350bee2c1209cc583027106c6ae38663281e06c24b7d4f107720d14124865d06ee18d437d496b8eea58d24a9d14103aa0764567491f8d361806300892485ab52b416a4807900e116241ac6630cba124c42646ad8c6e0e5a1ecc32f0d59014602883d9123e1ecc3b791f3106a254c2b2896110de1ccc41480790821259e58885f7189125863b784330f3d257e5a6895d8bee34c24a9c3d900ee1a8434d8b9b00ee1a841ec869b12a520d648f80510e3a128441a49599736254e2fb8dca92972d7c2fb8d6c89fb4cac43984fc928f1b649a8491f923e536a49fc6d92cd9247e34983d9123e249249cc5d70b922ae2498d0a12bd523a693b88e9251524b6192914a924b2e4c2fb8dc2923f0f6448ec6930c0317d4300491b8f6a1514394856910e2116248ac1f908b12446115809885b70b6cab7490b8a76047a484c7b5014e1cc2483cd7d1b25241693d965b27d92406199873891df1ffc3a948cf8d961bcc39748cb886610c42c948af8b0a1d4a42ac7ff10a9164e2b08569017d16462c885930a22482c2f448118a762042404c74d0c761f662cc86fb823a23ba378c3970b31191e2b580be8ab70454434453bad261662250c7b31e590f669a58050866b0c9437842e196f217dc6d442d38be237720b2c5f1158104662c288ae81c356cc632405191960144349869d0eee376c045c5f7174901d6243802a80a3232c350807701161a3c3a6826d095a504409496370fb21c34939885f017e01d4a4784f901c20142045c8cb0d261a74045877711da2e92056c80505a602fa045c08b023202b4136877311961a740b283450772071e1d683b1038e0f620b2c4a10b1d022e08c890111961ddc0b2808b042e156a0b2c3c104da1dcc46783350ab60d1408b88690df50466056877311961a7448086a106b204641708d7f01160592170c53b023220241ac80ad0ee6232c34e890126aa0b842e884a10c8d1f86078818e8c8f042c34e90cf0be2341a170c53b11961a7405683590ee60b8229dc1191202232c350808b00ed046605683590ee62404465869d0d4204646bf833502cb12842f88de48233232c34e8901015a04641ac877302ca1744170c4a105c10596465869d120202b408c83590ee612840b285f11a9d059605688cb0d3a24049aa86a10aea237446f87cb10ce0b8408581d502c90b862f88ac882cb51fc897843d02be08bc11582e1127d046613687730782233c19a81650b32165c08c88692c5a119cb0c40ad91961a745c0853b11961a7405685d1147902b60568809077a232c34e8b3d2d7a505c28b8ba9209a2bec14a8fce8a7702b448088cb0d421ddca1d808b8116141429d40ad91961a745c0890111961a74482852116a228f482088d511a6237c41f88670c8e2c4c1dc80ad080e10ec18287e12151191e34e8a3d0ba21d6432388f31679191e867868b0c8d241648088cb0d3a0cd42904647a27e191c78e490191c6232a47dc8fb1bde174456948fb8bae172455e48f9aa9a31aa47ac7e1051923c6275849523ed0146028828a91df045401544218be23842045c4210636022a476c5f721111bbe5c385ef16d90cd637787a9066914ee3d48f2b100a14ea19ac77304da56941e0807b119e42a414685bd066a41942b3862291d71d3434348e9890e0e5a46ccb4b0be23522250d277094203c4a9295e6919f0d44b1848cb8e42536a462d0c7076922bea6a91b6875717cc55440ad84da0eac3b983ad2bc639ecad284ad104204f403a80b9015a42a414685bd066904ae03c812a910f17b46ef480988320ef4a5747e18fb25694136877300ea01e441083ad076210c48f547d989561c2ca3446fbac3247fcb1644d189a257fa347c26d2ac5045e12381168d1b12b4b0d460d83ea0b9a2d3cd6f0bee2d8229ad3130e890e861e683a08a530d1c1e19290828f2bac2fb8bd081cf051c0734457a9e649921eec6f324e10f6e1ff96c4811707cc04543b38f66) (ReplayFast.packedGroup 6 0x2872068d34b01a22474a6d40d1a9b61a4c4924099802e269400b832f085e01449a586811346269c3d380990f1e13f40b8841f09861164a4f80d1100e102c03c86852a72062c3a5802501c505c6028934b002e269c34089a30132066421e832f085e05c450782db0e4e566c36c82bd09e2144c35844f181524edc3584171920205c216dd34b002e0cbc217868105b6283a217c5610dfe1cca16dc051002e4d2c34089a30e4e269c04c8199087a1e3c19787a71066201c22c81bd10b64fb436c82bd94021a4c6338c071b86381c4888e2483331db42c192650a760b6a04cc017269601444d3832f0f4e12f4217873902aa49c415e883309e2066404c89018b92175c49c8693156d13c626183f912350666028934b002e1a044d189a702e10266028801726961a044d18a0f0e4e1e9c21782bd087a49c436c8829012212f441989a70f2213c422689010a261ac42cc8589031e2804349819918ce301c6e18e071c4a088c04c4a019722301470f8e0526a638720ccc6931726319c603822b03312406054893d0a221ac43f081c882e30144a6d8883188a1a4c500817089e31e9c21784bd065e1ce448484f10b2e1d2441d442f8ad224020c1c355085e060c1fb4a1d880a4c5a27ec909298601e427e8429105116e62dc9616941f342c3498d0c887b1d5c21e49e593ca220a4f0cdc30bea2dba4d8c35507f6092484b80f10019269e03d83cd1211268e92983c307b60704484807b00f207e2484c32f05220a3c8e7830105fe2422403c7b503f2201a4c0c3e9038a4a341ba4973891e121c41248eb8d125244475494b8ea216ea475c5e50e9223aa441c9e1110524560ea8a68883733e42e88a78881702bc20d891481c70ab42c980bf26ce038a03ac07b0ee2160c25696e90816567cab8807491072c6c2f98b2082e3543444181710be62bca27ec42909f91a063da95488a6f0f340d744fd865e109c2c9873282031dc408041479a5e17dc5a5405fa80213f200bc017028e1a8c00b869b134d005e00b805f0da253c412496430e9a18d43ec405f8a6e017c4a586930d0114de02f80170a6e01444b3c4030da62fa4120832520660b641458289079200fa29bc69b0d42005c02f805112b21b44b1596271362209486b824929e21bec006817b0bee2c945d18af7169a1bac59c452f8bee53ba21ec7590eb632d20bdcdd31346329a00bc0170a6e051e02f89810a3e17dc34b8d6c802f005c29b8972802f005c16f8a0e802f14dc4b38a0f0da258ac21e8339143a1eccb1381470b4e239c3168791002e17dca78802b29424fb4596840502f63d6c36c92fe802f1614b13962b0a6e2d54a78802b0de22a44a50852f002d287629b88e0887b14dc21e4a0f92ce1a4c29b868092cf14dc02f894a8a6f017c29b869b12cd14de351869b0a6e269e02f89a7174927b62f785f31c0d268e5f18d310dd633c216fc7a705bd14de02f89a30da214dc4d8d6272c561a6c2ec94f10ffe1bc448fc9b1147114de02f89a3123e27b434d8536941b17dc6e9453780be28345b79489044617bcb21853717112836368962729e21ffcb1586f100be28063ad8071136127b634d8051137f2c942fb8ca6923f017c48f49ab8bea33224d1c05f0d421a6c4ac42df8da60b7a4c0cb5f0d2e2d8a29bc7470a6d21fe1c388e680bf21fc02f80770c62239c3b585051441242e2c2875b228a42c243fc05f11c11c962c294a1121649da21ec0512de1017e02f801126961a8c3508421973e17dc6e74193a586064c500405f93024d2c35186a100be10f42e684210e4a26aa21ec6a32696260421e86310ed6141451088318bd62dcc2f78b8c8bd717dc2f88dbc8a4334d42fb8b50887b283402886a3269626049aa86a1199e356c5cf903d11be219c2f88e110a422b6c0ea843d080e1ea410f4521842e49dc4f68c6e80bf4d2c351898100be173498e89aa884337dc8fb8521070e108202fc051141a1a8c9a586a1141e017c3188249026a4f5c249848b0f1e208c41286fb04ce08848268831055d017e4c0934b00a21a8c506887f263a1ea49aa877d143a286c46985eb00be26fc4238c2508c2298243fc0510d421a8c9a58a0d141e18c44c09355042e268c249848b10fe040c50ec77d11aa286c41f8a1c90ff1664932887e943b4f64b0383e718661bac612487f8e9221fa4dfc9bf19fa2fd43758e00941f38bc6678c0d1a2a1bac6ad4a0da6961a8c50685d913024a5c55785f714791c9631887710b0613ac8fb848b0e49283650c8a0f141a2872510c7e7115e0fa48f34a1da6961a8c4c087b700a24a5c50d8a1700bf1d6c3be88d5109e22c450e8ba9167a2bec14a805e943b1d6c2fb8071155d286e65585f71651285e62685f71625283e50b8a0e94331daca9c4a1793020ffc509c3c30ed614142e291aa941f4d2c35186a100a2333c68a852118de1d6c86785f1020649dc7084a0d826a49ac86b8a0989160d2437d4981a6962602502c03f051527feaf98e8309a63fc24fbcff309a63a124f8c3d313d700fc14849e9960e17bc58549e78bee17c465049e18bea27824f2d489188927862fb8ca291e323c44eec4b10b75276665285ef197927565e58d59052a337a4e7c5f71a5d272e2fa8d5292df25bc51b49b9998e17cc65249858eb601c44b7c5f71551215659185f7194920c605e955485cf4c1441d883105cd)) (q (ReplayFast.packedGroup 6 0x13ce3b5857c84f71d441b1859a849b014c008876b03ce01dc126851d09e600443b5824d238e4d2c2018241265a21f434484671dba1c2c2fd832304f615c445b45fb848227ac99344f380a600440f3876b049a100c120836309f5093601a958883cf014c12081e70786423419082910a3a46649934221abb64a420f3c05303ce4a443a889c083cf014c12085fb002203f4201932d0ed609341b1811d10d222bc279826704421a1c14986d903d2536c67f8d2d110638243148409067e079a2fdc05308060904247c48f090e4cb44b988230b2a206a029c9010ed6014c12493d70f1e18c42fd89471376099c996848b092600aa4a3c6310916124c41294ec9203014c318848d0bf520763a885890b0e20741bb48f187c6165a092c629215a3e1c1118a811a522d0c0068123020624f408e81250126068c76b485f963a2c9c58d847f2dc920263b88583018e23c2029d34b00a51eee0cb83e08f2f15fc878457d90d223ba2a7c237048e0dbc0cd430d8ffe088c1b78796853304540a541c784d6217a029c2170ed6014c14c8345077209b40e3429980a60d14ad083b904da1dac1d88137103a2882029c9a300a50486123804f06f5014e2be8121061a280402987590eb60a64a9e4053802e153c3bc83470f76161402992772516045440d47bb91aa22c444f80170ed638243dd84c28ab717d45c3454fa16a2a4a186c2170ab50a662fa8b1c852f005c3ad877911be219c469884711b61f2446a884f19fe38247c292c308121574b35854f01060a5c14c843b03520c34871455b8ed615f409081e90ab515063d485850bce15048f3458d91be219c46d87c906165ab4aba455b80ee283c2ad858524ee4a2c358853b022a206c23488248ab7005c6968cff1c121dfc46a88d3109e211c1048882824311c4090876b07860ffc2ad834906961634344c6fb103a0dea2c6c4b1129504862c18121068e202210ec6fb24c904862be8077263a283c480931d143a1dac2c1821d263a283c00b8a410e9e0d244ea86890c52160c3bc94f711aa11ec458859b0df612c409089470b1927560fd801707560e2c7e88fa313aa0a540ef8c0494834c740fd858329da383451086250c76088c37d83750a6233fc7e88f351f4639dc14a81a115e928862c194ed1c1a0ddc31d86fa943b150c70449018b064c7450e83631202166a50ec583101353b47068808941f174c2ec96a494030fecae2474382461d0c3b049c192e60d24279859a8ab71dac4cd83c3211a497c3a982470ab5268e1ff891093370f0c1ff87510b12161c0a549118dae22063d587908afb15f41fd89112b8a220248ec91b171617bc5b8491b8be217dc6dd491187f656941dc90c323da045440e48818afa005c44194db0eb61dec3b588d5113e22c4a8887bb868e0fec856862904460034996811d10d21d4c3ff8267044256743434745802e11ec44194db0eb64b44a88457d8afa165c2ce87490e9a1d442c48587023a00ac40e87448afb123c243882507c618f411b82670afa08821f1c48f090e1bec0cd42e5944e17d453442098dd6157420492c3032e2bbc1f18a2281db005c3bf88d511621994440888329b65384076858524f6047408a85e510d213fca4887bb2b9a1b64abc40ed8eb6005c3bf88d3108e23544278e0919fe5664314966b0aba3e1401e82f904120b9423180ec920311ec440c0170efe235444f888329b6538499f87bbaa1e543456881671a1d1d161338221209a1a1a279c115023a4a2c37d87ff10d212a423c87c309e51c4e2cb859d0b0e1bea344c75b110519fe19082908c5f1c4c33f457da09a583ca16868887531c141d444c3aa16541a083c1070409102eada95b8802f005c20543ab87562b321c5cb370bea342a175c96f0ba209762618b7a802f13c400b4205908e048c3b0838b040a0bac12e88170f7618bc2be8744900f0cfcb634111849212241e4837706e604444cd472795a617cc55744898e9e0d241a584890bf504d624681348c3b483c1d7861d0a211c1609f893d0b121662377cdf70d2637f2342d28b0b0a1e1c35884870a2117a62fb8aae8ad35b6456d42e787860ffc12083210a524a4428e82d082ef009c28840ef8ed61414173409982ee03bc85e4017802e02643bb89a50acf42241ebc5f702f305e41eb45618dde13f62fb8f4e8307060c3ff44f18ed607a2261c5f71b5512f619f83e0885f4664965440b8132005c2c5869d134a536a1ebcba50d262e7a1d0c051199e1a4c66a43318bda2daa194c5670e3d0b562008321074106662a2870482f31a5c34e895881df05e4077817683070a8c44040e38ffe0ca204cc05101324d2c15e80990da60c9407187a70e71038e00b80990ad21584198966708020c943698183033220cc16a80e28663005c2b0856901320cd4192934b00a21ddc16f83d70816090c11a87ff0662166419490a101de03c40fd95e70f320724071440bad3e40cc18082cf04e2006ca1443d781320c943698e4286631ffc194811f0056121c43a43298b320f5c1cb42db85b6211446f877d06331d6c3ab8cca85b744fca5a8c7e85ab4e84a4f8fc4857b0c94369840317d240cc12089c08333006c11a96648307100436982d5065105c66a385e881c71e9c369831910521cc2068d677251502663d380170132525406886d1091a050c19884bd02aa417ca2380bf0306) (q (ReplayFast.packedGroup 6 0x227c0ac81931a4e357c54d8d58832710f400b877903262354415889f05b60e0421e80170ef2234c445816703aa49a41fd80771a32344c67d8fdb0932048c1c2847b0b66040c2bc859a85b71e3c16d838195be2a7453c8ad885b7005c0b381d5025e101c506838105b601da1c0c5a11816344c6e68223282a022414982c285b7005c7ed913b0c2e11ec1118a971b5d072e08183848327235444f8b6117462e7430b8b7082b300fc434843d002e1de446f886711aa213c44f807702b2072c0c987a905b5064e0c98ae515be293456c942b100646ac1fd8a7e8327005c0b381d503260fec5e28e651a39072e21e807702b2005c3bc88df10ce236c3e4878b03960b6a183d0370c96399216dc8d31116211c46d88a71a822a346af8d5909320e8c116c7430db2548a0e5c78f0f16005c0c98ae5149a40dc732854d039618820c9c1d5087e064c6058e651c5d064e0c980171fb644ec23d8223016e2a64081830b070a2fca0c9ce33061630420acc0170ef2237c43388d31116236c3e488d5113e2d3c5d48a3b125224ac5d18b7f173a2be473283072136189c89d84990246132423e8227045a073c2d986e10f2d00fe434877702b21b4c192803f096e091416c896713e100fe434843d002e1de446a889f0eee169c1e9803f03f63e840eb8421138218a499f847b2516057448a8d2c82bb54b4928403f8b4e05643698869087a005c3bc88d5113e1ecc9268077007e05740c989050bee0b6c5318a6b073229b216dc43d2c8231e20c9caff164a2c8c1cc8b1482bb0f9c5938a6f2c82320201fc77702b21b4c3d9924d00ee169c1e98869087a005c3bc88d3108e17a439b803f0446566416d8c2118a630bc2308a5c807f1b4c3d9924d0ef22354427803f27b201c444b8a7b03262a2201fc7790bee0c9446e87cb11b6229c3c1862d0cea095c1438067007e0b3c1498c271f0a294c0ea812f0702057233ac675093231023c1cc3114be059c61147378e6e225c51b8b7b1696118459b473796122c0c5128461160117a600b877911a6211c46a883f113e0f9c4f593d9158e1e0c53c45af9646217c58c45a78d72056229ec6d323e9105e5c98b7d147216c45c4437f8da6100c934415990d210f400b877911b6229c3bb837f048a2b3c1e9815903f63e840eb841715a214f447c85a703aa17dc0388c848b4f2d440ef8b96882f45044a9895c82b31ddc56783d306fe0914434843d002e1de446e87cb11a6222c46d88a70b4e17a44df862d15a2326c6468c1d165232e4538898b0932532c097964103aa433408585af0dca105c37381590e6e20649b445e98daa005c3bc88d3108e235441f891f14c22b2498785e895932e045a88a3d08c22b2459e4a6198662c4c5308167184a2b261fe91aa923f1b5412280170ef2234c46d88a715a2249c564948927b226cc083891e95a318b437486db02da0a4c3398305059e095c5f34ac9802e30c452f8ac91621169e21e80170ef20f9cb1f801727b2040c5348ac72cc211ec56885a715ca01c45d445a791b621ecaf485a695a32ab40388b70959f0dfc0f2c24503c92b3636a91aa80db100c996806d023a02da0f2c6d52c56571c331849303c927ae5ce8ad9261e0f9a1bfc777002e0dfc4f54ac98f52059c9268c22958f2e8c0858ade912b522423d8649112929a65bf810b15750dfe03b8869087a005c3bc88db114e0dfc5348abd999e332c666801f196529a603b843d002e1de446d87c9114e235444f963f143b4cfcae98cab00de329a210ca1d290650dc6a9437f8482100c996813f00ee21a421e80170ef2235444f84211ffe3e045348629267e11ec2cb85790b0e233425c837f2bf609f47e44a69802e100c996813f1f0201dc21e877914d2048c56f84991fb6406c55ac47b2e0212e2210c01708421682550cd5b003e34f2210c43d0ef2236c453825d0842007c4ac45a1802e2e7456c8d591bea059c0ea8d13076f16841c2406f8db60edc0374a9b8c2e34ca54cc0171c662b945d48e011fb6075423d8a97870a2a5608180b694f3185c5564a6991aa227c6fd86171b5d29563d48f2a8137027404d413982720e0a295c7a70a5525863d489608dfb020437e41b5836a1b1202bc057255901c63ad80708137026c9b54a418d9e5b7a3aec5cd2dc903160629158803f1d7400f41078072211c19c8e4b020d288680782328c57136481b447d88fa18ac3264a1d969628dc0ef8b9094031ddc4f5c3d31ffd24564ea85f51229275659081df144d270661694bb286a2c324d1c553206d251e3d4858c920b306cae98c14912f1dfc46a883f113e18a444b933e92032b9c581858d162521f6ad5933e90d3014c40dc77707a6005c7ff478382162dfc5a7846116751c2e58385fb8be2310a294c75b0672432c3bc42e79fde3fdc2608ffa81db0f0c35e811d0a520c8417394310bf5014e02980ed0cef0f2420182410f05060e00b85f1158e378c660838503aa3532076c0ed068e014c120800d023a100c996886903061dac3a9457d955a17dc51d44c38be22cea173d29104820a1c01f807d264e02bc292427b9c124cfc261426192362dc20f3c6b10a2202ec94693ec81db014c0f380ed05ce1e2c33b424d81762412076c053049a0884029824d002203f40f3807704c2283c076426180a6093413d803504821dac0f38403265a4c7428282612ae2) (ReplayFast.packedGroup 6 0x26c42a0406f80b200fc434843d002e01bc09781fb11c205640af81670da258a4049962b29e23ea478a819f0df63cfa0afc1fb002e17dc7d481d903aa2a9a0acc869087a04bc47080170ef2234c44588db10f605645a48b4d168a28ac5a185b1044e15420acc12f03f601bc02c8249007e21a421e80170ef2236c0af83a30b16590c7d48485203612645418b78825f01bc02c803f10d210f400b877902b204bc45e824910d210f400b81670f661b44b2194f1090a4c5c1fd85f702f633641588bc91a520a5424c8fd282cf005c3bc88db114e17dc2908d31003e34a2097c24911be219c46d87c9002e17dc0b38201025e2f440c08d7082cf092400b87b30da258a404994f1262e0fec158816714e61bac521416782ce07545df843f060a0022097c8d50bee234c42388db114e22c442780170412080416d812f1546007c557412f83aa04bc203822c85b733d400f8cea845b0034a0a810305260e14aa98db084032aac0ea82da82b301bc02c803f10d210f400b877911aa22c4427820116aa2d7c5a08aeb0bde39445ac8b2d0b0a0feca9b85e52afe2d8a037c01702b207ec0374159860e016401f860902b208b4693430780b200fc5b08b7102b217cc5ca42db91be219c6ea8e6517c5080601f805902b221a421e80170ef2234c445884711b6229c16d8b4d168a28ac316801f0932532c1008b5085b700fc02c8159049221a421e80170ef2057c16d87b30da258a4b218663090a024c23d931707f6234c42388db10f623544278209165e2cc424c84e90a4e3c3a16dc0170ef20b6c46d415f8492236c3e488d5109e2bdc7288b3907f60034996811d109a590c5d289a316dd05661248869087a005c3bc88d31116211c0af8193060e35045468c8b02b10c1e434843d002e1de4469815f0c1208b61248869087a005c3bc88df10ce235442785f70be21ee4116811d022a21342be8be503aa590c7328dd8845b003467941d797e62aec47b8e008327005c6fd8adf1abe11840ea83b71a31057e445884714762e8c5bf812302b312642d987430e7e101c26486d903250166434805902b2057c4d585f5137217c47ed87fd1975057e03b81fb163a2c945918b1713aa3f6c24c8ab51f4d056603b805902b221a421e80170ef2234c44588d503ae057c4e5889f267e11ec9458d2c82bf2d240af8b4b168a28ac2d88fdb044f1ff45a341d780b205640fd8869087a005c3bc88d5113e075c11384211f51089e99f887d0bea11ec08185f1251637743fc8ac083af10f400b94db0ef2235444f933f2ba611ec94581cb86622da20afcb7d1736105c3fe875c82b307ec00b806f83ae3ea202cc869087a005c3bc88d5113e0164037815902be320c64495d31909057e21e80170ef201bc2d785f7194e01dc2fb8a650c5a005c2fb812f080e327c3f984c882b310f400b877911b6229c03b8abd087a1de446d88a70f92235444f8a1c824b2ca458e801f164901be46a889f199a334c64c86171951016601f886902b201bc03b805902be273c21e80170ef2235444f95d315021de446a889f267e11ecae98629109e049466c82f90af2166c081833f179234a414a87bb0709016603b8017087a1de446a88dd0f96237c433815f044e17dc02c8aa90c5a005c09784070f6608b46d54059802e10f43bc88d511a6211c46e87cb11be219c0af82270bee22c4427889f215a11f42f8820900b2290c00b90ad0c5a1ecc5518aa50992161436c85e50f4213fc2038fcb246d0166111923d0c5a0754097843f00b2103c2068539080e1ecc0e58bc1045b4c6426441cb801a072c5ed42278bee372c2fb87111162227c8568be3155606ee0ea812f087e0164207840d06120adc91b930d2b21057e3d9843d002e1de4469888b108e057c5a08b4b169a2d145158629093208b4a65415f887a005c3bc88d502be01dc00b877911aa227c0dd8a372ba628ba0ddc62d002e1de4469888b108e235444f81bb0c2e2dec24c84c9040352a43a141bb8c5a18245b38499024613243a185b50b661b9420785df0c0608042fc415f913e2d7c5cd95d316dd01be304843d002e1de446d87c9114e235444f80770702057c4ae8aa1267e06ec0378a8e837718b43bc88d31116211c46d87c9114e2354458889f215a4cfc91e847d090201bc4d68d43179a17c424c81232996089c3a185b50b661b940dd86030afe562a0afc077087a005c3bc88d3108e236c3e488d5109e17dc104815f060e169c524818115b5169e00b877911b61f2445388d5113e4cfc0378aae860f10f400b877911aa17c42fb807711be219c46e87cb11b61f2445388b1113e0754097843f00b2103c20683071b9e237c43388db114e007c7328bee860f42b499f923d08fa088c03783070a730c2415b92372b2214e43ef4307978e0edc5fa415f887a1de4469884711aa213c10485f111be219c46e87cb11b61f2444f815f15c20c1c525415f83aa057c6048e651c55057e856933f044611ec0af8103001a49ec681415f870a057c5f8862b1bf90e0621e80170ef22354458838115d22d2c5a68b51043203321c0c43d002e1de446d838105b70e8c16d8a3c87471f2445386db003e55d457742db8c5a005c3bc88d31116211c5c0849909921d0c36c82da87031de446f886711b61f2457b830717490b6e20381938f521e820acc03f10d210f400b877911aa)))) (q (q (ReplayFast.packedGroup 6 0x227c52d8de92166040c43e42db9a761ec4692422d8ef6235431492d126262332113d4f923ed088631894ec843b281c2fa892e841310ec06586df0dba081620790ee839f20fc19c958e8067073cb1f821d039e08141048032843b073c01980170efe235444f91f708f64cfc42a4209a3ee1ec41c38158840b073c44141dd890e1c4a0e7c033263a544410480170eb608143bc88db0f92073c40d8053006607743d8931d0303162c4708601247606043eb851b0aae2f7a0eec033039e206c02981dc8413073c0f2881a840b073c40d80330492590c36894f10c6a08720eed31d1a5a1ec40ee41db8aae1f5a0e7c033002e40f446a889f039e47dc23d933f03b60e1c2b042018c3a15820e7c033039e536a0eec76d2672528c94741db8ac247dc243861c839f005c3ad81cf0ef1075eb2b84c71d11073e46a889f1dc64cfa0e6d033050d00fe1798270807b126427496ef0ce100ce01f8033002e00f2019c0332c7e00cc42a803310d210f400b877911aa227c99f81bb88f64a2c0acc9e724f9019e36d84910a361c6a02cc48d049212242f1905e8067005c01f8033007b21a4246884113120a0c7ff4033807e21a421e801700b200cc0e781d3028e1de446a889f267e11ec856803d116248f446d88a70376056425f88dd0f961674382928b0206019c0e685f11509019e0338a2a83a72d142fb8d28839f005c434803f00b200cc21e81cf03a61c140eb85f715521c1403341d780ce28da0e9c43d0ef2235444f933f08f642b401e88b1247a236c45381bb02b212fc46e87cb0b3a4a2c081820103a307442fb85f11549074651985ef145d073e12e877902da23520afc15f16f217cc5b34183961217c4627416d913e4cfc23d928b02bb015c0adc5f70be2369a02bc7eb16ed00ce019803f10d210f402b815d02b62b620aec869087a00fc019805700b2056c51d8fdb08f6167494581030305056e382801700cf048c7c04057802e1de446f886716fe35040eb85f5292a37b2019c0570eee005c434803f00b2019c01983d3087a1de446a883f020a0ea451b898514b904166298b7b261e2ada02bc777002e21a401f805900ce00cc1e9843d0ef2235441f889f267e225402b83a9019b28942fb8a5680af005c434843d0ef2235441f889f267e225402b8b090bea314202bc01710d210f43bc88d5113e4cfc23d862d007e236c3e488b1066a057462b8519188100ce21e877911ba1f2c2018241265a04fc0198057019a2d2c544812313960904201835906fe13ec7a98d5b02061ba40b6969902b503361208403097e10f43bc88d51162227c856933f247a11ec01e80cd150e1de446d88a70376056446e87cb11a6222c0828a95039b048c1c2815b039a074c8b2410582462d242d88b4724f6040c1c2815b03ba07448b240cd913e4cfc23d862d087a0dfc2cb859d0af21d4408e82f9252203340c98ce080af10f43bc88d5168a34f402b85f51a75015e44f933f08f618b41bf85971a8615e417c80cc80670904201843d0ef2236c4538159020a06ec02b896f265a04fc3bc88dd0f96048c25f84fb1ea6040c1c2815b03aa073c0ed80331246459202bc43d00ad0806091838502b6073c0ed9164837718b4372849b0ce1015e3bc88d5113e42b499f803d08f622c491e862d097e165c2ce928b0af21d44081811d05f23efc94883430682064c02b8a770be228a2082c43d0ef2041446a415f8bee17d46d441598c5a1b9c4fd41058482100c316889f087a13ec12e811d267e11ec2cb928b0af21d4417c9291032633dc2f88b3080cf019c1f393d914d2040c3bb83d3075249dc48d8a3a80cf09042d080590c4e0904201803f10d210f400b877911aa13ec08e8fdb08f6165c94585790ea20be494881930986341202cc03f10d210f400b877911a6211c46a883f113e056402c806712be1de446a889f116223743e588df10ce04144ac877911aa227c8568629267e00f423d8927097e1de446a85970b3a4a2c2bc8103119a0d0c1a08057147217c456240578ef223743e588d31116048c1c285b302b6076c22f8056820b2fc469f8b7d157237cc0ea90ad1cca06ea02cc43d0ef2234c3bb83d3020a016444b83a914bd04165be8c5500e22ae2033c869087a005c3bc88d5113e20fc469884702b2249c01f88dd0f96100c12089b302be2d3454589a91aae42b499f847b007a019c081810506f20cdc10240678246056c033884082bf005c434843d0ef2235444f883f11a6211c0ac89b3048200fc0af933f08f60804110415f97362b5c0af81d5076d08061208403113e10f4314933f08f602dc081811d0b2e15e40c982f914fa1fe459c41938482064a0bdc17b0ffd064e2cb88410ffe09f40bdc2a32709056600b8ba31abe38a46fd8adf02b24c3c0ea83e7070a064c0818237048e0c349e14059924e2b5c02c8c6c82cf314cae98c4082bf2b5c6f984611a2105666fd8adf08c23462097d62b097104966148c31003e30ca083c1a11cc900fe00b803f140101be46a883f11a64304a634059a912041c9ec403f90d20164037803f024a17dc6424125887a005c3bc88df10ce236c453963d0bee32445328c9f194e17d40ea801f0c5a328c21f8a1b09921ecc18286d12a2d00fe0378059049200fc434843d002e1de446d88a7164e2c640928b1b0da258a4b2185ef29e21d1c4268883163e) (ReplayFast.packedGroup 6 0xe6b6b875b0ef6235441f90b300720ce44698847109e1bac204855d1f0a0e24075820704661fb40874015829e005c01980c5020a044c07486090eb61dec46a88b1113e234c0a292d1247a00540b5847b067e165c2ce928b0b0e04940c181d302ce064e2fb85fa82cf1d6c3bd88df10ce236c3e48ae7121e3994aba830b041240da074c017028a03a2089c113029f535c00b875b0ef6235441f90b30206064a089c167006604143ad80c5002e1dec46a883f0c5253dc089847b0b2e167494587490b0e053c0c181ce83a7163c58941cf8eb61dec41887a9120216342f88bb083070ff401d839682cf005ca6d875b0ef6235441f94f7112a31120a7c75b0ef6235444f88d329ee05ac44b847b067e4a2c092cb010be2307a082c75b002e1dec46a883f0066041409281830eb6005c3bd88d5113e0514968801508f61674945814f2baa17340b341258eb6005c3bd88d5107e04940c1c1930206060a0c9d2770ac104963ad80170ef6235444f94f7112e11ec2ce928b029e5754ae9870a822742cc3459250820b1d6c00b877b11aa1d14a6d8c450c52073a074c0e9002a3112074d37f0bee37042e48daa818b08b40e98017006603a40c98113024a093c31881130eb6051400b877b11aa230408285cd0e92161c7ff95290f5e09e413e82751fae3f847508fb305ba0adc062424f806603a40898193002e0044092c75b0ef6235446d88c1114e04940e983390b9a093c2fb81051a6a34c42bc9346849f2d4400f8b4c822712349368597022626242c389908327064c116c2170065074636894f12c5258ac4c64193802e03a43ad877b11aa04143a685870b122644b214105907e166408281030bee42cc58141058b32040c8598c2681d303a4019811b0b3a01943ad847b002e04120b5c6290a6a19320a7d26702d659c2074c0170eb603a408192770b3a11ec082d2d111b103a63ad877b11aa20fc07490b325a22c0c23d85f1251630aa07fc86b04921d3cb21406d849e01b407f8faf0926209201dc35305460fd47678012806700cc01d810514de17442ec8cb7193247dc06387b108f6334c7ed8ccc820b00ec2be81050066175c01d931d1b89041601985d70ba200ec00b8d411bda053c67d8b7f030a17c46f1403b807604140b9ca650bee289a082c0330bb200ec08281730f625bc20b9c5d90ba22c74649848d251617c465741058066175c2ec85d1007605cc98e810482e71744b7a4105998e32c464b80c723ee56f4664403b806600ec0c9810508ca0742082c173091a04120c9c03b002e1d6c4b792d108f6041694581d0807700cc2e885d90bae04140c9931d006617442ec803b02cb214c5ab403b806600ec2e8810502ca005c3ad877b11be219c246859725161d347f5822700ae07542fb8e651b61089e5f585f115dd064e0c987b105c1064e549848d251605b61698b7882cb041401985d70bb2174416d931d1a4212349458d390be22d12082c105263a00cc2e8825d00661d6c00b877b11aa17440b641058066175c2e88105002e536c3ad8226820b2de42f8874525163772074d0b3185d00ee01d840302ca2b340b2931d01d21d6c01980170eee064c082822d156e1734452422d8eee4b4423d85f1251622442e68ab2832703a417985f7155203a401d84030eb6005c314822d25a2412419b833f08f6088c2f8803525160dcc0c98a7685e703a401d84030eb6005c51b8629045a4b448248337067e11ec111803505e628a20f2c26b1295059601d81e501d21d6c019801702ca160ca7d83aa845328d42e98a2c82cb102c968847b251608042fa8164840328d42e48a3081d308a401d8403159a00cc2ec807704524c7410085f7006617446d580e9002e00cc0a785d10076100c3ad8629045a4b44824833708f6088c2f8803525160dcc0c98cf684031d6c00b80e90ef6235444f8033029e08a42e8803b060e47dc23d8487267e0802183c403002e2dec598862925a241241a3847b044600d4179c19306e503a601985d900760bcc07488c085e700cc2ec8077002e1d6c01985d105e61dec46a889f0bee0c1c8fb847b267e34ba183c0330ba200ec3ad80171a7a08b419f801719b634f41a3862925a2412401a847b044641b40c9c05303250bce5a28227169508a601985d70bb2174401d8017045203a4170cd690bee2d6a114c75b05c2089ca6d40e9849e1234036403b806603a417940158eb61dec46a883f21665b5c01c88d3108e0ce472588b10c5248f496882290076233419e85f70be2118c3e080150b0221b42e6848285e703343ad80170ef6235444f8339223e040c932859d08f64cfc4b7926d02e704142fb8aa30b9a2a42082ca310b9a28b2074c0e9006617642e8875b002e1ddc3bd88d5107e04140b991f70f6221fa0b9c17311524c3c5ab41058eb6005c3bd88d5107e227c08291f724ca11ec081933f030742cca6b41058eb61dec46a883f020a4b4423d859d2516040c859818281d300cc3ad80170ef6235441f830705e500ee01c877b11aa22c4314923d25a208a446680e908c6470c01d417b8ffe1d440bd82a304ae51b437c414f8eb61dec4698847067e10241c4814f24910c1e2eb85d90ba20c1c61d84571aed0c1e3d8926d29e6296a179c5d70eb61dec46a883f113e0bcc2c192650b2e040c23d90b3267e3192179c5d70ba21d6c3bd88d5107e)) (q (ReplayFast.packedGroup 6 0x3a72179ce9109c6402a017cea11f023ea478a8f9d029a00ba169d6db06850a3e7be8f771cc108fe19e823f09ae1364750423f9d36137c81240d78786035a0a4c1491cc5016e800805b117d03b63a885870df60de206bc3c507fe03b4170832d01ae03be3d5845c81db0ffc076838b01da0ffc077833102420a3cb73908b20da503c148834904d601dcb05831b065a08fc45b428f87fe0cc411b828f024203b41e2825d08ce4cecb548232852f0bcc7ff428f805a0924076833106360cb41ff823702420974233802700ee4b7414b823facf60e1a119c28f061212cc18a87b7074503be120867e81db0ffc076823301de422c1bd8f23047e28241a086d6847f08fc077c23305a64cec197828f07b608dc3db83ff01de0c52169c33104660b4c32c8f2285a703b4ae18233878a0ffc119908b06f60d2408e825d07521ed41c08467141201dc45b872d05a611721d4c3ff0466422c1a4837b023a09741c08467141201dc2b688b6870308cc11f430d916e01da119c23324a60f14198830d016641e4888824900ee0ffc11b824704ba119c1c043319336165a186c2330eca0cc2169d079222108ce1e282d3046602cc124856d000a0c3475080772b9e405a169c0530eca3722059c2d3016503b61e280ec874707e4229430d80ee0b4c186425d904a0972169ca9305a50e2e3da92868713142405f43878ae2151442e86c887033fcc7fc8e8486ff0bf4155435388a21b121a1d07306f50d061978290867b403480484e51d1d0cc61df8908863b07d4414430da01a3a84afd84d91f8640920fcc0af017207e2163c2c72ad90c26147831508a90c1e18e845485f34f4474c42f3a78e3a22170d2d900fa04741bd42dd8f6e183214bc9ff052d0b6e3e18478849f125c1278fed1d050b4e16985d50b8e2afa169cad50b9e37c204fc56d013d0ade317902b1fc21c5c81242979d123fec2668ff684fb1d3c31d863d04bb1bec1ba425382463342127c785098239fa11fd5db211508ce1e38892845b21344109344844f369c2f88b66841327b46dc85ed1b85081e4bb8b6e840b044c0edc1cb03a717d42f88db483a3076c00f8da8839f17642e68ab6837706ec2fb968a83772bb42f88bdc824b06ec2fb8124837733b42f88b2e83271d6406085f10fd5060e4b0876f11e64aa43e885490a221f9c013818883031dbc95440338da600ca0bdc76f0071053e13688f480670c941368a0505b1005600a80332c7d02de11182c28067053c00a8033016e0564945848d02cf111447e414f829e005442a415f86021e720a7c0b7002a005c0a7875503d1053e0dd92d081ff2c842f88cba818b088c20e40b79106005605b80150066019448e40b78eb6005c3bd88d5107e00541f390b3020649dc48e403d82064f9a00ac015263a005401984710eb6005c3bd88d5107e00542c187d3188900e63d3879e802b00e40198015007a046c93b926d00db239c2e6815c807b00543ad8033002e046caee803c8073005406280330072005c3ad811b0b3a11ec96885990af20194a66803d00da02dc1fd80ff0eb61dec46a8f8505f21aac81040ff81fe17dc2f88cec81ff03fc092c5ef166502de2ce84fb0cb246aa01ec0650ac100e600a803d07f600cc06280170072046c03680b704a60dac0498f351e0e069407f96e30be61bac57940ff965e1bac57640b7818a00cc3ad80170ef6005401c811b00da00f493688e11f5e0fec46d87c9016e124c41280ff0302162c33286310ed622bc14b40b78f1e4ef201ec033002a00e408d803d047e094c0cd403d9f5e02dc24988228073005c06280150066046c01c8677007a42d41c5403d8dd642ac60240398eb61dec46a862929ee00e423d83fb24f6166c67f857905f100e63ad94f72b3211ec11180b6802b00f401c8015024a053c2fb8b090b9a2c120a7cc410b9a30d2092c48d020b4a2c087403d802e00cc062801500720414304875b0ef6235441f90b302065b5c111833911be219c0a292770b3201bc93685791f7e20c447381250b9a089c73281a100790496936927711ce173400889b2820b1d6c3bd88d5107e42cc0819277022649b408241138bee17bc2f98b84820b04142e985cd1b5104166b285c91ad103a62e985cd1bd500f63ad877b11a6211c19c8e4b11be219c46d87c911aa20ac93c8e652aea0c2c81b80cb0dbe1b7410287c6807300540628017007200f407481050f521eb4087c19313d10416246928b0b2e1d24b0a81ce81d300540e88032807b311401cc0150c8a1d6c06280170ef6237c43388d3108e2354427883f0066051419c96d72166088c081803d0c1249dc2cc926d0b3a124c037883111ce00e42fb85f103421ee46768e6502f62f7201cc7492dae088c19c875b0ef6234c42388db0f9200e40748b2f02f61ea42c68aec81d317bc2a98b33206e05ec578406f8b321d34b21403d8eb6031400b877b11aa20fc8598103002a00cc0a2803d0b1649b4470815f0eb6005c3bd88d5107e42cc0818faf11be219c46d88a7109e007c300876b01d217d42fb85f10f7233bc0378db481d31d6c00b877b11aa20fc85981031f5e191401c80e916d62cd42f7806f170903a67d785f30bda2cbc5b4806f8b0a49ec9f68493030e204a01ec75b002e1dec00a96d7044659d4ab388e10c021e9c316806f08f6057c3ad877b11b6229c316887b0079) (q (ReplayFast.packedGroup 6 0x3b600383b9002a03940a480ed03531b2c37a81ff0e8e141c361814d8d961e9c37a80ab0e5e582c014905281db1b2c3d3879106da49da072c007077200541e4814d01ca4c740b681a907f60d1c076854f09f60e2c154813305ba06c603b847b039e17342ec8fdb157106a60b6931d002a037c14e856082db061447e40e58772001c1e4814d002a052407280df002a05b493281978b060d8c08a811d035103961e480e5251649dc2a1854f08f60db4205848f02ff3f6c49c8924829b0ee40038015029a05241e4817f01d61dac31c88af06c649da075c0150a865384a6d843d0efa177435388df10ce234c42388d5109e162c44181b1258615740cb80ea83635b8c0ef417f802a037ca6d81b102fe34b20d8c7570411053600382e5079206141dc8007002a0b9407681b10ac103b61a383fb0ed618e41df814d01da1d4a0d8c0070bb60ee498e843d05ca0fec8d587a9000e00541a383fb037620c49cf840703610b961dc82c1800e4c7447e85610f52005404a829d887a176c0bfc1bb106204940bf815882db102c21e88fb0d3a05b43bd41a988a252120b6c8df10ce234c42388db0f9234b467f81a90bea17c40b68ac108c232ea0d4c179035217b457895ad171906a60b68b2108c228d20bfc409273d03ae3ad92c3067e3e14204855d2cd64be49cf81a901d605fc400829c83bf2efc677956114e506c62bb83ee82930fec3ee8148829709fc0554149868e05241fd83ab080e0fc49e180f102961fbc836824704460fbc15482930786536c857858b0d3a03c40818347000e13cc89d82c11106254c297838503be36a20a4c58b068e0fec1d5840707e20fbc15483c30792528c00381fb052606c4006828329b61a740a482c083630f0c1e4834701e2536c34e82c103be047427981b10fde10f43bd88db11be1f2443382e515e62e4c5b590370a463f6a172c1d50bee39945ef41df8bea17cc2eb81df0efe237c4338e6515d90b0617283c50eb60c2c3bd88d511b6237c41587c910ce0b04ad68e65034628d21d5c3c7078642bc1d543c787920f0c1d5c3ab0b16536c441869d26ba1d6c924939f03aa2bca1d5c3ab05ca1d6c1e2939f0e4d0f1652385f514450f0e00394e0877f09d4b5943b795ba334468b88891bf10ec637986392ad1004e84b83a300250ea622888ae87170fd41c58012874702e4156838a850b0a142f0438b87de07141fa4387a9c2220c3e78cfe870353844418f8519fd053631c814c86bf4a148d986c286871b3cb6e414d84ce0d7a0a4c14d0292395a0d8c6fb03610d0612685e486634b7c7e1872e865b2bf42f88c0286370924b21874f06ed0c3642c837685e74b64140856b0e71011602287e3298a01f2170c7e30c350b7608e883685b71e3408d907304d502d605a8376851b03943e14287903a1662126d4cd049a144a13ecf2706ed01e601f887900f20b82135d6570c45097631f8040811b023416841cda3320732119c6f3004500fe148803f051907763a38040838f04ec34441618d3a15a20a9c7ff11e104ce0ee86fa82631a7447d4111802a2b2a072d4b30d6101e6057827080831b2c26586c2800f1eac0728007046e04ca016c7070f41001e020802d07860ffc00382dd14261eac1bd908d0e961d3c1a4930510761a0c18384270852066445a8620808300a409940078082054c0e3800700f61eac1ff811100f20904ac040798f560ffc09883212b0101061e1816107fe1dac0208241038e09240038079121224420b0c3c3008208dc12383ff04ba0f0c00383ff00821eac0e38079260a109c4cd848704660dd493d874f04fa09ac0b0879b12121c3a135c32d1076129c135427d895209ae16d84f68467009c1e183ff048e092412082370f560da427989092b0101e63d58079050205844198454838f01041ff83c3048e071c11b800704ba121c94141e58a1a1ac20e3c3c307fe010411b8247000e09744cd84870c7e1d4c1b4859a82a7001c03d83c32696242209dc50d0bc904de5ba85f11b7d04ce00383e3066104c61e182908243375c2fb8ba681df12ac31c92bc81b32e9c2f88e1481af2eb42f88e1a80830f0c845800712e6576a003c3c300820f14003828107fe0b4c0774041800e0ffc1bd907301de001c1ff837b008203641e2807c800f04849e780d70eea0f0c1a281310762083c003813304da47dc08a92c108d64dd2098c0d7279e1dd41a281370b0647dc1098858824304843db838301ad048699d81310786035c1ff8583024208dc12392b304b9048606b858302620f0c1ff908b0242165a098c15302760c6c098856d0786071c124830c838f422c146834904e1054e1e180d707fe054c258827d29da0d2c1a4868882a70ffc06b83c304fa53b43b8894a82770f0c06b83ff078a04ec1bd823702a608ca0b0d07901dd054e1ff837b048e0dd441284b106961d2c1e293050b964b0209dc3c5078604ec1a48369050e054c18a83a304e1054e09d811d104a1d2c06b858313b904ee08a811d078a0f0c06b83ff06e6234411b823282630cbc0984121824209aa098c3c526760ffc3da83c308aa11740e080d70eda04ec0a98121026207941ba41318eda160c08a85bb038e04c20a9d1f701ad04ee0b0964d027505362a58153029a3c8211fc2f3047e139c26d84e11d190cf65d085f11c250c2631c94ec85e708fc17984dd09aa) (ReplayFast.packedGroup 6 0x41ca043c8b9292a01dc25d88b70e56021a07ec06f012603f4006814b07f60d1c0069099046e0e8c123927703161ffc478826e826b594c08bc8b90b221f9c2f28177241503f602783cb00de0ee404987a7000e0f2407e8a3f0bea2b540dc81cd022103f602783cb1b9201bc04983c9077203f409f80fb292a14fa07ec06f000e024c3d381b9039a176c2a7806f012606e41dc83c90796013c00384fb0f4e02443c78155292a0abc03b8331022e04d407e8ba70d2a2e8207ed49500ee1e9c0ea817d0b361d2407e8195098a3b6a0bec2e12756063c0ca84d31c7504d6048825c822f4f8408b406f812601bc1b6953680df09240378092822f1e9c0ee40938796013c049836d022e065c02783cb012604541b78007079220d409a878b00ca372208bc3cb009e045c6e4415384a637e208bc007079205b41dc809306da1ea41b7940f023a058c1b1809107920f2c027800701b20e2c154815300c903663f0832d01ae045c19e869101b1045e0be8acb06160564092811704b908665958b8308c22cfa0e6d27b0d0a0862049c0930399045e14987ce81a7045c3488d1b1ac2389c6ff8cd711122b8a049c5990e9207a2048c04901a621cc0488093051602bc00d827082fb2f3c5a98d371aa2338c0be80891dc109760ac81bb04ba048c76b8f5505763d8a043c8b922c2483404387e70659021e12f82af010d09766d985ef1bcd093698e8dc884372f3c5a98c8f1ac634dc6a28d510112048c2808ed2832f1b5c0cb4219849a1ac2104d04d21c21e720eec21b03821e7a08bc1171ab9073e20186cf032d07361e581c9809e37220e3c8fd1b910716155909d0e121e8a0cbd1ab1b91045e1db8e2281fb06340e2879e80a702240ea8ec8809f013c201824100a60dcc3a8800701fa005408b81a701be22ec4c085e6822f045c0038197009e014c35e80fd002a1b3c12084030646468c16b8293060a0dcc1a583490ea241b40e38386822f014c027800701fa0054367840304820b640e6834280a7013c00380fd002a09040298117008f29040238190832f013c00380fd002a1b3c20191aa822f014c1e4804f000e03f400a86cf0806090408e8197011a0a948d5811702662a4a0c0c7930f2a1b0c0e48388822f013c07e8007002a014c36784032356090408e808d054a1bec0f282930701014e0278241080613ea027c053022e013c4c9878f20bd013e08b834500a61dbc12483b924c2013c08a8595109a1d4a0a6cee91e02391c77a8ed51f123c2208bc0530492001c075d40f002903960e287a080cb0e7405d85b6805b00b4287405380a64d2c072806500a644b403280e501d60d14029876f022e13bc38e93450b06053411b864308d61c4a0a6c3450b2e11ac321826510de0a2208bc06501ca0d140758117027609943b786b700a205340248273053a3f640dd414d81d60394032834524c2045c0a4c13b04ca1dbc16e411780ca03940758345023649843b78237022e0b0209dc76f072a428426840eb80a61b2c032834501ca44b43b789b50dea1e9c0b4843301d608dc123872f0276164c9d5928706e221d2075c14d00a501960298007002a1b2c03283fb24d20522032c007002a014c0c08247046e03ac3ff806525ea09720c0c053000e00540a6c6cb0dea039483686bb06ee047408a835308a21b0c0a680eb800e1f52032c6cb0f4e1bd403281ff0e6a1d1cb05850680cb07fc82981dc80a70394032834500a603aa0bfc46903cd03ae134806501ca0d143b780eb02fe08dc123829912622164389417f80ca0d140758583263a0394134805124c247b4836811d022a14c42cb847b02fe09ec44e889b19fe08247048831043206ea075c0e500ca0d143b7826901d601440c082e5046e091c477876f2142190c2368473039e57fa172c26900ca03941a2876f24c20454aff826505bb045408e802b08d60b720c0c26900ca03940c08237048e0a661a2817f0ffe5a02143d27703ca1bea134c0e502360a1a0efc76f086209a41d641cf84ee0be427c80768277114401593650d861b1c38482aa81d701941a280e501d6014e3b9826d00a618e43a996b502362072075c065068a039407583fb20da4f0c857813b053103ae032876f00a20d1407581df044608dc123829d039d0b0640e88750ea64284186429d8b0a22bc23b85e483bf03ac0728065068a498408a811b03be47b4003878d0ede014441885db037616343bf41df8ede150c45786b1072a099423b40eb80ca014407581810446091c11b876f068a073e3ff87530c4a39dc2b041b18eb21d5c6f940eb8302091c11180650ede01441a288af01d6189473b94da83030194072834524c2047408a811b02ff1dbc22887532d6a09943ff413b8ede56a4a90842b0fde270a076c6270ce503ae075860f12c2060421892350fa103ae3b7834512c206042cf87d10dda489c11b962280cb0394075906d048e08dc9e1834700ca03b4857931d022a04cc16e84f3036103b6075834701ca41b411b824727861ddc08a813309e616fa075c2c100c900c63b587030c721a1c825803080cb081400380150292150c0328007002a03b4075840b251611ec0bf40ed8b0a04ec3b58639115e0d243ec40eb800e00540a480ea81cb001c1dc801501ca03b40dcc6cb0f4e1bd400387db0372008c1fd836d03fe1d243a3859b0a0e1b0c8e3960b1cdd))))) (q (q (q (ReplayFast.packedGroup 6 0x3322075caf30bee2f7a04bc1ed0639013e05481e68027101c8e8400981d61da407580092aca1b44ab387b5065e0554b3a94f104e2004c1e6828880130024209804f012e044c09a85d311c104d62ff8db4812f03ac3d58413000e04cc04b8153029249da027c0eb0f56002420987ad263a013c03ec2270b9a239a027d31d0bee17bc5ac85cd16ed0026004858b001204cc03e877f01d61eaca07813311b6229c3e4813516e2072c04b804f16de054c0e88b54826b236c3e488a701d61eaca07813303a6025c02781532a2217d447081d11b8501f607587ab0012503c099807d012e013c0a9843d0ef2235446d87c90269013e3d580970b0a013a09ac8b12a22019e033852e812f1614318876b0bce22bc1f4821e809f1234331865f0bce49ec3c7874f0e8e18dc027953f055a1a9203ec1130013025c209940f01d6002403e883080134c7404b841301d61edca07800702664f5c3b5956b1432141410489bb2656171494b82790efe002446a883f0269025e209809682bf0f9c5b88ca9261e2ab204bc4f1263a503c075807d087a008203ec0590f6e161404b81670bce0624358804f004a00640138513293a15240588e690f4201f4221844708960c1a010c8e7004209841039559044d00862fb85ef00422e2436d8b8a82a71eac22d852c82a31b046bf85d1153d052e15381b48097290402581908293040c21e90310ef6235441f90b30292174c442414998a2173461d413b872e49da09bc1592166043a032c6cd0f5246ac3d68405071a0aa44c68064826b2ecc57d8bbb261e293a099d40f002d04b6365823282573b9c92c82ab017a4dc208ec84d0dd9045e0e282b0822b1c0c77341118c720c9a07ececf031503be3848707017d03963d584272ca903663ad833f25ed035e19480d68147028c20d40d79cd207d438f40d3895203ba049c2010bae024a051c5d70b9229d2049c5d116f102465fb80891b65023604685d70b922912046ca470ba22fb2027c7ab009e4a3203cc503002d01663d5804f817202ec21488ac800f561400340458f520252003c04f1b9213c4003403f9fee3fbc0eb82e680270114145400d9ba217cc7114007ab0a013c6e4800d002642bc04680070309004e009800d009e419c6e44013a63a085c009403b8d8e1b0c38492da8027003483381c90026024c00381348027004c006803a802701643d48093001a01e4a4a80770122004c1a2876f0276077c4b091f303c200fc13b8647116d00fe1328345023a47b43c7803f267a01f201fc0bf0ad61bec235824e802701640038079292a01dc027800d20ce024c56585db067a04dc23f803f0446004c44e88470bee086201fc079001a024402c94950f52028c3a88367007e0b4c13540a3800e013c0488059001a419c04980790d722b2ca4a832d0bb645841b980a305b6419c09b833d127a525403b87a903ba052a051d4950e9200fcb2b9073289900fea4a8597238e00fa048c05900f25254006809301ae3c9c0698059001a419c03c87a90b3a00341ba878f05e6013c56593ab027e028a03cc00d0122090420192910d7a1d441a4811d11e201e2048c09300b2003402780070dae02448d5837106ce05248339161127a036206bc34524c21dbc11b824705810166124800d00b20c6cb219629022a213202cc00d000e01643d4806481a7003413e40b5871a11a48e9409381260d2414380b501260d241b48367023a00340998079868a0d2403c40b581260d243a7874b0ea2003435e81c5016a0d942b940b586f61e3c3b386c5016a1c1c9b84093811a013c0488115023a0ea43b181c6812349dc046c00d20ce013c043c1370bee04b2037c9bd0d8d00ee833804f1731003602783cb1b924c7400640138ca64b343138e34801b013c1e58dc9001a004c1e48007030a1ea420187910d9e4ecc1e48007022e39a43588685051900361e5804f1b920ee43d4800d06c6004c20182410792001c8d5806f00760e2c1cd813305920394048406f800e0f24009806f010e0234b29409184d60a2a046c7a904be22e438788c6810f0ee40068163002601bc201824107920f2c0278007281e011c06b87e10f7e034c0438007079207ec3678363080609041dc8035022a023422882a520660a843ff86fb0ea604ac0c0964e810f01dc2b680b3205a4092006c013001a01be1dc82bc801b0f2c0098241001a013c1dc840306f20d243a5800700de37243d482fb050a021c14583170f3e10d405d8174810f09c418a815e80df0f2c009804f039d004e009804f0796001c1e4816d1b91014e829872e8027001c1e480fd06de0db41b1808707720e2c81980e502c6013c1e5806f012602443ee801300a6499c6e440538052145403b84b9238e014c5288ab115c62b7451f80890d2a11fc78540538436014c6e88b751bae32b40ea86951e95014e029847f02222e9c1cf8b82822307547d28ee51e8a380c0448bbc80a72e84607815300a503961c588b903c60fc440582590515021e07e836d009e0f2c04983c9000e021c3d385850f221f746e487a7022e179ca26928d0e460392043c007009e0ee41e583c900de03f40498dc906da0dbc0d48111026e0cb419e85db02c61e9c04891ab010e499c03b826b029711fc0a58b2b17562e9c5c18b3f171e1d7c3148695067e15ec873414b83aa02247648e3d02a23ba2043c087292a) (ReplayFast.packedGroup 6 0x1a4c9a5852e81131d6c35396ab0ef62bcc46a88d3125a213c4238b352cd60e641d2407180e213c4003804f002a00243bb8089211206fc3bd88d511a620fc04696ab083a025c7ed8ca729ca081a04bc83f08f6192449090c1119a0ce45db804718f10236624810f0ffa3f6a044c00907ae001c0278015001217dc2f781bf0ef6235444f883f011211ec7ed86551712205402388fc81131674945813680f703240734071809e005403886930d4201ec9a580238d96008c6b6407b8d42013c00a800900f604b403b407b8f6655243508693135d01c6027801500e224b4003807a80471bd4011407b809e00543ed810f2d5606ea038c04f002a001c03887db01be043c0928399040d01c602780150f6600240388325066a01dc23f80730fb617dc2f784ae80e71b2c98a4071809e0054365800712e9017e1a688ae809f013c004805f29b5019e07e801680bf4cec04b80e50f56017c200832100e2025c02f934b00ce013c0048a0f00ee286403981310012013c0338097141e01dc02f81cd00e6024c051833b0bea5a94a9e83d080e70c84072876b289612b404480df2ae20acc1678285019d017e04b800900be01cc03b86a100ce002404b805f00e601dc2e980ea80e70f343b587ab00f606bc45a80730132087a039c07b079a1eac14d85b90b81017e004804f00ce025c9a58a0f00ee017c34e80a680bf019c04b804f039a0024507807700be01cc2eb85c92a86512c0468093015a2a8a04bc1090a2e025c00b86cf0371025e027806702120c840e98517012e04d40868156826b10043d5841f229611640fc90790e1e55f2086c10d0bae04d42a19542826b24e41cc80a2821b04d463e911f020607447ed847b073249bc0514109809e073c0278157038e03ae0ab804f00e75aac07540678396019c980801680cf072c19084010f5601cc072806700e30f340f785fd08ba10a415c816a80cf055c0e580670a2e001c02780710efe235444f883f0bea220c0da85292602040c0af95d724f501ce03381cb0a2e013c0ab877f11aa234c41f80710bea220c5b786271fb65aeca6340718be6019e0e583210a2e1eac027800900ce19940ab807316d6328c3ad852900e21de408681092d4a235446983cd0a6e17f444f884f108e0c0c03b840708fa556c677831323a101ce0e581570a2e013c2fb888302261d6c294930102062e54039927a80cf072c20085170f56013c0ab81d5012e019c5538b6b02a6328a04bc3cd012d019e3bf88d511b622c43e4806700c654420eac1cb03a7145c36981b883a32e4c08596a48397013c0e581cf802e1a7407e858a839b001c62241cb809e055c0e38157009e1dfc46a82f701d5071e2f981c6814f031c47d40978642100404b94a705220a240539199059e40cc20c94308393001c6268c4902df1b2c1ee403d8352227c0b785f5036a00f4576416f913e2f7c6da803d82de00f49dc41c7838e5aac5ef41c78bea0586b558aec82af001c0278c44812f100419086cf294d013e99d804e81130a24148919902ad013e0039297012e002402781c70112535c175856112162152091c5d100e102260e3801726861a8403b805f0e0a035c349869d0eee42240bc86ef02c20e8460985d10246022476a41c78eee20242b341c5800e043a027c4f1009d05ae40683ea815b08ac0448eec809f02b416a80070f6e00249a1804f037e05ac08741bfa63a10f20b5c77b11aa234c44f856102b2247419c816a83730c842009445085e0b42056c007001206fc0e281b90f6e187c30d8f2d03da157c41985c10f420a2418080ac83734c7403b85cd0bb24a5c0dc41c59ffe06fe0048097037e59e422681ed03ea46ac07786d6837f1edc3d084470c3d06e652c8a4514ce2adc89e8ab8812f06e43db80970c3d06e619787b70e6615ac2b188330f4106d608981ca835317b42ff418f800e5a7a0c4c35505c504de0818136830b16442f3404f8e4a013a07ec7ab0cf202ac37a86cb063e0ccc397885d0852437a025c70303f9011e1538a410096011c00c801d24f605b43a780fd24b505b602a86e30a1d013e2c28685009e0d040b64177940617cc4e941678aca233a08ec0db0add0086b75936480130024010948b0ee618c4136956b137657ac0bb407d8b0a4a2c1a7897a80db0d3446283f080cb142c358402183120084036806515261234945807c80cb019408e817500f90476036818e80fb0624010806d082601f2036c02100ca06240048183082601b2010c0650266059c3bf8021023a05d40c2411d804204cc0b3877f00ca002408e8185830a076a08ec42b069a1dbc2c288af2a6654940c39497023a1e2c2498662832705d40ed418f80121dbc102834d031d008600480650306059c0c48413032600820b3c167000e00240c882df080a54da0cbcdad0b92370a0cac7530d5a16620c8c7a72931063e2c291352a660474249928a80cb00243b78167000e06fc3198493091a122c4108753115e1ffc05a82a503fe0194102418ba6ae51820c4c17f0011061646a88b111b61f24a88806780ce162a0c0d473120d05fe003925702c505f602581be814b070c052410184da04020bbc493091608b20bac6b124ee05fc945416d809e49ea010c0211061059e99d800882c74994275858312d6047a03ec11300f90556aca8bf882a7042c29441498dea3b9a09ac7570eb6)) (q (ReplayFast.packedGroup 6 0x5ec36887b30c36159425080a125b203fc0f6844f0e624cec06a890881ff028412280ff000e101207fc0a10f66186c250856303921b44a89825f038e21c41fb875101fd05ee3c080a106d611340e7817b07a5073e0e487b30c360ebc2268781039206161e08171802a021a050c6d10f6649fc00380a1039e07ac0f887b310525a82050c1c9075e073c0b881eb014105c60e48009010e158c0b88184839f51ac0e786d10f661ca43fa865c839f1ecc0e781d12aca4a043f1829083a31ecc2269316839f1ecc4db81f70382479c3a396428393072405541cb9562598c51f41c983921b443d9940f022249a41658ee70dee1ca4405862283934964394946a82271b2c0898ee6838f08440d5c2ad2a8250ca072c0e5035506fe122817c837318cc02a823d04a25b84286802a836b005c96841af8cb24a2a0d5c6310d9a045496d865c8353088c01e41978e9a195c2cd40c998e603220cac7ab2831064e11c8068825706ac095418ba5020a04b21418380a2008a07ac11f01ea165a0b5c2bf261620b201bc16b0c2a184401b416ba81a184c464413f844604ca058c4bf0162573c25c8fc3004e04fc14740c9819231c20b3c01b2d19058692c906127f1057e366934c82af04e4b6b4153848a002209cc223001104de0048076826b0e3c1e9413184a208f40154113a5ba1cc2088d0df28ba14442a4885a80a71e9c0298678814f029c2ce40538d961afc029408b8faa19e4365808b000e414c014801d28ba095401e410d8dda4dc2084c703022102c625d84b90162156206bc0d709710416891836081ff424c2cc4019804a006412a40eb8b2e122c1cb40e98e9a51043ff4069931a1ffc03440a18f7a028204bc7a7012d039e2c2928b0a76122c410819481b316143668633115e07942d2882081af02a420a40cf8ede05a436588cb0115032663b869118e903163b9826d084502b61a6842b2485029e0268254812717d42f685c916ed0236074887681171e9c47240758ffe1272032cef70cde3c3a022d6d70089013e31384c8808b03fc2fa85ed163d008e3228007007a088c3bb804f00ca008c0228015012a1a7435088832912022c6ed8dc700ee17240538db1077e01d2045c04f008a019401180950d26220c9a5803d0446522400a852b032d01160118065009e00f4111877701161a7435080671bb6371c6558b7300ee1d6c19c896529122abc2e483cd00ea36c2011c04f007a1ddc0458017004601146ed40238d421a4c00b80730045022e04a8065988a019400a804f01161a7434986a1189a31240968c348117013c60a875b007a088c3bd88d5113e023432a4065988a013c045866500ca005c34e81c880cb013c60a875b007a088c0328c4d25a6023623d810480cb022c027803d0446019446a889f215a05bc1f3408b809e0232032cc150eb61de40328681186901962e6931d1881013e01e8223015a10dc00a804f083a1a743508065011617dc089858b11c2220c7d583b1291208444748092811700f4111913b0a5d019601e8223015a013c20e86a122760194278841d0d3a44ec0454065886e005401e8073086e0054365803d0bee17bc5af8b8922de01942b287b3050221bc09c8410809f17dc02740738f6601cc0b384ed0de618e413995d8815b17dc05640c38d960cbc8b740ad815a1a7434986a101862d449a58b4c8187019c2c5806700ee035c0bc40ad809e0256062803c809f311401e8223227613c4588403d801200f4a6d80070e4200f400485610b0a013c0618c4716da005465280ad1b56048c3ed8599012a040c9ee40ad801200f42b080c3188e1ddc3c4838323ee13ac90780ad0f6611a424a80c72111030e003803d0012536c39085f7019102563d480150eee025400296d10186295430d80ef100a1e8417f82f5031d0326004804f007a0054587856109e21f6c0bc94e3015b00f400493dd10a901ee3d489610ede03bc3cd406d8b0a0d3c474403d800e01ec01e8051019203641a680e72d56033c03681a92a2217d42158bdf1b6a1be49c094dd0b0a061c14982a30b161ba44f0853b09e501b61a6805116e202b43b7842b07fa1be414981b529ba22bc2c586e913c213d4136806d0316483a067c03d00a201ec06480e72d56036402380ce81cf032462240d980f6032401e8193188a16a41cc96bd13c1033eb3980ac81931c8401e40ad82c22c1a051c76f0e2902663d980978ede1fea044d243218a452a03dc00700f600f4215876f069a01442f985f701121c8462281132a225aac2c28af307fa1be4a6e82930b161ba45c9826d29724a9c036920f0c0e5182044c03d0ede014402381e9188a5aac579407b807a01ec04b876f0bde022404c817502250266028818301825b0448e409780f605d4087407b807a01ec3b7808907321c84b5e852e811307a42d4407b988a23f408740718c721a3a01ec0710112238c03d804f00e2001c00a86a7188a5aac44194e1083a1d6c3bd88d511a6213c01e8097108e011c7ed809880f701c404488e3009e01c40038015188a17cc2fb888329c21074b558af30eb608bc02393db0b52102492487c700f60362044c0710112028c349934b13c1028e03888830eb6013ca708007188a022400a86a7083a5aac3bd88d511a6213c04b803d108e3f6c4968099874e16a2044c04f002a01c40038c450be617dc44194e10112) (q (ReplayFast.packedGroup 6 0xf647ad815303fe04fc00b805100f205bc82d9059011e249c81c8126827f05d41ec80e102a607fc7ad808500fe020c88c8eff093e3c4a072c0e1016e04fc0ee80230082039410f41b380fe020c0f740e581c202dc09f877b0d2e249c00880e4835705ec3bd413f81c205d43ad813f267605760038954827f03843ab89270eb605d409f81fb143225c209fc0e10eae249c05b8175027e01440ae877f0f125a9c02b413f81c21d6c02080fd92fe17bc4bc4041808205d4aaf80e102ea07ec01180b701fa278c82082e912064a5c4fe40fd81fa05d402081fb001e03840048223027e1b3400b96d7110504fe1fc888081fb001c4894041800e0104061c00f188901963e6895a808303840fd8023008201944ca4041808207ec070815301861d6c0728999284604fc42840e5816e05d4070877b002e1a5c0728926818703840408083037a25c2032d4e302b901060fd817501861b443da804101c201fc041815307b253c403280fd0356500477f40fd81fa05d2032cf5b07b203840a986d1002e04cc03c863302de40e41af808f124e019409340c381c205d40118041016e01dc4c3875b0366005c34d86cb07ba249a020c175267602dc0ba80e1004601044c3875b0366005c061816f13fa269c827890283671dec070404181c210e436880a1001252b40a983d91eb608e40a180270366005c03c863302de39042528041207201920d9c08500fe020c78986a91dfd02de0ba81b3016e07dc4e685f7124508ce0708023130e52d44b4422fa84e25a210fc9f30bde273210dc171142902de00380b711aa20fc99d8e4101c225b410f898a816f235410d89990f6a1b4483d80e1001224dc415807f010602da10dc00711aa213ca118a170142086a113c62d0d69086e46a884f284631120d9c17503f606ca104c84f0102020c1138955097a255a0d9c8d5041206cc0708023043628449a1822d93fa17cc4e64227909e508c41f80e112e2087e09c94b4843703840a98208836722c404195530656249c36c81b28413038401188d51162213c04080830412554c19589270db2086c4c3894d100e1eac3b594191329086e07080090446001c458832b0db2020caa98927109e086449987ab0ed6508c3ce841f126d0866415821780fe020c161420981c2008c104894d283a24d400488d5107e088c10b894504321edc2f689488433498ca5a8932842f25042f9800f1291082646a882b010601fc16182078446080601e80e083ff002407041fba67605d20fcc3e72846265a0fbc17101c107d6070807f010604e416141bd837a00220f8c02301c105d60ba891883df4694a5a41bd844642da0bac5f7134103863c081750f0203820ccc07f010606620dac5ef128906664e895a31cc905d600789f90bde276a0aed25d28450196493807f010601940ae8eef1de25cfc3338ef880cb249c093807f01063bfcb9f806482bb01fc334866b1e221afc33d4127810a01fc7868ef281c3282c2f989da818f022c00a405580460144b5581cc808f00545cc400d801a150c0ae400d8eda160c0638047042600349478811241d003606382a7001a049c2c185990b2e0e2c05a94f50e9e11a402a40c7818e1e94093800d27660c42063c76d001a05fc12680150f560574a9c852c801b031c98e800d024e14f2006c17f001a008c0de8dc8801b06f48fb848d000e05fc2c1800d01c205d42f983191c42331c70e818186721a5c8a2911e82eb4224652914527b900a601486cf0c820a94037415da63a0812037c06f0d89056e45b95cf047d02c624c85cf01623de449e8f368237398474f85ad1d29035606a877e81cf01dc2e981ee81272b6c2e88df680af039c049801700ae1d643bd88d5113e04160cc891c80af024c0ad809300ad039e049815d0126173447389a50ac1024e00780e70ba61724049817502c9039e10280170eee49dc945810308f605d40598181023631149ee9031288607bc00480e704461d540824175a51611ec2c29277090e12340ba9511007a5284a6d84a30eaa06d20f7d4ff00ed07ae1fc8455058e0fcc34f41e98f9a00520f1c3e7002e42b20f0c00707a5077e39e81dd80a21dea0edc75b027f429446b94b5027e1dea0ccc1a9215902ee05d8198807f12fc01f402d805a14520ebc6992bd1052e367814a833302f40cc41d5827244fa0e9c30b006d044e089940e838318cc02a96e110ad06f63d2919a834b1a5c0cac77b11aa236c41587c900d740bc035957481cb1c0c3b5819501c9004e37a814924b20a4c0098110834706f4115830b058a068c0d28360834720fc43081a31cc906f6115882d105e4294432810706c106e644793212c1103be0dc817c801f003cb29406580ca3c5a048c091170503464c88008801f1ea400791e70f421d242f285e7037a070407780d1259d07063d49646801f1ea479687a9001e07040e9842d2669074e95487490f52074a007c00f0c35074e3c380be83a31a5c34d851e839f1a8c34d8ae08393223c70c41c7835252220bdc48d00f105c699d802281ff123493680f5809a03d2050c0a10765035646a883f06c2043a050d46b01aa028400786d128d6035405085630f66202c39840d58da21862050c4a103921b443d9861b0ac60ebc0bd80a103e6035400394f1096e06ac20294d310e2515ca6040d5814207cc0e487b30c360ebc3c081708143) (ReplayFast.packedGroup 6 0x1c103800101c20124012800b107e015402f895500fa08ca02fc83f00aa009400586cf01c252d401189690c6603bcb15816c80ab002c056802480930124427883f0082020402a404980920772005c007010a002c000884f10560094070805f011224cc4a8894d28461a74a4d89370ef6249c3ad87590c7224d4a8089428113010403f808313a225b41158a1480bf20ac02f4085905603840048223000e017e10b8001107e038449994b506b6077c49a405580aa1574a11815c80ab255ca5a89708093213c41f808101061cf41f0835b12ad002e000884f004a03840408083000e017c0058055045a00241118049041207743aa873d011203641f0898e80930004003805f01c2002c02a822d0012088c41f882b188a01244938757296a077404e40498002001c02f8c4501c2002c02a822d2ace0124998405f804a1b2c0708041086e49a4050840500be02144938fab025a0f9403b830913c617342ba4085814203843ab877b0d36525403b405f804a03840518022801725242fa890c8003001c00080851056038403f8083126606a41614001800202140038c4507fa1efc0124001800e023c042884f004a010407080810106255c2ae83e112aa0cdc3b7800100be18cc00494410ea608f43ff40018102020c427804107be15741f0873d0e8202144aa80e100a2101c012876f20920ad446d88a700160004b5e8231124e203c87b93f101da1b643ce87a91889023e042884f10560094020808100fe020c003893312ae27442ae83df12da2554203876f02d10216042884f284603841ac883f011e24dc10394b512e2014420e8153045d023e1ac884f1056038403f8083283e085c09c822e810b20fc415807f01060214047820104460d84081927b058606d44a0408f810a038401e804988f603841ac883f1056088c10a94b50136023c246809d2a02086449d89430b9a0124070805100fe3c5204ec2171269026e070883f06b61d04a5a882b113e01fc041941f0ca2014449a408f842e2532044c82b00fe020c2f882c312190216012883f01c20ff436780850f2200f411194d506b60cdc92d818707521e4c3f440858082237c433883f004a021411180890ea20cdc3a7835d0296539a042c025107e038403e83fd0d9e0d6ca5a87410e7a087ca178085138e275c2f6926913910216070841d00a217bc4bf407d82fa088c1ad833701de083202fc007045d009602f802511a9017e05b8084804b009403e89d301c2010421b8015002e0204041889f109e023c23d8fdb0c9a249c31287410bde1dcc1f089f500be265a047c59700fa274c2c285ef13e902160bb807d81c2005c012923d1166228499f847b11ae1dfc8fb8056804b03840208437002a02140418007004a235442788b100fa249c047842b0135023e03e8927004a2354458884f000e0214041808f013702740fc408f811e01f4493802511aa22c441580e1008201fc041809b13a21ba44a7941d07fa46ac0bb409b813602140418a1f013b18b4359409b81c2010421b8015014259b436c8177010a020c113408f80fa249c01288d51162213c00380e1008210dc00a80850106284411786e90c5a10ac50a893f0d6901f601288d51162213c0708041086e00543b7800700fa023c508822f08560cac36c87a2811f023c04d80e1008210dc00a88b10c1e518436c832b02ed026e0708017008210dc00a80850106026c952952f0012092c11c8fc51faa12d47cd409b8a3a03840208437002a0d4400b80850106026c1c88009132250442378fd48137038400b80831fa1023e0708041086e00543b78007002e1ddc041842b0862023c9529735026a3f42047c0e1133e002203ec02511aa22c4427882b000e03840208437002a01f402b809b085608bc9a5808f254a00242c48587044604c404e81f512a1027607080170082021403f808313a224cc4a7947d28a9026e0708041086e0054a5c808f81c201f402b802511aa213c0038017008210dc00a808101060cdc1a6822f0012088ca2a83e112ad01f60708041086e495c00a402581c2010421b8015002e07743bf875700ae249c05b807d004a0d3427a80e101361ec4047409b844251e203ed44b282601f4a3c402581c2010421b801503ba1d5c493802504da03840208437002a005c3bf805703ba1d5c3ac837d010a020c04e81c3024e423c7b0809b1f6902760708041086e00541be800b013a020404280831f2e3e3ca66908f0f86098c7c98f951f32080c40f402581c2010421b80150ede50c405e8025017210c40524025838650c41598525004a3cbc1da40bda86202f40708041086e00540ee8757124e005c3bf805706fa03941578393027e423ca2d9480827f0ad40058001013a02040428f8d1f22288413140e581c2010421b801503ba1d5c49380170efe015c218870d246502f60708041086e00540ee8757124e005c3bf80570ede039410894312c0a43d47e29601059a02e405e80a50dfa423ca33948081cb038400b877f00ae021404180e5024e423c7ea41278386170a072c0e1002e3e6a05bc0e1002e1dfc98e8056811f240c2eb89fc80830104070817503f6008c4c3875b011e02dc033877a811f03940708175043601060708139000e0394020896d01c205d4047933b2dae262a047c00712da038402881331316088c12281b312a10106020817501c2)))) (q (q (ReplayFast.packedGroup 6 0x556a038cddf0eb607f470285c927b201c4897400180021d6c185806113de0f54b6b87c727ba1dec1dd866d044a0bbc20788d511be14cc41588671cca032c3f28827053e2744038c19f170d019e00a800924b23b9c111906105265aa402dc067190e32fc02d81a480cf076cb6b882d0d2e40bc6a5403780961c4403b8d23061600dc028801703a204cc64a8d870446472c032c76b0e06101c3d140379a460c2c03b804b00be1b64032877b0f8e237c2038867006e399464a93dd03422d62032c75b0eae3254a978d8680bf0c2c03283ba806f1dbc3ce87a9006e360a02dc7590eae1ec46f04055808a01340258bd500b62fec02a80170d2e2ff43b5870302c10156004824b0472088c02a877b11aa20fc02f836080b7011402680230d3a2f5402a877b11b6229c3b7834d085605543d4931d12c24dbc36c805b265e0ed48c089c5027a534c84f888c80b7095c13680ed17f901563ad87590eae2ee45f58bfd069a10ac347807104da04a49f294572d9501363c0804b009a016c02a8c031c2634246a8822b06760c2c357816b275a331470c96bd0241016e3c0804b009a015402d80611a92340419d8067002e1a5c0188e0e80cf018402480c10f521dec88f858d02064f8202dcbfb1786016c1cc80df17f9016e34e8bff17ba18a42f980f92d710156209822300b6300c6848d51061605ac02a8e1880b7088c033805b1785019e033805519ba0c2c00b80150ede00dc07c85a9128e1dea033c22300b744fc42288df0472015402d877f0f62015a026c7810096363403b8bd51a46339c185804d04461abc0b58c951b1201440ca8065806e03e2026c781026e3632022c04b0f02239c026804508260fe420f87ab000e553ca4f806503d60f3407f40658f56057a022c04d008a300c6848b8f0826088c0328843107a20bc89380551c320a54b64819d0585015611c86cd0c6601542814065844608e4125835700bf040c2468874808b013400482230472011402dc01700f21b343198055825600ea022d33b00aa211446f804501821dea02ad13f2dae31ea026c04d1c264cec02a805b00be2b0c94b804880ab005c34b80551c1d017e65e83390eb61eac9ee877b0206234c42392651bbe1d84203879e80b71d243aa876f0ed632f40c08e0e809b01340118cc50672300c11587ab296e4eb4421883d024222ac893876b00aa38640dc95391a1101563b587ab0e065accb54879d01a6107c825404da82e1b641de876f2a7201346018d0904560cec89f93ad1086048445596a70391013634e841d2d56088c5e1814f07322ff2025c781000e318c61c804b134a05c462d404b800e1e046318c39009a30ac025830b1762013401e800702a6316c111913b18ba008cad296bd0b7a0f9c82380570d1e12b4b1b404d800e005c34e8697009a316c62e876b02c1012e3c080071872318c025875b0eb21d5c07c8c17189e3174080868f04da04a462d874f0db2514c86988c3019a235c2eb877e80970004003878118c61dec46f8867187219b41dd85330db230ac4b1804b087e10ec06581ad05de1854831404b8a9a1554025404d800e005c34b870318b9012e07c8007188a4554627804b10c6235c3bd90410d3a033492a848d18b5012e00395d1185501262ad8e04808300d43ff402f805e0f340c2402f80160812012c36f091a0a0c32c865702ce002c026811f01e2479484981032bce0094017856d048a09fc13a8041009222dc33e90690d8623ac1024049891a2382020c48d0ada02cc0ad851f056e1e6424680b30ada056c28f82b70ede078484a87ab06fe1e4447f80b5089a226400b805a805f123412280b305061ffc2d1827f04ea1dac3b7953701ae0784226844127da10dc017814d00ce072c04881211132126408d93b10161009632b954a8017002c1b780f480170dbc026811f0cae1964af389df0ede0782002c05701a90006070800111aa00140ee8757124e5af401240058002235401280e1000a002c024875b0ef61a5c35189270082012c0d387cd1275012e020800b01c2012400088d50eb61dec34b89270d3a001401281a71299010600580e10082012400088d50eb61dec34b89270d461a744308025061610ec203805500ee012ca4989fd05d2278a02ac0e100820004024800b11aa001c03f808313a220b43ad877b0d4600940ed80648093001401281f1130e06fc49a80491306002c020819903b2245a024c00f01f9002e070800b0092008c4c340498016262c00088d5004a0384050898305d225f40248407036d0126005800113160094020886108760c14055400b81c201040128437001602ac192808a8017038400088d50016249ca4d8025000e285450b8f5d0012254411181b2801703840008849004a4d2c00396b3142e095caad840700960872002c0e1008200144b8800111aa1d6c3bd8861004a002c21d8407009226643d386f51096044c493949b13290126070800512e2000446a875b0ef6009434e8697132a249c00880308017009402080e1060a02ac4cc830b0d3a24dc7ae8994800b000446a8849004a0384020808300161d6cb3587cf0ef6095c1828005000e02acb59896d0d2e249a002c08301c201040058081216e088c81a885103b6000446a875b0ef61f3c18288492cd6095c01284370eee02acb59818f0009002e00389550106020410390b68003) (q (ReplayFast.packedGroup 6 0xdc006954b00620fb49479060806f182cb59837d04ce095cb548007004600ec01b8b0f26fe071a01bd069000e1d6c01b8c531bd20ce40ec8065061d00de00385f5006d00ee0079060806f311409196a511d24182017c37d00462562016d6d729ad0086470800f11cd00760118b2302f25b5c587400b802a001601b8153000a00dc01787ab000e0024005933b003a1b34319803b08ea0084109811707190076023931d00ae00dc017933b0012088c003801b821e52240ac400baa72001600287490016006c00e86f08017001401b81930011001601b80070056001401b8009008e02843b7876b0eda00bc003800b005a0e3402c818d0282015c00b800904460354081962f132100b601b80090f564b6c108837f084e1e82005c7ab07f2107caa74005806e0024023802f0eee001c0f980050d9a196400b802b01fe1dac3b687490972166c005803f11cd001602381f3006e001c002802b81523eba002c0370012092c11c804703e61db43b781ed0282088c01787ab000e46ac1fc84430056040c0169289002e0012015c18d2c5e00aa023c02f040900de99d802f006d00e602a804a806f008c2b0402fa676008c017800f29b500be017800711fd00be004802f0f5606bc9a6402facbe003c3d58009044614b401b801700ae00ba01bc1e5001208e409d402f800e1dfc46a80258b5220fc89f8c44800700e401287a70da200dc3c88585000e14ec2cc802f023e58ac1cb86370cb6000c32e403980a6009401c87630ede028402340398e8e1b44b1587a70cba00940038791132200bea508404804b1e9c017848d00721d1c01286d10cba0284140811d0315009601c802f0da21d1c32e876f0ec61dac3a48909079a00942cc40398072107c01c8429084a01749a586d100c21e9c199873901b61094224890880c31e9c05f882901761cba017c6d100a600bc2c2927b279a1794a2e81e6805f014c7ad86ff0da201849988067084a20cc1ec80db0cc6196c3a6859b079e00bc4844067807201863a38fea80a71bd47ad966928ba052404b8053029259a4088929d27d9017621387012af9004602588d5107e004402e80090446506c3188faf2c59017602588d5107e0024111801106c2040c9364011934a4cec00386310ee6012c46d87c900a24d2c008952f2c5a285c36c962b0f16311400795d5263e309c2c68bae809701443bf817f00ae5af40bf81dd0096003c06087570eb20172025c1dd00a21dfc0bf80610eae1d6402581b11bd602344ce893880970184028877f02fe07743ac804b1bd2102c073806d110d012e028877f02fe015c3819259022a1b3402581dd0eb21d5400487cd04220594084906912f609dc04f406180c207743ac817f00a21dfc02b80070eae5af462a406180a21dfc0bf80572d7a01440bf81dd0eae1d6439e873b00ce0d7442188a30c9a11ec945806080cf040c93b80619bc201762f78dac8097012c028877f263a0122025c0510efe05fc0ee875700964d2c046404b80a21dfc06780568093026402b402784460124461882d00a20ad4035804b04221dbc319824b004e26444108753022e03ec2159632804f1dbc013807526761dbc31986cd0ea20d343b382ab0a1a02bc03d8d2c80973b9c8e9876f0a9218cc36682390496196c42b83510219012685288d703be0d6a019c03307fa584a009c0e901d61662000c001002601243c08e1a80930004009803700ee1e04a4a8b98806f02841024013806e004c10280a10d0201da01bc0130a3e4cec01180611c21004e003803700263184683851f009603040248e110352001c6308183083901260048223227e211446f81aa8027017400380670026316c0508c588027019c0098d01014233fa009c067002602842b0401380ce004c11180090091004e033913f107a211489388df00e203e4702877b0026005a038d13f108a237c41e912700ce0cec03880132a1501c600b80150ef651543ab80570bae1ec4561868d1c1d019e0c180950389015646a883f035244fa01bc03700aa147c02ec0771ace0284330405580aa0024033842b032236f403887a900ba4dba038c5f31c15019e00a808b00aa01860048223000e3184661817b2dad015602a80c70046384202ac00700a206446308c012d56384201bc03700ce01540308023002a1fdc708405580ce0ff402a87a907fa014421580ad2a3e1fc49b7829300ae1b643bf88d511620cd470895911c2d019e1fe86d500ce46ac0304067801208f41118007002a07043fb807918c25b5c6614061a9321e9c025d5311c1500de28f87a70fee526400a4001800200dc0a9804a80bf005c3bd88d5107e44fc59985f719d9016e4798014809700dc025804d0ac101563df8014809b1a7404a4045970e17dc6db40378f02021a000c781008a00046c689a50f0235440258e131806068c5c74001808a0134025805500c200dc03386d900b63524000805100bd00060308d49002a32f4353870300021a5c707405b8012088c02e80150a061c0c05a829300b501763b7834d085658cc02e945707ed017684f82fd0ea648fc07d805c80cf019c3b7834d08564dbc3c5878d2a4201c4004814301ee58ca038c7a900a201846a481d31c09019e03080150d4e019c6a48cbd0616000434b8e0f29265aa4b598ddf01a6095c149807d080e07f40388e0513a25344174407da3c2) (ReplayFast.packedGroup 5 0x12c46a883f113e191432792950e820d6c62487730232043a005c47b003d00062f78000801307a4001c009004e000c1118007005d000e00480170472005c0048003008601a4004800325b25b6c06d8e688007001400b8007004e00ac00480030446002ca6a801a8017005c004800b0c661b34008801924ee01ba00cc21103350046013877703c2005c003800b003218ccab7931d0d9a0084008802d025d000e0138009000e00842ec80cd0006088c01840038042176400b800b0d9a009c00186a3039e58ac0a880d1044203cc9324031adae05ca00cc02700320024111800713c900be00c89e4805b41d433e854724b1009e00b8009032600241258016803f17bc94580008013002400b4003802e054c0018016803300842ec85d32d5e08a200bc023002e006400789d8803326e400bc0050031004e00c885480230a5c4fb84cf09ce3a02000c001008e021a000c0070002008c025805111aa00f411182f1021d0006003810f006e182407c8001170e00240508223171a00b4017877b11aa236c41f887b06c2040c932926d0b3a2ddc008802108f617345c481d716d1000627e8017007a08f42fb800100262a9200bc037014200ec01e8223002e012c46a88df107e219c1b080450bee06ec0838d2a802f00dc05085eb005a055c4f3400180021e040438017038a042c01b860901f217640d4947e802f00dc3048781171e03e400385d90efa235441f8b0b028a013400f8781171e00dc01386a10d46005c5c38b8d00e6503a013c037003e18243c08b8f01f2001c2ec877d11aa2c2c25f802f00222e1c17b8af1007e00dc30480f9028a1ecc0199513018a088c02f401f8f022e3c2ec805316ee2e3c5c4869b005e0df424c80370c1203e43be88db114e235441f889f000e2c2c00f8b870c4e4cdc02785ab05da082c12d87c5102d007e34d802f000e2c2c01b80a1171a007c5c58009048a009c578402f800e2c2c018802e80a700dc3048781171e03e400385d90efa235441f8b0b028a01369328163020642cc58f4047a35e00da022c5f71b7900fe0268b8c80774a4c0028086806f181406e402d8d4600b2018c157163d00be0118044805b05ec010401d83220064011885480330df4011814706fa005401e802d0d9e006437a87f70e3202ac3a3960c803300b4006803d04460df400380190cca008c00e802f2dae17c40618c5a805f088c33287770d2e07440648243046a52240718092805b00f4111877706fa001c00c8665005e0074476803d0446001c1be8023005900be1be80c680330df400a802f000e5acc01886cf007a00641078839014d00c61be8015005e5aa431c96c30c16))) (q (ReplayFast.packedGroup 3 0x1614000400d807a088c01180510021002e006869d0016008c01e804b0446235420e889f0c9e189400c93fb03c604143b98345006a08ec3764019801a1a7401e8223083a002c00c87510b0a00a4020810e8033003434e803d0446008c008c04b11aa227c88e8654801b00340038005184e34d400d801919b100360058437003a1ea400683fd00c6016a006c01d0022060c005800d19ea33ac3ac8023007a012404c82232b3233ca00ec0110b52001c21b81830036025450b401b8c8a0072008c011003300e40114011839a001c007810e8017001c011804b11aa227c028803d0446004400586548023008c028803d0446) (q (ReplayFast.packedGroup 2 0x141a6803d0472092c215876f0ffe1d4c319884d0312065a002c005001100060008007007a088c00b804b11aa20fc2b0951529ad000e00280010016000c00a87cd0025002e0068011001e002a008c04b11aa20fc0038011021e07540924011801e003601e822300962354003802480171584000c00b001a) (ReplayFast.packedGroup 0 0x3c08003001e1e04000808680073724000c0030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36220 : (runProg 6 (evenMask 217) (s36220,get4 s36220 0) p36220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h69 h78 h84 h102 h106 h108 h111 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36220 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3446,(R (R Z7792 u108 108) u116 116),(R u1 Z4 1)⟩,⟨(R Z810 u78 78),Z4658,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u126 Z1541 126),Z5289,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2424 u63 63),Z5811,(R Z2424 u63 63),(R Z2424 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3689,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1008 84),(R Z4827 u102 102),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1728,Z5427,Z1728,Z1728⟩,⟨Z2658,(R Z6841 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z436,Z4026,Z436,Z436⟩,⟨(R u71 Z1174 71),(R Z4938 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1879,Z5560,Z1879,Z1879⟩,⟨(R u127 Z2860 127),(R Z6988 u108 108),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z625,Z4342,Z625,Z625⟩,⟨Z1358,(R Z5026 u78 78),Z1358,Z1358⟩,⟨(R Z2105 u42 42),Z5678,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R Z7288 u108 108) u116 116),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3517,(R (R Z7838 u108 108) u116 116),(R u65 Z26 65)⟩,⟨Z859,Z4722,Z859,Z859⟩,⟨Z1584,Z5334,Z1584,Z1584⟩,⟨(R (R Z2504 u110 110) u111 111),Z5840,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩⟩,⟨⟨(R u7 Z312 7),Z3778,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1053,Z4847,Z1053,Z1053⟩,⟨Z1789,(R Z5456 u102 102),Z1789,Z1789⟩,⟨Z2680,(R (R Z6879 u108 108) u116 116),Z2680,Z2680⟩⟩,⟨⟨Z499,(R Z4094 u78 78),Z499,Z499⟩,⟨(R u84 Z1219 84),(R Z4959 u78 78),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1931,Z5589,Z1931,Z1931⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7051 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u46 Z665 46),(R Z4427 u102 102),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1379,(R Z5045 u78 78),Z1379,Z1379⟩,⟨Z2191,Z5699,Z2191,Z2191⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R (R Z7449 u28 28) u108 108),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3566,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z901 84),Z4772,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1633,(R Z5364 u102 102),Z1633,Z1633⟩,⟨(R u121 Z2551 121),Z6719,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z334,Z3827,Z334,Z334⟩,⟨(R (R Z1100 u30 30) u54 54),Z4876,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1819,Z5484,Z1819,Z1819⟩,⟨Z2764,(R Z6897 u108 108),Z2764,Z2764⟩⟩,⟨⟨Z544,(R Z4211 u102 102),Z544,Z544⟩,⟨(R u57 Z1250 57),(R Z4979 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u71 Z2007 71),Z5621,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2946 57),(R Z7186 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z739 71),Z4498,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u84 Z1428 84),Z5226,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2239 u108 108),(R Z5732 u102 102),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3323,(R Z7616 u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3615,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z942 u20 20),Z4796,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u1 Z1666 1),Z5394,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2611 u122 122),(R Z6760 u108 108),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z370 71),Z3866,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1137 7),Z4895,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1835,Z5518,Z1835,Z1835⟩,⟨Z2831,(R Z6930 u116 116),Z2831,Z2831⟩⟩,⟨⟨Z573,Z4278,Z573,Z573⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z4998 u78 78),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2062,Z5645,Z2062,Z2062⟩,⟨(R u57 Z3034 57),Z7232,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z779,Z4598,Z779,Z779⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5262 u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2310,Z5791,Z2310,Z2310⟩,⟨Z3385,(R (R Z7728 u108 108) u116 116),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3470,(R Z7808 u108 108),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),Z4666,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1554,Z5298,Z1554,Z1554⟩,⟨Z2454,Z5819,Z2454,Z2454⟩⟩,⟨⟨Z267,Z3703,Z267,Z267⟩,⟨(R (R u84 Z1018 84) u116 116),Z4832,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1741,Z5437,Z1741,Z1741⟩,⟨(R Z2662 u116 116),(R (R Z6846 u28 28) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z446,Z4038,Z446,Z446⟩,⟨Z1196,(R Z4943 u78 78),Z1196,Z1196⟩,⟨Z1909,Z5564,Z1909,Z1909⟩,⟨(R u127 Z2866 127),(R Z7005 u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z4350,(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨(R Z1364 u28 28),(R Z5031 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5683,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),Z7300,(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3527,(R (R (R Z7849 u108 108) u111 111) u116 116),(R u65 Z33 65)⟩,⟨Z873,(R Z4737 u78 78),Z873,Z873⟩,⟨(R u127 Z1589 127),Z5343,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u57 Z2512 57),Z5853,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z317 7),Z3786,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1067,(R Z4853 u102 102),Z1067,Z1067⟩,⟨Z1794,(R Z5460 u102 102),Z1794,Z1794⟩,⟨Z2735,Z6885,Z2735,Z2735⟩⟩,⟨⟨Z518,(R Z4105 u78 78),Z518,Z518⟩,⟨Z1223,(R Z4963 u78 78),Z1223,Z1223⟩,⟨(R u46 Z1942 46),(R Z5599 u102 102),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2914,(R Z7072 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z707 7),Z4449,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1387,(R Z5051 u78 78),Z1387,Z1387⟩,⟨Z2200,(R Z5718 u102 102),Z2200,Z2200⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z7484 u108 108) u116 116),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3574,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z905 84),Z4778,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1639,(R Z5368 u102 102),Z1639,Z1639⟩,⟨Z2570,Z6731,Z2570,Z2570⟩⟩,⟨⟨(R u7 Z342 7),Z3832,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1106,Z4880,Z1106,Z1106⟩,⟨Z1823,Z5489,Z1823,Z1823⟩,⟨(R Z2771 u125 125),Z6902,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z548,Z4227,Z548,Z548⟩,⟨(R u121 Z1270 121),(R Z4984 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2019 71),Z5626,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),(R Z7198 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z754 u111 111),(R Z4527 u102 102),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u84 Z1434 84),(R Z5236 u102 102),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2248,(R Z5736 u102 102),Z2248,Z2248⟩,⟨Z3335,(R (R Z7628 u108 108) u116 116),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z156,Z3620,Z156,Z156⟩,⟨(R u84 Z948 84),Z4806,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1692 65),Z5399,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,(R Z6775 u108 108),Z2620,Z2620⟩⟩,⟨⟨(R u1 Z396 1),Z3939,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1145 7),(R Z4924 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1839,Z5530,Z1839,Z1839⟩,⟨(R Z2847 u63 63),(R Z6942 u108 108),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z580,Z4291,Z580,Z580⟩,⟨Z1322,(R (R Z5004 u78 78) u102 102),Z1322,Z1322⟩,⟨Z2075,(R Z5656 u102 102),Z2075,Z2075⟩,⟨(R u121 Z3048 121),(R Z7248 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z790,Z4610,Z790,Z790⟩,⟨Z1485,(R Z5266 u102 102),Z1485,Z1485⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z5796,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3412,(R (R Z7739 u28 28) u116 116),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3489,(R Z7821 u116 116),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),Z4679,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1574,Z5303,Z1574,Z1574⟩,⟨(R u46 Z2465 46),Z5825,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u78 78) u102 102),Z3743,(R (R (R Z297 u69 69) u78 78) u102 102),(R (R (R Z297 u69 69) u78 78) u102 102)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4838 u102 102),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1754,(R Z5443 u102 102),Z1754,Z1754⟩,⟨Z2667,(R Z6861 u116 116),Z2667,Z2667⟩⟩,⟨⟨Z469,(R Z4058 u78 78),Z469,Z469⟩,⟨(R Z1205 u20 20),(R Z4947 u78 78),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z1920 u69 69) u102 102),Z5572,(R (R Z1920 u69 69) u102 102),(R (R Z1920 u69 69) u102 102)⟩,⟨Z2878,Z7021,Z2878,Z2878⟩⟩,⟨⟨(R Z651 u69 69),Z4394,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1369,(R Z5036 u78 78),Z1369,Z1369⟩,⟨(R u121 Z2126 121),Z5688,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z7326,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3534,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z885 u20 20),(R Z4742 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u127 Z1597 127),Z5347,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u121 Z2535 121),Z5860,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3803,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1074 u69 69),(R Z4857 u102 102),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1805,Z5474,Z1805,Z1805⟩,⟨(R (R Z2743 u54 54) u61 61),Z6889,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z525,(R Z4114 u78 78),Z525,Z525⟩,⟨(R u84 Z1227 84),(R Z4970 u78 78),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u7 Z1986 7),(R Z5603 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2926 u116 116),(R Z7080 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z716 7),Z4462,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1391,Z5200,Z1391,Z1391⟩,⟨Z2212,(R Z5722 u102 102),Z2212,Z2212⟩,⟨(R u126 Z3303 126),(R Z7520 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3593,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z909,Z4782,Z909,Z909⟩,⟨Z1649,Z5383,Z1649,Z1649⟩,⟨(R Z2584 u58 58),Z6741,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z362 71),Z3854,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1124,Z4885,Z1124,Z1124⟩,⟨Z1827,Z5497,Z1827,Z1827⟩,⟨(R u126 Z2809 126),(R Z6907 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z555,Z4243,Z555,Z555⟩,⟨(R u121 Z1277 121),(R Z4988 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2041,Z5630,Z2041,Z2041⟩,⟨(R u121 Z2963 121),Z7208,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z765,(R Z4535 u102 102),Z765,Z765⟩,⟨(R u84 Z1440 84),(R Z5247 u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2252,(R Z5741 u102 102),Z2252,Z2252⟩,⟨Z3351,(R (R Z7650 u28 28) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3644,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z969,Z4810,Z969,Z969⟩,⟨(R u65 Z1700 65),Z5406,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,(R Z6791 u116 116),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z418 65),Z3986,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1158 71),(R Z4929 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1857,(R Z5537 u102 102),Z1857,Z1857⟩,⟨(R Z2851 u63 63),Z6964,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z593,Z4315,Z593,Z593⟩,⟨Z1331,(R (R Z5008 u78 78) u102 102),Z1331,Z1331⟩,⟨(R Z2079 u102 102),(R Z5660 u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z3058 121),(R (R Z7255 u28 28) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z802,Z4626,Z802,Z802⟩,⟨(R Z1496 u125 125),Z5280,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5800,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3425,(R Z7749 u28 28),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R (R Z7827 u108 108) u111 111),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),Z4698,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1580,Z5320,Z1580,Z1580⟩,⟨Z2500,Z5833,Z2500,Z2500⟩⟩,⟨⟨(R u7 Z306 7),Z3756,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1041,Z4843,Z1041,Z1041⟩,⟨Z1773,Z5450,Z1773,Z1773⟩,⟨Z2672,(R Z6867 u116 116),Z2672,Z2672⟩⟩,⟨⟨(R u106 Z481 106),(R Z4071 u78 78),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1212,(R Z4954 u78 78),Z1212,Z1212⟩,⟨Z1925,Z5577,Z1925,Z1925⟩,⟨Z2897,Z7038,Z2897,Z2897⟩⟩,⟨⟨Z657,Z4411,Z657,Z657⟩,⟨Z1375,(R Z5040 u78 78),Z1375,Z1375⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z5693,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨(R u127 Z3255 127),Z7338,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3550,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z894 84),(R Z4746 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1614,Z5355,Z1614,Z1614⟩,⟨(R u121 Z2544 121),Z6713,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3821,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1079,Z4871,Z1079,Z1079⟩,⟨Z1815,Z5478,Z1815,Z1815⟩,⟨Z2749,Z6893,Z2749,Z2749⟩⟩,⟨⟨Z538,Z4206,Z538,Z538⟩,⟨(R u57 Z1239 57),(R Z4974 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1993 7),Z5617,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2930 u116 116),(R Z7156 u116 116),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u7 Z723 7),Z4486,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u84 Z1422 84),Z5214,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2235,(R Z5727 u102 102),Z2235,Z2235⟩,⟨Z3318,(R (R Z7593 u28 28) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3610,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,Z4790,Z935,Z935⟩,⟨Z1656,Z5390,Z1656,Z1656⟩,⟨Z2605,Z6749,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z366 71),Z3861,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1128,Z4890,Z1128,Z1128⟩,⟨Z1831,(R Z5510 u102 102),Z1831,Z1831⟩,⟨Z2825,Z6918,Z2825,Z2825⟩⟩,⟨⟨(R Z569 u28 28),Z4266,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1288,(R Z4994 u78 78),Z1288,Z1288⟩,⟨Z2052,Z5639,Z2052,Z2052⟩,⟨(R u57 Z3021 57),Z7220,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z774,(R Z4546 u102 102),Z774,Z774⟩,⟨Z1461,Z5254,Z1461,Z1461⟩,⟨Z2262,(R Z5747 u102 102),Z2262,Z2262⟩,⟨Z3357,(R (R Z7695 u28 28) u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3651,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1001 84),Z4819,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1706,(R Z5420 u102 102),Z1706,Z1706⟩,⟨Z2652,(R Z6816 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z427 65),(R Z4006 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1167 71),(R Z4933 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5552,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2855,Z6970,Z2855,Z2855⟩⟩,⟨⟨(R Z598 u108 108),(R Z4327 u102 102),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1339 u122 122),(R Z5022 u78 78),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2083,Z5674,Z2083,Z2083⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7274 u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z806 u78 78),Z4643,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u126 Z1530 126),Z5285,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u46 (R Z2370 u42 42) 46),Z5805,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3437,(R (R Z7759 u28 28) u108 108),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3447,Z7798,(R u1 Z5 1)⟩,⟨Z811,Z4659,Z811,Z811⟩,⟨(R u126 Z1544 126),Z5290,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2425 u63 63),Z5812,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3690,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1010 84),Z4829,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1734 u42 42),Z5431,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2659,(R Z6843 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z440,Z4027,Z440,Z440⟩,⟨(R u71 Z1175 71),(R Z4939 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1893,Z5561,Z1893,Z1893⟩,⟨(R u127 Z2862 127),(R Z6990 u116 116),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z637,Z4343,Z637,Z637⟩,⟨Z1361,(R Z5027 u78 78),Z1361,Z1361⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5680,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R Z7290 u111 111) u116 116),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3519,(R Z7842 u116 116),(R u65 Z27 65)⟩,⟨Z864,(R Z4734 u78 78),Z864,Z864⟩,⟨Z1585,Z5335,Z1585,Z1585⟩,⟨(R (R Z2506 u108 108) u110 110),Z5841,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z314 7),Z3780,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1054,(R Z4850 u102 102),Z1054,Z1054⟩,⟨Z1790,(R Z5457 u102 102),Z1790,Z1790⟩,⟨Z2683,(R Z6880 u108 108),Z2683,Z2683⟩⟩,⟨⟨Z503,(R Z4099 u78 78),Z503,Z503⟩,⟨(R u84 Z1220 84),(R Z4960 u78 78),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u46 Z1935 46),Z5590,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2907,Z7054,Z2907,Z2907⟩⟩,⟨⟨(R u46 Z667 46),Z4434,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1384,(R Z5047 u78 78),Z1384,Z1384⟩,⟨Z2194,Z5700,Z2194,Z2194⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R Z7451 u28 28) u116 116),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3568,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z902 84),(R Z4773 u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1635,(R Z5365 u102 102),Z1635,Z1635⟩,⟨Z2556,Z6720,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z339 7),Z3828,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4877,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1820,Z5485,Z1820,Z1820⟩,⟨(R Z2766 u125 125),(R Z6898 u111 111),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z545,Z4219,Z545,Z545⟩,⟨(R u57 Z1251 57),(R (R Z4980 u78 78) u102 102),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u71 Z2010 71),Z5622,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2947 57),(R Z7192 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4502,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u84 Z1431 84),Z5227,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z5733 u102 102),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3326,(R Z7621 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3616,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,Z4799,Z943,Z943⟩,⟨(R u1 Z1668 1),Z5395,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6762 u116 116),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨Z386,Z3868,Z386,Z386⟩,⟨(R u7 Z1139 7),Z4896,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1836,Z5519,Z1836,Z1836⟩,⟨Z2832,Z6932,Z2832,Z2832⟩⟩,⟨⟨Z575,Z4281,Z575,Z575⟩,⟨Z1317,(R Z4999 u78 78),Z1317,Z1317⟩,⟨Z2064,Z5648,Z2064,Z2064⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7236 u116 116),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z780,Z4599,Z780,Z780⟩,⟨Z1475,(R Z5263 u102 102),Z1475,Z1475⟩,⟨Z2339,Z5792,Z2339,Z2339⟩,⟨Z3386,(R Z7729 u108 108),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3471,(R Z7810 u116 116),(R u1 Z13 1)⟩,⟨(R u1 Z825 1),Z4667,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1556,Z5299,Z1556,Z1556⟩,⟨Z2459,Z5820,Z2459,Z2459⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z3716,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4833,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u106 Z1746 106),Z5439,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2663 u116 116),Z6856,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z452,Z4042,Z452,Z452⟩,⟨Z1197,(R Z4944 u78 78),Z1197,Z1197⟩,⟨Z1911,Z5566,Z1911,Z1911⟩,⟨(R u127 Z2868 127),(R Z7014 u116 116),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z4359,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨(R Z1365 u28 28),(R Z5032 u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2121 121),Z5684,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3201 126),(R Z7305 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3528,(R (R Z7851 u108 108) u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨Z882,(R Z4738 u78 78),Z882,Z882⟩,⟨(R u127 Z1592 127),Z5344,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u57 Z2515 57),Z5854,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z319 71),Z3789,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1070 u69 69),(R Z4854 u102 102),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1797,(R Z5461 u102 102),Z1797,Z1797⟩,⟨Z2738,Z6886,Z2738,Z2738⟩⟩,⟨⟨Z519,(R Z4107 u78 78),Z519,Z519⟩,⟨Z1224,(R Z4964 u78 78),Z1224,Z1224⟩,⟨Z1977,(R Z5600 u102 102),Z1977,Z1977⟩,⟨Z2920,Z7074,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z710 7),Z4450,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1388,(R Z5052 u78 78),Z1388,Z1388⟩,⟨Z2206,(R Z5719 u102 102),Z2206,Z2206⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7508 u108 108),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z906 84),Z4779,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1640,(R Z5369 u102 102),Z1640,Z1640⟩,⟨Z2576,Z6732,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z343 7),Z3833,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1107,Z4881,Z1107,Z1107⟩,⟨Z1824,Z5494,Z1824,Z1824⟩,⟨(R u126 Z2800 126),Z6903,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z550,Z4230,Z550,Z550⟩,⟨(R u121 Z1271 121),(R Z4985 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2022 71),Z5627,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),(R Z7200 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z758,(R Z4530 u102 102),Z758,Z758⟩,⟨(R u84 Z1435 84),Z5241,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2249,(R Z5738 u102 102),Z2249,Z2249⟩,⟨Z3337,(R Z7639 u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3635,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z950 84),Z4807,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u65 Z1694 65),Z5400,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,(R Z6783 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u1 Z398 1),Z3947,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1146 7),(R Z4925 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1845,(R Z5533 u102 102),Z1845,Z1845⟩,⟨Z2848,(R Z6955 u108 108),Z2848,Z2848⟩⟩,⟨⟨Z583,Z4294,Z583,Z583⟩,⟨Z1325,(R (R Z5005 u78 78) u102 102),Z1325,Z1325⟩,⟨Z2076,(R Z5657 u102 102),Z2076,Z2076⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7250 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z791,Z4614,Z791,Z791⟩,⟨Z1487,Z5277,Z1487,Z1487⟩,⟨(R (R Z2347 u111 111) u125 125),Z5797,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3413,(R Z7741 u28 28),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3493,Z7822,(R u1 Z17 1)⟩,⟨(R u65 Z845 65),Z4682,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1577 u63 63),Z5304,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u46 Z2467 46),Z5826,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u102 102),Z3750,(R (R (R Z298 u69 69) u78 78) u102 102),(R (R (R Z298 u69 69) u78 78) u102 102)⟩,⟨Z1023,Z4840,Z1023,Z1023⟩,⟨(R u106 Z1758 106),Z5445,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2668,Z6864,Z2668,Z2668⟩⟩,⟨⟨(R u106 Z470 106),(R Z4059 u78 78),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1207 u20 20),(R Z4949 u78 78),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z1921 u69 69) u102 102),Z5573,(R (R Z1921 u69 69) u102 102),(R (R Z1921 u69 69) u102 102)⟩,⟨Z2884,(R Z7025 u116 116),Z2884,Z2884⟩⟩,⟨⟨Z653,Z4398,Z653,Z653⟩,⟨Z1370,(R Z5037 u78 78),Z1370,Z1370⟩,⟨(R u121 Z2128 121),Z5689,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 Z3242 127),Z7335,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3545,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z887 u20 20),(R Z4743 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u127 Z1598 127),Z5349,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u121 Z2538 121),Z5863,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3805,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1075 u69 69),Z4868,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1808,Z5475,Z1808,Z1808⟩,⟨(R (R Z2744 u54 54) u61 61),Z6890,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z526,Z4191,Z526,Z526⟩,⟨Z1228,(R Z4971 u78 78),Z1228,Z1228⟩,⟨(R u7 Z1987 7),(R Z5604 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2927 u116 116),(R (R Z7133 u28 28) u108 108),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4470 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1392,Z5205,Z1392,Z1392⟩,⟨Z2213,(R Z5723 u102 102),Z2213,Z2213⟩,⟨(R u126 Z3304 126),(R (R Z7562 u108 108) u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨Z87,Z3594,Z87,Z87⟩,⟨Z910,Z4785,Z910,Z910⟩,⟨Z1653,Z5384,Z1653,Z1653⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6744 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z363 71),Z3858,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1125,Z4886,Z1125,Z1125⟩,⟨Z1828,Z5499,Z1828,Z1828⟩,⟨(R u126 Z2813 126),Z6911,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z557,Z4246,Z557,Z557⟩,⟨(R u121 Z1279 121),(R Z4989 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2042,Z5632,Z2042,Z2042⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7211 u108 108),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z769,(R Z4539 u102 102),Z769,Z769⟩,⟨Z1443,Z5249,Z1443,Z1443⟩,⟨Z2259,(R Z5743 u102 102),Z2259,Z2259⟩,⟨Z3352,(R Z7671 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3645,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z997 84),(R Z4815 u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u65 Z1701 65),Z5409,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2635,Z6794,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z421 65),Z3990,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1161 71),(R Z4930 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5538 u102 102),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2852,Z6965,Z2852,Z2852⟩⟩,⟨⟨(R Z594 u108 108),Z4318,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1336 u122 122),(R (R Z5009 u78 78) u102 102),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2080 u102 102),(R Z5661 u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u121 Z3059 121),Z7258,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z803,Z4627,Z803,Z803⟩,⟨(R Z1497 u125 125),Z5281,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5802,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3427,(R (R Z7750 u28 28) u108 108),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3503,(R (R Z7828 u108 108) u116 116),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),Z4702,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1581,Z5321,Z1581,Z1581⟩,⟨(R (R (R Z2501 u108 108) u110 110) u111 111),Z5835,(R (R (R Z2501 u108 108) u110 110) u111 111),(R (R (R Z2501 u108 108) u110 110) u111 111)⟩⟩,⟨⟨(R u7 Z308 7),Z3757,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1044,Z4844,Z1044,Z1044⟩,⟨Z1782,Z5451,Z1782,Z1782⟩,⟨Z2674,(R Z6874 u108 108),Z2674,Z2674⟩⟩,⟨⟨(R u106 Z482 106),(R Z4074 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u84 Z1213 84),(R (R Z4955 u78 78) u102 102),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u46 Z1926 46),Z5579,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7043 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u46 Z659 46),Z4414,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1376,(R Z5042 u78 78),Z1376,Z1376⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5695,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R Z7341 u116 116),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3551,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z895,(R Z4747 u78 78),Z895,Z895⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5356,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6715,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3823,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1082,Z4872,Z1082,Z1082⟩,⟨Z1816,Z5481,Z1816,Z1816⟩,⟨Z2757,Z6894,Z2757,Z2757⟩⟩,⟨⟨Z540,Z4207,Z540,Z540⟩,⟨(R u57 Z1242 57),(R Z4975 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1995 7),Z5618,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),Z7158,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4490,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1423,Z5219,Z1423,Z1423⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z5728 u102 102),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3319,(R (R Z7595 u28 28) u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3611,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z938 u20 20),Z4792,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1657,Z5391,Z1657,Z1657⟩,⟨(R (R Z2607 u116 116) u122 122),Z6753,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z367 71),Z3862,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1129,Z4891,Z1129,Z1129⟩,⟨Z1832,Z5512,Z1832,Z1832⟩,⟨Z2826,Z6924,Z2826,Z2826⟩⟩,⟨⟨(R Z570 u28 28),Z4267,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4995 u78 78),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2053,Z5640,Z2053,Z2053⟩,⟨(R u57 Z3022 57),(R Z7223 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z775,(R Z4547 u102 102),Z775,Z775⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5259 u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2264 u42 42),(R Z5750 u102 102),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3359,(R Z7714 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3656,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1002 84),Z4820,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1712,Z5423,Z1712,Z1712⟩,⟨Z2655,Z6818,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z428 65),Z4014,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1169 71),(R Z4934 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5555,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u127 Z2856 127),Z6975,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z599,Z4334,Z599,Z599⟩,⟨(R Z1340 u122 122),(R Z5023 u78 78),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u57 Z2095 57),Z5675,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7276 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z807 u78 78),Z4650,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u126 Z1533 126),Z5286,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2402,Z5807,Z2402,Z2402⟩,⟨Z3441,(R (R Z7761 u28 28) u116 116),Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3449,(R Z7799 u108 108),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z4662,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1547 u78 78),Z5292,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R Z2426 u63 63),Z5817,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3691,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1013 84),Z4830,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1735,(R Z5432 u102 102),Z1735,Z1735⟩,⟨(R Z2660 u116 116),(R (R Z6844 u28 28) u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z441,Z4030,Z441,Z441⟩,⟨Z1182,(R Z4940 u78 78),Z1182,Z1182⟩,⟨Z1894,Z5562,Z1894,Z1894⟩,⟨Z2863,(R (R Z6997 u28 28) u108 108),Z2863,Z2863⟩⟩,⟨⟨Z641,Z4346,Z641,Z641⟩,⟨(R Z1362 u28 28),(R Z5029 u78 78),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5681,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R Z3120 u108 108) u122 122),Z7293,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3522,(R (R Z7844 u108 108) u116 116),(R u65 Z31 65)⟩,⟨Z869,(R Z4735 u78 78),Z869,Z869⟩,⟨(R u127 Z1586 127),Z5337,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2507,Z5843,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z315 7),Z3783,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1056,(R Z4851 u102 102),Z1056,Z1056⟩,⟨Z1791,(R Z5458 u102 102),Z1791,Z1791⟩,⟨(R Z2689 u20 20),(R (R Z6881 u111 111) u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z514,(R Z4102 u78 78),Z514,Z514⟩,⟨(R u84 Z1221 84),(R Z4961 u78 78),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1937,Z5591,Z1937,Z1937⟩,⟨Z2908,Z7061,Z2908,Z2908⟩⟩,⟨⟨(R u46 Z670 46),Z4442,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1385,(R Z5048 u78 78),Z1385,Z1385⟩,⟨Z2196,Z5705,Z2196,Z2196⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7462,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3570,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z903 84),Z4775,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1637,(R Z5366 u102 102),Z1637,Z1637⟩,⟨Z2560,Z6724,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z340 7),Z3829,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4878,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1821,Z5486,Z1821,Z1821⟩,⟨(R Z2767 u125 125),(R Z6899 u116 116),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z546,Z4223,Z546,Z546⟩,⟨(R u121 Z1265 121),(R Z4982 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2013 71),Z5623,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7194,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z745 71),Z4506,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1432,Z5231,Z1432,Z1432⟩,⟨(R Z2241 u111 111),(R Z5734 u102 102),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3327,Z7622,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3617,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z945 84),(R Z4802 u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u1 Z1672 1),Z5397,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z6764,Z2613,Z2613⟩⟩,⟨⟨Z387,Z3875,Z387,Z387⟩,⟨(R u7 Z1141 7),Z4898,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1837,(R Z5521 u102 102),Z1837,Z1837⟩,⟨Z2837,Z6938,Z2837,Z2837⟩⟩,⟨⟨Z577,Z4286,Z577,Z577⟩,⟨Z1319,(R Z5000 u78 78),Z1319,Z1319⟩,⟨Z2073,(R Z5654 u102 102),Z2073,Z2073⟩,⟨(R u121 Z3046 121),Z7241,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z782,Z4602,Z782,Z782⟩,⟨Z1478,(R Z5264 u102 102),Z1478,Z1478⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z5793,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3388,(R Z7734 u28 28),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3472,(R (R Z7813 u108 108) u116 116),(R u1 Z14 1)⟩,⟨(R u1 Z827 1),Z4674,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1558,Z5300,Z1558,Z1558⟩,⟨Z2461,Z5821,Z2461,Z2461⟩⟩,⟨⟨(R (R (R Z295 u69 69) u78 78) u102 102),Z3732,(R (R (R Z295 u69 69) u78 78) u102 102),(R (R (R Z295 u69 69) u78 78) u102 102)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4834,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u106 Z1752 106),Z5440,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2664 u116 116),Z6858,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z457,(R Z4055 u78 78),Z457,Z457⟩,⟨Z1202,(R Z4945 u78 78),Z1202,Z1202⟩,⟨Z1914,Z5567,Z1914,Z1914⟩,⟨(R u127 Z2869 127),Z7016,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R (R Z649 u69 69) u78 78),Z4362,(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨(R Z1366 u28 28),(R Z5033 u78 78),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2123 121),Z5685,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3203 126),Z7314,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨Z35,Z3530,Z35,Z35⟩,⟨Z883,(R Z4739 u78 78),Z883,Z883⟩,⟨(R u127 Z1594 127),Z5345,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u57 Z2518 57),Z5855,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z320 71),Z3800,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1072 u69 69),(R Z4855 u102 102),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1799,(R Z5462 u102 102),Z1799,Z1799⟩,⟨(R (R Z2740 u54 54) u61 61),Z6887,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z522,(R Z4110 u78 78),Z522,Z522⟩,⟨(R u84 Z1225 84),(R Z4967 u78 78),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1981 7),(R Z5601 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2924,Z7075,Z2924,Z2924⟩⟩,⟨⟨(R u7 Z713 7),Z4457,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1389,(R Z5054 u78 78),Z1389,Z1389⟩,⟨Z2207,(R Z5720 u102 102),Z2207,Z2207⟩,⟨(R u126 Z3301 126),(R Z7510 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z907,Z4780,Z907,Z907⟩,⟨Z1644,(R Z5370 u102 102),Z1644,Z1644⟩,⟨(R (R Z2581 u54 54) u58 58),Z6733,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z344 7),Z3835,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1108,Z4883,Z1108,Z1108⟩,⟨Z1825,Z5495,Z1825,Z1825⟩,⟨(R u126 Z2803 126),Z6905,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z551,Z4231,Z551,Z551⟩,⟨(R u121 Z1274 121),(R Z4986 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2030,Z5628,Z2030,Z2030⟩,⟨(R u121 Z2961 121),Z7203,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z759,(R Z4531 u102 102),Z759,Z759⟩,⟨(R u84 Z1437 84),Z5244,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2250,(R Z5739 u102 102),Z2250,Z2250⟩,⟨Z3339,(R Z7641 u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z163,Z3641,Z163,Z163⟩,⟨(R u84 Z952 84),Z4808,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u65 Z1695 65),Z5403,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2629,Z6786,Z2629,Z2629⟩⟩,⟨⟨(R u1 Z405 1),(R Z3974 u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1148 7),(R (R Z4926 u78 78) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1848,(R Z5534 u102 102),Z1848,Z1848⟩,⟨(R Z2849 u63 63),(R Z6957 u116 116),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z584,Z4303,Z584,Z584⟩,⟨Z1326,(R (R Z5006 u78 78) u102 102),Z1326,Z1326⟩,⟨(R Z2077 u102 102),(R Z5658 u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R (R Z7253 u28 28) u108 108),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z794,Z4622,Z794,Z794⟩,⟨Z1490,Z5278,Z1490,Z1490⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5798,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3417,(R Z7743 u28 28),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R Z7823 u108 108),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),Z4683,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1578 u63 63),(R Z5316 u102 102),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u46 Z2469 46),Z5830,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u7 Z304 7),Z3752,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1032,Z4841,Z1032,Z1032⟩,⟨(R Z1761 u102 102),Z5446,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2669,(R Z6865 u108 108),Z2669,Z2669⟩⟩,⟨⟨(R u106 Z476 106),(R Z4062 u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1208 u20 20),(R Z4952 u78 78),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R Z1922 u69 69) u102 102),Z5574,(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,⟨Z2885,(R (R Z7032 u108 108) u116 116),Z2885,Z2885⟩⟩,⟨⟨Z654,Z4399,Z654,Z654⟩,⟨Z1372,(R Z5038 u78 78),Z1372,Z1372⟩,⟨(R u106 Z2171 106),Z5690,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3244 127),Z7336,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3546,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z891 84),(R Z4744 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1600,(R Z5352 u102 102),Z1600,Z1600⟩,⟨(R u121 Z2541 121),Z5864,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3806,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1076,Z4869,Z1076,Z1076⟩,⟨Z1813,Z5476,Z1813,Z1813⟩,⟨(R Z2745 u61 61),(R Z6891 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z529,Z4195,Z529,Z529⟩,⟨Z1232,(R Z4972 u78 78),Z1232,Z1232⟩,⟨(R u7 Z1990 7),(R Z5605 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2928,(R (R Z7135 u28 28) u116 116),Z2928,Z2928⟩⟩,⟨⟨(R u7 Z720 7),Z4478,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1393,Z5210,Z1393,Z1393⟩,⟨Z2214,(R Z5725 u102 102),Z2214,Z2214⟩,⟨(R u126 Z3305 126),Z7572,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨Z88,Z3606,Z88,Z88⟩,⟨Z915,Z4787,Z915,Z915⟩,⟨Z1654,Z5385,Z1654,Z1654⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6745 u111 111),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z364 71),Z3859,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1126,Z4887,Z1126,Z1126⟩,⟨Z1829,Z5500,Z1829,Z1829⟩,⟨(R u126 Z2816 126),(R Z6913 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z561,Z4255,Z561,Z561⟩,⟨(R u121 Z1280 121),(R (R Z4991 u78 78) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2044,Z5634,Z2044,Z2044⟩,⟨Z3018,(R Z7213 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z770,(R Z4542 u102 102),Z770,Z770⟩,⟨Z1447,Z5250,Z1447,Z1447⟩,⟨Z2260,(R Z5744 u102 102),Z2260,Z2260⟩,⟨Z3353,(R Z7676 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3647,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z998 84),Z4817,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u65 Z1703 65),Z5410,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2637,Z6795,Z2637,Z2637⟩⟩,⟨⟨(R u65 Z422 65),Z3998,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1163 71),(R Z4931 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1866 u108 108),(R Z5539 u102 102),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u127 Z2853 127),(R Z6967 u108 108),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R Z596 u108 108),Z4322,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1337 u122 122),(R (R Z5010 u78 78) u102 102),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2081,Z5672,Z2081,Z2081⟩,⟨(R u121 Z3060 121),(R Z7263 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z804,Z4635,Z804,Z804⟩,⟨(R Z1498 u125 125),Z5282,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5803,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3428,(R (R Z7751 u28 28) u111 111),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R (R Z7830 u111 111) u116 116),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),Z4710,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1582,Z5324,Z1582,Z1582⟩,⟨(R (R (R Z2502 u108 108) u110 110) u111 111),Z5838,(R (R (R Z2502 u108 108) u110 110) u111 111),(R (R (R Z2502 u108 108) u110 110) u111 111)⟩⟩,⟨⟨(R u7 Z309 7),Z3775,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1046,Z4845,Z1046,Z1046⟩,⟨Z1787,Z5452,Z1787,Z1787⟩,⟨Z2677,(R Z6876 u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u106 Z486 106),(R (R Z4078 u78 78) u102 102),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u84 Z1215 84),(R Z4957 u78 78),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1928,Z5581,Z1928,Z1928⟩,⟨(R (R Z2900 u54 54) u64 64),Z7046,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u46 Z661 46),Z4422,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1377,(R Z5043 u78 78),Z1377,Z1377⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z5696,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7393 u108 108) u116 116),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3563,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z897,(R Z4748 u78 78),Z897,Z897⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5360,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6716,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3824,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1088,Z4873,Z1088,Z1088⟩,⟨Z1817,Z5482,Z1817,Z1817⟩,⟨Z2758,Z6895,Z2758,Z2758⟩⟩,⟨⟨Z541,(R Z4209 u102 102),Z541,Z541⟩,⟨(R u57 Z1245 57),(R Z4976 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u7 Z1996 7),Z5619,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2941 57),(R (R Z7167 u108 108) u111 111),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z733 71),Z4491,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u84 Z1425 84),Z5220,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z5729 u102 102),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3321,Z7612,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3613,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z940 u20 20),Z4793,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1658,Z5392,Z1658,Z1658⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6754 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z368 71),Z3863,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1132 7),Z4892,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1833,Z5513,Z1833,Z1833⟩,⟨Z2828,Z6925,Z2828,Z2828⟩⟩,⟨⟨(R Z571 u28 28),(R Z4270 u102 102),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4996 u78 78),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2055,Z5641,Z2055,Z2055⟩,⟨(R u57 Z3032 57),(R Z7224 u111 111),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z776,Z4590,Z776,Z776⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5260 u102 102),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2295,Z5789,Z2295,Z2295⟩,⟨Z3382,(R Z7716 u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z189,Z3663,Z189,Z189⟩,⟨(R u84 Z1004 84),Z4821,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1715,Z5424,Z1715,Z1715⟩,⟨Z2656,(R Z6835 u108 108),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z430 65),Z4018,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1171 71),(R Z4935 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5556,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2858,(R Z6978 u108 108),Z2858,Z2858⟩⟩,⟨⟨Z609,Z4335,Z609,Z609⟩,⟨Z1341,(R Z5024 u78 78),Z1341,Z1341⟩,⟨(R u57 Z2097 57),Z5676,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7283 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z808 u78 78),Z4651,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u126 Z1535 126),Z5287,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2412,Z5808,Z2412,Z2412⟩,⟨Z3443,(R (R (R Z7763 u28 28) u108 108) u111 111),Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3469,(R Z7801 u116 116),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),Z4663,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1553,Z5293,Z1553,Z1553⟩,⟨(R Z2427 u63 63),Z5818,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨Z247,Z3696,Z247,Z247⟩,⟨(R u84 Z1017 84),Z4831,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u106 Z1740 106),Z5435,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2661 u116 116),(R (R Z6845 u28 28) u111 111),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z443,Z4034,Z443,Z443⟩,⟨Z1191,(R (R Z4941 u78 78) u102 102),Z1191,Z1191⟩,⟨Z1897,Z5563,Z1897,Z1897⟩,⟨(R u127 Z2865 127),(R (R Z6999 u28 28) u116 116),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z644,Z4347,Z644,Z644⟩,⟨(R Z1363 u28 28),(R Z5030 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5682,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),Z7299,(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3524,(R Z7845 u108 108),(R u65 Z32 65)⟩,⟨Z871,(R Z4736 u78 78),Z871,Z871⟩,⟨(R u127 Z1588 127),(R Z5341 u102 102),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u57 Z2509 57),Z5845,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z316 7),Z3784,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1058,(R Z4852 u102 102),Z1058,Z1058⟩,⟨Z1792,(R Z5459 u102 102),Z1792,Z1792⟩,⟨Z2719,Z6884,Z2719,Z2719⟩⟩,⟨⟨Z515,(R Z4103 u78 78),Z515,Z515⟩,⟨Z1222,(R Z4962 u78 78),Z1222,Z1222⟩,⟨(R u46 Z1939 46),Z5594,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2913,Z7068,Z2913,Z2913⟩⟩,⟨⟨Z705,Z4446,Z705,Z705⟩,⟨Z1386,(R Z5049 u78 78),Z1386,Z1386⟩,⟨Z2198,(R Z5717 u102 102),Z2198,Z2198⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7470 u108 108),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z904 84),Z4777,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1638,(R Z5367 u102 102),Z1638,Z1638⟩,⟨Z2564,(R Z6727 u108 108),Z2564,Z2564⟩⟩,⟨⟨(R u7 Z341 7),Z3830,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1103,Z4879,Z1103,Z1103⟩,⟨Z1822,Z5488,Z1822,Z1822⟩,⟨(R Z2770 u125 125),Z6900,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z547,Z4226,Z547,Z547⟩,⟨(R u121 Z1268 121),(R Z4983 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2016 71),Z5625,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),Z7195,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4523 u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1433,Z5232,Z1433,Z1433⟩,⟨Z2247,(R Z5735 u102 102),Z2247,Z2247⟩,⟨Z3333,(R (R Z7627 u108 108) u111 111),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z141,Z3619,Z141,Z141⟩,⟨(R u84 Z947 84),Z4804,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1689 65),Z5398,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,Z6772,Z2619,Z2619⟩⟩,⟨⟨(R u1 Z389 1),Z3881,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),(R Z4921 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1838,Z5524,Z1838,Z1838⟩,⟨Z2838,Z6939,Z2838,Z2838⟩⟩,⟨⟨Z578,Z4290,Z578,Z578⟩,⟨Z1320,(R (R Z5003 u78 78) u102 102),Z1320,Z1320⟩,⟨Z2074,(R Z5655 u102 102),Z2074,Z2074⟩,⟨(R u121 Z3047 121),(R Z7244 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z783,Z4606,Z783,Z783⟩,⟨Z1484,(R Z5265 u102 102),Z1484,Z1484⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z5794,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3390,(R (R Z7737 u28 28) u108 108),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3488,(R Z7819 u108 108),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z4678,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1559,Z5301,Z1559,Z1559⟩,⟨Z2463,Z5823,Z2463,Z2463⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z3742,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4835,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u106 Z1753 106),Z5441,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2665,(R Z6859 u108 108),Z2665,Z2665⟩⟩,⟨⟨(R Z462 u42 42),(R Z4057 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1203 u20 20),(R Z4946 u78 78),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z1919 u69 69) u102 102),Z5568,(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,⟨Z2874,(R Z7020 u116 116),Z2874,Z2874⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),Z4391,(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1368,(R Z5034 u78 78),Z1368,Z1368⟩,⟨(R u121 Z2125 121),Z5687,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3208 126),Z7320,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3531,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z884,(R (R Z4740 u78 78) u102 102),Z884,Z884⟩,⟨(R u127 Z1595 127),Z5346,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u57 Z2524 57),Z5857,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z321 71),Z3801,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1073 u69 69),(R Z4856 u102 102),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1803,Z5473,Z1803,Z1803⟩,⟨(R (R Z2741 u54 54) u61 61),Z6888,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z523,(R Z4111 u78 78),Z523,Z523⟩,⟨(R u84 Z1226 84),(R (R Z4968 u78 78) u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u7 Z1984 7),(R Z5602 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2925 u116 116),(R Z7078 u108 108),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u7 Z714 7),Z4458,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1390,(R Z5197 u102 102),Z1390,Z1390⟩,⟨Z2210,(R Z5721 u102 102),Z2210,Z2210⟩,⟨(R u126 Z3302 126),(R Z7518 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z908,Z4781,Z908,Z908⟩,⟨Z1646,Z5382,Z1646,Z1646⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6738 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z361 71),Z3837,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1123,Z4884,Z1123,Z1123⟩,⟨Z1826,Z5496,Z1826,Z1826⟩,⟨(R u126 Z2807 126),Z6906,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z553,Z4239,Z553,Z553⟩,⟨(R u121 Z1276 121),(R Z4987 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2036,Z5629,Z2036,Z2036⟩,⟨(R u121 Z2962 121),Z7204,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z764,(R Z4534 u102 102),Z764,Z764⟩,⟨(R u84 Z1438 84),Z5245,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2251,(R Z5740 u102 102),Z2251,Z2251⟩,⟨Z3341,(R (R Z7648 u28 28) u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3642,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z958,Z4809,Z958,Z958⟩,⟨(R u65 Z1698 65),Z5405,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,(R Z6789 u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z415 65),Z3982,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1149 7),(R Z4928 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1851,(R Z5535 u102 102),Z1851,Z1851⟩,⟨(R Z2850 u63 63),Z6959,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z589,Z4306,Z589,Z589⟩,⟨Z1328,(R (R Z5007 u78 78) u102 102),Z1328,Z1328⟩,⟨(R Z2078 u102 102),(R Z5659 u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z7254 u28 28) u111 111),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z801,Z4625,Z801,Z801⟩,⟨(R Z1495 u125 125),Z5279,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5799,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3422,(R (R Z7746 u28 28) u116 116),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R Z7825 u116 116),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),Z4686,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1579 u63 63),Z5319,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2472,Z5832,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z305 7),Z3754,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1038,Z4842,Z1038,Z1038⟩,⟨Z1765,Z5447,Z1765,Z1765⟩,⟨Z2671,(R Z6866 u111 111),Z2671,Z2671⟩⟩,⟨⟨Z480,(R Z4063 u78 78),Z480,Z480⟩,⟨(R u84 Z1209 84),(R Z4953 u78 78),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z1923 u69 69),Z5575,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2888,(R Z7036 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u46 Z656 46),Z4407,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1373,(R Z5039 u78 78),Z1373,Z1373⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z5691,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨(R u127 Z3246 127),Z7337,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3547,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z892 84),(R Z4745 u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1606,Z5354,Z1606,Z1606⟩,⟨(R u121 Z2542 121),Z5866,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3818,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1077,Z4870,Z1077,Z1077⟩,⟨Z1814,Z5477,Z1814,Z1814⟩,⟨Z2748,Z6892,Z2748,Z2748⟩⟩,⟨⟨Z535,Z4199,Z535,Z535⟩,⟨Z1235,(R Z4973 u78 78),Z1235,Z1235⟩,⟨(R u7 Z1992 7),(R Z5606 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2929 u116 116),(R Z7154 u108 108),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u7 Z722 7),Z4482,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1421,(R Z5211 u102 102),Z1421,Z1421⟩,⟨Z2230,(R Z5726 u102 102),Z2230,Z2230⟩,⟨(R u126 Z3306 126),(R Z7590 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3609,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,(R Z4788 u102 102),Z917,Z917⟩,⟨Z1655,Z5387,Z1655,Z1655⟩,⟨Z2596,(R Z6746 u116 116),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z365 71),Z3860,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1127,Z4889,Z1127,Z1127⟩,⟨Z1830,Z5501,Z1830,Z1830⟩,⟨(R Z2821 u102 102),(R Z6915 u116 116),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨Z564,Z4259,Z564,Z564⟩,⟨Z1282,(R Z4993 u78 78),Z1282,Z1282⟩,⟨Z2047,Z5638,Z2047,Z2047⟩,⟨(R u57 Z3020 57),(R Z7217 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z771,(R Z4543 u102 102),Z771,Z771⟩,⟨Z1458,Z5253,Z1458,Z1458⟩,⟨Z2261,(R Z5745 u102 102),Z2261,Z2261⟩,⟨Z3355,(R (R Z7683 u108 108) u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3649,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z999 84),Z4818,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u65 Z1704 65),Z5415,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2651,(R Z6814 u108 108),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z424 65),Z4002,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1165 71),(R Z4932 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1867 u116 116),Z5551,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2854,(R Z6969 u116 116),Z2854,Z2854⟩⟩,⟨⟨(R Z597 u108 108),(R Z4326 u102 102),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1338 u122 122),(R Z5021 u78 78),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2082 u102 102),Z5673,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3071,(R Z7268 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R Z805 u78 78),Z4642,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R Z1499 u125 125),Z5283,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5804,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3430,(R (R Z7752 u28 28) u116 116),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3506,(R (R Z7837 u108 108) u111 111),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),Z4711,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u127 Z1583 127),Z5332,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u111 111),Z5839,(R (R (R Z2503 u108 108) u110 110) u111 111),(R (R (R Z2503 u108 108) u110 110) u111 111)⟩⟩,⟨⟨(R u7 Z310 7),Z3776,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1049,Z4846,Z1049,Z1049⟩,⟨Z1788,(R Z5455 u102 102),Z1788,Z1788⟩,⟨Z2678,(R (R Z6878 u108 108) u111 111),Z2678,Z2678⟩⟩,⟨⟨(R Z487 u78 78),(R Z4086 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1217,(R Z4958 u78 78),Z1217,Z1217⟩,⟨(R u46 Z1929 46),(R Z5587 u102 102),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7049 u108 108),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z663,(R Z4426 u102 102),Z663,Z663⟩,⟨Z1378,(R Z5044 u78 78),Z1378,Z1378⟩,⟨Z2189,Z5698,Z2189,Z2189⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),(R Z7419 u108 108),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3564,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z899,(R Z4749 u78 78),Z899,Z899⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5361,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),Z6717,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3825,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4874,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1818,Z5483,Z1818,Z1818⟩,⟨Z2761,Z6896,Z2761,Z2761⟩⟩,⟨⟨Z543,(R Z4210 u102 102),Z543,Z543⟩,⟨(R u57 Z1248 57),(R Z4977 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1997 7),Z5620,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),(R (R Z7168 u108 108) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z736 71),Z4494,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1427,(R Z5224 u102 102),Z1427,Z1427⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z5730 u102 102),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3322,(R Z7614 u108 108),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3614,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z941 u20 20),Z4794,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u1 Z1663 1),Z5393,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6757,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z369 71),Z3864,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1135 7),Z4894,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1834,Z5515,Z1834,Z1834⟩,⟨Z2829,Z6926,Z2829,Z2829⟩⟩,⟨⟨(R Z572 u28 28),(R Z4271 u102 102),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4997 u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2061,Z5643,Z2061,Z2061⟩,⟨(R u57 Z3033 57),Z7227,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z777,Z4594,Z777,Z777⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5261 u102 102),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u46 Z2296 46),Z5790,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3384,(R Z7723 u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3670,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1007 84),Z4822,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1724,Z5425,Z1724,Z1724⟩,⟨Z2657,(R Z6840 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u65 Z431 65),Z4022,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),(R Z4937 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1871,Z5559,Z1871,Z1871⟩,⟨(R u127 Z2859 127),(R Z6980 u116 116),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z621,Z4339,Z621,Z621⟩,⟨Z1355,(R Z5025 u78 78),Z1355,Z1355⟩,⟨(R u57 Z2099 57),Z5677,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7287 u108 108) u111 111),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z809,Z4654,Z809,Z809⟩,⟨(R u126 Z1539 126),Z5288,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2423,Z5809,Z2423,Z2423⟩,⟨Z3445,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3445,Z3445⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36220 ok36220)
