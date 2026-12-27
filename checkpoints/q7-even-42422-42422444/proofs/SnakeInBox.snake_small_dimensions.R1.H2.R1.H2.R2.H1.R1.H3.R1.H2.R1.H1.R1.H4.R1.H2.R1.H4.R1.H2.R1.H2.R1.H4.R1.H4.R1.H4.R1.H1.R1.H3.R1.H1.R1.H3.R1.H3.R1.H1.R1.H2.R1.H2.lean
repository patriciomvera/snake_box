import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s23057 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117653516058635) (lf 57349) (lf 57349)) (node (lf 1035923583015338118) (lf 8855464075059188760628) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490487432) (lf 6272568599774962565128) (lf 13490487432) (lf 13490487432)) (node (lf 2007219) (lf 972868784883367974) (lf 2007219) (lf 2007219))) (node (node (lf 1400971) (lf 1116978477548142616) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 918844280247222336) (lf 4228243495) (lf 4228243495)) (node (lf 12544182333624451366932) (lf 882780300735184904) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3244303)) (node (node (lf 46732801187861) (lf 1080980466318344216) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957927) (lf 8486457149184428113996) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558295504352788506) (lf 6789140490831622602772) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195211)) (node (node (lf 12684861595) (lf 810742495222071340) (lf 12684861595) (lf 12684861595)) (node (lf 5570617411) (lf 1103500666028621846) (lf 5570617411) (lf 5570617411)) (node (lf 135255904018658) (lf 972859989864153110) (lf 135255904018658) (lf 135255904018658)) (lf 116553869885451))) (node (node (node (lf 1204363) (lf 918844284475113544) (lf 1204363) (lf 1204363)) (node (lf 7046832165) (lf 1116992771199549494) (lf 7046832165) (lf 7046832165)) (node (lf 44535388872717) (lf 8191047997842755108872) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147447) (lf 7231979461982978293816) (lf 8121147447) (lf 8121147447))) (node (node (lf 7527046286980775231620) (lf 900818886352863256) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446957) (lf 1035944469373550656) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106587207) (lf 5682263784414951669772) (lf 48934106587207) (lf 48934106587207)) (lf 3162395)) (node (node (lf 954862087519248516) (lf 1117024657037197336) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362543159) (lf 8486529211176512684116) (lf 4362543159) (lf 4362543159)) (node (lf 14832804045) (lf 7231952420594004721684) (lf 14832804045) (lf 14832804045)) (lf 3227993)) (node (node (lf 6375596055) (lf 1080958476085624876) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289283) (lf 1103489672657010736) (lf 117111747289283) (lf 117111747289283)) (node (lf 66528037642341) (lf 972862187813601306) (lf 66528037642341) (lf 66528037642341)) (lf 85770362912779))) (node (node (node (lf 9463472261) (lf 116556688949259) (lf 9463472261) (lf 9463472261)) (node (lf 11611234467) (lf 954863185017077814) (lf 11611234467) (lf 11611234467)) (node (lf 5302214727) (lf 747672310303211528) (lf 5302214727) (lf 5302214727)) (node (lf 136905708437688) (lf 972881979022901310) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1695903) (lf 100064014286872) (lf 1695903) (lf 1695903)) (node (lf 12148170915) (lf 1080989262411497536) (lf 12148170915) (lf 12148170915)) (node (lf 1108007568621101206) (lf 693631313126834188) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3522861)) (node (node (lf 13745439023113) (lf 85766202408988) (lf 13745439023113) (lf 13745439023113)) (node (lf 136901614297269) (lf 1026940570264436826) (lf 136901614297269) (lf 136901614297269)) (node (lf 14899970264) (lf 81370840432660) (lf 14899970264) (lf 14899970264)) (lf 3424613)) (node (node (lf 11208532131) (lf 954862082686664756) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 16442523718) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15168258218) (lf 855774094523088932) (lf 15168258218) (lf 15168258218)) (lf 1080962874132037643))) (node (node (node (lf 1368199) (lf 1117024658043895920) (lf 1368199) (lf 1368199)) (node (lf 103915460059277) (lf 125351036977210) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107619411) (lf 7231952413996934955016) (lf 6107619411) (lf 6107619411)) (node (lf 3195139) (lf 972888577166475338) (lf 3195139) (lf 3195139))) (node (node (lf 1543675923) (lf 954873077803057176) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 954873080621727816) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384981) (lf 7969849200743446724620) (lf 14564384981) (lf 14564384981)) (lf 3522875)) (node (node (lf 85232590957989897410068490) (lf 8412670146501176623132) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956091) (lf 1103483072902791176) (lf 69823350956091) (lf 69823350956091)) (node (lf 13134550210374361710628) (lf 792716004769005590) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3449251)) (node (node (lf 99517413499013) (lf 900818889976905780) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964745) (lf 8190984947447971807240) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856716849) (lf 7231952430489609371686) (lf 62129856716849) (lf 62129856716849)) (lf 109955995090955)))) (node (node (node (node (lf 548883) (lf 125351036977163) (lf 548883) (lf 548883)) (node (lf 3288653861) (lf 1035926878798266420) (lf 3288653861) (lf 3288653861)) (node (lf 50033081294923) (lf 675614716265152520) (lf 50033081294923) (lf 50033081294923)) (node (lf 1859795) (lf 792726999885283370) (lf 1859795) (lf 1859795))) (node (node (lf 80999653353768227677749252) (lf 94562295316504) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 1026930672914726976) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530389) (lf 999873890375745544) (lf 119311307530389) (lf 119311307530389)) (lf 3178773)) (node (node (lf 99516339626131) (lf 1035945568885194776) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669463) (lf 981896877409255500) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245001371) (lf 8191093040436098662420) (lf 122610245001371) (lf 122610245001371)) (lf 3539277)) (node (node (lf 103914386186381) (lf 819749694074175532) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235326147) (lf 1103478676735262756) (lf 15235326147) (lf 15235326147)) (node (lf 135255904018598) (lf 7010510430214329516058) (lf 135255904018598) (lf 135255904018598)) (lf 126452897726488))) (node (node (node (lf 1597587) (lf 1035937874786959432) (lf 1597587) (lf 1597587)) (node (lf 3825606665) (lf 963870381587300406) (lf 3825606665) (lf 3825606665)) (node (lf 112713566560397) (lf 6789140484234552836104) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798647) (lf 882806687403638840) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187979) (lf 1080962874132037656) (lf 1187979) (lf 1187979)) (node (lf 97318457409680) (lf 981902372551442496) (lf 97318457409680) (lf 97318457409680)) (node (lf 47834326425623) (lf 6493920523659648335884) (lf 47834326425623) (lf 47834326425623)) (lf 3375389)) (node (node (lf 47832447000599) (lf 7822194192156302082076) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120639543) (lf 8855473099850629562452) (lf 8120639543) (lf 8120639543)) (node (lf 69825364451415) (lf 7969849205141493235732) (lf 69825364451415) (lf 69825364451415)) (lf 3440987)) (node (node (lf 1564831) (lf 8855355984270085161004) (lf 1564831) (lf 1564831)) (node (lf 112713432342661) (lf 1103486374658949176) (lf 112713432342661) (lf 112713432342661)) (node (lf 8121032805) (lf 747687705076613156) (lf 8121032805) (lf 8121032805)) (lf 954857684640038923))) (node (node (node (lf 10000375941) (lf 1035945571368353878) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 8855464076158700388406) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 765686708141637640) (lf 7449731143) (lf 7449731143)) (node (lf 2007229) (lf 107757508804676) (lf 2007229) (lf 2007229))) (node (node (lf 1140957193) (lf 8456192024) (lf 1140957193) (lf 1140957193)) (node (lf 1482805) (lf 1117019159478976576) (lf 1482805) (lf 1482805)) (node (lf 66526426882133) (lf 6493992581253686394892) (lf 66526426882133) (lf 66526426882133)) (lf 3473717)) (node (node (lf 48929945346057) (lf 900805692213428252) (lf 48929945346057) (lf 48929945346057)) (node (lf 16644513974) (lf 8855473108646722584676) (lf 16644513974) (lf 16644513974)) (node (lf 1876195) (lf 7969687076654419230742) (lf 1876195) (lf 1876195)) (lf 3359079)) (node (node (lf 11476983971) (lf 918833285130879028) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 1103512765085892696) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826572574767) (lf 972867685371658276) (lf 69826572574767) (lf 69826572574767)) (lf 100064886734902))) (node (node (node (lf 79174032212100) (lf 774704900767711256) (lf 79174032212100) (lf 79174032212100)) (node (lf 846773498580123812) (lf 8456241210) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14295916691) (lf 7231979435594699227144) (lf 14295916691) (lf 14295916691)) (lf 3547567)) (node (node (lf 10403094675) (lf 109959619084312) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424645268) (lf 981894678385999944) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16711885015) (lf 909804095912099852) (lf 16711885015) (lf 16711885015)) (lf 3178821)) (node (node (lf 8043492070650799079562) (lf 954848891365916700) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015575691422) (lf 134699302060040) (lf 105015575691422) (lf 105015575691422)) (node (lf 134155788370116) (lf 855766397270605846) (lf 134155788370116) (lf 134155788370116)) (lf 3416479)) (node (node (lf 810742502000967812) (lf 8043735278220454035508) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120437257) (lf 6124985639985762959368) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175186096) (lf 7969822193439333613606) (lf 16175186096) (lf 16175186096)) (lf 117656804573242)))) (node (node (node (node (lf 1138821) (lf 126453166161984) (lf 1138821) (lf 1138821)) (node (lf 3825606695) (lf 100059853570102) (lf 3825606695) (lf 3825606695)) (node (lf 13758980291) (lf 6051225685288554807304) (lf 13758980291) (lf 13758980291)) (node (lf 2040053) (lf 855780691592855600) (lf 2040053) (lf 2040053))) (node (node (lf 112711552868493) (lf 981879282806915096) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226795) (lf 109959619084352) (lf 12819226795) (lf 12819226795)) (node (lf 119311307415701) (lf 909801898499457032) (lf 119311307415701) (lf 119311307415701)) (lf 3326229)) (node (node (lf 117108525670533) (lf 1117012562409111576) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 1117004866230616140) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 990912328639266970) (lf 7010510426915794632724) (lf 990912328639266970) (lf 990912328639266970)) (lf 3375445)) (node (node (lf 14832345237) (lf 1116987273641410604) (lf 14832345237) (lf 14832345237)) (node (lf 55530505183301) (lf 1103492970386636836) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273498697) (lf 7969786158045244817434) (lf 57731273498697) (lf 57731273498697)) (lf 9060728856))) (node (node (node (lf 1409359877) (lf 963882479503720524) (lf 1409359877) (lf 1409359877)) (node (lf 10920940896786848202788) (lf 1080963973643763766) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 120960038027404) (lf 738665111048454152) (lf 120960038027404) (lf 120960038027404)) (node (lf 16712130743) (lf 972878680488017976) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695889) (lf 100059853537304) (lf 1695889) (lf 1695889)) (node (lf 131953275027600) (lf 1117010363385823296) (lf 131953275027600) (lf 131953275027600)) (node (lf 119311441748119) (lf 7453151215494289850380) (lf 119311441748119) (lf 119311441748119)) (lf 3522845)) (node (node (lf 84023517546408279781031942) (lf 8412526031313100505116) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 66524816023605) (lf 1080980467258097748) (lf 66524816023605) (lf 66524816023605)) (node (lf 105785658223678075989245982) (lf 7969876226739257507860) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3162463)) (node (node (lf 14966579355) (lf 8855464070661142249516) (lf 14966579355) (lf 14966579355)) (node (lf 125908377247941) (lf 1103500668310323256) (lf 125908377247941) (lf 125908377247941)) (node (lf 7584161865) (lf 6789194542823244169252) (lf 7584161865) (lf 7584161865)) (lf 819754097288069172))) (node (node (node (lf 13221666949) (lf 1035953267949748324) (lf 13221666949) (lf 13221666949)) (node (lf 1351106279510458380) (lf 1035927978309894198) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040845519) (lf 6789194527430081380360) (lf 16040845519) (lf 16040845519)) (node (lf 69826438225983) (lf 972885277557784644) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5436219409) (lf 117653516058648) (lf 5436219409) (lf 5436219409)) (node (lf 1387137825643986964) (lf 136347898544192) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426882073) (lf 6789149493632830849036) (lf 66526426882073) (lf 66526426882073)) (lf 3408183)) (node (node (lf 48932092846089) (lf 1116978477548437532) (lf 48932092846089) (lf 48932092846089)) (node (lf 1414162721943142426) (lf 1080989263351119972) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007363) (lf 6789149499130388987926) (lf 15504007363) (lf 15504007363)) (lf 3285391)) (node (node (lf 55528894275619) (lf 1026919677798383668) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535120453701) (lf 5682227753418909384712) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175194287) (lf 6789167522324991524902) (lf 16175194287) (lf 16175194287)) (lf 981884783653765174))) (node (node (node (lf 109960827576452) (lf 900805692213133336) (lf 109960827576452) (lf 109960827576452)) (node (lf 846773498580074636) (lf 116556688949306) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698569923) (lf 7969849198544423469064) (lf 14698569923) (lf 14698569923)) (lf 3260681)) (node (node (lf 12013723795) (lf 1026932871938015256) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 1026930674659786824) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903762026697) (lf 972854492306014220) (lf 136903762026697) (lf 136903762026697)) (lf 3162439)) (node (node (lf 1286173) (lf 8855419025868775440412) (lf 1286173) (lf 1286173)) (node (lf 105015575691422) (lf 134699570495500) (lf 105015575691422) (lf 105015575691422)) (node (lf 1892455) (lf 855766399552307222) (lf 1892455) (lf 1892455)) (lf 94560952975371)) (node (node (lf 8412526040113556504708) (lf 954862085505450036) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852041) (lf 7231790284410349322248) (lf 48933703852041) (lf 48933703852041)) (node (lf 974899) (lf 855775193363628070) (lf 974899) (lf 974899)) (lf 126453166161978)))) (node (node (node (node (lf 1138823) (lf 136348770959424) (lf 1138823) (lf 1138823)) (node (lf 7046897703) (lf 963870381587251254) (lf 7046897703) (lf 7046897703)) (node (lf 1679437) (lf 693629114103578632) (lf 1679437) (lf 1679437)) (node (lf 2023543) (lf 7969903263730184568880) (lf 2023543) (lf 2023543))) (node (node (lf 6346382602072256233604) (lf 94566456066072) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 112158642372672) (lf 16040583343) (lf 16040583343)) (node (lf 9002984002601856041108) (lf 972852293282758664) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3277079)) (node (node (lf 954848892909928580) (lf 125352782102552) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35737953558581) (lf 963886876946251860) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832853149) (lf 792714903646765076) (lf 14832853149) (lf 14832853149)) (lf 3490133)) (node (node (lf 2080595991) (lf 963864884029161516) (lf 2080595991) (lf 2080595991)) (node (lf 97926681079912863791333380) (lf 134701181108260) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584161895) (lf 7969849208440028119066) (lf 7584161895) (lf 7584161895)) (lf 954848891969896476))) (node (node (node (lf 4630618117) (lf 1026937272601968724) (lf 4630618117) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 8412634131997808754742) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 6494001586253917896712) (lf 5436465227) (lf 5436465227)) (node (lf 2039929) (lf 7969876249829001691198) (lf 2039929) (lf 2039929))) (node (node (lf 1302663) (lf 981884780365135896) (lf 1302663) (lf 1302663)) (node (lf 3959857203) (lf 1080983764853276736) (lf 3959857203) (lf 3959857203)) (node (lf 1108007568621101266) (lf 666609717644263436) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3195179)) (node (node (lf 819742003734659206) (lf 819740897981153308) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362543129) (lf 9150666042126304673878) (lf 4362543129) (lf 4362543129)) (node (lf 1004422578034032798) (lf 81370840350740) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3342687)) (node (node (lf 1302685) (lf 1116987274044571692) (lf 1302685) (lf 1302685)) (node (lf 8412670172896167502018) (lf 134703328313412) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040681643) (lf 792723699739787300) (lf 16040681643) (lf 16040681643)) (lf 954862082686615563))) (node (node (node (lf 188423) (lf 1080990363466727526) (lf 188423) (lf 188423)) (node (lf 103915728511147) (lf 112155286831162) (lf 103915728511147) (lf 103915728511147)) (node (lf 12396716465226540220432) (lf 7969786148149640167432) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 991345) (lf 122052099571782) (lf 991345) (lf 991345))) (node (node (lf 1187977) (lf 131948912050200) (lf 1187977) (lf 1187977)) (node (lf 103916265447589) (lf 7896161336625625464904) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426767385) (lf 7969786150348663422988) (lf 66526426767385) (lf 66526426767385)) (lf 3391803)) (node (node (lf 1269787) (lf 9150485866255372320796) (lf 1269787) (lf 1269787)) (node (lf 103915929829532) (lf 1117024657439916144) (lf 103915929829532) (lf 103915929829532)) (node (lf 1876069) (lf 7969741119849947774998) (lf 1876069) (lf 1876069)) (lf 3391859)) (node (node (lf 55528894341157) (lf 98964502741044) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852103) (lf 7010393326728413020168) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911023) (lf 6789194543922755797030) (lf 16040911023) (lf 16040911023)) (lf 1035927979182309430))) (node (node (node (lf 352267) (lf 981870486713761816) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 125352782102586) (lf 7449485359) (lf 7449485359)) (node (lf 46734814781461) (lf 7453367386077380771848) (lf 46734814781461) (lf 46734814781461)) (lf 3244301)) (node (node (lf 29139004497941) (lf 963886874261880856) (lf 29139004497941) (lf 29139004497941)) (node (lf 93694038668630720082395158) (lf 9150666034429723279432) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 52232909840411) (lf 675621313334919188) (lf 52232909840411) (lf 52232909840411)) (lf 3342663)) (node (node (lf 1279038238836817932) (lf 1026906485403975708) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1441187619047669808) (lf 134700107169812) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 61029808136231) (lf 82468741365782) (lf 61029808136231) (lf 61029808136231)) (lf 4295163915)) (node (node (lf 100617059360931) (lf 8486484157588052852788) (lf 100617059360931) (lf 100617059360931)) (node (lf 99135754527527676485861384) (lf 7969660047360073564168) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1666396739890462770) (lf 855775195645329446) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 109960223064128))))) (node (node (node (node (node (lf 155653) (lf 117657073008704) (lf 155653) (lf 155653)) (node (lf 1035927981061849222) (lf 9150611980239078457396) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14497161352) (lf 7010438362724686807048) (lf 14497161352) (lf 14497161352)) (node (lf 2023651) (lf 91266445082662) (lf 2023651) (lf 2023651))) (node (node (lf 1663115) (lf 85770362912792) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 954873077803057216) (lf 7449468967) (lf 7449468967)) (node (lf 1531270608053633044) (lf 909801896486158344) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260687)) (node (node (lf 83417800140907063963435012) (lf 1117009263874179096) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015777091751) (lf 9150539935839179931724) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287405265141786) (lf 7010501419716539875348) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3244363)) (node (node (lf 14832345243) (lf 7822230229749414133804) (lf 14832345243) (lf 14832345243)) (node (lf 6644359235) (lf 134700241584150) (lf 6644359235) (lf 6644359235)) (node (lf 1108016365720846502) (lf 6493992588950267789338) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 116557561364504))) (node (node (node (lf 1335435) (lf 981894679258415176) (lf 1335435) (lf 1335435)) (node (lf 3825508361) (lf 900819985864589366) (lf 3825508361) (lf 3825508361)) (node (lf 1495237412451287052) (lf 6125057697579801018376) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8523800679) (lf 855785088968278072) (lf 8523800679) (lf 8523800679))) (node (node (lf 253969) (lf 918833285130780696) (lf 253969) (lf 253969)) (node (lf 7583834161) (lf 1080980466318344256) (lf 7583834161) (lf 7583834161)) (node (lf 48934106587159) (lf 6051198665889813790732) (lf 48934106587159) (lf 48934106587159)) (lf 3195163)) (node (node (lf 1237015) (lf 131949851967512) (lf 1237015) (lf 1237015)) (node (lf 35737953558553) (lf 8855464092651374805076) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832803997) (lf 828743700665794580) (lf 14832803997) (lf 14832803997)) (lf 3277145)) (node (node (lf 6375858207) (lf 1116987273641459756) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311491) (lf 134701986218032) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454227529) (lf 6494001601647080685604) (lf 62129454227529) (lf 62129454227529)) (lf 810742494416699403))) (node (node (node (lf 10000343173) (lf 981902375571374166) (lf 10000343173) (lf 10000343173)) (node (lf 783720904639398026) (lf 963870384271835190) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 747672311913824264) (lf 6375989323) (lf 6375989323)) (node (lf 1121531563521802424) (lf 104460584615998) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1695919) (lf 4295442456) (lf 1695919) (lf 1695919)) (node (lf 12148170899) (lf 1117018059967332416) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568553951382) (lf 7969687071156861091852) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3375413)) (node (node (lf 31337759301653) (lf 954848888547131420) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416630964) (lf 1035947769519194202) (lf 12416630964) (lf 12416630964)) (node (lf 1859683) (lf 972858890352525332) (lf 1859683) (lf 1859683)) (lf 3457381)) (node (node (lf 11476967587) (lf 1116991671687921716) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172896167501956) (lf 16442523728) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1957999) (lf 7969849213937586257956) (lf 1957999) (lf 1957999)) (lf 98965107228724))) (node (node (node (lf 1122313) (lf 136348502573176) (lf 1122313) (lf 1122313)) (node (lf 103915728511141) (lf 126450682822714) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430150867) (lf 828737102924939272) (lf 14430150867) (lf 14430150867)) (node (lf 3227907) (lf 118754235842640) (lf 3227907) (lf 3227907))) (node (node (lf 1812111379) (lf 963880277192015896) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 9150548940839411433544) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441764553) (lf 882782499758440460) (lf 119311441764553) (lf 119311441764553)) (lf 3350935)) (node (node (lf 87421711769747) (lf 8486457122796149047324) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823350956087) (lf 1103489669972656136) (lf 69823350956087) (lf 69823350956087)) (node (lf 1603336999258325028) (lf 7010591492808599076886) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473785)) (node (node (lf 125906229502117) (lf 8412634130898297126964) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259986953) (lf 630578721601978376) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454063665) (lf 828753595599355942) (lf 62129454063665) (lf 62129454063665)) (lf 109960491499578)))) (node (node (node (node (lf 548899) (lf 125353654517824) (lf 548899) (lf 548899)) (node (lf 3825524773) (lf 9150666023434607001652) (lf 3825524773) (lf 3825524773)) (node (lf 99739700883462732043010058) (lf 7969669054559328321544) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859763) (lf 828755796904312874) (lf 1859763) (lf 1859763))) (node (node (lf 81000833945388945089052676) (lf 900814488306286616) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819243183) (lf 1035937872303685696) (lf 12819243183) (lf 12819243183)) (node (lf 121510330785941) (lf 74773770584072) (lf 121510330785941) (lf 121510330785941)) (lf 3195157)) (node (node (lf 117108525670547) (lf 1080981565829988376) (lf 117108525670547) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 8486529206778466173004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999920078253867210) (lf 8781388850795878055956) (lf 999920078253867210) (lf 999920078253867210)) (lf 3178833)) (node (node (lf 121506572230797) (lf 819749694476828716) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161633475) (lf 1103483074781839396) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720846502) (lf 747682205236772890) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 126453166161944))) (node (node (node (lf 1597603) (lf 1080973870792310856) (lf 1597603) (lf 1597603)) (node (lf 7046897713) (lf 981884780365217846) (lf 7046897713) (lf 7046897713)) (node (lf 121509793849485) (lf 7010501413119470108680) (lf 121509793849485) (lf 121509793849485)) (node (lf 7986667575) (lf 101160439038008) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187975) (lf 1116991671687872536) (lf 1187975) (lf 1187975)) (node (lf 131953275027628) (lf 1026938369496236096) (lf 131953275027628) (lf 131953275027628)) (node (lf 52232641372183) (lf 7010429357724455305228) (lf 52232641372183) (lf 52232641372183)) (lf 3440925)) (node (node (lf 84022336846697872777953286) (lf 810733699129049116) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 66524279136281) (lf 9150621005030519259220) (lf 66524279136281) (lf 66524279136281)) (node (lf 12913288357382577635406) (lf 855765300040679444) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3473755)) (node (node (lf 1826975) (lf 8855392013067104190508) (lf 1826975) (lf 1826975)) (node (lf 125908377215173) (lf 1103489673193881656) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258185) (lf 6494019616045590200356) (lf 7047258185) (lf 7047258185)) (lf 963864884028997643))) (node (node (node (lf 11074117765) (lf 1117010364392734806) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 9150611981338590085174) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 7453250292487068925960) (lf 7449862223) (lf 7449862223)) (node (lf 1810621) (lf 972885277557702724) (lf 1810621) (lf 1810621))) (node (node (lf 3288473613) (lf 109955995140120) (lf 3288473613) (lf 3288473613)) (node (lf 1387139475112869924) (lf 126452293746752) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 48934106603545) (lf 6789140486433576091660) (lf 48934106603545) (lf 48934106603545)) (lf 3506485)) (node (node (lf 31337759285257) (lf 954848888547180572) (lf 31337759285257) (lf 31337759285257)) (node (lf 16644513972) (lf 9150621013826612281444) (lf 16644513972) (lf 16644513972)) (node (lf 15369789635) (lf 8191048005539336503318) (lf 15369789635) (lf 15369789635)) (lf 3408231)) (node (node (lf 12013854883) (lf 954862082686713908) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 134706147213416) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 110621361578709332299202606) (lf 90166933372964) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 100064618348598))) (node (node (node (lf 900799099506311300) (lf 810733698323546136) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 792728653582860428) (lf 109959619084346) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698602707) (lf 855758700689211400) (lf 14698602707) (lf 14698602707)) (lf 3178761)) (node (node (lf 12013707411) (lf 954875276826345496) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 8486529204579442917448) (lf 1499191) (lf 1499191)) (node (lf 136903762043081) (lf 8781559983183671934988) (lf 136903762043081) (lf 136903762043081)) (lf 3195205)) (node (node (lf 981871590655615114) (lf 8043744272225569259548) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12819284142) (lf 1103463281961631756) (lf 12819284142) (lf 12819284142)) (node (lf 134155788370084) (lf 855766397941694486) (lf 134155788370084) (lf 134155788370084)) (lf 3383707)) (node (node (lf 1026919682631049378) (lf 8412670159695316156468) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933166948361) (lf 6493920521460625080328) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175186096) (lf 8191183122324250886182) (lf 16175186096) (lf 16175186096)) (lf 117653516009483)))) (node (node (node (node (lf 1204357) (lf 131948912050187) (lf 1204357) (lf 1204357)) (node (lf 3288653833) (lf 900819985864540214) (lf 3288653833) (lf 3288653833)) (node (lf 14698520779) (lf 6125012661583527231496) (lf 14698520779) (lf 14698520779)) (node (lf 2007269) (lf 7969849220534656024624) (lf 2007269) (lf 2007269))) (node (node (lf 95118293049477) (lf 1026915279751708696) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 1026932871938015296) (lf 16040452267) (lf 16040452267)) (node (lf 121510330671253) (lf 972852292208951304) (lf 121510330671253) (lf 121510330671253)) (lf 3162391)) (node (node (lf 117110136348821) (lf 119855223881752) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651826838) (lf 8412679184486756958292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810651) (lf 747678908983590932) (lf 1810651) (lf 1810651)) (lf 3391829)) (node (node (lf 12684861581) (lf 94566456180780) (lf 12684861581) (lf 12684861581)) (node (lf 55531042054213) (lf 134701180911652) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047274597) (lf 792718203792261146) (lf 7047274597) (lf 7047274597)) (lf 8455913483))) (node (node (node (lf 4630585349) (lf 963886877550231636) (lf 4630585349) (lf 4630585349)) (node (lf 10920940896786177097736) (lf 1116992771199598646) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 990904631520952460) (lf 8191093033839028895752) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577781975) (lf 101162049732664) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302667) (lf 900819985864507416) (lf 1302667) (lf 1302667)) (node (lf 131953275011216) (lf 117656200593472) (lf 131953275011216) (lf 131953275011216)) (node (lf 122610110881943) (lf 666609716033650700) (lf 122610110881943) (lf 122610110881943)) (lf 3408169)) (node (node (lf 100615985488019) (lf 8855247889082935050268) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825639449) (lf 1117009264277127252) (lf 3825639449) (lf 3825639449)) (node (lf 14967070935) (lf 882786897804951572) (lf 14967070935) (lf 14967070935)) (lf 3211615)) (node (node (lf 12819095703) (lf 1026915281496997932) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289221) (lf 1103503966845255736) (lf 117111747289221) (lf 117111747289221)) (node (lf 8121032777) (lf 7010555471708161441828) (lf 8121032777) (lf 8121032777)) (lf 98960341893131))) (node (node (node (lf 13221798021) (lf 1117018060974129252) (lf 13221798021) (lf 13221798021)) (node (lf 1351104630041640972) (lf 1080963974583681078) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62127843418185) (lf 7010555456314998652936) (lf 62127843418185) (lf 62127843418185)) (node (lf 1040505) (lf 999906875724660804) (lf 1040505) (lf 1040505))) (node (node (lf 9731940489) (lf 119852807749656) (lf 9731940489) (lf 9731940489)) (node (lf 1387139475112755220) (lf 8486421118188385828936) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 66526426865737) (lf 747674510937079820) (lf 66526426865737) (lf 66526426865737)) (lf 3424567)) (node (node (lf 10330573028832560988180) (lf 85770363207708) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12685058221) (lf 1117018060370149476) (lf 12685058221) (lf 12685058221)) (node (lf 15504007331) (lf 7010510428015306260502) (lf 15504007331) (lf 15504007331)) (lf 3309935)) (node (node (lf 3557138469) (lf 1035926877187342388) (lf 3557138469) (lf 3557138469)) (node (lf 48933166964805) (lf 6051162634893771505672) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507192058063) (lf 7010528451209908797478) (lf 132507192058063) (lf 132507192058063)) (lf 1026920779659116598))) (node (node (node (lf 1138699) (lf 918820090991050776) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 1117010363385823290) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 855758702970912776) (lf 14698569875) (lf 14698569875)) (lf 3326217)) (node (node (lf 14161207443) (lf 1035940071326973976) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 8855473093253559795784) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885001) (lf 6051207677487115059220) (lf 16711885001) (lf 16711885001)) (lf 3211591)) (node (node (lf 15944730714125) (lf 9150566931048665137180) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015575691422) (lf 1103472078591655956) (lf 105015575691422) (lf 105015575691422)) (node (lf 61029942616135) (lf 882787995034877974) (lf 61029942616135) (lf 61029942616135)) (lf 98965375057944)) (node (node (lf 1026919682631049348) (lf 8043744285419708792884) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729796874249) (lf 666607516339306504) (lf 57729796874249) (lf 57729796874249)) (node (lf 811091) (lf 7453340380972290916390) (lf 811091) (lf 811091)) (lf 136348770959418)))) (node (node (node (node (lf 1204359) (lf 9060728896) (lf 1204359) (lf 1204359)) (node (lf 7046750217) (lf 1026920777309962294) (lf 7046750217) (lf 7046750217)) (node (lf 44535388921925) (lf 7453178234893030866952) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523817079) (lf 972874282441506864) (lf 8523817079) (lf 8523817079))) (node (node (lf 7526974222789667537028) (lf 819754091852234776) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 963886874261880896) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 999873891047030792) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326231)) (node (node (lf 954862087519248530) (lf 1080990361923141656) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3825655861) (lf 8855419056655101018196) (lf 3825655861) (lf 3825655861)) (node (lf 1810645) (lf 7969786154746709934100) (lf 1810645) (lf 1810645)) (lf 3539285)) (node (node (lf 4228112411) (lf 981879282807078956) (lf 4228112411) (lf 4228112411)) (node (lf 97926681115943860034904068) (lf 1103483074916057126) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500755017) (lf 8191210137324945391642) (lf 66527500755017) (lf 66527500755017)) (lf 954848892238331932))) (node (node (node (lf 2483200005) (lf 1035944471588290644) (lf 2483200005) (lf 2483200005)) (node (lf 10994466657705893576714) (lf 918834387998048310) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465223) (lf 6789149491433807593480) (lf 5436465223) (lf 5436465223)) (node (lf 13872496543862660726840) (lf 882809987549134910) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1433735) (lf 1026920777309929496) (lf 1433735) (lf 1433735)) (node (lf 3557187619) (lf 1117012562409111616) (lf 3557187619) (lf 3557187619)) (node (lf 999917878962176150) (lf 7969669056758351577100) (lf 999917878962176150) (lf 999917878962176150)) (lf 3244331)) (node (node (lf 963857191810515078) (lf 819740898383806492) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8120705081) (lf 1080981566769725526) (lf 8120705081) (lf 8120705081)) (node (lf 14967087321) (lf 909808493958610964) (lf 14967087321) (lf 14967087321)) (lf 3514795)) (node (node (lf 1286289) (lf 819754092523339828) (lf 1286289) (lf 1286289)) (node (lf 7822338331541218279556) (lf 134703328395332) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15235375275) (lf 792723701350400036) (lf 15235375275) (lf 15235375275)) (lf 954862086377865268))) (node (node (node (lf 581639) (lf 1117019160754192486) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 116553870213178) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396716465226540187664) (lf 792708308187611144) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 991297) (lf 6979977286) (lf 991297) (lf 991297))) (node (node (lf 11879456905) (lf 136347495432216) (lf 11879456905) (lf 11879456905)) (node (lf 103916265447573) (lf 8412670170690432434248) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691760790363645214744) (lf 792710507210866700) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3440955)) (node (node (lf 50031738724379) (lf 900805695837372444) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 1103458883646619656) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 747680008495218710) (lf 57731139018789) (lf 57731139018789)) (lf 3252619)) (node (node (lf 99517413499043) (lf 7822320306140008218676) (lf 99517413499043) (lf 99517413499043)) (node (lf 57729796874311) (lf 630578719320277000) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080995317645164718) (lf 792724799251415078) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 100064014286859))) (node (node (node (lf 614411) (lf 1026906483658555416) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 126452293746746) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 882780299124572168) (lf 48933972254741) (lf 48933972254741)) (lf 3326221)) (node (node (lf 46731190542357) (lf 981901273039798296) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855654) (lf 1080973870188331080) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1558297154224275530) (lf 7969669061156398088212) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3408201)) (node (node (lf 156132597465100) (lf 1035913684658733084) (lf 156132597465100) (lf 156132597465100)) (node (lf 4765294659) (lf 134700107366420) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 82470351978518) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 109960223064088)) (node (node (lf 127005875298467) (lf 8855419039062914973748) (lf 127005875298467) (lf 127005875298467)) (node (lf 119310502109321) (lf 8191020976244990836744) (lf 119310502109321) (lf 119310502109321)) (node (lf 2023669) (lf 882796793409601574) (lf 2023669) (lf 2023669)) (lf 112155286831115))))) (node (node (node (node (node (lf 548869) (lf 119852807749643) (lf 548869) (lf 548869)) (node (lf 1035927981531652230) (lf 1026919679543509044) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 118760746287240) (lf 675614715594063880) (lf 118760746287240) (lf 118760746287240)) (node (lf 2023635) (lf 999890383721447462) (lf 2023635) (lf 2023635))) (node (node (lf 1155085) (lf 810742494416699416) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 963880277192015936) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522401300) (lf 74772159971336) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3293455)) (node (node (lf 83418980732527781374738436) (lf 116556688949272) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107859607) (lf 954875279644983372) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350219) (lf 738671707447132180) (lf 122610379350219) (lf 122610379350219)) (lf 3457357)) (node (node (lf 86322065875085) (lf 8855247897879028072492) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 1103472078994309146) (lf 13624713411) (lf 13624713411)) (node (lf 130857387704486) (lf 6272640667264605274138) (lf 130857387704486) (lf 130857387704486)) (lf 117656804573208))) (node (node (node (lf 1597579) (lf 1026930675263766600) (lf 1597579) (lf 1597579)) (node (lf 7046897701) (lf 918834384642506806) (lf 7046897701) (lf 7046897701)) (node (lf 1495239061920055308) (lf 6272631650169745866760) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8523800663) (lf 855785089639366712) (lf 8523800663) (lf 8523800663))) (node (node (lf 647215) (lf 981883680853491736) (lf 647215) (lf 647215)) (node (lf 132503030849709) (lf 1117009263874179136) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232775721031) (lf 6124985642184786214924) (lf 52232775721031) (lf 52232775721031)) (lf 3244315)) (node (node (lf 47830433718291) (lf 136347898544152) (lf 47830433718291) (lf 47830433718291)) (node (lf 66524816023607) (lf 9150611997831264501844) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832738461) (lf 7969822183543728963604) (lf 14832738461) (lf 14832738461)) (lf 3342681)) (node (node (lf 1302683) (lf 94566456229932) (lf 1302683) (lf 1302683)) (node (lf 125908377182403) (lf 1103500667773452336) (lf 125908377182403) (lf 125908377182403)) (node (lf 7584161893) (lf 6789149506826970382372) (lf 7584161893) (lf 7584161893)) (lf 94561892663307))) (node (node (node (lf 11074084997) (lf 981902375839809622) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 981884782781349942) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 6494019600652427411464) (lf 7449731147) (lf 7449731147)) (node (lf 136905573990584) (lf 972881980096708670) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 7600842271574581133446) (lf 116553870163992) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388643) (lf 125352782102592) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 8781343810401557757964) (lf 1777753) (lf 1777753)) (lf 3391797)) (node (node (lf 48929945346069) (lf 1116978477548388380) (lf 48929945346069) (lf 48929945346069)) (node (lf 136351858475188) (lf 1080983765792981082) (lf 136351858475188) (lf 136351858475188)) (node (lf 6913040483) (lf 6125012669280108625942) (lf 6913040483) (lf 6913040483)) (lf 3506533)) (node (node (lf 12013838499) (lf 98964502691892) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 1103503968992739416) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826572574823) (lf 855774096133701668) (lf 69826572574823) (lf 69826572574823)) (lf 98964502642699))) (node (node (node (lf 4899151881) (lf 136347898544139) (lf 4899151881) (lf 4899151881)) (node (lf 97318390243469) (lf 131948912050234) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 828737103596027912) (lf 14698586323) (lf 14698586323)) (node (lf 3260675) (lf 122052770775120) (lf 3260675) (lf 3260675))) (node (node (lf 1812127763) (lf 1026930672914726936) (lf 1812127763) (lf 1812127763)) (node (lf 9002839869819446395028) (lf 963880279876485192) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136903762043093) (lf 972854491232124940) (lf 136903762043093) (lf 136903762043093)) (lf 3440961)) (node (node (lf 120407194820755) (lf 8855392004271011168284) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638576148527) (lf 134699301781512) (lf 34638576148527) (lf 34638576148527)) (node (lf 1603338648727093284) (lf 828744800177422358) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3187075)) (node (node (lf 125905692565637) (lf 9150503893848021368884) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852101) (lf 5534689829625983565832) (lf 48933703852101) (lf 48933703852101)) (node (lf 1974510) (lf 7453313359374526644262) (lf 1974510) (lf 1974510)) (lf 116557292929082)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726528) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548809) (lf 1080962875072053300) (lf 2617548809) (lf 2617548809)) (node (lf 12175202411205714526218) (lf 8191029983444245594120) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1728691) (lf 7010591507102250238000) (lf 1728691) (lf 1728691))) (node (node (lf 81000834017446539126980612) (lf 954857684640038936) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 1080973869248479296) (lf 16040468655) (lf 16040468655)) (node (lf 117112149942421) (lf 7969903241739952013320) (lf 117112149942421) (lf 117112149942421)) (lf 3227925)) (node (node (lf 117110136283283) (lf 1117010363385823256) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925158) (lf 9150611993433217990732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999920078253867162) (lf 6494001592850987663380) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244369)) (node (node (lf 10537312397) (lf 819749698637578284) (lf 10537312397) (lf 10537312397)) (node (lf 1613893) (lf 1103486373316771876) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 7453232287984164061210) (lf 62129454243941) (lf 62129454243941)) (lf 131948911722507))) (node (node (node (lf 7158066364012550996100) (lf 1117002668079775816) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832137) (lf 1026920777310011446) (lf 7046832137) (lf 7046832137)) (node (lf 120960038027460) (lf 738665110377365512) (lf 120960038027460) (lf 120960038027460)) (node (lf 16712130791) (lf 101162049650744) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302673) (lf 98964502642712) (lf 1302673) (lf 1302673)) (node (lf 1080961229026328720) (lf 1035945568885194816) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103367511432038939215151174) (lf 7231790286609372577804) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3473693)) (node (node (lf 84023517438318590189256710) (lf 7379508363183486566428) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362543157) (lf 1035944470984310868) (lf 4362543157) (lf 4362543157)) (node (lf 12913148743045081579550) (lf 882786895523250196) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3490139)) (node (node (lf 10671579287) (lf 8855401020266358947884) (lf 10671579287) (lf 10671579287)) (node (lf 117111478853765) (lf 134702523007032) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642313) (lf 765702101975515172) (lf 66528037642313) (lf 66528037642313)) (lf 981879282806915083))) (node (node (node (lf 13221601413) (lf 117656200593419) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 1026920779055136822) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 8191120055436793167880) (lf 14966972619) (lf 14966972619)) (node (lf 16376365244) (lf 999906875724578884) (lf 16376365244) (lf 16376365244))) (node (node (lf 5435957261) (lf 112155286831128) (lf 5435957261) (lf 5435957261)) (node (lf 1387139475112869908) (lf 1117024657037197376) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 66526426882121) (lf 738667310071709708) (lf 66526426882121) (lf 66526426882121)) (lf 3522869)) (node (node (lf 48929945329673) (lf 981870486714056732) (lf 48929945329673) (lf 48929945329673)) (node (lf 34638576050203) (lf 1035953267077333092) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789603) (lf 6493992586751244533782) (lf 15369789603) (lf 15369789603)) (lf 3457383)) (node (node (lf 15235080355) (lf 963869282075672628) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 5460866824533992112136) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194343) (lf 972867685371740196) (lf 16175194343) (lf 16175194343)) (lf 900819990092513334))) (node (node (node (lf 900799099506311300) (lf 85765799510040) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 846773498580123788) (lf 112158642372666) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14430134467) (lf 7453340364479616499720) (lf 14430134467) (lf 14430134467)) (lf 3211529)) (node (node (lf 14161191059) (lf 963882476215304216) (lf 14161191059) (lf 14161191059)) (node (lf 34638441930791) (lf 8855464086054305038408) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564368585) (lf 972854491232206860) (lf 14564368585) (lf 14564368585)) (lf 3227973)) (node (node (lf 981870491076804746) (lf 8412697168098940895260) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12819284126) (lf 1103478675124649996) (lf 12819284126) (lf 12819284126)) (node (lf 1099004218327990436) (lf 7969849206241004863510) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 9059893259)) (node (node (lf 1026915284114751620) (lf 8855392017465150701620) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259970569) (lf 6789068426640514777096) (lf 57729259970569) (lf 57729259970569)) (node (lf 1974448) (lf 828753597881057318) (lf 1974448) (lf 1974448)) (lf 119856096297018)))) (node (node (node (node (lf 1335429) (lf 136348502523968) (lf 1335429) (lf 1335429)) (node (lf 7046832167) (lf 918834384642457654) (lf 7046832167) (lf 7046832167)) (node (lf 14698504387) (lf 6272586614173472079880) (lf 14698504387) (lf 14698504387)) (node (lf 2007253) (lf 855780693203468336) (lf 2007253) (lf 2007253))) (node (node (lf 112711552835717) (lf 1035922479140667416) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226791) (lf 1035940071326974016) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406084) (lf 999873890375827464) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3211543)) (node (node (lf 117110136283269) (lf 1080989262411497496) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653868811560468630) (lf 8855401042256591503444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853205) (lf 6789194534027151147028) (lf 14832853205) (lf 14832853205)) (lf 3424597)) (node (node (lf 14832345229) (lf 900814488306450476) (lf 14832345229) (lf 14832345229)) (node (lf 55531042086981) (lf 1103500666968145956) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642343) (lf 828747000811290650) (lf 66528037642343) (lf 66528037642343)) (lf 810733704162213916))) (node (node (node (lf 1409392645) (lf 981901276059746388) (lf 1409392645) (lf 1409392645)) (node (lf 10920940896786848186376) (lf 100064014368822) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 120960037978252) (lf 738665112659066888) (lf 120960037978252) (lf 120960037978252)) (node (lf 16577781943) (lf 882809985267433534) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433739) (lf 954863182198259736) (lf 1433739) (lf 1433739)) (node (lf 1466419) (lf 1026940568519524416) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 7969660049559096819724) (lf 135804250415255) (lf 135804250415255)) (lf 3457321)) (node (node (lf 118209782145171) (lf 9150395794262824747036) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120639541) (lf 981902374967394390) (lf 8120639541) (lf 8120639541)) (node (lf 14967038159) (lf 81369229738004) (lf 14967038159) (lf 14967038159)) (lf 3277151)) (node (node (lf 14966579351) (lf 9150666019036560490540) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311429) (lf 134702523285560) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040878283) (lf 792723699068698660) (lf 16040878283) (lf 16040878283)) (lf 98965375156276))) (node (node (node (lf 1105927) (lf 1117018061242564708) (lf 1105927) (lf 1105927)) (node (lf 1351106279510409228) (lf 1116992771602710582) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12396576851988690042896) (lf 792708305905909768) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1040497) (lf 107759119499332) (lf 1040497) (lf 1040497))) (node (node (lf 1187981) (lf 125351036977176) (lf 1187981) (lf 1187981)) (node (lf 101716973740197) (lf 9150503904843137646664) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972287513) (lf 765688909446594572) (lf 48933972287513) (lf 48933972287513)) (lf 3522871)) (node (node (lf 84628054252196339615170568) (lf 7822320292945868685340) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12685058205) (lf 9150666050922397696102) (lf 12685058205) (lf 12685058205)) (node (lf 1859779) (lf 747680006213517334) (lf 1859779) (lf 1859779)) (lf 3482023)) (node (node (lf 6778363941) (lf 1080962874132135988) (lf 6778363941) (lf 6778363941)) (node (lf 57729259987013) (lf 6124949611188743929864) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507192058031) (lf 7453250308979743342630) (lf 132507192058031) (lf 132507192058031)) (lf 1026920779927552054))) (node (node (node (lf 106507) (lf 954848888546885656) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 117656200593466) (lf 3288719399) (lf 3288719399)) (node (lf 8043744303020015894674) (lf 8781505937789120135176) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3178765)) (node (node (lf 7748434236364146507923) (lf 1117004865827602456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 9150620998433449492552) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117012018962530504) (lf 7010438369321756573716) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3227975)) (node (node (lf 156132597514260) (lf 981870489130188828) (lf 156132597514260) (lf 156132597514260)) (node (lf 35738356228145) (lf 1103478675661520916) (lf 35738356228145) (lf 35738356228145)) (node (lf 61029942616103) (lf 882787995705966614) (lf 61029942616103) (lf 61029942616103)) (lf 100064618266648)) (node (node (lf 6912532515) (lf 9150548929844295155764) (lf 6912532515) (lf 6912532515)) (node (lf 57730333745161) (lf 7453151213295266594824) (lf 57730333745161) (lf 57730333745161)) (node (lf 811059) (lf 7969849215037097885734) (lf 811059) (lf 811059)) (lf 8456192011)))) (node (node (node (node (lf 1335431) (lf 8456241163) (lf 1335431) (lf 1335431)) (node (lf 3825606693) (lf 1035927976698921014) (lf 3825606693) (lf 3825606693)) (node (lf 44535388921869) (lf 693629114774667272) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147495) (lf 96764003221552) (lf 8121147495) (lf 8121147495))) (node (node (lf 7527046280383705464964) (lf 98959939239960) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477613) (lf 981901273039798336) (lf 4362477613) (lf 4362477613)) (node (lf 9003002018649834291348) (lf 1071931485487693832) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3408153)) (node (node (lf 954862087049461892) (lf 1117019159478976536) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772813337) (lf 9150566961834990714964) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810637) (lf 792714905257377812) (lf 1810637) (lf 1810637)) (lf 3359063)) (node (node (lf 6375596059) (lf 1026915279751872556) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853827) (lf 134701315325990) (lf 117111478853827) (lf 117111478853827)) (node (lf 8121032807) (lf 972862187813519386) (lf 8121032807) (lf 8121032807)) (lf 963856091224653852))) (node (node (node (lf 4630683653) (lf 1117009264881107028) (lf 4630683653) (lf 4630683653)) (node (lf 10994520702000933650442) (lf 7896161326730020814902) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6376005711) (lf 7010510420318724866056) (lf 6376005711) (lf 6376005711)) (node (lf 136905775325369) (lf 104458973921342) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695879) (lf 1035927976698888216) (lf 1695879) (lf 1695879)) (node (lf 3959873587) (lf 119855223881792) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571222) (lf 6125012663782550487052) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3457325)) (node (node (lf 963870385950048390) (lf 7822239228152575868956) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524816023577) (lf 1117010363788755030) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827033) (lf 7969903248337021779988) (lf 1827033) (lf 1827033)) (lf 3375461)) (node (node (lf 10604478608) (lf 8043600170231632674868) (lf 10604478608) (lf 10604478608)) (node (lf 8412634141899923931268) (lf 134703328591940) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15973761226) (lf 7010591500505180471332) (lf 15973761226) (lf 15973761226)) (lf 1026919677798285323))) (node (node (node (lf 1122439) (lf 126452293746699) (lf 1122439) (lf 1122439)) (node (lf 103915460059301) (lf 117653516058682) (lf 103915460059301) (lf 103915460059301)) (node (lf 5839167571) (lf 8781442887394336833544) (lf 5839167571) (lf 5839167571)) (node (lf 925761) (lf 118754235842630) (lf 925761) (lf 925761))) (node (node (lf 1450129) (lf 8456241176) (lf 1450129) (lf 1450129)) (node (lf 101716973625493) (lf 8486457146985404858440) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691900403601495359512) (lf 7010591487311040937996) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3473723)) (node (node (lf 85231410240267290920763402) (lf 9150503880653881835548) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244535) (lf 1103472077786349576) (lf 35738356244535) (lf 35738356244535)) (node (lf 1603338648727339076) (lf 792716003158392854) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3375481)) (node (node (lf 125905692565667) (lf 8412616116499787612212) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453641) (lf 7453115184498247565320) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974385) (lf 792724800862027814) (lf 1974385) (lf 1974385)) (lf 4295442443))) (node (node (node (lf 1155211) (lf 1035913683047514136) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 131949851967546) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522516036) (lf 7969876220142187741192) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3162383)) (node (node (lf 46732801155093) (lf 1026937269984591896) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 1117002667207360584) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1558297154224275482) (lf 7969687075554907602964) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3457353)) (node (node (lf 10537361557) (lf 1080949680932519964) (lf 10537361557) (lf 10537361557)) (node (lf 5033730115) (lf 1103512760522489876) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118798886) (lf 972859988790345750) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 112159246352408)) (node (node (lf 127005875364007) (lf 9150566944242804670516) (lf 127005875364007) (lf 127005875364007)) (node (lf 14497161412) (lf 666607518621007880) (lf 14497161412) (lf 14497161412)) (node (lf 2007267) (lf 91264834388006) (lf 2007267) (lf 2007267)) (lf 116553870213131))))) (node (node (node (node (node (lf 155655) (lf 119856096297024) (lf 155655) (lf 155655)) (node (lf 8486322024707295297670) (lf 9150620987438333214772) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 7453160220494521352200) (lf 1663051) (lf 1663051)) (node (lf 2023603) (lf 792726998274670634) (lf 2023603) (lf 2023603))) (node (node (lf 42334217805837) (lf 94561892663320) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702699) (lf 981894675969933376) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530437) (lf 972852292208869384) (lf 119311307530437) (lf 119311307530437)) (lf 3326223)) (node (node (lf 83418980840614172431630340) (lf 1026938369496236056) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802102669479) (lf 9150566957436944203852) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066955) (lf 738671708118220820) (lf 122610245066955) (lf 122610245066955)) (lf 3490125)) (node (node (lf 103914386186389) (lf 810742499382820908) (lf 103914386186389) (lf 103914386186389)) (node (lf 14161584323) (lf 1103475378200330276) (lf 14161584323) (lf 14161584323)) (node (lf 135255434215590) (lf 6789149501329412243482) (lf 135255434215590) (lf 135255434215590)) (lf 125351036649483))) (node (node (node (lf 1335443) (lf 1035937874518523976) (lf 1335443) (lf 1335443)) (node (lf 7046733833) (lf 954863182198341686) (lf 7046733833) (lf 7046733833)) (node (lf 121509793849541) (lf 6493992579054663139336) (lf 121509793849541) (lf 121509793849541)) (node (lf 7986798679) (lf 855785091249979448) (lf 7986798679) (lf 7986798679))) (node (node (lf 81605370723245044590002182) (lf 1026919677798285336) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132503030833297) (lf 116556688949312) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106488855) (lf 6272559594774731063308) (lf 48934106488855) (lf 48934106488855)) (lf 3277083)) (node (node (lf 47830836387863) (lf 6641602571436743295004) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655833) (lf 1026937271729553492) (lf 3825655833) (lf 3825655833)) (node (lf 1826911) (lf 855765298430066708) (lf 1826911) (lf 1826911)) (lf 3359067)) (node (node (lf 1302679) (lf 900814491930394668) (lf 1302679) (lf 1302679)) (node (lf 117111747322053) (lf 134701986414640) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500738633) (lf 747687703466000420) (lf 66527500738633) (lf 66527500738633)) (lf 94562295316491))) (node (node (node (lf 13221568645) (lf 1035945571099918422) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 8486529194683838267446) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 7231889363602151653384) (lf 6375989319) (lf 6375989319)) (node (lf 2007261) (lf 8781623061066245931070) (lf 2007261) (lf 2007261))) (node (node (lf 1187857) (lf 136347495383064) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 1080990361923141696) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603593) (lf 6125057699778824273932) (lf 48934106603593) (lf 48934106603593)) (lf 3424565)) (node (node (lf 31337759301641) (lf 85770363158556) (lf 31337759301641) (lf 31337759301641)) (node (lf 136351858475188) (lf 1117012562812010586) (lf 136351858475188) (lf 136351858475188)) (node (lf 15504023779) (lf 7010456384819777716246) (lf 15504023779) (lf 15504023779)) (lf 3539301)) (node (node (lf 15235063971) (lf 900818886352961588) (lf 15235063971) (lf 15235063971)) (node (lf 98530627489893313900199942) (lf 134704670769240) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129856897071) (lf 882795693897973796) (lf 62129856897071) (lf 62129856897071)) (lf 98965375664180))) (node (node (node (lf 79791760533807327459983364) (lf 136348771008632) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915728511117) (lf 136347495432250) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916739) (lf 828737105206640648) (lf 14295916739) (lf 14295916739)) (node (lf 3350935) (lf 1071975465952804952) (lf 3350935) (lf 3350935))) (node (node (lf 10134659219) (lf 1117002666804314136) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 9150566955237920948296) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384969) (lf 76972793839628) (lf 14564384969) (lf 14564384969)) (lf 3547567)) (node (node (lf 711654513434574986) (lf 9150539909450900865052) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 69823216705591) (lf 134699301863432) (lf 69823216705591) (lf 69823216705591)) (node (lf 125909316706469) (lf 828744801788035094) (lf 125909316706469) (lf 125909316706469)) (lf 3219847)) (node (node (lf 125906229436549) (lf 7896161325630509187124) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874309) (lf 6051198663690790535176) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175186096) (lf 828753596270444582) (lf 16175186096) (lf 16175186096)) (lf 116553870163979)))) (node (node (node (node (lf 1106053) (lf 126450682822667) (lf 1106053) (lf 1106053)) (node (lf 7046750245) (lf 1116991672091082804) (lf 7046750245) (lf 7046750245)) (node (lf 12175256455500754599946) (lf 675614717875765256) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1108019663920054450) (lf 828759095439196208) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 81000834017453136196747268) (lf 963864884028997656) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11745452199) (lf 1117002666804314176) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237829) (lf 8191264170624869285896) (lf 121510599237829) (lf 121510599237829)) (lf 3277077)) (node (node (lf 99516339626117) (lf 117656200593432) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 9150666036628746534988) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999920078253801626) (lf 6789149498030877360148) (lf 999920078253801626) (lf 999920078253801626)) (lf 3342673)) (node (node (lf 12684861589) (lf 94562295431212) (lf 12684861589) (lf 12684861589)) (node (lf 46734412161093) (lf 134701180829732) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755045) (lf 8191102050933888303130) (lf 66527500755045) (lf 66527500755045)) (lf 136348502523928))) (node (node (node (lf 872488965) (lf 109960223506504) (lf 872488965) (lf 872488965)) (node (lf 7046897673) (lf 1035927976698970166) (lf 7046897673) (lf 7046897673)) (node (lf 112713499443340) (lf 7453223270889304653832) (lf 112713499443340) (lf 112713499443340)) (node (lf 16712130775) (lf 1071957873766481976) (lf 16712130775) (lf 16712130775))) (node (node (lf 1433745) (lf 100059450884120) (lf 1433745) (lf 1433745)) (node (lf 1080961229026328720) (lf 1080981565829988416) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103367511405016791359471638) (lf 666609715362562060) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3490077)) (node (node (lf 84023517546404981246148614) (lf 8043591149838238384156) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953542169) (lf 9150666041026793046100) (lf 35737953542169) (lf 35737953542169)) (node (lf 12913288357382309134366) (lf 882786896194338836) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3539291)) (node (node (lf 12819095707) (lf 981879285223211052) (lf 12819095707) (lf 12819095707)) (node (lf 125907571875973) (lf 134702523088952) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121098345) (lf 765702103586127908) (lf 8121098345) (lf 8121098345)) (lf 94566456066059))) (node (node (node (lf 11074183301) (lf 119855223881739) (lf 11074183301) (lf 11074183301)) (node (lf 1351106279510458404) (lf 8855473083357955145782) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040714443) (lf 765686710423339016) (lf 16040714443) (lf 16040714443)) (node (lf 8523604031) (lf 107759119417412) (lf 8523604031) (lf 8523604031))) (node (node (lf 5435957257) (lf 116553870213144) (lf 5435957257) (lf 5435957257)) (node (lf 11363446580124630417428) (lf 131949851967552) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 48934106505241) (lf 738667311682322444) (lf 48934106505241) (lf 48934106505241)) (lf 3359031)) (node (node (lf 48932092846101) (lf 1035913683047809052) (lf 48932092846101) (lf 48932092846101)) (node (lf 1414164371814629402) (lf 9150666049822886068324) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1892579) (lf 738672807629848598) (lf 1892579) (lf 1892579)) (lf 3539303)) (node (node (lf 1351717) (lf 981883680853590068) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 5534653800828964536328) (lf 1646665) (lf 1646665)) (node (lf 16175194319) (lf 90166933454884) (lf 16175194319) (lf 16175194319)) (lf 963870384875814966))) (node (node (node (lf 109960827576454) (lf 85766202163224) (lf 109960827576454) (lf 109960827576454)) (node (lf 846771849111306380) (lf 1117009263874179130) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14430134419) (lf 855758701360300040) (lf 14430134419) (lf 14430134419)) (lf 3227913)) (node (node (lf 10403111059) (lf 981896874993221656) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930775) (lf 9150611991234194735176) (lf 34638441930775) (lf 34638441930775)) (node (lf 16711885013) (lf 1071933684510752780) (lf 16711885013) (lf 16711885013)) (lf 3342661)) (node (node (lf 981871590588432522) (lf 8486484144393913319452) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12819218590) (lf 1103483073171226636) (lf 12819218590) (lf 12819218590)) (node (lf 134155788124324) (lf 8191210135125922136086) (lf 134155788124324) (lf 134155788124324)) (lf 85771235328024)) (node (node (lf 1026919682161262724) (lf 9150539922645040398388) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57730333810761) (lf 7010429355525432049672) (lf 57730333810761) (lf 57730333810761)) (node (lf 974947) (lf 8781478932684030279718) (lf 974947) (lf 974947)) (lf 125353654517818)))) (node (node (node (node (lf 1597573) (lf 136347495432203) (lf 1597573) (lf 1597573)) (node (lf 3825524745) (lf 954863182198292534) (lf 3825524745) (lf 3825524745)) (node (lf 8043708269824413548682) (lf 7231817306008113594376) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007221) (lf 96764003139632) (lf 2007221) (lf 2007221))) (node (node (lf 112711552966797) (lf 1116987273641295896) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452263) (lf 1117004865827602496) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406036) (lf 74773770665992) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3227927)) (node (node (lf 810733704834072708) (lf 1117018059967332376) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1515577) (lf 9150548947436481200212) (lf 1515577) (lf 1515577)) (node (lf 14832853197) (lf 7010555462912068419604) (lf 14832853197) (lf 14832853197)) (lf 3473749)) (node (node (lf 8117414155484147122316) (lf 954857684640202796) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926090784102505085681668) (lf 1103503965503078436) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243913) (lf 855768596964950042) (lf 62129454243913) (lf 62129454243913)) (lf 85766202163211))) (node (node (node (lf 2483134469) (lf 1026937272333533268) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 900819989488533558) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 6272640657369000624136) (lf 1695823) (lf 1695823)) (node (lf 16577650871) (lf 882809985938522174) (lf 16577650871) (lf 16577650871))) (node (node (lf 1695883) (lf 963870381587218456) (lf 1695883) (lf 1695883)) (node (lf 3691421747) (lf 1035947767908483136) (lf 3691421747) (lf 3691421747)) (node (lf 122609976631447) (lf 8191020978444014092300) (lf 122609976631447) (lf 122609976631447)) (lf 3522857)) (node (node (lf 118209782210711) (lf 810733703289798684) (lf 118209782210711) (lf 118209782210711)) (node (lf 66524279119897) (lf 1035945570495938646) (lf 66524279119897) (lf 66524279119897)) (node (lf 14967038111) (lf 972858889278636052) (lf 14967038111) (lf 14967038111)) (lf 3318163)) (node (node (lf 14966841503) (lf 1080958477025542188) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182341) (lf 1103512762938409016) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040878251) (lf 7453277329477995986980) (lf 16040878251) (lf 16040878251)) (lf 900818886352863243))) (node (node (node (lf 73735) (lf 125353654730852) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 109955995140154) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901283135817486237712) (lf 792708306576998408) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1040449) (lf 118753162035270) (lf 1040449) (lf 1040449))) (node (node (lf 11879456909) (lf 126450682822680) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740181) (lf 918844283602698312) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426865689) (lf 792710505600253964) (lf 66526426865689) (lf 66526426865689)) (lf 3359035)) (node (node (lf 10330573028832560971784) (lf 8412616103305648078876) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12684992669) (lf 1117019159881777254) (lf 12684992669) (lf 12684992669)) (node (lf 1859747) (lf 747680006884605974) (lf 1859747) (lf 1859747)) (lf 3359091)) (node (node (lf 6778429477) (lf 1116991671687970868) (lf 6778429477) (lf 6778429477)) (node (lf 40136939708425) (lf 6272523563778688778248) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911055) (lf 8191120071929467584550) (lf 16040911055) (lf 16040911055)) (lf 1035927978913873974))) (node (node (node (lf 221195) (lf 963856087935844376) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 119855223881786) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 882780298453483528) (lf 1744981) (lf 1744981)) (lf 3195149)) (node (node (lf 1220629) (lf 112158642372632) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 1035937873914544200) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 675621312663830548) (lf 1794139) (lf 1794139)) (lf 3260743)) (node (node (lf 156132597514252) (lf 9150611967044938924060) (lf 156132597514252) (lf 156132597514252)) (node (lf 4362592305) (lf 1103483073708097556) (lf 4362592305) (lf 4362592305)) (node (lf 57731273252903) (lf 882787997316579350) (lf 57731273252903) (lf 57731273252903)) (lf 3892510731)) (node (node (lf 6912663591) (lf 8412697181293080428596) (lf 6912663591) (lf 6912663591)) (node (lf 99135754527523827993837576) (lf 666607517010395144) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 679987) (lf 8191210143922015158310) (lf 679987) (lf 679987)) (lf 9329164346)))) (node (node (node (node (lf 1597575) (lf 9329164352) (lf 1597575) (lf 1597575)) (node (lf 3288637449) (lf 1080963973643714614) (lf 3288637449) (lf 3288637449)) (node (lf 42336231399437) (lf 7969687068957837836296) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147479) (lf 972874283515314224) (lf 8121147479) (lf 8121147479))) (node (node (lf 7527046286980976582794) (lf 98960341893144) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7583703085) (lf 1026937269984591936) (lf 7583703085) (lf 7583703085)) (node (lf 1761367) (lf 5534689831825006821388) (lf 1761367) (lf 1761367)) (lf 3522841)) (node (node (lf 7822230220957683957892) (lf 126452293746712) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 66524279136309) (lf 981901275455766612) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810589) (lf 7010591491709087449108) (lf 1810589) (lf 1810589)) (lf 3178841)) (node (node (lf 4228112407) (lf 1035922479140831276) (lf 4228112407) (lf 4228112407)) (node (lf 125907571876035) (lf 1103483075587145776) (lf 125907571876035) (lf 125907571876035)) (node (lf 7047274569) (lf 7969903251635556663322) (lf 7047274569) (lf 7047274569)) (lf 1035913685262712860))) (node (node (node (lf 4630814725) (lf 1117009265149542484) (lf 4630814725) (lf 4630814725)) (node (lf 11745468587) (lf 9150539923744552026166) (lf 11745468587) (lf 11745468587)) (node (lf 7449747535) (lf 747672309632122888) (lf 7449747535) (lf 7449747535)) (node (lf 136905708437720) (lf 104460584534078) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1433759) (lf 1116992771199516696) (lf 1433759) (lf 1433759)) (node (lf 12282405043) (lf 1035953265466703936) (lf 12282405043) (lf 12282405043)) (node (lf 1108004270019068054) (lf 6272586616372495335436) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3506477)) (node (node (lf 963870386419851398) (lf 819740902544556060) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8120639513) (lf 9150612001129799385178) (lf 8120639513) (lf 8120639513)) (node (lf 1810649) (lf 972858889278717972) (lf 1810649) (lf 1810649)) (lf 3391845)) (node (node (lf 2885984291) (lf 98960341942324) (lf 2885984291) (lf 2885984291)) (node (lf 8412670170696942895236) (lf 16442327110) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15973761194) (lf 828752498369429540) (lf 15973761194) (lf 15973761194)) (lf 1035926879402246196))) (node (node (node (lf 1237127) (lf 126453166358630) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 119852807749690) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 7010591485112017682440) (lf 6107603027) (lf 6107603027)) (node (lf 3162371) (lf 122052770775110) (lf 3162371) (lf 3162371))) (node (node (lf 1204243) (lf 918844280247222296) (lf 1204243) (lf 1204243)) (node (lf 103915996881045) (lf 9150539933640156676168) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691900403601361141784) (lf 855760900383555596) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3506491)) (node (node (lf 85232590831888008332066826) (lf 8043735265026314502172) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244511) (lf 1103478674856214536) (lf 35738356244511) (lf 35738356244511)) (node (lf 1603338648727339044) (lf 7969786155846221561878) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3408249)) (node (node (lf 125906229436579) (lf 9150485879449511854132) (lf 125906229436579) (lf 125906229436579)) (node (lf 57730333745223) (lf 7969624018563054534664) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129856913489) (lf 7010591501604692099110) (lf 62129856913489) (lf 62129856913489)) (lf 9328656442))) (node (node (node (lf 1269899) (lf 1080949679992307736) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 136347898544186) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522515988) (lf 8191237149027105013768) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3211535)) (node (node (lf 46731190509573) (lf 1035944469373550616) (lf 46731190509573) (lf 46731190509573)) (node (lf 93696104730989123407757334) (lf 8412670172889455689804) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1558297154224209946) (lf 6493992585651732906004) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3162443)) (node (node (lf 10537361549) (lf 1116978477951549468) (lf 10537361549) (lf 10537361549)) (node (lf 5033746499) (lf 1103483073842315286) (lf 5033746499) (lf 5033746499)) (node (lf 108203214755541699262988326) (lf 82470352060438) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 116557292929048)) (node (node (lf 819750800901554310) (lf 981883683269722164) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 118760746287240) (lf 6124994647185017716744) (lf 118760746287240) (lf 118760746287240)) (node (lf 2007251) (lf 91266445000742) (lf 2007251) (lf 2007251)) (lf 117656804573248))))))
set_option maxRecDepth 524288 in
private def p23057 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d4046408f80ea023a11dc0790475057e03b815e82c301dc0b043c980b60f22044c0750111103603d840c878f016c1e343cd80b60f321e5c05b079504c602c8130825b0164096412f80b204ba205c07b0815022e03a808a881f01ec20744eb8c2213aa034c05f00d11b4e3b086d28e431d843a046638eb6198a37fc75b0e411a363ad868c8cfb1d9433e465f8eca197a373c7650dfd1b8637386e08d9b1b9c36646c18dce1b0235bc6e70d6d1ac637386b08d3f1b9c34f472d8e761cb238cc73b0e311c1e39d87068d5f1cec35747438eaa1d32382c7550e091bf63aa86fc8e731d543a145f98ed617e239bc76b0e911b8e37187388e4b1b8c392470f8dc61c3a377c6e30ddd1cd639b87528e471d4439a46eb8ea21c8a330c7670cc119963b386ea8bf31d5c2fc400d8cca0032331c66300191986330800c8cbf197c006412b81ca01640954f478c5a3b1a75fc5231d7d105e0418416814301f4050409d80fa02722b5c6130ad50b9630b82e485cf185c17341ff80c207fa103c061040d080e030820284030184100420580c20812121c081048539ce0408e72892f185424b413980be04e209fc05f027d01be02e806e813701f404d409980fa026204fc07d013d04f602f813c8277017c09d456f8c2615ba2b6c6130ad9127630a849c8933185424c44958c2a125224dc615093501b602e806c85c7185c17142e98c2e0ba2170c61705c1190e308864282d301fc0b4416780fe059a0b6c07f02d93d163168eb09d0301147404e89808e3a22735c0611cd52fd65fa817317b93b5602f8ed49e8715540164f078d921af63aa86bc8c7f017c78344eb89d618bc31f4ed78082017c76b4efb80be069c77d46a18eca1a827a0c02907813cfe0d380c49e7b00ac1e04eed838207b233fc3db1dd908f633f823c8d070174022806c814f1a0c0534f3b8082017476b4ea3808a3a8a49ccef301191f7e49c836312811f261a687c90fee0d8c3ef4efb9df604e279cc05f1df604ea038c04700e11a3e3a8868e9e6f178422b47598d461bca2bdc57b0e971d643a54f358de61c063b387009e67020414380c49e6301944894f2f854e0312772c0a71dca04b2796c3e908a93ca60cd80771e513cae17a87c89e53039417a8efc9e4f17941584f25805e0232790c43900ae0dfc7904f2380ae3c861ee83c89e3f035406246878d0e029a78ec0ad017e0aa278dc66f0e1919f633e80a68ed306e449d47598ed21d642fc4e99809e3a62376c75b0dd91be637186f89de73bcc0534edd869a029c76e815c8983029c22d84c10cf93c6614685e49e2f035c1544f15809e07040f44f1380ae032404480671e2319bc33c4ecd80c23b3211cc07904711b663b486d89e0301747804f0f8e1e1b8c33d4f0d81ae09941544f0b808a3a32333c6670e1d1ae61b086b88d6b1d5435a4ec980ba3b22784c05f01ce3c1e0d381389d9b0a2476646858d0a029a764c0431d911c4e3b487129e0b0ae41664f0385720d3a780c0db00d10dce15c82ca835f06bc1b94ecf81aa3b3a345c68b0ece19b277dc0131d911ae615c8efa8cff029c33f86b89dff196c4d2466f8eb619ba77ec059014e3b940984efb85963af41a746d78ed61b5a77cc0c106e519de3b386769def157c0f9c5f903e61cf277ac7670d713bce33e87650ce93bc60208043032d3bbe37c8667814e199c34346818d02029a776c0a707921a0437ac75b0de93bae22685389dd30dfc25583cc80d3010c0344ee78086000a34bc75b0d2d3b9634b875b0d013b3e03e818d1d9d1a4e3b286928d4f1d443534ee383520312095c19902553b8614a83108d471d9c3514edf815a02bc1b746f18eca1bc276ec6a30cff1d9c33f4edb83520a2c1b7416b80fe05aa76cc0ad05513b5e06980689dab039c09c4ed383520dba768c7670d1507ce3b5875683d707ac00a81f282df01fc077816e9d9f012404c4ecd838207fa765c061052a07041004ec981b201a21b6c07f02dd0dae1b680bf06d51b5630a83a70a421252334c6690da93af675e86d68397072c0e6860e9d8f1844278863e9d8b056c0ba46c58ed21b12761c617057e0b8a760c1c500593afe308846309ca044c24b46cf8ed61b3a75ec76b0d853aee22f847e9d73145c32642fd82520bf275bc6ab0e2b1d8438a47278e4e1dac35446418c22190275ac76b0e4d3ace06e82a89d63184431f4eaf895a1c4438ec76b0e393ab635586c78ec21b1a755c517082610b22b4c6130ad13aa62638ea788ba11f2752c01300520eea751c05d01b601a2750c0e7022d3a7e74f8c9307b6321a74fc06b192e0f7c6424e9d822e009c0f7406b87de0f64645400380ba03640354001800a000c000843b07b2129c1e3812d1d371bdc34cc7510d31071e05b80bd005907160e281c70c1d3a6616e81169d2f03640d381bc9d2b17942f6828d1d2711440624e9181da11d2747c51d08613a3606c8e8b80ba01a2744c0d900ba0fec03547318eca1cc2743c0e702313a1628e84348c8b13cc3224e838c221912740c05d01b601b273fc0dd05611c2e22a86f109831d9438544bb8982181425d4e7d88da11bc30685ff05c239ee0f381df005939e62928e7786ae193273ac5250c9939ce0e482428e7f1da439f4e718a3a1932737c6090c0a161c2c0829703fd39b62338469005939ae0e4828f040d39a60fb83210461) (q (ReplayFast.packedGroup 6 0x41c60eb8372a0df017463183db18cd41b602e8bfd07b62fca835c05f00ba303c1ed8c04a0d30f1464550678a8a1572832c143180931d663a808a99370f741ed8c9aa0c718b48264fb59f6a3f3a830c2b703ae15147e7862903e5417e31886428f7f006c007811906aa04723cfc7bf1cea1e7a82ec20918b5416e1f18d7e9bfb01841f1821b1bf9416610a8c269ceb0d5473a505781fa3c143658719201d415668e8beb04363432804d0091e09414e3c4877b078a1e12828c213041a36c2827c1e31f660b82826c0610a8e161a825c00f003a07bc1a981eca00b192480250499d1600540ff50478ce21bdc1ee83c7000a019a2ddc5b90b761602822c37b07a60f1a47ec04111f921ae440886f066221aa821c42920830e1420b503f81c605cc0af503d839607fa0b0c4f902c140ee0cc80e5026127ae06a817f013124c6248840291fb034c03648a7914e23f443d80fd12c123f607c810111f9229e453893101f627aa81cc05f02760084062503780c2080401180c48e4f1c9c0bb503588c640ce31b860ea06318c475842cf8726121438b871b0e721b342b185f5059d40be23584c2a05b151c2b447078e0e1d127dcc56b0ad2014c7dc502b8c6e12e2814c2c3021a0b9a813c02d1cda125c08581bca04b0d5c04b826ca0470e7c1d7802c9e83004c7a04f4f810602047a74fb59f6a1d1a810c07d0102078c137501f8106020430185c0a03b03ec807501b83aa159280cc27b0cf9405e3168640a02b008c0ff501389d23fe23c1c51d0f0540462108484a00f13b424a47bb8abe1e6e39c86c88f2b0adc16647358c6612fa342c51b09c23e822e5c5cb0e6a1a123c1c08300fa10c23b9c4e50c5e3ac23b7c08300fe1454803462b8c561dbc3b981010f051dbe07d80f90f7518ae3b7879501fa1e6a17ec62b05f9403e22e84cb08fd403623f900b859a4026366871aa00f11942884f6581663d92802cf8304dd400e39c855ca00307547e74fff9a5205cc6704ffd8db21b42788c02f00ce3c4439d4ffb8ca6207a7fcc62f0c853fde14781c904013fd61448ff09fe7013404e4ff183820802207c44106fe0f3479a840e9fdf03947724fed845a3f846f64feb81ae096c04e4fe981ba3b8a7f3c0dd1fcb06ac0624fe3850e095c0e182429fc33f8462d82171bb93f8611582110452310a7efc65b15952bce2d385a115e516562ca859b0b1e2bb2677cceb19de195432b8acc99df2d6432e8ad099d71964329865b159d33a60298f4885ff18bc2748eb085f30be42f882fe888b33ac677844519d133ae21c8cea9fbb013c08e415d833203940ae4e9d807a3a72345c3eb08f6019c34581049dcb01647724fdb80a600b211cc1bf049608e27ecc5511faf18d43074fd5889215cc1e44fd3857e0d541714fd18c620d0432142b389c2139c1dd42ab856602bc1554a0b941616bc2d28a029417282c2d48a009f9f15142af4fcd8e6e1cf27e5c73f0abd3bde2a28ef69f93146c3264fc78a3612527e2c6310c810486235850c82370484009811a9f8701dc03a81769f83119424a4fbf89de3eba7dec6c71e090f0e16885f50ac507762a681dd0ad50ee61dc801707853eee02684291f730e141dd4fb79d62180c2b54fb58d9a0b2a7d9c60b0ad93ec6395870508453ebe28a8465092d3eb62098f7a9f571c4c39f855d0be611f27d4c3950845140e29485029f4f119424d4fa58c6e130a7d1c637061d3e8623184969f3f0afc1724f9d9d7a3c127cdc5490b793e6628b84130a153e5e1d585689f2b15340164f938222126a7c8c54d0a9600b2797c2a51e5d3e3e0dd81b901893e3608982e685430a841284f8b820205e2384c7090d82094a7c4c6d70d5121762a4856a86a30ae41a8480f901e195c42e4f8788be14020d7c291035d3c7e03e8f1e9f0b004c0f44d9b8a2e14423a5c74b0af935be026809a9a970b7402781ee9a8f351c0cc8d6e9a8f352c6a381a11b35352e0cf819b0346352a6b7c19d033635ba63ac6770de5317663a8c53050a31727c1c6170c2607ba7c0c54f0b7931d613c827718e93dfe020809a8c7f03bc31f4f7d835a03bc0b34f7b88d6144c299850a9ef303a40d2817d02cd3dde0f5835503d607b416082e2811b033401c842101193d0e2ab8f429eeb13dc29c46878a46193211ec2670c99002e03c827d047a1a1c00586f9078d3b7603c827d1db93dce08c8f7186aa0b8211ec07904fa0d3411e4f6f8a3a10b27b6c76107753dae0c9864c9ed30a2c15444fb88be13ea7b3c2bf05c133ae21f8cea9ecb008409c4f63805e0fa421080671ec33c440454f5f80223a327aec5490ad13d6e14682a89e7f017c79f4f59817e06f27abc5450ac53d5613f86809ea706a40de4e93836e3a4a7a8c5db1e9f153c2e046d589c6118c36a4f4d86f60f1a7a5c5cf01893d263b083be9d270a647494f2d8a921702794c6a102bd3c96210808a801b04b434c800c9e4700ac1de41c5838a07b2789c6110c993ba609686930d1107c601381f09d3b11ec08249398a4219323b5c37b07911d9e0c980988ecb064c0ca864c8ec30e241c3860e8eb7010c745475782760c4e31b830c86170c2c30383128eab01d449c4753819e3cb2140c2811e511d462218ee88e9b01d47894749809e3a723a0c43b1e451cee03a8f2480d70fc403546458c221912033c05700cd057603b815c811b) (ReplayFast.packedGroup 6 0x15ac31a82d9068d04c61e78141017a13bc03081310317153c2c341318eba02e40558635037a39d41a340bd8eba007c00783bf077602f42a3904d17e218f427a40bd80c2017484380bd0aee310205ec83b01fa03ec3cf40a787021e44277823d07021e4431e83cf0036007c00783bf209a13a4829405580aa0e041e7801b07b60f743ae805d03162f8a02ac01b07020bcc07b877d00aa1a1429e80a707b60f7402e8c91193610742558830814f0214747405585e6006c11e83810efa033401a807507b610ec1ee83cf0eba131407080f7017a018402e8055003e1a142778c430a7a326c0d084ab10960a0c64e8131082e13dc2dc852d189e1c8c13d80a68efb00d43be4131883202e4055805d0a7a39c40de8171030239d404583470cf20bac34b903b02620684610477d879e1d741ee801f001e0eec20c80cd00ea0f6c21d80bb017202ac030805d00aa0074621853d1ce2326c0d081bd02e20d5c04582430cea4064627476d8a1205a229dc3d71ca911d623a860e8703393400d423d80ba08f48378c64847b34b400d4127834212ac096401b8036049c030823d1bfe084c70b423d87e637f2093c127047909d61c083e907da396a11ec3f50a7e02ec05c80ab037a19341ab8eb2831702e405581bd0a7e3daa093c3cf0eba2ee41f68bc0811f003c00e82d903d1006e02e82f318c6049c02e801b190e017c602853d191206843be808f0a3e017483d408f8172394a00dc05d00be30141e7801f001e05140c5847708f631dc1dd823d0a3a01745b2864d00ba02e400d876d011e059c60c408f80ba017c60280e1025a1a547688677003e003c1dd841900c230fc0558077011e2f6c7dd80991906321413082670872315429d80d11fdd023e070803502e6023c081824505920d6211ec3cf031611dc00f800f00ba11ec63b83bb0832017c602814501c203dc05d81710a4a08f45ed803504ea30640cb819906ae04b434a86770116032c840427580ba2d940c0864c847b0f3c00f800f07761494030805d187e017c6028b651f76025c6418c8500f610e411e8c5504ea0344772819913d630620c5c05d00be30140a284c501ee02e400d88331dd22f6c3cc8c1902d2062c3bf8fa10f091e6602e805f180a051407b88331dd22f6c26280ab001e420c04d87990f3a210c0ad87e88f3b41dc41a815b0fc91e663ce90770f31420e02e805f180a051426280f70efe1e142918fa09dd3017402f8c0501c2420c60c81991dd241b2841c0b900360db2840ceb318a920ce262805f1f5e20cc29984ba824f0174642812700d6321a836c03502e60412729c0ab03791db602e805f180a02e400d8199183206040b3412780ba0bcc02f8c0518c62d943b681270a7e41b43bec05d190a14f4644843d0a7e018461f8b65079e02ec05c80ab00aa007c007801d09de31141dd864d083206f40b8819306ae2f6c1218075006a03340458c49203219d23b6c05d190a018461f805f180a318c1e780bb017202ac02a801f001e00743b6853f0a7a32240d0843d210218f42778c8b188a1df472983bf083241340de878903260d5c2cb8bdb04860334624827b0ccd420602e8c6320f72d94836c0b90156193483d81bc9ca701745b28e710efb1dfc1e7805d003e003c3be83bb071e31da17bc60909350bce17b82f3188b01746228c77190a0f9c6454c4580ba31145f28c80988b0f541e8908697e3018431985868a7709d429d4be587b6420229dc27b18890bde29d83ed07d20bdc72d453b85ee0bcc1c0ce531c910bde1f183dd07ae3954179cbf105e60f3c00f800f20da0bdc1dd8491070201741e7801f001e0eec248805f17ca2ff425582b309de16cc42542f797e214ec836908305ee01745fb423d817602ac11e82a8a10741b402e83dd07b62ff2333c66708b141b602e906d07070e0c69a506d97e20f3c248906ca0f70d541a546e38e361b34169452f8d361b8c2974d2d87ba0f8c7194bf1a0f60f3c00f801b001e147428f851b07762fc408c908297e3006c007811900ba2fc45f983eb1a592fc61f083d317e1420e02e8bf91a6e0f5c698507b85e6149c2a04e4d80ba421472647bf8036003c1a987be85e741ec84182f32109422e0ec82d321131e6c2b2508587c20f8c1ee8e62a1070bcc1fa907b85e6017474f8c8b00ba393674f8c9900ba3a7c1ec8c968f7f0d5c08b475d803e003c30a8613077d14ee248907a85e7393417983cf00ba007c00790830a7632541e8875d18fd14ee1798e4d2106421429d908907a201745b48c8109221efc326508985e639348419085210f017464b5085879e017400f800f07b60f543ae8c7aa107393417983cf00ba007c0078c8521060f9c3ae8c76a107393402e8c8a9c9b39341eb83e90a7a3962726c2f30a7a3932729c3f31c9d39361e7801f001e39341ee875d1ca5393600f800f1c9a1d76248875ca0db007c007875da0f60eea1fac3f507e20fcc72e43f59cae0fd472d42f385e634d402e838397e60fcc69c42f385e60e061ee82f787c63502179c05d20da2fda141c57905061a0437a83cd00120e0c1c08efd05ee0bcc31d85f90eb942061ea8c7aa0ff151c2b5507d8c12180c25f505da0ba310a83dc01b001e047408c90798c2e39d23c8c78f0ca61e422c4c6c505a516162c486030b0941de2908fa0a0eb104c2de5073812e10d2205c37f0815))) (q (ReplayFast.packedGroup 6 0x239c263890ca30f0bfc6775089a1120b2a8c2c333117d0ffe76483fea307275c19c88aaa303195c507517f8b222d528bec75f0c7545ee1458370a2f3139c1fe515f872a457a8bbc3430c810b3e07e82cea2eb0bfc81551739346195c4dc4a8f95fa195c54751718686404a8b7c631219545b68a28254a2d72d0c8b4c62d2195459e0588538a2cb195c32e8b44a2c72af48b0c6551571457e1c98ad4a2bb0e4c2d5901a96372a7432e8b1aa2b7006c3fc51598a46125a3aec6330c1e15462a8875ca2af0e8424d515580a60ef48a9c02b03d945462fb84fc9f430cb456844e389c63e828a7cf0f08a9403622f900ca25344a4361431d856e0c74868500d81fa135480650e181fa4382272c4e51f4107c602781f0a29b075c4c3514b8a4a3c4a582c3931609093e0ec829d049d452631891478682190288bc32d222d3c1e0ec82531e0e0b4a8a2c6c10e8d27760fb89dca28707dc2be5141802a009c08e513f8eb60ffa89ec5911f9d44ee0ec90daa27307544cd5137872a029c89ad08f0ac940f614b903ca26703f4805513188da39ea897c0f3027944b6236860ea2573b4437951299d6a13f2893cdff009a065a868c0fd21a144960e08586a2470e3c75451218a8e15b288fc0fd11cd37fe6ff81969faf005401583ba8657184c2a38fd6864b447c192832aa23f0cec4dd511d91ce0cbc547511580361dea889c335222a444a30dc61b0c421874528511b8676276288cc07f00fa065a88bc333063622c288ac33106320cbc45f5113863628ca888c6130c99443e0248098a21b1e6c7e7510b8512179a884c029002e045a883c6350aa6183a87ec0c121f9441607b8178a207145423284951f5e0e1402883bca2032a6404389a4a1ff18cc30750fd816206f287dc51508ca014c027849aa1f3212c11850f78b860a6c2f450f58cb627ba879c739177143c607e8912a1bb43748574eff9dfe26e2877c0fd08fd43b65a98657158543ae02983be9f570e547d550e981f622b2873c5fb0bfa1602872c51d0a81438e5938657153d3eee06d8fbaa1c3135416750df8cae21ba805d00b0909437632d8a98a16742cc3a245f9856e18a42fc4f958b2607dc6d4432b8656227a1dac56f0ad60ed47ca50db856e0b2a78ccf190bd93d6e86c85e51eb617b286cc0dd0bd9435e31a8310a1ab03747ac82a8a1a703f443850d1a0163242867c71b0d3e055a866c12902a71c6c34f81528847108c3838562a19713cc75850c992d2195c4a550c7862e1902050c04b0141431631c902aa187036c154479f926e195c49545eba0fe16142f5879f1d99430636586af02e942fe3298efea17b274432b8a04a177021c21150b98d9a0b4285bc04b013542c685890858cb6421285ac7450e8e1b3438c82d10bee120a859c719090942c64bf865712a142be54b8657162142b60eb8fcea1570e5475350a98c661602853c3fd008e100a852c2990bd1320e64184baa14718cc2c54f938a420ecc7c950a1a13e195c3298abaa13f2af432d8b46a057427c32b902aa13f2a9c32d8b32a137426c84ec65b200d426e507865713ad426601480170239425e00b81eea12b0d2c5c550938a3a3c4a848c483211f1c643a2508d8c5a1602843c10101fa220a1fac46f0c1d01ae1fa806aa10b194c4a9508388de04d47d25081820203f4437507b8bf6193283bc6570cb629fa839c3511d7a0dca551d073154e195455150738cae1974598506f953641b632b8b18a0d7197459d505b87263aa2829c0bb00591e5618c8794a0a307942b64fbd862e3ef2827c6c70599413682390498caa19744ec5047941a195c4ea5035834a0312815c653154940863298ac4a033194c45650078ca627627f6c0631fd93b760cd8edc820f00f40835001819e411a7ffc0d900dd3fbe071906c9fd3085c8284fbb851241225f2c3e317c905860ce81609eff185481a4af38b1e2bca792c0cd1e493dae1458fe88a0711842814f63819a3d8a3a8c05b0ea11d36017874c9dd3146c803476d83621db2772c52520e53a7e0d3813a8e77032439d4e7586a64082739c28f1ce5394e03b807906a139362288293018937fe06a809c9bfb195432e881c9a5b07641294c9d89da1502648c0fd201d320e8158f08988b138c24a4bf18c0a3ac25dcc593200127ae144820493bb164c0ea895784663f3c425c73f0d65041e23d8106908f009c00981ee8ecf03543b348438382080a41dc60b0b0d20d630683109067013c08f48319ffe36623f4c51b092d16b62d185970b5a2d2a3f2c3dd04e91e7e31a85470b010fd61fa8e9e8f3b1e744e3833711951e76198833d114101ae1fa8c9700d632623ccc9dd15b604044ab43f5a10a0fd23c8c5b10b5e2bba3c2c58d0b46168457a459595de1654575477f81a63dfa3bec0cd087e1d523aec5530059130e01f83e70ab60e62260c353209d0e062aa84110b79060e0c1851302d10bce06e81bd05520a0e28f8e76826309dc06885e30981015602680988037017c02e8055003641ac604401b8036015402f83dd20b5015600d813107ae0f741f180551ca909ee290849a847b17fc2fd84c28263015462240bd82fe026a053c45f08f9015602a83cf070208f400d82f301ee029c0a09087017a04c4030805d188215dc342853d108e12ac64a413182820f3c05e84ef091e1d7400f800f0c9a04c41de8547209a) (q (ReplayFast.packedGroup 6 0x20e626288370c26184430b8839140603f448b4839898a20dc26b861311ca131441c483d80be03dc32386490c2a185c062862ba23218aa41cc403214e3a3241bc6130bfa17ec30886150bfe20f441c8b25106e16742d985af16422b6c9368b22907b17f42fd86110c2a17fc2c985a90b561694595883d107e2b7c597926d897e160425c81b508a21754062926b8bda036c2014b138c2618542d48b12a43300f490c52698c6a0c528a1c6292285499e91189eb0bcd0bd66f68d6705ea389a343c61506ae1a1a791c0151e45499616082e0a4c7078c83f52038a420ec424a51bfa37e00b282ec45124050bee0fb82bd05f537766ee905d186937766ee8213041a36ea6eecda9043e3772930d1af0695497e1e084ed077949763268f1324b7185c1a5525980ae49624d5c2a31355496602c805b1809495e0e08d4a9e5f148c79740d38082034a92ac6850a361384929c05109293abe753845d1d5d477e2a791dea4a3148c24d4c4588c63112927c5cd1f01493671185771bbd492e32a8924a4932b2c5318367145d484631481f72421383e925924d2492383c1048deca49b4934110820f1bb149366d882151b49492e925822b044a08646d1524ba492082c10e8ddc9fd33f847f452499b7636a41088dbea48f0e442ae524589de3ac25aacb550b3a16a42d78b4896ab2d545a7859916952d562c985a516a9490e2d58b4ea02b4054062474985ba1d22920c20504020c1e18381caa47f00941de4037805e00dc61a412d81ca04b291ec0e502bd48ee6a083dd1a7148e62269040a46f0ef40148116a46b129c26d5233805e019a67bc3dd19ed48be009922e869f0af41a75231836a04fa917c029077948b69168de305ea388a916c2f105de37c2377c6ef0cf548ae022856903dd0a3e1ab91948393072414781fea3ab03bc8ea522980860472913c4131b354896073813ca4470a5c1024c9d8a363272867c0fb0909409686784849fb3113420b47338c2e3f62296c52d02be1a8c3994f2f9cda1252772c46f097d0ea679790251dca025c1ab83a904e2070c016522180a647420c2c1a502cd05a60c28168a3f3057c8fc80668987106c2615045888e411290fc43b094e411290ec44106fe0f1a90dc0ef0ed91a2e018868aa4330dec1e9847b072d485e2a485bea42b117425652138b1e3f3a7e6cfcd0afd484615e835d05f50bde17b856ca00310ec80041218a2604827e0c5151f81483e0738e9e8017066c005403387d200cc033520d80a23a9408c520b808601b2904c73f0ac9481e0808f04a40b0d4c3264eb780a20eea756cec51d5a3c1223fc45f01f611fc75b8ec4a4070a347f3458b8b7e39cc2c55201826a12fa8ffc135062146fe25a91be81a7034c04e5053816a414a8fec6571031207e329881ea3f7182c301830e903f196c40f51f98d4619b28fbc45f090522be1b088ae836f06dc1b751f58c6a161a8d6c3b7235947ce0d2836ca3e3014408e51c7a38e2b428f7cddf041a317a896c637225947160f391c4a3db0cfc19488b0a3d70cfc46e4fd9857e3f628f4c6130669479e2e891d90bd147960c081218a6604828d2c65b2349478e1e28b3ca3c30e94233849aa3bf17342df43f58c660fd28e8c08323a126261b183611311477605480b50551476e05580bb05514766143828d0b7d475e0238002a3ab06b409d51d3853a08d27b4cedf1ed13c9601c8f249f0b009c7c251d1870a00b2806c2b92019473e070812c83670c4418681b30275473630990332263184c8df9130a3970d5419a5167815a459a8e2c3552389472614a820082c7058c0d380f4a38f29fc1ae8a54a0670afc81947578eae0c2a8cfd19f1a51471673d91b3238946c631a84b50c1d465e8cb91b0a38b04241714a1386c2284a8d0c03100cd467632d91a09fd346746148fe91b49470e0e983729ccb0c44079860e9cbf397c64d8e64a3830f6c1f98c62a37f18dc1fa51bd8ad6182c17051bb8b82174412151b9821200b28d9c2c1058600b28d6c355074a46ca25ac2c5237112c625a84b10c1d0cce7d08653066546768d6919ca3730b1c01651b7981e12ac64551b5852e08028d9c113205146c65338367146546be17482e7057e0d22814d02905ce0b0401651ad843e082461d51ab82260ba28c5ce830c620d0a571cae3231546a66338e0f042637b28d3c63708de0b1c30751a59596167c548511b8a4639b4016810b092d3e868d2911b1f42283a8d2c8dd15a20cdc4ec511b8662446a50cc36106c628628cfd19f1ad9468e1ae88c8a343237407e8aa6a33f0504638519d9bb23fa4628518380a20eec08e82bf0ec10cce8c1832d0666236a8cdd19b06420ce445f519b94660c9c46d519994b60d9c513519786c60d845104fa5826e3e927f0cfe1045e08ac10c8c38a32b147c789519381d603b4307518fa31e376410d8c5094a7294c1ae8a7ca31f08541168c3a866b147c3264325866a0c9258ccb19231e1354263890e96332c6448284cf15c146468c9919109aa131c468519395362a0c26788cea317462c5524ae395c6132457184d711a1464646584cb1509463e57284cb11d1463614382ac9247463432e86571245463646c865511b94626268890095c72a6c26888ce91cf462447384d509962b8a59ccb2f1242132c59c518b9562132c46d48f989a6136447c5189962e240c2678ade91cf) (ReplayFast.packedGroup 6 0x89462148079fc2463c8d447d9915e22c23acd08721d224da181d05506062ff41098d1286070c0c10a8be88a6337743ec87590a611fde437865711051fc658c865723211fbe1b18a128fdb2904538835d154d1f8e53a8a4306ba2aca3eccddd0442089c1078c388fab278432b89c68fa323a432b88ca8f930f741e88c808f6b17b4282c0db00dd109e213850524711e2e64a83e31cb11d2623190fe8a1f044c1aa85232231110e1d58c44885f004401181ee8033207c00c4303843608b468642758c5a431a103c6070c1616020b0c3e304e900660b080b5016619fc308842f00320bcc039c07d010209b200cc0190c62451c05480b5055208bc113822d00ae020c03e807300220204011807f03d2081c6d88db71b0636d46648dab04020c14181844106fe0f8c06485711a9a36cc1e4819904fa3bba217c0190c6219041a080b301521d2405a8023040e3d3c1004239816602a40de4207816a02a40088023055207a43ac4019803208e4041807f040e18242174019810601fc2878019016602dc05480b5202a086c3c583710106020403f84431b0a37546e984f90fda201c1ae87d08887006405980b7015202d480a821b0f163d9403f83711a8e015c041807d00e61ed46c68d8b197a35146c4844307c60324255827d1dde48723dacf65016a02cc1b8821b003202dc054901501061f246f98d531be213e425583e3104613ac422478b816a02cc1b8808100fe375c6fb87c91b1d1d6610d822d044e368a3a8c0b501660bca3a4c3570379058680c81608e47181c41d467fa3fa219a103c5130a2105867af820702c202d4059867f10b6217c3f8836f10220d8431880b50022008c8a3820103de30f41078c2a8cff05843c585770b2602d4059802310ae1fbc1b7880b06c2080461e4531a0b2308a103c1610f16081c2bb885f0cae2042103c0b50046081c059808100fe30dc60983710f9230f2217c083010217020b0c7f302c1103e23184e1097d0f3624883be82c315c43c5808300fa01cc040807f0faa1ed47b287f7079a351c0b08bcf18023034603827d088e0dfc604805b019a19fa1e6c7f704721dbc1e6842f0102020c625807d17ae00940089169077e103c623442f84721dbc041807d004a004403f834d17a2306c8b483bf182e103e2178be50fb10f3611c876f004a00448b483bf17ca1f8a11cc0b701660bfc29c41618c5a1ed480b8f650fee15c403e8021010201fc0b08be1184231341a6827d079a1bcc77a86a304720574619817102e63a645fd43cd8106323c1bf8441004a00441e483cf07aa14c463f41618c5a15c404180250022020403f84470956058460d8c4b069a09f420783cd07960dec1e78c790a6349141df440f80fe020c60d8081189601f45ee86f31dea1a8c11c815d185e05c43a48bf482c315c403e807f0ea21bcc3518531081e2f441a680e502c114c63a886f70e461a642558447033e020403f8c1501ca13e481d875906ce14c2207c5710ea21bd4223819f00b601cc03f827d081e1a040668c1c8fef020c636807d17b218b4012801122d249141df8be518d210bc3ecc41f1041103e25584f9081d1ed631686410c220d0441487f70f6a1fbc2d591690fc51ed6008802303de020403f836110161f643da47f78022008c0f7808100fe215c3fb87c70fb3075c3ec48298022008c0f78c2b016a02cc11082f318a51f66608834d18491f5642a85ab105220b23acc08100fe30546008c4d0ea21d640b0450f8a26143a3c5c78b0faa02d4059836f0fb11fce05a80b306dd1f6603f8c1901023124635834d0fe51f56316864100fa2d9405a80b30022020401187d5068207bc61687d905e609aa3ecd1dd044231523eac0b5004607fc61f807f1832020462480b3004204e41b48c0518d60d34795478b8f1621242c987d9016a00440118201187e083c0fb8c2d0faa0d040f748498b262152414c02500221e0c201925f08011f6680f86408f17216c3c588510b56100c414478b90a202d405980210022008c2d58201105230fc2758219041e04ec424878b18c630b460281290c7a07bc8a387d8a03302040418f2c967b0edc828483f96d220fc5e14b2f84aa45142b14b238cae249258bc0d90d052c4e27385330a812486308861509e920fe1ee8bc08e9f194c559470782e227d2097c0e1025d109621287070ac919a62fa82ca897319a43a743a98de21c7a0a7c3a90972053c30886170c570d2c5da43a98c22185c589890d0666184430b88ab0c2a240c080888108f618ac26286170c2222ac309891703ae1e3c41f892103720ea241fc61124950ea63238649107e497430986150c2e2eac5c581eb108e014c0f7802b07820ea41df4b138c2e406430a8653233907ce0f9855c95b71bc43744a0b8e164872501c429078127d6066921d083a31d2472c19f239d00ce0678032907f191c29a8540907b184430a861715be277c08089589073259c07e89348c5703dc32386490c2a185c31548378cae2cf2269d05d0bc912e625c84d30c2218545898b1689a7184c308861709a627d407e890c89a716a426b89068973131441b86130c22185c26985930b5216ac2d28839107e12e450580fd124112e62fd85fd0b0217fc25c8451097e06d42ea926b107920fe3088617123a03f450348398c22185c88f89de89a7131441b86130c2220e426a84d3122d)))) (q (q (ReplayFast.packedGroup 6 0x43c0848550977f01447a44bbb85ba3f725a4c0d5013d0ea622384a5078e0ea426d4a7986ba0d9c548468b81c61a2a2d6c04f0096065a25cc2fb0972450a2d3c0d50093012404d459b8c9629e47d982e6845f185c8d9860e844b28645144219845e086411245958b2a16b45dd85a70b362d225ddc5ad17762d3a105c22f044a085c1058c34977715642d6917e870300ac1218293070127b60eb89ed05a520f641e84491ddd2ec6013801303d92e5e8b6855e972714847894b91a1ee08c25c7d24f0b76477a5c6c5d11e952e1e7e586b2970b0d4c8d982e68abb0e542ae4b77876609ea5b9c5cd0bc92dbe08782e696d70afc1708fa303c204d401649ed8f3615821a6ce271c160d346ca49658c724282499c96501f603f4499496592ca03e44f64b6596ca257c07c89e896cb03ec07e892e8f0b020c2268fe4848f1e1466d8ccf048e33525b0cb6119f235940a58c0896c32d845fb81471a452d860a1814118c92c66302860d061d2bfe05f820095e7260c1f48c8694f7118c9014a79874a0edc249902894eb185c9024a6186aa3e32526c68d02090d460ac83509487104c2e0498d83c20454173498b887a068c33e485185323b8a0b4c0e902d11f663ec885106c60d9c46147858f0a38241258dba8f0b09341248dae8b2b1654579878515f103962ed844f0b8100fe4c58ca9197203945e6803f16d6086c4c68ca48397072c1004a1b808e3a2a4c4c44f051a26223b5c43b07a21daa509c43f050a1a02501c43908a9278e3878454807f32bc01f89e285030f447a6403f996610ec5018ca5007e06940d581a9179a328465b8cab019e12ac1404a0381ca32e45e680ad017e089c1168ca319523fc475982b104ae477a4f1c1a7193d27861a98ec2931f177c22d437d88720df420640e5995e32e47858ca301ca32ca4c6c28905e500fe652803f131a32a201fccb9196600fc657498980ba036c06246618ec23f6a0dac1b50275130e0d38f3887fb004c00140e5844e08845e68ca9007f0ff465a8e89195a3a8c651803f1312017400c905d196e0a341bd898f0876016c5b582f3034a069c6508c9f00ee039425583c70de6199433084c3037e32c42dc8ca6931303644c48ca91d46328c1078ca505123c9a1fec0d9098a271c1fe806e938f011c746499381a2178c22d498f87ba0f641e88bcd196a3a24656498d842a32e24c5ccb9131308b41108bcd1e16328a4c1c98318fa0f74728498387a20f5c649492985c23b0c493c04f02310cc61988927066e0cbc54b492793920cf44f248e9954e29a455e847f12a5228e9248a7b06ba2942434ca4d158a0d7453c485f90be28b41b38a6090bf0d8c1b08a1a90b749241b183611439215642a898b131e0d9c4d24855931226341ae899290a31f648d188dc8fb31f644604845a32e471a04cc765013120ee0568e8a90471d6448246a5896a3e8a20fc63709790f261e4841f125203f4493441f81f203ec4c143c9911a21a40808884866323d445183311199053e0a78d3b083e32ca0a7c421083632c200fc01f1076184430b834b1046191c30986150c2e1e645bb8ea31716053c5d88e891e761a941e48bb5175e10d42ad842115fe23c407e89e2829f208c3cc8b77108a053c24f8e9f16fe129c5d64823908a208a41ec37b1fa920b63098617038207ba411c6150c2e48a23ccc6110c2e0cca00fc01f0c22185c1a5833310a907d6253814e803f208c00f81f50d490a9602983c083eb1e6400f81f504ae20b43098617085e211415382a5048a1774428883d08420f263088617079120f606786110c2a185c788873b0cf60d2c1998fdd1079214606786130c22185430b805307821064788873b0cf60d2c19991f1107b2144387814108ae2dfc21b8f3e8f33184430b834b06662eba352c6110c2e0d2c1998b6e87930d2c1998baa83eb184430b834b06662e2a00fc9e1138e099403188450c2a185c15382a50bba2e3c1ee85e51732007c20081f507922dcc08fc049023d0f2630986150c2e20f42d4879883eb09945c782a5138e278421d825b170e015c0b8817f031a2e145b980e31dba23a200fc3dd0876099412d8b8700f201f43098615009a217c5c8837f0792216c1e08d6f003e05c40bf818d20ba2e145b98b9701c600c427c819d03ea1a940af43c98c2a185c20c809708ae047c3868b730cde00c41e4485f809a184c30a885e93c309945c949c784ca033c5c948e99da62e32457c051023d217e1c28a0290b7184c30a80151e79215e03e842f04dd211642286170c220ccc1a58613108e2e2c42ac22717692146308861706960ccc5bb4849819e0fc422d8f1b00cd211600982a71d1620ea1e4c6110c2e019c0a58227212907d602b86110c2e1bd433786630792019c0fa8571029608041a58b9a90533c3c22b4823854e0f3c411882917862eec5df83e300e22d9a414c6110c2e0d2c41483ed0c22185c1998bb4905320a441dc6110c2e0d2c1998b60905b00ac00b900490530f3c153806e90470f3c41183e707d214145b44823879e208c47e883f07b60fcc5b248238bca0f3c32386130c92185415388290772208c21885b904dd20a61e78bbd07e601bc5b148238c8e184c30a83b900a610c41c283be904300241e3422f845e36fc6f6820d18cd08be117821b041e30a2117cda5044e30ea112c2251b5208bc61142258446) (q (ReplayFast.packedGroup 6 0x410420c875508763672052c357048a0d4c0c2833d07fa1a143df8bd10c960d7c63a811701ce150429a85371e3e0dbc27f80272212008481380d91fce03ac1bb84630ee6134c052813108fe410420c86d514f610e42ca92591c8a398c70f8cf11932399c13b802f0ef910e62a7874882631cd42ed40a5818e101c0528f510bb616dc3a440a5880e13fc03b80a519da32ec5ef8cf119b23384222805907e604c2052c439014a3174245841d0e7619ec387845508b20fcc2e48e668917390413b8e1a88ff3864646822d1cc110e627f848b087211fa27fc19b033235b223fcd7d1926066423f448b80ee11fc6498c0b18b2326420e80590bc6199a23fc057005e0dd470d822d1cc50ff61af83fd067a06141ab835302361e7c29b85350916017c23f8d3700b60d5c0b58cfd00be09145e881bd1d2e3c7c1b78d3f018e03745fc8831007e10ec68d802f033609dc1ba875509fe34f223fc35702d60d4c08d8bd11e3e11fc1b788308d8f2d9447d81011149122e1ab879f0a6e122c76f81bc891706141ab879f0a6e05ac29a835302360d7c1fe833d048a06f406380d901aa037441886c708ff122c1b0847f01f2327a23fc9cf113e11fc4e5448b891621a444e46c799fa33ec68d8d3f17f200fc0cd805904ee00bc1ba8d3d09fe1d5421d8d3689ff106421090411a610dd620e8374891703e407d89c086bf0cf4325835f0a810dde2318fc686eb10e43aa435f87fa06141a98357067a0d7c29b81bd01b2035406e837514d2196c17f8a7e82eb05d435586a90d8e3ad48a882cc86eb14dc5e8836f02d60dd455e88dd02b603e44748c1f02ea33f463a86ab1d421b1c6a481471e090dd61ba811b194620c41bb8d1a86eb0dd46cc815b0cb60bfc5a343758d0a03dc1ba877321410dd615c815b1d8a36443558375209d0d7e1fe833d030a127c1ab83530f3e149c29b853502d627644ff87c7115a27143e287c308fe056c4f88c750d0a2f440de811701ee3a847f3836f1b42031c06f848b1d8a35246c88d990d5209dc1af8eb51dfa10e427f479f867a20e21fec35706a61e7c0c2835706a60ff4327c6530cae0bfc4a843fd8fee25d44a38953065e0ff44b4877321610ff63ac864e867b0ff432b83fd09c213a40c28353067a21bc455865b124a29fc23f8b46915722ac32d890291570cbc07c865b14de3ab458e486fa1ea21bc32d89c290df196c4fe847f11550cf61fe84e906ae0d4c19e865b12690cf61a984e906ae0cf41fe84e1030a21bc32d896690df21bc32d897290df21bc32d894490df193c435c65b068d193e8048eba87fb138427384e9030a0d5c1a983fd0c9e253419e894b128224ac437900d1291193e274909b09c213a481584e9214204042748ebb0e361b345348fa11e090ff61ab8353216240ac84d90a10ca6040422f8a671d76056c3888eb50dae13f43278f02830b0d5c1a9886b0a660ff441c90b109ce0ccc610812102b214cc815909b020206145348f0518531b2c3578c28830b3df432981850c6e40ba41cc64b0a810ff643583530666196c610812102b20d5c4358353068e426c858865714fe4304782434787fa20e407d80f913dd061608d836b068e465c68f818507fb240c44081011155061668f8f7d1ac605040c283fd18bd328e07c882299430d741a7493f86c20d7449f486b86ae12f6317846b024214cc27484bc867b21ac6508935067a24aa650c86b066e0cbc4a84c9f8202233a434c869128603f44364869820203e446244bd9efa12f242fc85f10d1059e0b38510895b118429484ac8f930f6c3e447498c2a1d2264ac3212421323e28f91e4988f084c623440b8882102a1bec41b06f90a0621d8280931b0d4c4c6498981062622643c52122ad31fe064923298f3129482245a7831a169a63ac46324a905be0d6816e98db0afc8984c4d9d4a460a005c05b0015312e1638e64988f0a6c7f648e78c2e40ca266c4cd11cd2bce1629106930703546b740bd81aa02f241ac04f1d81194608b811b00a23f02096c199025917ae30288348b97068c32885ca8ba7174c2f543eb87d6260c1f083d907a631ea1f5caf3188e0fac1f28c84988f39241f88c7695e72bcc7254c458a3613bc2a042fb8c520bea17ec2bd05f930fe617905a987315148a14c37872a30bc8554c338c2a3f22617d0030e2d2bce5798e56838b119487d81c4985b0b7c08d4c29820205d256ccb4702b625fa47cc7570271238e0e981d514010a4e2e085bd0526176a266c8e3099a23e2471c8e309a2135c56c48e391c2132447144d389a617b2612c52109290f3602883cc9843119434284e10a66320a60ec54721fd306e02884911d4a047260bd10d05a530561878311052a072a321c1291ad9122e0ad835d1d8a3e241a744898c0a12242458f1305b6190a609c4ef1d053046306846708d239ec2b7848d05cd30362a2855c980f0afc8e646ef8d6608ca334c43b08ad0e5e01c83970dde022a2afc1d90e7e1b14334855e9487290c3049226907b016c41e42199e861702105c2190415301651a832711b9300630582c7058a408c2b44bfb81f203f44a54bf5857242225f4c58f1f69059e0b3816d0362142a5f0c35523292f760289099077d2f66066802f18ea3c82465cbd911660c844654bd986720c9c5114bd7802a009c08c4bd1815e3d625e7c02700563f5c1da83be979b) (ReplayFast.packedGroup 6 0x2ac05d801b055200740ba806100ba14c400781ed011e02e48f481bc80bf491427786050fd1006e05d805f0172006c00f82f280bf17b400dc0bb017202ac030805d001e007415885311f06006c82583350379006e0ba83170036017c415806100ba02ec05582b10a62078c177c34b22de0d0a02fc06100ba02ec05582b10a6205d402f81e3069602e4055828f0379017e22c82a300c2017405d80ab056214c41778175017200746a5904b06060bc402f85af037a465442942f180ba02ec05582b100c20c0c1778175062e006c02f85a50b2616a4415885922d2218202fc05f00ba316c0a08d6085df05d418b911505e205d418b911508b213cc177432d8c1a126a191c11312950bd6051806685e3017420142ef8cb61e3a176c11306aa494430682e282eb0bb40ba845885db3f1432280bb01720dc422c806100be0c8c00d832d05da1f0c17783e3245a35a2177c06100be017461e82f118050bb600d806100be017417a82ef05da2ffc1f18d54865b116405d80b906e20c8c00d835b00c201743e9832d0416201c3d881e323b50c8e1ad80610f9a20bc412836320c60c8c3e1435b80c20d6c3e6882f06c61f0c320862d0647209c92683230ef50d6e00d86410c5a18bc1ad87d706461e221adc01b00be01742c8835b05ea1f3c1e28d7b1916051c3ba435b8f8638fc1e287ce8423084461342f586b6018402f82f505de0bb46ad47cb8a36150222cc7cb08b11f0e030805f05ea1f0c6fc47cb8ca6206a22cc459017602e4030805f102a1f948ad87f920261ffc4da862d0c620dc440687cb078a48b46b482ed1aa926d622c864110291f9640a864508b3206c18b87e522b6017427984588fcb194c40a47c98f922d2c2d58af48f93167c2c98aee8a771f2464b853b1cb5081e30586070c1a161c81e82068f931f943e48c8a92cf164c73449539d62180c2b6494b8a4612724a3c6031f2d2516101854d8a9a07042b5494180fe40d23c8c9410b521e442d98aec928325049218af8928316943c8493fa0fe0efa49cc42100720f441bd876b15b60e6249ac50906d924964db829d159d112622483ca92072c3c2d28b0c91d30a7415189b4915f13b428d849c91570d9c5324733a25a46fa239c29703fd11c6307847308e200b21c5c38b0e6522a632b8b3a914b070477681ef113b0d4c171486f958216a4566486b88a214e2157c0dd055d21a60d58540906720cc457856c90c7124408d48398aae09042df48319cd616fa411c82318be050c5f748238282051c68f47f799ea358c0a58c02899313248c447df8102393219ecad316020e4c58540c7867a031c4a342499b5a33341248db88ccf15140eb86668f8f185449c47c385e235c23dfc1d522991e7e499887f020222a23cac32b04011df674d812c8817102c79a921c80ab14742f6843101ae01520f2c1e503ba408a3acc29d03aa2e5a3a4c3952166157202ac43100aa10b22f5c1d70bd6164c886473b84c617b239ac44f20811b5e2c88545248d199e2c985608bd70cb483845db99423ff464a44ff836205aa245c7951d7a3282207c7ef14d50ad625a802d0aae3dfa0c2c011247d02961ab8353056a103c052865b03090d7e2278416830b03dc342909b0cae2ccc080897e814b029415a848b06ba0af4207818506ae0d4c27f918106320b3436186d706be0d3a27fc65b0569029615a80a5081e12fe32b865b14a9103e052835322e105d632b865b10c5029605284c502ea3d14245818506ae0d4c32585410bd613fc31b8c750d0a3a842074175897e17ac32580a5098a0d4c1ab81350bb61a142a0848b030a199c17f81748ccf0d4c1ab81350bb61a1433344bf814a131425d8537097d14d65f7814919e912fe8c38637014a131425d84bf0a6a183439a83150e760a2415390368e7701842f482971fe23c7c7fb826a8e6b0dbc394c28b2149199e17f866689ff199c0ba447f84023fdc144826a83cb07942b441758a4e3e840ba888312d2135c4bf417582ea244c482847f115905d60ba84d7168e13fc507417593e205d458f46b18eb2208c4b480f913e1199e15a835706a621aa245c2ff091517ae32b82b48bb7046c63a8116891741dc15ac2b50bd6176c324835306ae122c17f868518ea199c88942b58916176c2f582b50c920d4c1ab818505fe1a1407b8c75059a1b0c36b83fd0e5225443588aba8e530b3436586af0ca6254c7628abc856b0ad415b82b91efe2842358cad102b63c0c8cb8667a34e045a327c23723bd17ae245868518ea0d5c1a98ea1014a131483e45db86a60bfc2e4d00713ad122e05284c5091620e227fc15b1852481a0f2cf9103ca15ba245c0a5030a0d5c1a985270916234c54e84d705fe2aea245d1750916193c4a9448b891613fc46184d705fe299a27fc45f02b613f439786b105fe194c1a38ec48917117c46e875914d2276426b815b15a213f48098fbd0e5111fe0ad845f22523c1222cc40322b505d60ad8174888b3fec40c429596320a542f54131816a12d409843fd94ce0dd63298a6886bf195c56c433d8fbe031e49f80c712a509de75288ae826318dc77086a4818f0d9c49d40a5830a0d5c1a9864b048a0cf41fe8c750d0a045c3df9109004e008407380e9014a352402c837718ea15046d085370a6a2f448138f1f06de3f9c06380d9198636646c88c1f04ee067c01783751b3e))) (q (q (ReplayFast.packedGroup 6 0x347e2e6858a90a7347c61d42e390a60b8a0a8c1511bd205246a8415182a2051c6ac45779a4615d42bb8e2e9a47378c2b98dee9a3f378c1ee8de69a2703942df4d0d80a20efa125cda519a2092c6e84cfd877e1fbc8a941198052005c08c4cfb8452088c10b8da299ef464c494453b806200bc01f416182c214ea2bdc4610af533d60a5814719ed32ce304860519650ba67738b1705d133c63068498995732ac6338e3307ba38b2171cbcf05c533b632a891899c3030c77c457b878a15ea66cc2e105c6013c74346b38d6608d23a4c58d0a8a1d224ebc9d7096a3dfa24ec51d21ca3dbc4348eea87ff146c1ff849c99ab17cc2414ccd810201f413748578102215a415c49d0c960b9a17bc64b05ed0bc68f082f1076e20aa260c1e31cea0d4c26082e1073e0ebc4294ad983b62b62546ca8d0caa2a42614c5cb185133260eb90da8be30b2c2f8863a8b970bb428783a50b952fee8408bfb119d330e0fb89d2996f144c53a4c299852044c17680531eed24ce0eb81d513011e7e3cf893312012a663298a9896031f0c580892c94ff2f4440a47c996323602312c6172395058e09e813f01e2058a0b3c1670f9112b631284ac876b008c53f43a387460ed2417c82f162b143c58a4be58a1e32da5ecc50f17c902ee29180ba855f0a2c15743a38a960e8a25cc629097129ee1a98a7a92530afc494452d833a14b24dac6091369071630a81c495df10745ec4a7f802a29fa345c14d0d15228680c8aee8b9722842e54ca98ca632a2417c50f105d32ee02883c099730e4c1c888ea990f148453a4c77849621525ffc78317fd1d7630b84630d0a31d4086875c82eb143c0ba8cb514c130a61aa91aa96ef05046c042c18c1a321c1608bcf16ee214a17ec36705f92ea62918c28962b044c0ba925103ce31da451c13d244a11a43f444c989922c5426b890a90b72ea4141432d86a60cb2300c85b1145081e3008206920f163c4834c298226138a575cc2915d532de089835505da0b8c65ac3ad073a214a536ca9906ba29b22e5c3551ee20ba4087885286530cec1948a348897112c2e5492785c20b8c5d8892695f30b0457c4cb3a24a1f3a658c65b195f194c51a4cad8ec20f0263bc1df0fa52f96291811323c202ec24b84690fc903a60748fae82c305845f28c7707ce3212655d1c118ca0f8c7154ae58cae2b92653c657158131761dc8e2098b3039c0da4c3f8c26159c62c4c2186ae44421d1c3a30ad13046048843095db03cc18745d388de31720f2c3a503c904ce0998cea8b3b02fc05682ac83cb151c1db8c20826716746088c3f0bda3d6c153801903ca1794576863920fe174c9318f0b194e0d2c42881328b3b194c2ce8fde9953196c8809084994f139c2014ad38b3a2b4a652c3e307b62fda651c6130bda147442e82630c9930fe5b98c3e993f06dc7d14c959fee46d42df4c8d8032209c4eb856898db08048da910a8bab18d42ea81fd0b05317631b920098b3121c3074c4b962e475c2b74c3f8ca64692614c58f185130f632d90209853194c5654859873a2162613c5130c992bae2ce8abe8b6700ac00b81ec82cf16a42d98aea81d3119428a816701d21442099c635061a0c3c0fe813320712c2e4c68b0a984b1854232860e984318543e98a10983f100c8538e8a9823194c32d85a915892f3e08a8bce981709a40f7826c980f007c78e437798ea0dda600d253092d2ffe26990e497bf31d42708377877a0dda5e7c10d00592f360fd91f4972f039c1884b8d989606ca236c46d0eb92e165a58a8e96d713841bb4b658c662e3a5a5c6530cb62a4253cc1c90b091fbe28e8a748bb3175c2ec80c4881f103c511840f14f2295a207c40f06ba1fbc51b41ef809607ba59dc2b717d12bae2ce8aea8e4f014c3e945018e4e140224dc35309360bc4234846703c2076c0164b19834e04fa205c4f908152c3e8f981969617076c3e9478986ae1e2206bc0d705612c063e190d295f32f5c173496781ae027a3efc1d517720a743a386b712cd003e00787de9283003c4a04471801e11c2399c00f0e650ad600782b4906b003c41a41e5801e0792098c00f02612bbe0078c1089a7003c2694219801e0862576c00f18012b660078b848f0b003c3c24a7f801e2f3a53dc00f16d5154600785508ebb003c3ae4a6f801e2f322cdc00f0b3508be007822e94cf003c5c64661801e198252ac00f2441214600788508d4b003c3524a11801e46c24ebc00f1f2127160078f2e9383003c82e49b7801e47424dac00f18d9228600791c490c3003c6034859801e446a429c00f236520be00791ac9057003c81444b5801e12d21dac00f0769209e0079022904b003c799481b801e3daa40ac00f1e3d20360078f8e8fff003c74947f9801e3a523f2c00f1cf51f5e0078e7c818b003c062402d801e00b23e9c00f1cd91f3e0078e6e8f9b324419786e28f87040407d88a0803b1d1438c801c8f63185c1aa864c8f1f3eac8be433782b6176a18fc337063e22ca2c5c54f0b151d9e02687668f13025c137477b95be457c57747758c1e16be0078f4288b30e846124371801e043c8dc435b81ce04ea196c1e323790c0e0f1827085e30cb417341758226298430692508177044c530860d092d02e626b80fb0e9102ae1c98545187d023e316924480c3164c830405d8b26419a00ec4cb1d4d006e28a8fa6801f) (ReplayFast.packedGroup 6 0x43c0848eed03652b7631890c694f70afc7b84a4397ae0d6e1ad91c9172e06ca1adc30f061a2bfc1ad422399fe08a45f3421d843a088c5f5421199f60844611488583aa075c44249c5858e47fa00dc117003521be304860d1719216639f913c906f134c64e42b5826a0ad23b1c3b902c11cde41b8ab08d832c441ca8b328c432cf458245ff8ab20cf41ca8adc85c72bf45ab425f857e3dcc7cf41b783b60d4c12f82e2822304c41b781b71f49024e04981108b670d4c619438b87163e02219d1b51fea17a2170c63706a60afc17081db13c2046466c8a7b1d960c42208c135193e420a12fc521182a0e84208825f0865168642c89c4865329e40b34325814233ac3c185e51e32173c406429b94ce1792118c8350056425a050c653065202820b2c41301d1028631c8cef02ca028419286530cb632c43f78b73134a0754565857b0a8a07dc39e8b8704621cdc14d8c390b86179a2bdcacb177226921a2ce3f0af237e20b2c63919de0594192c58f0ca6196c1a2416582ca33aa04ac095077d05962d080a10c72024400f861b02ca1f1c05282a5169617942e190a10ca6196c5658d0d156615142bd41658142168400f80910c724284815909b0ca6196c658845f00c22b2a00fc5cd23be17a400f82591ce102463c1851d08260c947558431009a024413382610bd2290c10c816514cd16863298b3b09af17342a785e9074f479c75943258a2e104c75c85ff0bfa142c6cd90750362304453342a5874e0ffa0f9c5c30bc902862ac81f30142168443740a18c7233bc31c83250172073c05083531866196c3298cb120560ca41ca85650e7a1d1c5b987370d6e135c56540a18c720c9405c81cf014216cc3298cb119520ca431082a5195e30cc2b282d905be1ce41b58cdd0d0a1d8c59c863a854b18e481582a5072a338a26bc1f7172230e2192c65b064a02e40e784d7200d0dde23188e70aaa0afc31b861706ee1b040548a1e8173217405c8c3c97b302941ac433b8ca60cea05cc653067602e2575c39509051b065ec8684817302e40f9c65b153102e657581f3017109560ea825283e718e428d8caf19de194c32d81f3026629d465489a503aa406c3a386c104aa34de14d85ec817318e40f981330cb6194c842902b01722372657c38d07222d2c1ffc4ed07fd2bae32d865313b2075c26bc6530c7229a467782b917d20d165b98aca83e7362432d8a990cb616a431c81f30592075c1a28dbe83e718e42d48653195e18844ec8cef16e62b2c2a284d71a1a0d4c65b8c33157a07cc553486f8cb618e45758b7310dd2cee31c865b1962426c5658b3b13490a4605f82911ad12b761c88adc9993125c600923709291f3607e87cc8c5315143144c398b2630e256cc01515b10c6e18d8cc886070d4c1814c158aaa34da22cc46708b1251e4a38ec688970a14225483d87aa20f2363c1710d8d2cee0ec8b3a9693075c4c24b3d872a0e445704b13872a1592508c1d71675259e4b385ec8f3f19643cf476f8a262c4a0f2c6130a8e2cf41d2876f169207923b7c76f08ca2842587c1351829275e3298aa6876f0edc1d289d68223148c0098111161d20ce8c98832999707dc59640db81b609c25a4c24110723cb42eb84168f1f089420783c50c010cee19d91ea89af21745a440b98172135c2f7878e9693196c3298c3d19520ca44d281d516920d24665450d8a26143261fd1ef1b79172e90b8f9b0486030c820449b867623520e2ca610b9607121b6cbb109362c3c025836c97b30afc7bf8557179d23a674488e8962b205474748e98c963cec21a426d9e763a8c136482f91d22b344748d82893716b46ff43ad8a1e044c24d83ad073a2b6401645cb905e172c5ec8b1505aa30fa0f9c45f03e5362619d91ec8c5318a40fb85931f9a2ee20f9c39503e53616368873f00b9360e14f89a29afb080c42192649ab32c3c6ac912696a319745a84afda3c62bf26bbc51b1ac61f2a3bdcb0d0ef535c622f855c88eb1d8423a4d658ca6196c6b24d6994ce16fa1c0c5af070200b26b2c8dd09ae2a9a25bc4b70a81358e8b38a149ab301341b64d5596d640aa6a9d10301d1351691d8bfc9a77131425d84cc943f13b428d8a1486c70d841b18a1e9a1b29a415e8a348abb0e54848855c967321143ec84d1044913262648b389937124452c47e380561f8a644c6170cc20b92591ce810bd9296608c8d0c942b21a40de482390460d9c1b18a58904728541b08a2486db0db458745a38b46164448d47f790461fda1b6c09d015a0db22bac5750ae637c250cca19164638d41f38e3c943338fc6a28e4287030e0469b47e38aaa34ea112c7e3044a0d9c50c8a5c8f171e2c1f98c9b19113536564865716ad352e6398e4307ba38fa586cd4b161a2c92653c655194d1fb63f68a17a3320d841b18a16961b0e3c1c98b0c9a970e441c98b029a9314fc53a4d479c8a384c10a8df49a8b0f4471d4b2387b60f5471b4afb8cba195c57d48db9646236a69dd1bb0b7934de20885c09a63387470182091b9d32666bb83d11af50dde2708b6b0ec20dda630c39318c10fd67a783f496ef350c5bb8c98920324541c9890088db124490643f58a9e0fd4236802c852741041494d23888e10f4642459b80520efa178c59b05e11c9e69183b9030a3c8c08980bb0e4e125a691c5230a4a0ee253cc5cd14f2477a1dec7c70779)) (q (ReplayFast.packedGroup 6 0x1a02187c1091b12466a172c93313a2074c4ce42e18a463ebc8ac894b08d2356216fca790d0e2c12161c20b04c6201a149c1d91ead09be3098e70840f0f44334413d8d261bc425584471042049a05fc13d027e004c41d40ad817e02b20ffc90f0caa242a056c0ad0561062e1a48be1031507e60fc81fb9b8a385410f8c7283f309bc62982271b65062e0fc83490c5a062c16a861719660b0a0c5c18b069207ec02f418b869207e4316820700de000c057801503fe062a103c1f9040e0d240fc862d0c2e0a4c1da87cf0587153c307429382c207e4103821103f60b9c1a982de83f70d245f081fa84df08841168c2a83f707e413781fb19360a4c773816083f70b740fd912085272dcc108426f86923d140fc421195f62a320fcc21105b20a4c10882d9069207e430b826f05522e4c2d99154855339c41dc426f84220b7458b83eb1632103c1b582a884470fcc1ed8c6a84230b940fc821106aa0d248a58fff0ec6088a108c2e1044608441a9830d03f21fbc3b142238422088c1a9826f05ce0c34161813d06d6103c53a853f05510c3679d806f054e09c2154c7d105230aa48cf426f8446185c14182e5023208441118cb71d220d243f7835315f2080c77382d70c2e14c4153804904de0a4431e85e50b6e183a148c2e503f23b9c52c829085cb16cc11142e184220b7e86a85ec855314d40a681451805088e1a48be104221ed493390d50a610846111821085332ddc0a2814d181d0a56009859a8453326c0354211842207e411483b9052a014c67e429594b2475c1da82030a620aac1a982e70c16476473f42298692017c108861705b6124c3264211842208a416c82938c2e14fc32642299ffe08441148bd1040908a66a482ab0a610846108834904522c5c1f582931086103c1b58bd11cfe351c57d919085272fc424c40db9e76036c037422984523ffc148c3eb0fe20a42114ccf11055084616e82db04520842148c36b081e39146e1822718e108a63f785a717a239fc138421185ba0d241088fc7043b1814922421185563b9c5eb821083f30d247ae861703f218f4277821d10b907e61a481f91d623edc30181e323ce436415485ec83f307e4111cbe10691087616c81e705aa39c47b64211840614c20fdc61705b639c423641f99eba185c42e82d90a9239c461390fd052507363e98498836f015c02d8c6282231814437410f9bc6111c6f54109821e04440db8b110212151c430856a82230c5c5888109036e04440e6804f03f5044618b8b11036e04240e686171ece29ec325811108862f5c0fc856e822318dc2b7811107460edc62641fb83be07ec43041cd857e185c17281df03ce07ec3994109836e18dc08483170c8207320dbc2110c6a088c2a38b11057e185c10e907f205a077c2ea83170cc23b4c0db422382122c448a481cc843b0c5c10886350c8233ba108cb11062e084456e821d1eb633ba10ec35303c63d9a108cb1102120c5c0d981cd839a245c19c8ac2839b0cfc24d41b3857e185c3188afd04220d6c08681b3039a12243074211857e0b944f0830e83f30ebc1cf81f9104d07ee30986090a9618dc25a8b0f005907e609a81e1026208020f0c637138906de576860e82db0eac774414b8f16397a088c013005204d423781110d4904de10e8222822b26dc21841098212043e19d8add0cfd042658882bf0c2e156418b8109022a052c53d8fd3021e04dc0ed83f4826f3f4c537810f14f618d415f8eed21ae0c3409b836f0532428a0a5c11516220c5c0a585b306a63d9c0f089e1057e336408c8131082224a20a5c11502122c440a58b11062e156415f89270c96153c47381b71f460a54769414b857e1d7208ac1090c6a2c4415f8617062e153c5c681fd03f604547e983710716175c406411582120c5c5888617057e18d42a78b8d03f607f456e833b0ab204540a589e106a633da0a5cadd021218d468f8cee822b185c2a7860f062e1f4c6128469131a045412182e5191205b48ef8f0b009622bc41782ab0f22316c6c98d1d19b6052c0b9888082132c443128108836f182415f8617096212da084c1090c6e2c4415f8559062e06dc148892716220afc084863705220c5c2ac81b703f208445d88c2d045200546368311061a04dc76f8f6914ce179a114c8a50e51084619d8add1666075458882bf062e3e7c5eb8c6d04520c340218f6904210a4630b8685021a118c12fcc750ee906de15f835305c23d9c4c681b706ed0426588862515ba0cec48e843316220afc30b831702120d4c7b381e103b60d6c3018c9503f239c46198cb719b204641858edf05223a2c1b780c1082e17047f1880683f32b74677410996220afc30b8559062e04247e48926821310cc5888559062e0b7c0fc810917ae180c64a82290086082a114c33b15ba2ccc0ea8b11062e097c073830b1dbe3da4745821083f32c4421982df062e3b242d7820b06762b7458882df1d922ccc0ea81f9186a08a47598dba8b5f043408a85af192a082a219cb11057e2b742ac831705ca27845d88cef0e52070421947298eae1ca476987578eae069c185491d8b262b2419c891c9667268c19c889696232b741994b058c6a347a57fc657113d2bf615f810913c20d4c1ad81db1ecd2616151829d1309290e0ea8b4882130afc0848a4305ca0c3e5d881b31d963fc418780bf0275042615f8a7b1fa6) (ReplayFast.packedGroup 6 0x1fbc08d84ed09c210ca036c00b0326065402ccb9b0c9900e602083968017334404481a51b0e06ac6f58de30072214c0368d51095602346f281a91bbe01bc059843f00b2033403a8ded0272377c6c385b90016374201cc0391bc211cc50d408d883a102a044c06d1aa201bc6688089011a37a40a881451876343c7738ded079e04ec8bd8dde8277378c2538019087e01640668075033e04ec6f589c11bde15dc50986f5089104ee6f180cd00ea04e44c48de5083a282a09ccdef0aee177c225408d807237840368d5108e62e6c7448c3b0282343c0de818f03221932044cedb061501b6037806d027230ec04688531bc6483c6878cd123aa361c0b981a70276008421f8035027e11cc6f68133011237941c485770b0a3f1457a4139834e04ec0098396811b0f3c6f1806d241e343c66891d51b0e05cc03781a70276008421f8035027e11cc6f68133011237941c485770b0a19146a64089883a2bbc2cc804480db33440d3808d1daa343c01a863f1b0e05cc0378139004210fc009849f019a11cc6f1805b011237944fa83cf00da214a044c1a71daa343c01a863f1b0e05cc09c80df004e0b146ef819b1dba37441438088858b069c09c802119c2206a046c06f1db6334401c8de1011a0e1c0b88d0f006a078424f81a711f20b146f68de307b627d46f289b714aa011c1054389851a113c79f4387834e11cc0de4313987600bc028849f070e0e241c288e71bca378c42987071d41023601c8de100a207840378cd11bda0064099831300560e1c1c4838511ce37946f1808d1d4247c420e83db1ff216841d08ad48627014476d8312846310bc118437d87e637b2046c0e70a6901be6f684730072378450d918e808b0334414808a807311cc01c83cf07d201bc61d403999a22e6c01c80450ea210fc61d842106fa0914046867b0e1e1d4a1becedb1bbe10fc61d80570842033403a847321aa05c479286750cf61b9c38784570bba0ab42ce82730cfa262c0cf819b1bd60df46a88d871bca03bc49a4045896a00e666883970022004c0228da51bda156c7078de3084200e41bd8939073215dc37489c10de237ac14084ab093e16ce74f8d508b5f1a740ab443f887e10f46f789c11bd50e5e2398e8a850b10841cb4243883202e2044c075048616e41228def01120a14779459b8842453c792456b8de20a046f1454d8a7a37a225acc3b188e3762249ce891bd1121624f82808907127c90e447381ba376406c8c471875107e2ef8dec87df0fbc6f643c38eda361a1adc54d08e50d465bd864c849f08dc127434fa1f22ee21a3c197046e0d42199c62d0c6613d207ad0fd17a2250479f80f4862712d418943318e3233520a9c15320390c7e08482d2856b118c15a841e84ef042445b832111a1053e14b8e6b1a2500fe2a0803f04ee0c7c0a78f451fa20cc418b8e828663103c28f851306622a1c54889491516295c511815b08863ff41a743318a3e0cc432b895a8663144c32b8a3715d22bdc19b8a6a829f053c18f8277151d0c7e2018f0b0a82192c01f8fff1d920b9c30390cb235d09de1e78fff00d5053e2a0851f21ca02e40a78b4b1e16100a0a7c3cf0b6500fe198831f029e15ac01f86390a82147c3e5879d02360d2c692403f829e1f2c6b2402586620c7c87285410a3e053c05c835b0ad618e428987cb04ee014c39a83bb004a3c6486c803f0b9e3cfc69d403f807e34fc6a18d3d083a173456943318a8215ac28f90e5029e16cc05c431f8f96150428f856b063e24b43e189da863f2c044aa80f911c1053e2cd8333039e15ac2a085130a3e1f2c872814f0ab21dec18f834712ba2c1c581845f0202120c38d86cd06620b4a1a3c31f0f9643942b5814f0ab21dec19981cf0a82147c1a383c3090a2bac2f990b50ac5121656f84850e8e1b3416982d102120adc51f44858dae173459543c38e2e1c6c39c86cd07850c7e0a7856b0a82144c3e590e513fa27944f789df063e117c57587170e72173436b8a06829f0ccc2b5814f0b66277a18fc7cb0a82147c1a3414f8f960ccc0e7856b0a82144c28f90e509260d1c199856b0f9616dc87287cb0a8215ac2428333039e147c2d78ad512b2046c18f82d30d961abc0bd808506de053a2d7d0e50f961504289856b090a1754199838f0b5e1c6c75d84d511e9175658e8b07071e2b9a242c3330ad61504289851f0f96175458e897315ce04042d7871b090a135448845d58f960ccc2b585410a3e0d1c2d7871b23ee16de56f85b3962e01aa2d7c1cf0d9a0b4c1688109056e4612249c77b12ee2cfc592845f0202120c38d86cd05a60b4408482b714950cce87287cb0a82147c2b5885d0b360ccc1a584928b37462c758456b8bda037460f454b8a123f6229dc6090c1603d229ac49123e112de25b8535193235fa29ac3d507b635d225bcd7b1af20f9c6b9449b89e6100a24cc0791ea9124e08d83b901721dec1a38d20863f042418f911c8913042446542cd8d8a1c4c166446d8c624912223c3410315110e1b382fa88672b9454242cd859a17dc87744118c5a45240c5864087eb0f741b843eb8cae2bc21dbc89b0642227a1acc18f06b10ebe91c85408747056c35c438b8876116a1bbc3430c620d2a1b8c53b00cd0dbe2f285b5089e15a482085ed0ad63c643098c2704c63aca1adc0d5216d0cfe1aa835321a90c4602d807b0882))))) (q (q (q (ReplayFast.packedGroup 6 0x486c07781830a8100266f48de5005e343c61d80310016379c1f8843d00ce212433586f100de0114004406f9bca113c0ae40459bd2379c61d83f1087a002c0178d0f0062019c339870f08aa106482084f7187637a46f383f1005e343c005803100ce19ac398843d1092378c25286550a5500266f08c791bc5001e04488070112214c0448071048a30ec004808500a600bc687804501c6361c03f80e11aa2001c06f806f1bce033401a800b08e606a463f8419083a19bc6f28385136e152c0e18deb1ba210f41c482af1bde377c0d18498810b00244e3806f010a01c661d800b10a61d32022c00900de379c0178d0f006a002c0228de900e20e141f78089187606a463f874d083219b4768810508ee0214029840307750216122808508e63fa48c6824a8113271c0044071808a37a40048de7005e343c01a800b08e6379420e80891876022c1e78070811700bc68780351bce379420e80cd011619ec3878a0281130fc40d440459bce00bc68780350016011461d80891bca10741be81a88113011461d80091bce03340178d0f006a021400580051bc6214c1fa81a90e9a19ac3368419048a1a4c768810508ee14f46f581271aa23a7c8ea80271e8203cc28680e6808b3a24004cde71bc200241e88de28013379c6f08f250cf21a3437a800b005e343c01a800908f202240818de31e4a19e437686f50cea108403a805b008a0dec140876b0732197c31381d10b1a0aec77b4089805e343c07080e31aa2361c8ea84851bc5002679286790d1a033401a828500120412037cde7019a00bc6878035001601bc6f480891bc20f9423d8f25050a19e40048a4c811301bc0178d0f006a379c6f1843b1bd2177400584731092286c61d404588760112037cde30bba379c0178d0f006a10ec0378de1008b10841e8804480df01bc23983fb00e101be2ee8de7019a002c61d885318fe19cc387838b1bc501b65cd847308523fcc6b780a5066900161c2849f0106002c239807500da0f3c1fd8de3187606dc6f38ded019e31fc21d80050cd61c3437883c7079600242bb8089089e35442598deb01923cfa036cde700da01bc61d406d819a01b46f1843b005e343c01a8385093e002c80080670d1e1a9c335866d0ce61bc433b870f078e00240448d51096637ac0468d87033a05cc7f7903f01161d3423b84f7083209147eb83b901cf1cd42e5408d893e0e146f1806d019a002c0178d0f006a019c339870f087619ac37883c7001202246a881ad096637ac02d8075010611cc046844f018a032642882731316377a046cde30876127c005802f1a1e00d406680670cd61bc41e585771bd9022600590010d3210ec041802f1a1e11cc09688e5024e361c6ef8deb0f0a152c3ff828b083237bc79b8dd880df11cc038406d9bc60f64249885280d30384255852f024d012663c912b1d39010e29e8dea805f378c0218de1023a37a4017800b07a6012423b851b092a03b40348d51094e48d438f86f10d2604f490e812d1bd60f0c6f240698092146c021811d092a03b45b584771bc20dec6f483d300160ea40374049805e11cc024806919a2443c0368d5101ce1fbc08f406d88e604746f480431bc20f4c253806d227e10ca036c11d1bd2129c091806919a2010c6f0800b097614cc29b81691b0e04ec6f3404988e600bc0248cd100d3379c08e8de9008637841e9802f08e610ec09c80cd0192115461d870d00d21bd490f8d508087379c6f1811d1bd200bc005847307b2010c386866f011a37940368cd118fe0222036c4290091010e6f1806d023204746f483d90876010c61d80cf08aa10642018eb6823300bc08c408d823a37a41ec86f502a24872036cde3023a37a41ec843b005e11cc046838508b237946b78cd1019a107422a870d00da1bd4241408d82fa01b623b8de3023a37a41ec843b0016023421984db0c8a0eac38f8ded0de201b41e5417d891a11dc6f1811d1bd20f6421d800b093e136c38f86ff0de21c3490e8de5190614cc2268fd92086106466880cd08a9057620f8dee823b11cc3ad8c3b1bc604746f388530876033c0648de10922057420c8455000a1c320aec0c91bc2033c017800b08e635bc75b8cd1070a31fc6f28673083a278a08ecde31bce13b4017811b02320f3c239875b187610ec06780c91bc201446f680050e1a115422d8993083217742ef8dd9078237bc14684c105590326017800b027200cc78d8752805f00bc0c68cd0805f3b2461d802f036a37840288171001605f40c78d87019235440738f09241e04846f3831310a606a420c841d056637940419239056a320c08e87d71975032661d8de7019237b2095c19900161a4c350867d02560574139836505d60da46ef40c9833200bc064800b07e606a463f8419083a19ac3398de50d421c3c91e84f720821cd421b898f1bdd06d60da80c91d9230ea0dac17108e606d49058de71bc60f3c21d859a836b05c40058c3b1ec6379a0d4cc7f01923d820cdcaad0b262aaa0c8c4510189054624f808c8087010c1cb40059bda30ec00586f50cde31fc0338cd1000a201c10587410aee0a34786413b8efa0a0209cc473083210840248cd0811b12942538deb18b23542044c75b187501be0da8dea80db241c486400b9bce01b423981bd00163cec6f181a71aa206ac6f584ab00da002c61d885302a2050468785a71d9e) (q (ReplayFast.packedGroup 6 0x168c72740498832114c6768cb90b463952022c31700760cb400b403d88320cec01d8317007a225c17f86451d06304c320862d1132223c44584c5111a18143018619112a448c1e2838f0e2e3abc39c85270a521b5c44888930083144c7dc850a807b021c01e8657061e106401d803902120c5c17f86450c8218b413b88d71196248c1e2859f12ce339a01ec3210212301201dc03b05fe0c3a01dc039062e0c3c3228e831826190431684c50c0a186419381090912019419c8a29144e24ec51a8a2f007640741e287170e221bf438e83f7242a12b41c7852714563e64512403b8b3e28ba00bc109002d00e601c803d061d00e601d830f062e190431686030082030408482ff027e3a0c32280b1018612240228e89007101160848317040a201a01dc30f0182184406182f2807304240b0803b0d06482c2b6803880830424670403d82120dac18b803d0c8a0bfc0848b190082010e3ec80431195010618b803d0c823a0c3228c1306660bfc084804116c21fdc1128601081e0f1467a906517e5010618b82ff0c8a304c74184c50c820ccc01e81b9037614f40b8861901ee06347bc84890212052c02180410c01010e6a582231c7a0f8c637404182c20e3492c8109044a1fb422e83c509021c4438e84af028e04948db8bdb1a46321460c80cd04563b7462a8825189100f618b86451ffd00e608484b71432050c300885f0b2200e201dc36b0fb2286201ccd411a720f447448d328067195c506403183ee0002017caff115900862928357012e0d1c3c44017a22e0eda006c3bd21d5002e58b80da8013147428f80b8800f0d545b74005826e340468a821f17d9000e6658a40800300040068171000e33440c9819502fe0f3c4298ef1000500060068171000e33446f38001000a033c00b4005800a37940048de3243a1be4339800d02e2001c6688001005e343c00591a1002f3b5c61d400d870e0002004c009093e000401784731d3e008407980f101e9002624f8001000a37940178d0f001605c40048c3b0062003402091d51b0e14f46f58de710a6067427c80cf23f100366f4849f0002069c0178b9b001a04fc088905f22b21332006c4030013127c26180019bc635440068001000a37946f1837f0882002400b8694801300146f28de31aa20004019921d079e0dfc2208009005e343c070805b00f6002c239812f025a23941758d871bbe1a0c6d2803b081a1c0c33181bf035e3742019c0051bca0dfc22086f3002f1c0420640099aa2378c0028de5005e343c0058c3b0062005c42980092439005e6a88de3001b12ac6f584a70a9900066a880011bcd002637b86f90d3219cc17a91ce800310640178d0f01c200146f28de306fe016c03d800b08e6107420d8cd11bc201344c18ff3017a05c46c381990012033c0688c3b1bb23a2412d82651bd237446d284a7000206fc0064009833200bc68780e11bc600146f280090d2a1a5c351831102be09cc27c8deb035620542288def04f209fc6ec825b1ba100260cc802f1a1e03840028de51bc6110402d807b0016473c09384a71bd637a40d58e891876214c0188067025619aa002cde71bc6002c0028de1007230ec01986730e1e19ac378866f019e015c01e801719a200243b580451aa23a7c8ea81a70026361c03b8049033a010a024c43b000a378404184730d0209cc062844f1bde12642e382791ba2081c6ec84191fd50116004803d0082002c0028de1007230ec019866b0d26049c0214041805e343c06f80e10b6500f60028de1001600f43358033007230ea01ec49f000a15ac6f04039802e00e46684017800a378400b849f1bc6379c0668421050210ec1e8870a802f00bc6878069001247546a8853d1bd600bc68780e1000a37840058de71bc60f4421d812709561a6c37c8f4c800b00240178d0f0016005c66880051bc6379c00380cd02e6361c7448c3b10a60dc433591d51aa204f4021401780120134239842901363fcc1c2851f1842497a004c04519a2002402080171bd637a40178d0f08e6378c252803d013610642148de71bc20a0456d9218807b005c6f58de91bc61294087802f1a1e01bc6c380e3008a334400581710092378403684290a5a13dc6f687350aee16144844009802e37ac20380091bcd005e00b804519a200f404b8473035606f201ec02f1a1e01146688017085237846f3841900de361c0718473173602640178d0f1bd211ec01e83e5001601040258c3b1b4a00cc33686651da20e6c0eb8106802f11340178d0f00de361c071804519a237a4005847300e2378402c809f013a034c0b8801718763a7434584170d12028c27b8f2880b300bc68780711bc200f40378d8701c601dc0228cd108e6091402c8041009630ec6d280570f0a09cc11f8dd1037e08ec35d866306f6378a02cc04519a211cc04d819506ae0162038c04519a211cc5cd8ff3084e39dc6b7406f80de37ac28481b100e205c40b540719bce37a40228cd100de37ac2268509208637840178d0f001601c46a880e11d3a1a24378921f1bc501c60378deb0a1205ba037c04519a205fc0228cd1080e379c00485270efe10ac2a040099876033c00440699b0e05cc00340459bd2378c6f383d91bc637a40178d0f1bce001c0b881731b0e01146a8802f1a1e002c0348deb0a1213fa034c4a70876068409e80690e3e194c26e4045834a) (ReplayFast.packedGroup 6 0x6ec3b28181197e003c7398cc5197a15e4660418389e6134c01f417d831a05f43d987b70f4601d40c187bd1e8a203c2a285910eb1060e02c865d0f8105f60c6817d232905fe32b87ae82fb061c01c807700f205fc0c187a902fa1f9a0c1c51f06b213920bfc183007205fc0c9819103121fac26787e0832701dc03d87ab0f4a394c0b586df01ee1cb47df87ad0a061eba0c4c1911e8a1f843f5807700ea203c1e28ce5031236720c8c07700f205f20c6c4ef030e05fc3dc4187830e1ecc32b87c4830f060c01c80fd02d61f7432b87f4830701d403c87790ee21ddc72986dd0d7a34b4150878700b21e320bfc07700f21ff43c087a90fce0cbc0bec1d320e505be03a807904a905ae7ce8e5282d33c2c5bb4093867e17b2016c46908ca119c08b8093005901fe089835500fe0b820b2c133021218ec2f885ef0f75058e5bc8b750bc22df208bc02b0aae045a09ac0810261045e120813081670294619404998ea02cc16380490d0a1a1c08b41318b7e0d7c2e040b38d0a18dc0248f7f0166152405284630c2a08c4666825e8167042c0098b6a80931a1423188e70aaa155c15f8439131a02940868bcf038e02a405980b5199a1fcc81b82dd11f23e8a014ca431361004e09a86371dca139c0148013079a174a009c01308de04d416380290c6e184c0b1813103c201240e54163826a18dc0b188631dc9058e1a0815f80b233ba0abc8a703aa0f220a8c1ab032101a60e081ee80b7016c0348bd30436331a034c22700d1040e4f5826881d3046c7ee8e791f0903962c9895681c713540ab40d5908e2eea042c31d123d01be1ca913515d5017e07d802e804b009402f8687014a13bc0748d7680bf017c01284ef1d06020c27786870c9629d405286151aee01bc2328d530ca230042a4802701d60ddc238405f80be00963438bd121fa192c53a80a501c633bc04287831ede179408183b3004a12447478261011603542e082191e7e14ea042c68717a23b4c0718cef249e016418790fd0c9629d405286150bda037412c826305e625042e080b90696059c0d3834d23f602146b340e382a2192c53a834b0d0e2f447ff854900b2020c42e8f5d04ba485c07280e306b60b0a0a8c30f0d0e2f443258a7502a23ffc1a58167195603341618ff11b7e05760eb909a82a333bc2e691df04b2179a0a3c6571559050e392869081b70d0486580da8283036450a413f9b72376c1078d3080630c9c018413d83ee046209dc341219613a40c5408b811605fc87e406f89de1474308864d1f7e1194037816482731dcc0818c44826f230c32b88c8825f018c4ee41258a8a0c6c0eb85930f7504662c9829d03aa0d3a025cd7d0001005e3e8801705fe223c02588950b220f142ac82c903ae07ac6e5404b802e00e416487d10c5a49144468393110a16ac5fa8886802f0b2400b861100960a0c28d8559024a13bc1648118824b13bc5ff404b8c220a0c2ac87d1024a0ee4025412b97f6049e32b86b0824b16ac0eb8125024e21d44678091120a0e8c47d412783ae0e4c5fa4125918a21b41c981238202047e0eb82d313da0cc4365411d83ae482208cc21d199104468c58ec6821f03dc02f410585fe111a06fc0df202d040e5e890fd035614e42098b1481eb0d040d9408b834a022a049c357012503ce29183ac81e3154c5e640ef80462b62073c1092225038e1d881e481bf0d048b480db85fe062a069cebf0d0e062c61440cf86521e42066c3eb1511032658b830c8187499c62140bd8b9a153c84640ab9ac2316c0a08d1c813f23f48eb8434813b18c4763409b83ae0a742af86b28133075c42c408d8dc61202045c17f14fd02265fd892a810b29cc4638129144101fe278834917c901ce1bb864480e3416c84786d680df061c913406d8046004403981e880d3083c5ea405b999e334c1068be2807f00fc2f240598bda01642a483a680b3328c2f6836f0a92476480c8f9b0b9e016406e80c480b321742a485c104ae476476c4057932226e41b089a28093184c60e40438cae01063df89b303a6281201ec0fb1ae100ee912912f02c500e6084831700760cec01c88bf05fe19147418c130c8218b446088b71166131445a86050c06186445e83c5007a3abc75485270a521c5c45c86fd0e86010445d85910a8a0fdc10b857e8083144c2858f991f7100f61c683930ad222ea01cc33b007600e418b803d11020bfc3228e8318261904316888310ee21c426288750c0a186443e83c50082010c43d83931d5e149c2948f9910f101162098054808700ec01c833b007a220418b86410c0601042b4838d008a1914438862d10fa0bfc43b83c50c32304c43a8e83098a220c32a8eaf10fe14a402a841310f1010601d8039007a0c5c19d88810c8a21c4320862d10fa0bfc43b83c50c32180c3028c1310ea3a0c262888310e6448c1c787171d5e1ce429385290dae21e4020887a807b00ec18b803d061e0bfc3228e831826190431684c50c0a180c30c804311be23cc47b88ed11d6012402b838d0ad1015e01d88df078a23ac75785270a520104477404991e216440554043861e0c5c322851d1d06184401d81090c9a23a41b58042807b0c3c01e841900760c5c3228c13008a0ee402487d1062e1914025c5ed0a0a0582024c03d008a0c5c320862d1826191417f803b083212240ff83b90092246c48a8901078a))) (q (ReplayFast.packedGroup 6 0x36492829f05462692003c00722922e12003cfff02c2001c8a48cee800f001c30b8059001a0d5408982a8801b475c02c8228800f01648eb8037057e185c0bf83090ec200348758295077e0ee4173800706a6011402a806b096211d2006c03702fe0c2415f86850c2e1d848ea805706aa298429185ad0019015e8eb806b0c2e121c247860f14ea01549178e9e80ab01542da85e4806f020c0bf834123ae0afc30b80b50c6a03c40c28761030e06241738355030249a473980570ece00da02bc083057e05fc1a080b50c6a03c40c386170ec2062404982aa806f091c0c680ab00ca49646078c7317c62ff4627819f00ae09f401b80cb0532090c3aa853d1a46052a0c6c137111222641b081fa8313014449f8a6104722f3a0c3c6170ec20d4c9319261177e33345e74185816a18d404182bf0c2e061453080070ec224fa0c2c185016a020c8eb907f045106160bf8341016a020c83f879101270afc04982e6816b061c05a8185090e05fc30b830701060afc05a818509220b9c8eb833f0a61061e04182bf016a061424882e714c2475c19f8bd1040214c20c2c0b5010605fc1a082bf076a13d431b8187062a08040c282e706aa2f420c3c2bf030a0b9c76f83551ea506161a084f50c6e0afc30b82db177e09bc62641819dbe3d4a05bd053040102d68eb806a8107475c035817f0682020c31b82d909ea123c83d4083857e185c05b85670c1e02dc05a87f323ae05fc0418341030a26d40c040b5a3ae05fc0418341016e06142b382bf062a3fc405a8186830b077c2b38053057e0e940c283151fe202d43e9822e830b077c15f86170fe61f4c30740b782fe0b6430b82bf19d2014c3b083bc8107014c15f861701063d2404180b700a603c40f640b782fe0b6404180b7057e185c0ed87c7245e198205bc0530046061464381ec810705fc16c82bf0106228419540838ace47d40fe85810312020404180b700b23d420c4c56702fe0d048eb818790c2060627a806a82ff475c0848caa82f3001c0de416d91562b3a0b5c65700f504e670b8505191504666458ee71a71040e26a9132819300e416740c38e7201d200ec965168e007403d8071a48a0ddc609401d957a00745748b1f02da01c45a0407b92ca2d1c8a4807b12ca037c5a3407b80f626bc1a980c30392210c08140c3948a2d0c0fb8abd14ee0dac1ae865d168a37e42c980c880f729140618abd12ca2d1c03d80df168607dc08c80c980b22d02061c3271225023e4c687d2803b427c01c80c3003a037c4ff891302d6023c58f80fd05fe2cd422e907f039e40b41c6808c811f023c061401d96822af4061862d003a491458f40c39e6201ec0bf89af02f22d045a1859f079e244c09c8a45064e07dc04c89ff06a60324061409983ee167c04c81d70ddd04e60bc8b41229227fc0eb914913fe05fc4d7817916822d0c0c086c90e72199c36b839316122c7c3438138830304241b98a7682ff05e45a08b430b3e07545dc87470d6e244c0bf8a45021208d414e8abc82ff0c9c4ee417d807208d20bcc91300ca0f3c62582ff1686167c8348b3482df03f4166416b922613642678b4705fe2cd2038c05922c900760b690a1003a07540b589af15d21fbc58482ff166a10440388b4282db4284275816f02da0e341ca8b0909e612720b7d0a10b2645aa0b6d165214213ac59a845d02da11f438b8739017a419c5a1416da14213ac59a84cb1225007685084770ab205ac00e8ae9072616ac0b6897515d2244c03290790772371c58b8c80803b45940b5801d071a17b42799149148a3d142028b4324ce3a8c7ca401d89d62cd42798f45168615142c98913003a15820b6c16b072616ac0b69135098a0e4c867891282db16ac7a28fd1168629142a281f7064215843a386b71e6208ca0b5c9ff214205ac0b68ae9072616ac878811e82db075c2758b350f9a244a0b5c1090632291203dd165157901e65dd82dd03e101de80c83ab00ee04340b684670fca15ba03bc3ab00ee077c0f384ed039901de17b82f080eb164c856402181ee0082007c00f0cb6003c329881c801f01e46fe8813030201e400787fd09de05ac3d380591e8a2024407816f228a2ee2007c07902fa01dc03a877901f605e435486ab0e2a003c0c0807b1d6a3e1c402901d097a200203cc16b02fe01d403c829d04a205f435f86af1f8505f600787970cae1e820b5c16b001e01dc03d807502fa213c3d081871082117c280418782fa003c3d0816b109e01dc03d807501662134230850082fb05f402c86571bfa204a0bec16b0312061c0c8865700ee01ec03a880902fa06320c8c1810c2201dc03d80750a061cac38281910c9a146c32b88091f521ff20c8c07700f6140c39786e106a6195c3d98e530fb9061e0c0807700f6195c3fd9093014a061c40086df0e5a140a0c6c7fd016620020c4c657100905ae0b581890fe905ae0c4800f0f42062440e81810c22063428a8fbf01ee05ac90287c482d701dc0b5848b02121f6a0c6c1890302003c42084bd109a063436d8715203a1e4a0c6c1810312207403b8e5319421f148a487da83130604007807700ea195c3cb851314ea1f743d98e530dbe1abc7c587fd220a3efa0c3c7dd0ff6394c3f787b2801f003c0c0c8170cae21920becf87072a3ec2007c28f17c205f48b484f3232a203c28f861100ee01d403c854110d2) (q (ReplayFast.packedGroup 6 0x407438d869f00ca01f205ad03100160bfc4f984cf125e26f409480c109de228c05a80591e8a27dc4fc85911b01030601c89e90d8e054a05ac00b13f6002c17f89f3137a04a42678eb10f9218b42cb89f880fb00e44f486c701c501ee07c80fd12bd014e2d588370079008e0eb80c88017002c05a916900fa01ec01180c100a602d4005803902d628ac55b913903ee0394031c063093503068a480b480a7014c05a800b09e617b41538c1e816b25940b58aba8017002c85040b1807207548e9400b80fa01ec011807b016a02c401c8007007a01f4032816b129a020c515839309aa03ec86787170e361ce434f915d02aa266c09483530fde2aa41dc84e9001631f2058c4ef028d01f602c805380f605ac8b040238cae2ad2007c0531d9201f400780c10046191c30986490c22179c8738b5517822e0c0fa835080fb185c3cc80c10046179c3098611027a191c32480530c2e18547648f3b0f32030401185e7001e184c2fe85fb0c2242a42c191d5099202fc785819702c60c145c5827102ad003e06080230bce003c011807d018a014c30985fd0c92185c1fd80b1245603740f540b180a60fec06080b1022a2f2a058c0c1016104560298023174e2f0c2f08ed717322ef45e18023174e191c324843504e22dc4210824d135101f6060805300c6184c30888fd21ce16545e08b1700f9003e0078023018b2e945e380531e1608845ca400f8a7a003c06080230bd2184c3088bc121ce2d52007c0c1047a439c0078bc917022f145e384ab0ae602aa007c053047a24841fd8799018a03040118bb716fe2ecc5d78bb517562e7c13c81a101a2003a06ec1c304d9030606080c58c22496a060c799175e030401e8bb507b62eb2060cbb5079e008c5cf8baf01a2030402986130c22178c06e83fb175a2eac21d821508b600043868f0b0dea2e2c3b5855b0ae203145a740dd80462e7c00c80530c8e150406c8151052e0854000405380a6030601185ec80d3195c041405380d2014c2fe85fb0b0d01a602980230c2618445aa8b69174e084c5ce405380d22da40608069107e00f42008053043e2e62060c06900462e9a034c0230c8e184c324861701ba2e8c08a81c100a601a40f58ba1086a2db40608c0a822b008c06e8b5f044e2e22029c053105903761168b670046191c30986490c2e08845ae81c1105a01a40f58053086a2d6c6058b63018307242108133018103162fe8133029e20c2058c6130bfa17ec308858116a901f601e86470c2618545e18b6907a22ef41dc8295076a011c08a4023816201f40088081004640148ee40b181ba052c2fe91d9018a02c415840c18c26184448140b1818202c414d414b980e02b209ecb550c550416422836b0692216a066c81915a2195441b8acc811b00f45868c5c807b2e140669013011a00f42088164819b02340828b84811b02340c28a56811b023432b87d5029604f45c2862d0fa203341b986cb0e320bfc922843319222a0a0c2c657011903360e781d720fe03320a5c08d007a052a046c03d15ee2e14316808d22ee2e12046cb8505fe00f457b84330faa023454880cd03ae10cc5c287d10c6249143e68ae0811b2e143e8863102121f5483f902d1e8a073c922838d098a2b8407e845d011904f613a8b84807b00f402c8210807b03340c28007007200f409e86571446295c22186d10fde1cfc5dc8994827b0614003803d019a00e45488a37027a1fbc4d3403d819a06142c98039000e15145c2818715ae2a4451b813d134e0d4c65b801d0fa22f84619895b007a2b820c3c0cd030a164c01c80070a8a195c5408a23030e3f3c39e86cf0886295a0c3cb8503aa26541a98cb7150e1f446198be1010600f44a44185819a1f540c38657030a00e403a87470d9a0dcc52b4185830a1f520c3c7d5152203342f58a6a830b075c066417f8072415a048d0e5012214746b1416595ee052e32b8a8a828f3ac4741862f088d04be6a28ca50705043602c89d081eb197404140f19ffe32aa065c1d516a502d632b88d28157051c59b40938aea0d12041caa30013016454f80ab154a024c04181cf03ae002453a89ca810702ac55280b5144e004c3af873f00b22a7c0419213154102d60558aa50072016454f808315420bac05086251422272a055c8cf00b22a7c0418aa10b26024c17f8a9b015632dc07a8aa7153a289c933852903ee04a470292311ab502ae17f8059153e272c0eb80ab00e701cc86540ab9536233c02c8a9f01062a842c98a8300ca0f146e58b231915024e01c8059153e265c04989cb01062a845dc87470d9a470c52d409380b2265c54f808315422a9c01c8bb90e7a1b3c0498007144e110c52d4093807201648628aa5132e2a7c0418aa122de13cc513812f0805020e05e89d71549015e58b8dc88093330c4dd404580b233aa009c1330212004c32d86530089004e675865b0ca6207c0098d6500b22b1431b81330212185423180490d0a2dac4d280f7071a422c4ec8007021a044c36a839d106a02e2009cceb00b204cc08486530cb62b1440f863b0c3a2b2c02b846300920b7c3428c7516d6269400980830aa2239c4ec40578cb6194c6758059158a18e402b863700b2185c00382bf09ce45e45ff90a71959020e0ec8164808b2acc02288dc80af426c0eb816480ab196c1ba40458c3e134431d40378c2620ca007c00f1079) (ReplayFast.packedGroup 6 0xf42ac81d5030a0294059811502a60ee40eb909b000e033c09a836b1c7500fe677803f16ca062a01fccef015240ac01f84e70ede00240c98bff02ca01bc1e7849f00ba149c2a0851f01ff42c407d818c81a312fc05c405d872a01743a386b70e7a3ad42c9913708be00e42ee84fb09fa102431290b101fe03ec0b98131084a1bfc424870d046a034422d406fa056117c5ff902b02ca01bc5b98593031502a60c980b3054a2dac3428ba9030a059407b90b1143e021c054817b196a1aac3ae87211772062a0c9ccef09ce00fc84d819917fe064c0598b6b16ca06141c6818b05261d1c36682d305a23e842fb8657032d066607b8685032a40aa0cbc54505261cf43a385f90d9a0c7c05c419581fa06320c9d02b02ca0e5485a856303232dcc2a2818a807f33bc01f81d5030900fe0e780a5199a139c01f85ed0a6e0a9c3fc4005800a43b2046c005011904160028104819b001406640cb800a032a0c6c00511b5062e0028d4c831300141714187800a1b020c2c00522e505ae002873682cb00148574153800a2c3209ac005108904ce00288668263001426e412b800a137a08ec0051599045e0028a9681e300144e140b9800a28ca050c005134502560028ad0812300145ac4081800a283a02ac00512a10116002897e805b11940044023842a389a00dc29d1461004e01c813706e600ba002c045187a008c002810901290016011800500aa0244078860908ce1194016813300261d7c39f80a10172073c2b2838d072200f400d813101021f4c02788ae8143008c3438054805b0154078846508ce18240028023014204d401640f18046025402a800501e202e4291813d004503c6009875f0e7e04cc04881cf0aca0e3402a83911dd200f200dc015004e045c0ed801a80ab008c02a80958182028202ac639205604cc009875f0e7e01540e78b130123196c0028a9880ab008c00280c1017100862188095085900160b282c90c720d2c00280f100790016011800502ca0c94009875f0db21b140108054800b059419280130ebe1b1400280911e0a19643298a7c81230a94002816505921e7a002c2a502ca0b2408d832500261d7c09980230c72147405a8bd90696054c04888e9023a3a141338005059204aa08ec38d0239059684e87ef0045054e39d8114804733ac011815282af0d5429181c514c2044c1b64023804618e45b9830f0c4a42740ab90be804718e43af801300462dcc187832502c63594009861b0b5218ea0b1c51f016a0ffc2768c9d10d2063c7d787e909c60ebc304886b0b79055e362855f03b244ec099858f06e628720aac50f0175054e05080130ebe1cfc32d8ceb16e6194c2bd414f85d6208c53640bb89da02ea087c38f007903be263803c805700ac07740e981f6407426590cc81770d540898323017645641708727196a2c2a05ec1d905a5018632e804b8072054c0a78aab00c227348a480df156628a4055804b1332043c368844314b9012e0748aaf02a601844e691491452037c05581f710060d4c0258183088d01860748aaf029e02f4030402186e63c140e78020821f1cfc5dc810f0155054e3a78ab0829716ac01e410f829602f655980bd0ca62ac2030caab03ae00e4055806115622fa415b8a2900261d7c39f807480c3066c55581d700720184004815301ee3efc04180fd11a1018655580610106043c555819b03ae00e40a9cc170155018605581d70072117c0308a290c62234487090cb007905468b480aa829f01640a5caaf01d31954559400f801e03a209ec00f1ced04e60078ce8825f003c6134115801e39c2081c00f177d0396007924081c7003c73c40dd801e3d22069c00f232503260078af2818b003c3b040b5801e193204cc3010e45023e28b800880af188401e4023807a18e41a4830f01e10076306808e801302d4004805922c5002685080b5156a00740118a2b018a00f400488d30132020c1c984d501a60ee452f836b06ce38e406084e91336032402b40d3818a00f405a80830726234c0118a2b0012297c15e9079139e00e40814057818a00f426a80b500ae273a04cc0b5156a008c06290a10012034c05a88d3018a00f40328039004628ac85089cf0686026480b8ab6819302d446980c5007a428400483550072111c17482ed00ca31840414023a14211b485080b5018a00f446980650192001c4e7808301fa13540118ab501ba13a47ff85d317f23f748f8856e81bb02d455b80c5007a234c032859f15523ffc83440c9801e428405a80dd0106032455a80591572031401e85b10a8e001c4e7863111a6019407e8fff17fa464c7ee91f12241037623690a08193031400380b5139e00f48508f45098a234c011807101050316850800909e606ec60f40c1801e0a0a03ec62d01be45da03dc38d07220ffc01e4073800e062a02bc1d90191002600480b511a5002e1c9803c8013002401e90a1001601ca004d0a105fe0024060896f129a0f3c4b583c500ae25b402c89710b2e0194151813880af01ec004896b099e0f3c060896f078a01f42c8806503ae015c64540c180f63d12004c009001601c2004c00b023601f407c807b079e019406280c109aa02d400440c58016046c03e80f900f60f3c03280c109aa2c6a060cfff17f102d632b801c80f7002c277811b00fa01ec09783cf1ffd01f6005892f05fe27cc05a84ef13d2)))) (q (q (ReplayFast.packedGroup 6 0xdac003802300023a8c01c8c5f00aa38940d38e2680ab19140024023a2920012000c007000a00e4706807d1086008c0004007800a191400280df000a001c1b58fff202601ac05289eb00a901ae7ff80070f1e1f6401c806518c5015601c8c5f1b7a087c706405385fe001201fc59310bd00b60a687d880573a0c0024025800a3a0c758814706ed007e9228004803b01940be400582be007432b803f000a33bc09988368013019404d40058012426c00e8cef0cae04cc002801f02ca0234012830f0012014a012d0770039002601f800900d60b24003808106d600e40398e22803b00fc00e851b14ea00e401280cd007d00962e4801f022e001404680cb07f90076012801f022e1114002803f061e00ac2e4802d011a0072016c025003e058c01f402b817600aa012c0a100aa0094002803f003e045c04a8655023a01ec0ea800901e6062c31480cd000e02e2012c01f000a045c05085c9007e01540438cef00f6063418780f91e0e06fc0ef401f803e00fc15280251865007e01f82a50a4201ac00f82c90072001c0c68073013e02041b5806518bd007e0c2909b00ee0014187818d003e00fc152818b02ce151405e80f92161007e016801f007e0a94035909b0a1e044c1608073113900b601f82a5003e426c015c06b0385007e015803f054a039c060802d00fe071c1b986c90e72007c26b865d012101fe32b802a805b41dc015c0e301ce0ff415c8095007e01ac0258445054a002400280a103b2063416581950d921b0c39c86cf0e3a0bf425680b9005a3e4c00e838d04f6042c00f80c90701007e03f8004803b0ff405081d90055002600e80a90012007c1ab82c9061e00fc0028cef10ae025c0788164812f00741648009003e0d5c6778857061e02a404b8e85071a014a065c15d0055007e0548009007e007c1528162803f33bc01f806b003e062404a801d000a06140ec830f06e61b2435e824f23bd007e32b801e80ff062c0b38fce803f007c01f806b0096064c0c5807789ae33ba015c14b17e9007e01f82a502c6002200ed09b003e061401f80090226143c015801d22b213b40048007061e041200fc03f00d6426c03b818b003e05aa03bc03f0012426c1228c2900d601cc01f82a502ea01fc5d8863500ed007e01f800903260a9408a40098072007c0048353186600fa00fccef003e001401f909b0196111408b83fd01e301ec02940cba13633bc00f8005007e41dc0b2865700f604cc029c005007e05740298bf4801333bc0c290b1003e0594002803f00f6021c002803f00d605ac0ea80f10a3600b40658407001205640bb86ab0d5a1c8435e856304a6150c11b85c081e7021c07940f1800a00fc03d81d5010e03c40c580f3a49e477c20382370e1242ea078c03f00d6064c64e81ab21fa3dd2065c087007e01ec0c88422803f33bc00f803f054a01ac0b584d703a1020609a8007010217241b080f0803f007c002803f054a052a00fc0a90196062c07980950caa007c08e40f38196062c0798361026a18d432e8b8f012103ce0c080f30696389a079cc87007d032e01f82a5032600fc035816a80ef00fc03b82a502ea03cc5f282d502ad01160b98430807f33bc02280cb01060ff401f85c8819740ac022909b20ee00fe15c80e7007e076c0b540b59b0a033a022c04500b200141a980b516e603fa022c0cb038a061401f816b0cae40ac28e87b1008a01640028b730316061c5dc41c5838a020c31280a100aa2dcc0c58bb9007e05ac0c3c7450e3240740c640cb80b200140658069030e045c01f816b16e6062c2a2859315c630da0c3c6570197189477f804521ba021c04a829d00b20014065818703222cba0efc64f0315076e868818c83a3064c0c541b5836a06940d88c64836b06d463341cf9d460b9a01fc03f038901ae3b9806a839b2fdc6a081a51a69072e01c82d280d7057c03541c781963bfa035c77300d503fe28f818b025e072c0e3845f0a8a164c07f855c839714740b241c78a3640aa0e2c059000902f60ec87bb017905760ae8004838701cc614413b805a04ec24b41bf817a1e6c14941bd96aa432c31881bd149e169452341bd8b32164c52441b78cae247a0dac1ad1c65019e1e7806682630f3c098412b879e04aa01ec3f9007906ce1e8803c83630f6c01e41af87ae00f20d6c3dd007906a61f0803c834f0fcc01e41a587c600f20d1c3df00790196032803c8343167c01e419f87ce00f20cec3d50079066e1f6803c8333135401e419787a600f20cac4cf0079064e1e2803c82f716c401e40098a2200220b9c41300110586283800882ab14cc00441538a32002209dc515001104be2898008824311ac004411580ee055206ac2dd01a9034631e813a819f00e417d40b3807212e204dc0390135029601c8c3e811b0e4401e406f82c200f2035c03f00090176035803c807f33bc052805d007e00f42ac806f1f5a3dec20a8bdf205602cc262818d061e0b3c84d8007026a0dac1a4808c816704bc29981210976323c7be40a5807e00f41c683931aa901be037902b09c22ffc05984e10a362dac01f8559075e1f8c5ef406f80120174037909b032a0292054d07707f9029685a91f70ac61c6c2fa90b880df11dc004805d007e156400380cf0aca1d1438c80a7098a01bc0c5926717fe0ee46fd81f701a101be2e6854f23be0724851405d807e) (q (ReplayFast.packedGroup 6 0x17c018811b053a01940218cff0a0a2f9a033c05f053a00bc0e98031048a046c03581eb21aa33fa02fc02b00620ddc041805f005e018c03388d500d701644914067817a021a031c2ef0055017e015811b0062017c1a181d3015a00e416986cb0e32020c0cc8ebb012e403c025405f80560ddc1a1805f015a01945fe808123ae34ca02fc0d7014500c6093803080ab000c4b4405182a604f2023c065000d00c65fd808900be020a015c02b01a63ffc01c802b01a600c2014c8e3005101160478044807b000c8644035829e208c51d401b8006258a004c01b001200dc00c8ee7007a027c06d811b00a2011c60d8035031e09ba028c06b00a9003e84c8c1b001e0142023cc7b1caa0694724403d8012006c0668037811601cc1bb403597ba0b5c081402d8fda002c42f40098012025401640098012018c00c801b05ba028401b402d801200640318035005a006c06a803780ce30c201ac0090032018c016801b1e02035401e40098032018c01680090eb602bc01b8035228201b4100403580363cec780875b24ae008c76f81c9006a09ac42a885f03aa092201bc09d00320024276875b015e026c10240098032018c016801b24ae30c401b8047013a00244f54047808e01b414489eb0402008c8a040058306001206fc0df000901f603e800481b7036c00240d181a2001204ec09d000903864a9800481b345dc00240d7a1960012069c4f3000903367588004818718f400240b78c620012045c62f0009013e3168004808f00b400d9257186200de62b8221192d00b6002801b128e011c016804f03823c2c64b8c8d01da03ac01b8ff506563b32016c059005a325c618822118ae0a2415580d703ba41fc23f402d80b2006c3ad8f011e76022c1648023005a3b7c18181c9001a38447038db918ee335a045c75b015e48a41a1914101da03ac3ca4047808e019c6d38dcf186208540454047800a251c02c801b05ba02dc1558f852452011a05bc005051e001400d82dd128e046a031c063000900de01b8400815b45bc002406da2d2001201bc00505ba070492b8f150ace0e7c056862d006e034c1ab806d104d02b600281c1009e210c05b863101a5006600c8d41019a346405680050186006c86584f30c0e18c420180b9068500660028d410032060c06140cd845a08845fb8f0b1a0d032e27580048193001417f81508187350469a81cd0346067469f8e891a5d02f600290cb029502a60018960814b000c49e40a382f627540a5810c8143006c78082dd007b019c09f8dcf042a369a01ac01b05ba028a016c03d005a00140508035014a13cc7008e63043608546498ea31c350296002802322d2210a01ac005004600d427991691b9a08144f58203015e386c00a8221043e3a2c64b4035800a13cc01a406780ce380c11382211882022e780813e80cf083c1068209192e3c0470e40359b9a38041078e62805b00f4011802d006a019c3ec801b05ba022c05d8c6f014737047808e110442390a045c01b05ba008c1b58dc1044e390a033c02300ce0dac0524067800a02840118a17099613ac1124035800a00b401e80a100460dac01a80a9142e132c17f8224806b0dac3ec8d2701c202f471b80c302621c7c37586930ce2473c09680a31b2e022c66f803500ce271c63740c3894e38f205ec47b020e050c09540479882315c10a8c96805b00f405080bd0176008c0168efb1d1a35ac67c8047142e11ec6ba402d807a028405e80bb004600b400284eb163100b60118d6b19f200b460440bd800a008c00d82dd1d923c246a78c09043e08348b48d5d13d6355a05dc02306d502e674680d91e1605e2054c0a51ad6008c77d8f0918de053469340a5828a05246938ec918dd028600280010c5e036c00d403d8cae0014050802f010600f408d892b01f619544ea805922de27440a58d40807b02840178083209a001402c916f13a20664032800b029600f437d873f1f56406c4e480e3130102861a1801b80720014322801b1c6238ac0d4819718ca475c714401b803638a4719819d1c55006e744801b18c9027e277800481373d14002400180e6000204ac00509e20442048c06518e502360cc8c7080e301c400240099e8e0012001c005001201a4520800313e203d4598805900fa02445934003800a00240348a41012a023424f8083000201cc48291690252000c3f682f90da61b9432e83791a6e2cc200bc005000201cc0f184f31f6d0026551800522de01640118109011a020c87181270296020c03489f1120a002400281d7002e16240ca80650b5d023604680f50106195c593805916610236046808320da00140008341010613a404b8657000a020c5208f45165a0cdc538408d800a023483784e900d227c435881d705a63d1436480c31659025e00284e9025e05542a0408d800a020c18b81090002404c0464095862e0004084808314820c644f84091824a2cb2046ca3d0632279a043c0390016047a040c0811a72067c69a4081833a06cc6a0407f8296406a03dcfff18690146028893e80ef34ac1168bee806306d4018406b8336067464240559cb606bc64b403198c6006e0da8e2d034e38aa003c0fd02de16ba000c0050c8a00040118fff00721f64032800710be052c6334007800a000401187d900ca00e47ff800700b2078c03e82ab10aa210c3008c5100620a7c00d40018046) (ReplayFast.packedGroup 6 0xc0078abe800700dc00c80030106004c00b8021145a02dc00388d48007008400180090026030432b89788007000c00980210085000e00c865700b205c40018013002e01c448c8007812e00bc00340098032004c00b8009002202dc0008059136624645938ac5008203f414e81cb0d921ad406b81a10039002632b80210026329c009801705ca01a401b8a2d11aa03f40e586cb0e3202dc40581eb004a025c75d80150bca174475d85ed0012430c78b805b008a40445494015803215c402380151a1645046364015803215c47fb85d1236a017400a80272282048410c8cf30096058468284ab1a11004e00c80130106195c00b8013005500be06b80648057006404185eb14e1004e0098017005603f446e85eb026d004e0178017005603f40eb80130cae1b248798888805f00bc0718017005603f40eb85930026195c36488cd0e723032017c0170056040407e90de8057005c03a801703ae1d1c36681ca802f005c824802b00b200ca015d0bd0032003c031814b006a27c4504800b0a8a00ac0178199185e00644f880a7219e00c2015c01900c600d44f8800b002e261c015814b00fe212c05840358cae005a018c051126d00ae032802e802f005c0368017004200c44e84017802e2744010c0590001005e0518017126615640f5802f00ca01ea00bc06b13b227448268b7313a6188c012802b006a00644e88b7313a6164c2a28083002e008438b87390e8630342b0857d1392083407185ed125600bc08d8505007303ec5fe40178032020c066808b002e012a01ac9d1209a2dcc018c9d30b2615144ec80250c46034c06680cb016e26ec02480390e960af44df402b8032020c005839501a62ffc4e440218032020c26280a700a224ac867802e803f006402a401781de024a000c923018602ec01080010186008c04d80c501f6031c00f80f706aa008c02980df0112005c30080310c0e00ec2cc816905cd008600f8001018a03ec061802301ee014c04480310c0e008458c82908043005c0258023017e35b409487690171007e32e80c30c4a000406280fb0cae25f200bc0190106132c0254001818600ac00f8001002e014c01084cb00c1008600c80c10079005e06180010fde014c00b80d301be008c1b5801f004234a47229225037a190c057402180321fb4300885f0e9200d200fc01f209a008c1b5809b0042008c04d836b00be3eec7808ea31a5634441078d0280bf00ac014c0d3080500362c985450165000600f805f0002019c05040018032017c00682ab0002347403c8dbb0052019e011805f06d6026c03b400180be003400f8001004602dc05e8a008003014c02f82ab001a004400080df01a606f40678053013e012a02fc00d00ce030c01182ab00a6034c036805f00fa06f405780cf825203142658d1b244a357a062c019154502be2cc80c880fb347470f92251ac205247648c5a80cf00ac061400d818600ac00c82ab015e019c06580c50106012c26580cf001a01f40698acb0b32387a067c65500cd031632e80668187007c82640af803e008c8264077855600860108ec91a2e34ac1108f0b1a0500860fc802100ee345a04dc09b0185027e02988a880cf0064029809f01a6035c03680ad06d601c40338083159e28c40258ac7015e05b40fb84cb1c8e488c6fa4067813e02b4033809b86c6294a033c019013e02b406b82ab00e20dac062809b0042019c68b409b813e034c05680d7055601c41b580c5004234a468b829d0135031606980e1138e07e204fc01f00a60004823401f8032007c04f808300a6012c0bf8a64803f195400f409f8cae007a034c01900d1021e0a58086803f014c04f801f0095027e00c8aa30cba41ac0bf8a7c803f29a400c817f0105006600f851b013e006424a401f8c0a007a021c043194e2b12061c16d146100ae0158088814326144ea40998006250a037c10f033203f403740258cae0092049c1931cb9009601280830126068405785c503e6275446c80fd00ca04640c98098804b024c04f8024812702b404985c50b860282057c0930b8a170c01180a18bca28c204ecdf913d6210c0fc40938cae0bac2e285710b8607cc1b5816d14ca033c368873f012625141018ac110722ee44d0409b80b2132c0cc80cb13590236032808c8133014c0254097898a033201cc04b08c2117404184ed0276489401c8e5d094635ea01cc4a90942360201bc2eb0021006600c851b092e181406640199d920062015c0370055001e01c8006812b00e4074407980f200aa044c0db00550206068802a80e700e4091407186ee00aa037c03920150176072802a809f00e4812404d80720dca023c305005500c6061802a80430b74015401992623b9c02e4011868600aa007c02b009e035c7ff80db01b201c4023809900de0374008800f037206ec0398080801f00ac02780d701b6026c0388fff00de003c02380d9013204e400c80dd009a0ee4062853f17a200c41e480210b7609ac5b98e7e8033006404481b1034e2fca044cbfd035a34e2040c5d90b1501ce07183b8808f026c0158059009e036c03880d700d6248c02c84c5154600e4023406b80b24132033c083053a26aa02fc6550019010e32b8b50806300ac08d8377048a00c402f806700860aac14e806b03d633fc32e802880d7035c0328c4b17d5010e015824500b207ac1bb80d700ce))) (q (q (ReplayFast.packedGroup 4 0x3c0118035018a016483c8043003e00640178009804a0032003c01d004e031402c800f004600d432b80090022001c02080b4804f0074000800f1ffe008c02c8033004e00fc3ec802d00ca3202013c0590066003c05d81a1004e002c71d40278342003c05d8fff0046009c0fb809c804f00cc00780bb1ffe008c45d8a3900ca043c634401d801e008c30080bb1ffe00dc00e802b00b201940138033007a31a201bc00f0046180405d8fff00020164019803718d201940db4037821e00da007c021001e001400180450cae0052022c005000606dc00b80fd010e000c5a686570009006600c80a8805b0064016404380320292020c01900ad00f600c85fe8077006452c403780320cf201ac0190fd900ce00c83b880630064041401b8032006a017c019013100ae00c88fe804f0064590401d80322ca200ac0191659004600c8a40801300645934007803229c2002c00f000e004c0048003158e004400c800300262b1c00b800703ae0024041852514c601343648739000a002c0a5901b027a267a002c8110009004600880d317fd004e2ee80008013002400c80830006005c03680cb015a012c517831d11ad0026004800080230064041800b0006005c4a7814b00e50026004800f0032020c001801711ae298c15c806e8013000c5b98a94800f) (ReplayFast.packedGroup 3 0x32c05540098052001e0098007000200c4007802300b2002c008800d11aa235c09b88dd001222c2006c03100160034008c059001e3ffc0118601007e1f640168065190200cc00880c7007600e2008d079001d001e003800b81be003a003c00f000e002c0089079003500460078023000e002c30081b7001b003c05d8fff01020232005c00f0046003400581a101360074491400b80b2003c01181a10cae0064005801100b2068432b8019001e008c83c801d026e220c46087df0bb622640ad808f14e9007600780bb1ffe024200cc00f01763ffc011885f01222462008c7d900ca06640089079018d004607d804e801b)) (q (ReplayFast.packedGroup 1 0x242f6860700190026325835502820022006c0091e02073a005c657000e00540058017015a03240428a50801718940038015123e008c528897b012a) (ReplayFast.packedGroup 0 0x8009000600840024003800e01b400580030002002600380d301ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23057 : (runProg 6 (evenMask 217) (s23057,get4 s23057 0) p23057).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h93 h96 h99 h104 h112 h116 h117 h118 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u48 := (R u112 Z2454 112)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s23057 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4435 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z966 u84 84),Z5405,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z6752,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R u121 Z2953 121),(R Z7623 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4749 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5587 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2160 u58 58),(R Z6861 u116 116),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3385⟩,⟨⟨Z459,(R Z4865 u76 76),Z459,Z459⟩,⟨Z1369,Z5712,Z1369,Z1369⟩,⟨(R (R Z2320 u46 46) u61 61),Z7085,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3663⟩,⟨⟨(R u80 Z681 80),(R Z5195 u96 96),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u1 Z1674 1),Z6218,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z7288 u116 116),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,(R Z4011 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4472,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z983 20),(R Z5429 u93 93),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1937,Z6776,Z1937,Z1937⟩,⟨(R u57 Z3022 57),Z7733,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z298,(R Z4787 u76 76),Z298,Z298⟩,⟨Z1197,(R Z5612 u96 96),Z1197,Z1197⟩,⟨Z2191,Z6885,Z2191,Z2191⟩,Z3441⟩,⟨⟨(R Z492 u76 76),(R Z4901 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u20 Z1399 20),Z5774,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u126 Z2391 126),Z7129,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3727⟩,⟨⟨(R u7 Z723 7),(R Z5244 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1743,Z6502,Z1743,Z1743⟩,⟨Z2677,(R Z7388 u104 104),Z2677,Z2677⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4587 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u117 Z1056 117),(R Z5472 u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1990 7),(R Z6813 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7787 u104 104),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4812 u76 76) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1270 121),(R Z5640 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2240 u99 99),(R Z6925 u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3534⟩,⟨⟨Z548,(R (R Z4966 u93 93) u96 96),Z548,Z548⟩,⟨Z1424,(R Z5827 u127 127),Z1424,Z1424⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R Z7165 u104 104) u116 116),(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,Z3778⟩,⟨⟨(R u65 Z840 65),(R Z5330 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1763,(R (R Z6646 u99 99) u116 116),Z1763,Z1763⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7534 u104 104),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z4303⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4722,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1110,(R (R Z5515 u93 93) u96 96),Z1110,Z1110⟩,⟨(R u57 Z2095 57),Z6840,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3319,(R Z7838 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z389 1),(R Z4839 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1336,(R Z5671 u127 127),Z1336,Z1336⟩,⟨(R u112 Z2269 112),Z7005,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3596⟩,⟨⟨Z625,Z5015,Z625,Z625⟩,⟨Z1557,Z5990,Z1557,Z1557⟩,⟨(R Z2584 u58 58),(R Z7246 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3861⟩,⟨⟨Z907,(R Z5362 u127 127),Z907,Z907⟩,⟨Z1827,Z6728,Z1827,Z1827⟩,⟨Z2888,Z7589,Z2888,Z2888⟩,(R Z4375 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4447 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z971 20),(R Z5411 u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1873,(R Z6759 u104 104),Z1873,Z1873⟩,⟨(R u121 Z2961 121),(R Z7641 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z268,(R (R Z4771 u76 76) u96 96),Z268,Z268⟩,⟨(R u71 Z1161 71),(R Z5592 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2166,(R Z6866 u99 99),Z2166,Z2166⟩,Z3412⟩,⟨⟨Z472,(R Z4871 u76 76),Z472,Z472⟩,⟨Z1377,(R Z5731 u127 127),Z1377,Z1377⟩,⟨Z2336,Z7092,Z2336,Z2336⟩,Z3679⟩,⟨⟨Z686,(R Z5208 u93 93),Z686,Z686⟩,⟨(R u65 Z1695 65),Z6358,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2664 u99 99) u116 116),Z7323,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4496,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z987 20),(R Z5434 u96 96),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1957,Z6796,Z1957,Z1957⟩,⟨(R u57 Z3033 57),(R Z7743 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4796 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5617 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2204,Z6890,Z2204,Z2204⟩,Z3451⟩,⟨⟨Z503,Z4927,Z503,Z503⟩,⟨(R u20 Z1403 20),Z5780,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2413,Z7141,Z2413,Z2413⟩,Z3737⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5265,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1751,Z6534,Z1751,Z1751⟩,⟨(R u20 Z2681 20),(R Z7499 u116 116),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z4215⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4604,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,Z5496,Z1079,Z1079⟩,⟨(R u7 Z1996 7),(R Z6822 u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3206 126),(R (R Z7798 u99 99) u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4825 u76 76) u93 93) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1288,(R Z5645 u96 96),Z1288,Z1288⟩,⟨Z2245,Z6948,Z2245,Z2245⟩,Z3568⟩,⟨⟨Z555,(R Z4979 u96 96),Z555,Z555⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5854,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7184,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3784⟩,⟨⟨(R u65 Z849 65),(R Z5341 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z6698,Z1788,Z1788⟩,⟨Z2834,(R Z7548 u99 99),Z2834,Z2834⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4734 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1124 u118 118),(R (R (R Z5520 u93 93) u96 96) u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2119 121),Z6848,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3339⟩,⟨⟨(R u65 Z418 65),(R (R Z4848 u76 76) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1340,(R Z5686 u127 127),Z1340,Z1340⟩,⟨(R u112 Z2274 112),(R Z7022 u104 104),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3632⟩,⟨⟨Z647,(R Z5020 u127 127),Z647,Z647⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z6022 u116 116),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7258 u99 99),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3875⟩,⟨⟨(R Z911 u84 84),Z5374,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1831,Z6735,Z1831,Z1831⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),Z7593,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,(R Z4386 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4452 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z975 20),(R (R Z5418 u93 93) u96 96),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R u117 Z1903 117),Z6765,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7700 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z289,(R Z4776 u76 76),Z289,Z289⟩,⟨(R u71 Z1169 71),(R (R Z5597 u96 96) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2177,(R Z6872 u116 116),Z2177,Z2177⟩,Z3420⟩,⟨⟨Z484,(R Z4881 u76 76),Z484,Z484⟩,⟨Z1391,(R Z5752 u127 127),Z1391,Z1391⟩,⟨(R Z2346 u125 125),Z7098,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3707⟩,⟨⟨(R u80 Z691 80),(R Z5233 u93 93),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1724,Z6378,Z1724,Z1724⟩,⟨Z2669,Z7349,Z2669,Z2669⟩,(R (R Z4046 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4518,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z992 20),(R Z5440 u96 96),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6801 u104 104),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z3048 121),(R Z7759 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4800 u76 76) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5623 u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2219,Z6895,Z2219,Z2219⟩,Z3458⟩,⟨⟨Z519,Z4946,Z519,Z519⟩,⟨Z1407,(R Z5787 u127 127),Z1407,Z1407⟩,⟨Z2427,Z7148,Z2427,Z2427⟩,Z3750⟩,⟨⟨(R u71 Z746 71),Z5300,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1755,Z6554,Z1755,Z1755⟩,⟨(R u20 Z2685 20),Z7512,(R u20 Z2685 20),(R u20 Z2685 20)⟩,Z4254⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4676,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5502 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),Z6829,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3231,(R Z7808 u104 104),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4829 u76 76) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5652 u96 96) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2252,Z6961,Z2252,Z2252⟩,Z3574⟩,⟨⟨Z566,(R Z4989 u96 96),Z566,Z566⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5861 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),Z7217,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3823⟩,⟨⟨Z873,(R Z5346 u96 96),Z873,Z873⟩,⟨Z1819,Z6715,Z1819,Z1819⟩,⟨(R u117 Z2855 117),Z7568,(R u117 Z2855 117),(R u117 Z2855 117)⟩,Z4340⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4739 u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1128 u118 118),(R (R Z5550 u93 93) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2126 121),Z6852,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3355⟩,⟨⟨(R u65 Z427 65),(R Z4853 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1349,(R Z5697 u127 127),Z1349,Z1349⟩,⟨Z2282,(R Z7032 u116 116),Z2282,Z2282⟩,Z3642⟩,⟨⟨Z652,Z5033,Z652,Z652⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z6094 u116 116),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2613,(R Z7263 u116 116),Z2613,Z2613⟩,(R Z3983 u76 76)⟩,⟨⟨Z915,(R Z5381 u127 127),Z915,Z915⟩,⟨Z1836,Z6740,Z1836,Z1836⟩,⟨(R u57 Z2941 57),(R Z7598 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4404 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4464 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z979 20),(R Z5422 u93 93),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1924,(R Z6772 u99 99),Z1924,Z1924⟩,⟨Z3018,Z7719,Z3018,Z3018⟩⟩,⟨⟨Z294,(R (R Z4783 u76 76) u127 127),Z294,Z294⟩,⟨(R u71 Z1175 71),(R (R Z5607 u96 96) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2186,(R Z6879 u116 116),Z2186,Z2186⟩,Z3427⟩,⟨⟨(R Z488 u76 76),(R (R Z4893 u76 76) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1395,(R Z5760 u127 127),Z1395,Z1395⟩,⟨(R u126 Z2384 126),(R Z7123 u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3713⟩,⟨⟨(R u7 Z716 7),(R Z5238 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1735,(R Z6394 u116 116),Z1735,Z1735⟩,⟨(R u20 Z2673 20),Z7366,(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z4082⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4568,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1044,Z5458,Z1044,Z1044⟩,⟨(R u7 Z1981 7),Z6807,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3071,Z7772,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z327 71),(R Z4805 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1242 57),(R Z5629 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2236 u99 99),(R Z6899 u116 116),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3519⟩,⟨⟨(R Z540 u76 76),(R Z4952 u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u20 Z1411 20),Z5814,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R Z2453 u127 127),(R (R Z7156 u99 99) u116 116),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3757⟩,⟨⟨(R u112 (R u80 Z788 80) 112),(R Z5312 u127 127),(R u112 (R u80 Z788 80) 112),(R u112 (R u80 Z788 80) 112)⟩,⟨Z1759,(R Z6602 u99 99),Z1759,Z1759⟩,⟨(R u117 Z2761 117),(R Z7517 u104 104),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z4275⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4698,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1104,(R (R Z5510 u93 93) u96 96),Z1104,Z1104⟩,⟨(R Z2054 u48 48),Z6835,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R (R Z7824 u99 99) u104 104),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4835 u76 76) u96 96),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1325,Z5663,Z1325,Z1325⟩,⟨Z2262,Z6988,Z2262,Z2262⟩,Z3591⟩,⟨⟨Z599,Z5000,Z599,Z599⟩,⟨(R (R Z1547 u93 93) u96 96),(R Z5872 u127 127),(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,⟨Z2560,Z7223,Z2560,Z2560⟩,Z3835⟩,⟨⟨Z882,(R (R Z5351 u96 96) u127 127),Z882,Z882⟩,⟨Z1823,Z6722,Z1823,Z1823⟩,⟨(R u117 Z2864 117),Z7578,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z4352⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4743 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5576 u93 93) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2145,Z6857,Z2145,Z2145⟩,Z3375⟩,⟨⟨Z452,(R Z4859 u76 76),Z452,Z452⟩,⟨Z1362,Z5705,Z1362,Z1362⟩,⟨Z2310,(R Z7048 u104 104),Z2310,Z2310⟩,Z3651⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5046 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1627 u16 16) u30 30),(R Z6150 u104 104),(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨Z2632,(R (R Z7273 u99 99) u104 104),Z2632,Z2632⟩,(R (R Z3999 u76 76) u96 96)⟩,⟨⟨Z954,Z5392,Z954,Z954⟩,⟨Z1844,Z6744,Z1844,Z1844⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7603 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4422 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4436 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z967 u84 84),Z5406,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),Z6755,(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨(R u121 Z2955 121),(R (R Z7625 u104 104) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4750 u76 76) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5588 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6863 u99 99),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3386⟩,⟨⟨Z461,(R Z4866 u76 76),Z461,Z461⟩,⟨Z1372,Z5715,Z1372,Z1372⟩,⟨(R Z2321 u61 61),Z7086,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3665⟩,⟨⟨(R u80 Z682 80),Z5198,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u1 Z1675 1),(R Z6226 u116 116),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2661 u116 116),Z7309,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4484,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z984 20),(R Z5431 u96 96),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6793,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3029 57),(R Z7734 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4788 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u20 Z1200 20),(R Z5614 u96 96),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2193,Z6887,Z2193,Z2193⟩,Z3443⟩,⟨⟨Z493,(R (R Z4902 u76 76) u127 127),Z493,Z493⟩,⟨Z1400,Z5776,Z1400,Z1400⟩,⟨(R u126 Z2393 126),(R Z7132 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3729⟩,⟨⟨(R u7 Z725 7),(R Z5245 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1744,(R Z6514 u104 104),Z1744,Z1744⟩,⟨Z2678,Z7490,Z2678,Z2678⟩,Z4191⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4590,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1070 u93 93),(R Z5480 u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1992 7),(R Z6816 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3120 u128 128),(R (R Z7789 u104 104) u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4813 u76 76) u93 93) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1271 121),(R Z5641 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2241 u99 99),Z6928,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3563⟩,⟨⟨Z549,(R Z4969 u93 93),Z549,Z549⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5831 u127 127),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2507,(R Z7168 u116 116),Z2507,Z2507⟩,Z3780⟩,⟨⟨(R u65 Z843 65),(R Z5338 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1764,(R (R Z6682 u104 104) u116 116),Z1764,Z1764⟩,⟨Z2825,Z7535,Z2825,Z2825⟩,(R Z4310 u127 127)⟩⟩,⟨⟨⟨Z141,(R Z4730 u127 127),Z141,Z141⟩,⟨Z1113,(R (R Z5516 u93 93) u96 96),Z1113,Z1113⟩,⟨(R u121 Z2112 121),(R Z6841 u99 99),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3321,(R (R Z7844 u104 104) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z392 1),(R Z4840 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1337,Z5678,Z1337,Z1337⟩,⟨Z2270,(R Z7014 u116 116),Z2270,Z2270⟩,Z3613⟩,⟨⟨Z626,Z5016,Z626,Z626⟩,⟨Z1560,Z5998,Z1560,Z1560⟩,⟨(R (R Z2585 u54 54) u58 58),Z7248,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3862⟩,⟨⟨Z908,Z5367,Z908,Z908⟩,⟨Z1828,(R Z6729 u116 116),Z1828,Z1828⟩,⟨Z2897,(R Z7590 u99 99),Z2897,Z2897⟩,(R Z4376 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4448 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z972 20),Z5415,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1893,Z6760,Z1893,Z1893⟩,⟨(R u121 Z2962 121),(R Z7650 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z269,(R Z4772 u76 76),Z269,Z269⟩,⟨(R u71 Z1163 71),(R Z5593 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2169,(R (R Z6867 u99 99) u116 116),Z2169,Z2169⟩,Z3413⟩,⟨⟨Z473,(R Z4873 u76 76),Z473,Z473⟩,⟨Z1388,Z5738,Z1388,Z1388⟩,⟨(R Z2342 u125 125),Z7094,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3689⟩,⟨⟨Z687,(R Z5209 u96 96),Z687,Z687⟩,⟨(R u65 Z1703 65),Z6362,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2665 u99 99),(R Z7325 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R Z4032 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4502,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z988 20),(R Z5435 u96 96),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1959,Z6797,Z1959,Z1959⟩,⟨(R u57 Z3034 57),(R (R Z7749 u99 99) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4797 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5619 u96 96),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2207,Z6892,Z2207,Z2207⟩,Z3454⟩,⟨⟨Z514,(R Z4939 u96 96),Z514,Z514⟩,⟨Z1404,Z5781,Z1404,Z1404⟩,⟨(R Z2422 u48 48),(R Z7143 u116 116),(R Z2422 u48 48),(R Z2422 u48 48)⟩,Z3738⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5274,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1752,Z6538,Z1752,Z1752⟩,⟨(R u20 Z2682 20),Z7501,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z4219⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4614,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,Z5497,Z1082,Z1082⟩,⟨(R u7 Z1997 7),Z6823,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3209 126),(R Z7799 u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4826 u76 76) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5646 u96 96) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2246,Z6949,Z2246,Z2246⟩,Z3569⟩,⟨⟨Z560,(R Z4981 u96 96),Z560,Z560⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5855,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u121 Z2541 121),Z7185,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3786⟩,⟨⟨(R u65 Z851 65),(R Z5342 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,(R Z6710 u116 116),Z1790,Z1790⟩,⟨Z2850,(R (R Z7550 u99 99) u116 116),Z2850,Z2850⟩,(R Z4318 u96 96)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4735 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1125 u118 118),(R (R Z5531 u93 93) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2121 121),(R Z6849 u99 99),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3351⟩,⟨⟨(R u65 Z421 65),(R Z4849 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,Z5693,Z1341,Z1341⟩,⟨Z2276,Z7026,Z2276,Z2276⟩,Z3633⟩,⟨⟨(R Z649 u93 93),Z5021,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),Z6030,(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7260 u104 104),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3881⟩,⟨⟨(R Z912 u84 84),Z5376,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1833,Z6737,Z1833,Z1833⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7594,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R Z4387 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4459 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z976 20),(R Z5419 u93 93),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u117 Z1905 117),Z6766,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7701,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z290,(R Z4778 u76 76),Z290,Z290⟩,⟨(R u71 Z1171 71),(R Z5602 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2180,(R Z6874 u104 104),Z2180,Z2180⟩,Z3422⟩,⟨⟨Z485,(R (R Z4882 u76 76) u127 127),Z485,Z485⟩,⟨Z1392,Z5755,Z1392,Z1392⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z7105 u116 116),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3708⟩,⟨⟨(R u80 Z692 80),(R (R Z5234 u93 93) u127 127),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1726,(R Z6382 u104 104),Z1726,Z1726⟩,⟨(R u20 Z2670 20),(R Z7351 u116 116),(R u20 Z2670 20),(R u20 Z2670 20)⟩,(R (R Z4047 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4554,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z994 20),(R Z5441 u96 96),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1975 u118 118),Z6803,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3058 121),(R (R Z7761 u104 104) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4801 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5624 u96 96) u127 127),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2222,(R Z6896 u104 104),Z2222,Z2222⟩,Z3509⟩,⟨⟨Z531,Z4949,Z531,Z531⟩,⟨(R u20 Z1408 20),(R Z5788 u127 127),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u112 Z2428 112),(R Z7150 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3752⟩,⟨⟨(R u71 Z748 71),(R Z5302 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1756,Z6558,Z1756,Z1756⟩,⟨(R u20 Z2686 20),Z7513,(R u20 Z2686 20),(R u20 Z2686 20)⟩,(R Z4263 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4686,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5507 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2042,Z6830,Z2042,Z2042⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7809 u104 104),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4830 u76 76) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5658,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2256,(R Z6969 u116 116),Z2256,Z2256⟩,Z3575⟩,⟨⟨(R Z569 u16 16),(R (R Z4990 u96 96) u127 127),(R Z569 u16 16),(R Z569 u16 16)⟩,⟨(R u126 Z1544 126),(R Z5862 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2548 121),Z7218,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3824⟩,⟨⟨(R u20 Z875 20),(R Z5347 u96 96),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1820,Z6717,Z1820,Z1820⟩,⟨Z2857,Z7569,Z2857,Z2857⟩,Z4346⟩⟩,⟨⟨⟨Z194,(R Z4740 u76 76),Z194,Z194⟩,⟨Z1129,(R Z5557 u93 93),Z1129,Z1129⟩,⟨(R u121 Z2128 121),(R Z6854 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3359⟩,⟨⟨(R u65 Z428 65),(R Z4854 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1355,Z5699,Z1355,Z1355⟩,⟨(R u112 Z2285 112),Z7039,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3644⟩,⟨⟨Z657,Z5034,Z657,Z657⟩,⟨(R (R Z1605 u93 93) u127 127),Z6114,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2619,(R Z7265 u99 99),Z2619,Z2619⟩,(R Z3988 u76 76)⟩,⟨⟨(R Z916 u84 84),Z5382,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1837,(R Z6741 u99 99),Z1837,Z1837⟩,⟨(R u57 Z2945 57),Z7599,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4466 u96 96) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z980 20),(R Z5425 u93 93),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1925,Z6773,Z1925,Z1925⟩,⟨(R u57 Z3019 57),(R Z7723 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z295,(R Z4784 u76 76),Z295,Z295⟩,⟨Z1182,(R Z5608 u96 96),Z1182,Z1182⟩,⟨Z2187,(R Z6881 u116 116),Z2187,Z2187⟩,Z3430⟩,⟨⟨(R Z489 u76 76),(R Z4895 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u20 Z1396 20),Z5765,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z7124,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3715⟩,⟨⟨(R u7 Z719 7),(R Z5239 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1738,Z6410,Z1738,Z1738⟩,⟨Z2674,Z7367,Z2674,Z2674⟩,Z4084⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4570,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1046 u53 53),(R Z5463 u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1984 7),Z6808,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3095 u58 58),(R Z7774 u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4807 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1244 57),(R Z5630 u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2237 u99 99),Z6913,(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3521⟩,⟨⟨(R Z541 u76 76),(R Z4953 u96 96),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u20 Z1412 20),(R Z5815 u127 127),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u112 Z2481 112),(R Z7158 u104 104),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3763⟩,⟨⟨(R u112 (R u80 Z799 80) 112),(R Z5314 u96 96),(R u112 (R u80 Z799 80) 112),(R u112 (R u80 Z799 80) 112)⟩,⟨Z1760,(R Z6610 u104 104),Z1760,Z1760⟩,⟨(R u117 Z2764 117),(R Z7520 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z4276⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4704,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,(R (R Z5511 u93 93) u96 96),Z1105,Z1105⟩,⟨(R Z2055 u48 48),(R Z6837 u116 116),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R (R (R Z7825 u99 99) u104 104) u116 116),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4836 u76 76) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1326,Z5666,Z1326,Z1326⟩,⟨(R Z2264 u48 48),(R Z6990 u116 116),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3593⟩,⟨⟨Z609,(R Z5001 u127 127),Z609,Z609⟩,⟨Z1553,Z5954,Z1553,Z1553⟩,⟨Z2576,(R Z7225 u116 116),Z2576,Z2576⟩,Z3854⟩,⟨⟨Z895,Z5353,Z895,Z895⟩,⟨Z1824,(R Z6724 u99 99),Z1824,Z1824⟩,⟨(R Z2876 u127 127),(R Z7583 u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4745 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5580 u93 93) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,(R Z6858 u104 104),Z2151,Z2151⟩,Z3380⟩,⟨⟨Z453,(R Z4860 u76 76),Z453,Z453⟩,⟨Z1363,(R Z5706 u127 127),Z1363,Z1363⟩,⟨(R (R Z2316 u46 46) u61 61),Z7049,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3653⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z5050 u127 127),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R Z6162 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,(R (R Z7276 u99 99) u116 116),Z2634,Z2634⟩,(R Z4002 u76 76)⟩,⟨⟨Z958,Z5394,Z958,Z958⟩,⟨Z1859,Z6745,Z1859,Z1859⟩,⟨(R u121 Z2949 121),(R Z7610 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4427 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4439 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z968 u84 84),(R Z5407 u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6757 u99 99),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u121 Z2956 121),(R Z7630 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z247,(R Z4768 u76 76),Z247,Z247⟩,⟨(R u7 Z1149 7),(R Z5589 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z6864 u99 99) u104 104),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3388⟩,⟨⟨Z462,(R (R Z4867 u76 76) u127 127),Z462,Z462⟩,⟨Z1375,(R Z5716 u127 127),Z1375,Z1375⟩,⟨Z2323,(R Z7088 u99 99),Z2323,Z2323⟩,Z3675⟩,⟨⟨Z683,Z5205,Z683,Z683⟩,⟨(R u65 Z1692 65),Z6238,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2662 u99 99) u116 116),Z7320,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,(R Z4014 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4490,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z985 20),(R Z5432 u96 96),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6794,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3030 57),(R Z7736 u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4791 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1212,(R Z5615 u96 96),Z1212,Z1212⟩,⟨Z2194,Z6888,Z2194,Z2194⟩,Z3445⟩,⟨⟨Z497,(R (R Z4903 u76 76) u127 127),Z497,Z497⟩,⟨Z1401,Z5777,Z1401,Z1401⟩,⟨(R u126 Z2394 126),Z7133,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3732⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5246 u96 96) u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1746,Z6518,Z1746,Z1746⟩,⟨(R u20 Z2679 20),Z7491,(R u20 Z2679 20),(R u20 Z2679 20)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4592,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,(R Z5487 u127 127),Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z6818,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7792 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4816 u76 76) u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1276 121),(R (R Z5642 u96 96) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,Z6931,Z2242,Z2242⟩,Z3564⟩,⟨⟨Z550,(R Z4977 u93 93),Z550,Z550⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5836 u127 127),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u57 Z2509 57),Z7175,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3782⟩,⟨⟨(R u65 Z845 65),(R (R Z5339 u93 93) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,Z6690,Z1773,Z1773⟩,⟨Z2830,(R Z7537 u116 116),Z2830,Z2830⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4731 u127 127),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1114,(R (R Z5518 u93 93) u96 96),Z1114,Z1114⟩,⟨(R u121 Z2115 121),(R Z6843 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3323,(R (R Z7846 u104 104) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z398 1),(R Z4843 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1338,(R Z5679 u127 127),Z1338,Z1338⟩,⟨Z2271,(R Z7018 u99 99),Z2271,Z2271⟩,Z3616⟩,⟨⟨Z638,Z5018,Z638,Z638⟩,⟨Z1564,(R Z6002 u99 99),Z1564,Z1564⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7252 u104 104),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3866⟩,⟨⟨Z909,Z5371,Z909,Z909⟩,⟨Z1829,Z6731,Z1829,Z1829⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),Z7591,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩,(R Z4382 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4450 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z973 20),(R Z5416 u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1894 u53 53),Z6761,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2963 121),Z7688,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z270,(R Z4774 u76 76),Z270,Z270⟩,⟨(R u71 Z1165 71),(R Z5595 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2171,Z6870,Z2171,Z2171⟩,Z3415⟩,⟨⟨Z476,(R Z4874 u76 76),Z476,Z476⟩,⟨Z1389,Z5741,Z1389,Z1389⟩,⟨(R Z2344 u125 125),Z7096,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3691⟩,⟨⟨(R u80 Z689 80),(R Z5221 u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1712,Z6366,Z1712,Z1712⟩,⟨Z2667,Z7326,Z2667,Z2667⟩,(R Z4039 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4508,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z989 20),(R Z5437 u96 96),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6799 u99 99),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z3046 121),(R (R Z7752 u99 99) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4798 u76 76) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1231 u84 84),(R Z5620 u96 96),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2210,Z6893,Z2210,Z2210⟩,Z3455⟩,⟨⟨Z515,Z4940,Z515,Z515⟩,⟨(R u20 Z1405 20),(R Z5782 u127 127),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R Z2423 u48 48),(R Z7145 u99 99),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3739⟩,⟨⟨(R u71 Z742 71),Z5282,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1753,(R Z6542 u99 99),Z1753,Z1753⟩,⟨Z2683,(R Z7507 u104 104),Z2683,Z2683⟩,Z4223⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4619 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,(R Z5498 u127 127),Z1088,Z1088⟩,⟨(R u71 Z2018 71),Z6826,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7800 u99 99),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4827 u76 76) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5650 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2250,(R Z6954 u104 104),Z2250,Z2250⟩,Z3570⟩,⟨⟨Z561,(R Z4983 u96 96),Z561,Z561⟩,⟨Z1461,(R Z5856 u127 127),Z1461,Z1461⟩,⟨(R u121 Z2542 121),Z7204,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3789⟩,⟨⟨(R u65 Z853 65),(R Z5343 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,Z6713,Z1791,Z1791⟩,⟨(R u117 Z2852 117),(R Z7557 u104 104),(R u117 Z2852 117),(R u117 Z2852 117)⟩,Z4322⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4737 u76 76) u93 93),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1126 u118 118),(R (R Z5541 u93 93) u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2123 121),Z6850,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3352⟩,⟨⟨(R u65 Z422 65),(R Z4850 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1346,Z5695,Z1346,Z1346⟩,⟨(R u112 Z2279 112),(R Z7027 u104 104),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3635⟩,⟨⟨(R Z650 u93 93),Z5030,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),Z6058,(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R Z2611 u118 118),Z7261,(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R Z3895 u76 76)⟩,⟨⟨(R Z913 u84 84),Z5379,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1834,Z6738,Z1834,Z1834⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R Z7595 u116 116),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩,(R Z4392 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4462 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z977 20),(R Z5420 u93 93),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u117 Z1914 117),Z6767,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7703 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z292,(R Z4779 u76 76),Z292,Z292⟩,⟨(R u71 Z1172 71),(R Z5603 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2183,(R Z6875 u104 104),Z2183,Z2183⟩,Z3424⟩,⟨⟨Z486,(R Z4891 u76 76),Z486,Z486⟩,⟨Z1393,Z5758,Z1393,Z1393⟩,⟨(R u126 Z2380 126),Z7118,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3710⟩,⟨⟨(R u80 Z693 80),(R Z5235 u96 96),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1729,Z6386,Z1729,Z1729⟩,⟨Z2671,(R Z7360 u116 116),Z2671,Z2671⟩,Z4060⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4558,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z996 20),(R (R Z5442 u96 96) u127 127),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6804 u116 116),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z3059 121),(R Z7769 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4803 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1235,(R Z5626 u96 96),Z1235,Z1235⟩,⟨Z2225,Z6897,Z2225,Z2225⟩,Z3512⟩,⟨⟨Z535,Z4950,Z535,Z535⟩,⟨(R u20 Z1409 20),(R Z5795 u127 127),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u112 Z2432 112),(R (R Z7153 u99 99) u104 104),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3754⟩,⟨⟨(R u71 Z749 71),Z5310,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1757,(R Z6562 u116 116),Z1757,Z1757⟩,⟨(R u117 Z2757 117),(R Z7515 u99 99),(R u117 Z2757 117),(R u117 Z2757 117)⟩,(R Z4264 u96 96)⟩⟩,⟨⟨⟨Z88,Z4688,Z88,Z88⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5508 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2052 u48 48),(R Z6832 u99 99),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R (R Z7810 u104 104) u116 116),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4832 u76 76) u96 96),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1316,Z5661,Z1316,Z1316⟩,⟨Z2257,(R Z6980 u116 116),Z2257,Z2257⟩,Z3579⟩,⟨⟨Z570,Z4992,Z570,Z570⟩,⟨(R u126 Z1545 126),Z5866,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7220 u99 99),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3830⟩,⟨⟨(R u20 Z877 20),(R Z5349 u96 96),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1821,Z6718,Z1821,Z1821⟩,⟨Z2858,Z7572,Z2858,Z2858⟩,Z4348⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4741 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5558 u93 93) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2131,Z6855,Z2131,Z2131⟩,Z3372⟩,⟨⟨Z436,(R Z4857 u76 76),Z436,Z436⟩,⟨Z1358,Z5700,Z1358,Z1358⟩,⟨(R Z2292 u76 76),Z7044,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3645⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5035 u127 127),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1611,Z6126,Z1611,Z1611⟩,⟨Z2620,(R Z7267 u104 104),Z2620,Z2620⟩,(R Z3990 u76 76)⟩,⟨⟨(R u20 Z921 20),Z5388,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1838,Z6742,Z1838,Z1838⟩,⟨(R u57 Z2946 57),Z7601,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4419 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4467 u96 96) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z981 20),(R Z5426 u93 93),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1928,(R Z6774 u104 104),Z1928,Z1928⟩,⟨(R u57 Z3020 57),(R (R Z7725 u104 104) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z296,(R (R Z4785 u76 76) u93 93),Z296,Z296⟩,⟨(R u20 Z1193 20),(R Z5609 u96 96),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2188,(R Z6883 u116 116),Z2188,Z2188⟩,Z3433⟩,⟨⟨(R Z490 u76 76),(R Z4896 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1397,Z5766,Z1397,Z1397⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z7126 u116 116),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3716⟩,⟨⟨(R u7 Z720 7),(R Z5241 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1740,(R Z6442 u116 116),Z1740,Z1740⟩,⟨(R u20 Z2675 20),(R Z7379 u99 99),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z4086⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4582,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1049 u53 53),Z5464,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1986 7),Z6809,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3107,(R (R Z7777 u99 99) u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z329 71),(R Z4808 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),(R (R Z5631 u96 96) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2238,Z6919,Z2238,Z2238⟩,Z3531⟩,⟨⟨(R Z543 u76 76),Z4956,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1413,(R Z5816 u127 127),Z1413,Z1413⟩,⟨(R u112 (R u80 Z2487 80) 112),Z7159,(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,Z3775⟩,⟨⟨(R (R u80 (R Z805 u76 76) 80) u96 96),Z5319,(R (R u80 (R Z805 u76 76) 80) u96 96),(R (R u80 (R Z805 u76 76) 80) u96 96)⟩,⟨Z1761,(R Z6622 u116 116),Z1761,Z1761⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7522,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z4291⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4707 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1107,(R (R Z5512 u93 93) u96 96),Z1107,Z1107⟩,⟨(R u57 Z2086 57),Z6838,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R (R Z7828 u99 99) u116 116),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z4837 u76 76) u96 96) u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1328,Z5667,Z1328,Z1328⟩,⟨(R Z2267 u48 48),Z6992,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3594⟩,⟨⟨Z620,Z5010,Z620,Z620⟩,⟨Z1554,Z5974,Z1554,Z1554⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7243 u104 104),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3858⟩,⟨⟨Z897,Z5357,Z897,Z897⟩,⟨Z1825,Z6725,Z1825,Z1825⟩,⟨Z2878,(R Z7586 u116 116),Z2878,Z2878⟩,(R (R Z4371 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4746 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5585 u93 93) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6859,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3382⟩,⟨⟨Z456,(R Z4862 u76 76),Z456,Z456⟩,⟨Z1364,(R Z5707 u127 127),Z1364,Z1364⟩,⟨(R (R Z2318 u46 46) u61 61),Z7064,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3656⟩,⟨⟨(R u80 Z679 80),(R Z5055 u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u1 Z1666 1),Z6166,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2635,(R Z7283 u104 104),Z2635,Z2635⟩,(R Z4006 u76 76)⟩,⟨⟨Z961,Z5395,Z961,Z961⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),(R Z6746 u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R u121 Z2951 121),(R (R Z7613 u99 99) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4431 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4440 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z969,Z5410,Z969,Z969⟩,⟨Z1871,Z6758,Z1871,Z1871⟩,⟨(R u121 Z2957 121),(R Z7638 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z267,(R (R Z4770 u76 76) u93 93),Z267,Z267⟩,⟨(R u71 Z1158 71),(R Z5590 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2164,(R Z6865 u99 99),Z2164,Z2164⟩,Z3390⟩,⟨⟨Z464,(R Z4870 u76 76),Z464,Z464⟩,⟨Z1376,Z5730,Z1376,Z1376⟩,⟨Z2332,(R Z7090 u104 104),Z2332,Z2332⟩,Z3677⟩,⟨⟨Z684,(R Z5207 u127 127),Z684,Z684⟩,⟨(R u65 Z1694 65),Z6354,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2663 u99 99) u116 116),Z7322,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,(R Z4027 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4494,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z986 20),(R Z5433 u96 96),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1955,Z6795,Z1955,Z1955⟩,⟨(R u57 Z3032 57),(R Z7739 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4793 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1224,(R (R Z5616 u96 96) u127 127),Z1224,Z1224⟩,⟨Z2198,Z6889,Z2198,Z2198⟩,Z3446⟩,⟨⟨Z500,Z4921,Z500,Z500⟩,⟨(R u20 Z1402 20),(R Z5778 u127 127),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2401,(R Z7140 u104 104),Z2401,Z2401⟩,Z3733⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5257 u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1749,(R Z6526 u116 116),Z1749,Z1749⟩,⟨Z2680,(R Z7496 u104 104),Z2680,Z2680⟩,(R Z4203 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4602,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,Z5494,Z1077,Z1077⟩,⟨(R u7 Z1995 7),Z6821,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3205 126),Z7793,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z334,(R (R Z4824 u76 76) u93 93),Z334,Z334⟩,⟨(R u121 Z1277 121),(R Z5644 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2244,Z6946,Z2244,Z2244⟩,Z3566⟩,⟨⟨Z554,(R (R Z4978 u93 93) u127 127),Z554,Z554⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5837 u127 127),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u121 Z2535 121),Z7179,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3783⟩,⟨⟨(R u65 Z847 65),(R Z5340 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1787,(R Z6694 u116 116),Z1787,Z1787⟩,⟨Z2832,(R Z7544 u116 116),Z2832,Z2832⟩,(R Z4312 u127 127)⟩⟩,⟨⟨⟨Z163,(R Z4732 u127 127),Z163,Z163⟩,⟨Z1116,(R (R Z5519 u93 93) u96 96),Z1116,Z1116⟩,⟨(R u121 Z2117 121),(R Z6846 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3328,(R Z7851 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z415 65),(R Z4847 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1339,Z5685,Z1339,Z1339⟩,⟨(R u112 Z2273 112),(R (R Z7020 u99 99) u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3620⟩,⟨⟨(R Z646 u93 93),Z5019,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1566,(R Z6010 u104 104),Z1566,Z1566⟩,⟨Z2596,(R Z7255 u116 116),Z2596,Z2596⟩,Z3868⟩,⟨⟨Z910,Z5373,Z910,Z910⟩,⟨Z1830,Z6734,Z1830,Z1830⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7592 u104 104),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,(R Z4383 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4451 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z974 20),(R Z5417 u127 127),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1897 u53 53),(R Z6762 u116 116),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7695 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z272,(R Z4775 u76 76),Z272,Z272⟩,⟨(R u71 Z1167 71),(R Z5596 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2173,Z6871,Z2173,Z2173⟩,Z3417⟩,⟨⟨Z483,(R (R Z4875 u76 76) u127 127),Z483,Z483⟩,⟨Z1390,Z5750,Z1390,Z1390⟩,⟨(R Z2345 u125 125),Z7097,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3696⟩,⟨⟨(R u80 Z690 80),(R (R Z5222 u93 93) u96 96),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1723,(R Z6374 u99 99),Z1723,Z1723⟩,⟨Z2668,Z7329,Z2668,Z2668⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4510 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z990 20),(R Z5438 u96 96),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6800,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z3047 121),(R Z7753 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4799 u76 76) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1232 u96 96),(R Z5622 u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2213,(R Z6894 u99 99),Z2213,Z2213⟩,Z3456⟩,⟨⟨Z517,Z4944,Z517,Z517⟩,⟨Z1406,Z5786,Z1406,Z1406⟩,⟨(R Z2426 u48 48),(R Z7147 u104 104),(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3741⟩,⟨⟨(R u71 Z745 71),(R Z5291 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1754,(R Z6550 u104 104),Z1754,Z1754⟩,⟨(R u20 Z2684 20),(R Z7510 u116 116),(R u20 Z2684 20),(R u20 Z2684 20)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4647 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5500,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R Z6827 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u64 Z3221 64),(R (R Z7801 u99 99) u116 116),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4828 u76 76) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1312 u58 58),(R (R Z5651 u96 96) u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2251,(R Z6957 u116 116),Z2251,Z2251⟩,Z3572⟩,⟨⟨Z562,(R Z4986 u96 96),Z562,Z562⟩,⟨(R (R Z1470 u30 30) u61 61),Z5860,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7210 u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3792⟩,⟨⟨Z864,(R Z5344 u96 96),Z864,Z864⟩,⟨Z1818,Z6714,Z1818,Z1818⟩,⟨(R u117 Z2854 117),(R (R Z7559 u104 104) u116 116),(R u117 Z2854 117),(R u117 Z2854 117)⟩,Z4334⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4738 u76 76) u96 96),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1127 u118 118),(R Z5549 u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2125 121),(R Z6851 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3353⟩,⟨⟨(R u65 Z424 65),(R Z4851 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1347,Z5696,Z1347,Z1347⟩,⟨(R u112 Z2280 112),(R Z7030 u104 104),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3641⟩,⟨⟨(R Z651 u93 93),Z5031,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z6062,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R (R Z2612 u116 116) u118 118),Z7262,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,(R Z3976 u76 76)⟩,⟨⟨(R Z914 u84 84),Z5380,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1835,Z6739,Z1835,Z1835⟩,⟨(R u57 Z2939 57),Z7596,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4400 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4463 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z978 20),(R Z5421 u93 93),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1919,Z6771,Z1919,Z1919⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7716 u99 99) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z293,(R Z4782 u76 76),Z293,Z293⟩,⟨(R u71 Z1174 71),(R Z5606 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2185,(R (R Z6876 u104 104) u116 116),Z2185,Z2185⟩,Z3425⟩,⟨⟨(R Z487 u76 76),(R Z4892 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1394,Z5759,Z1394,Z1394⟩,⟨(R u126 Z2382 126),Z7119,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3712⟩,⟨⟨Z703,(R Z5237 u96 96),Z703,Z703⟩,⟨Z1734,Z6390,Z1734,Z1734⟩,⟨Z2672,(R Z7365 u104 104),Z2672,Z2672⟩,(R Z4071 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4566,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R Z5453 u127 127),Z1023,Z1023⟩,⟨Z1977,Z6806,Z1977,Z1977⟩,⟨(R u121 Z3060 121),(R Z7771 u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4804 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1239 57),(R Z5627 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2228,Z6898,Z2228,Z2228⟩,Z3515⟩,⟨⟨Z538,(R Z4951 u127 127),Z538,Z538⟩,⟨Z1410,(R Z5810 u127 127),Z1410,Z1410⟩,⟨(R u112 Z2434 112),(R Z7154 u99 99),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3756⟩,⟨⟨(R u71 Z751 71),(R Z5311 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1758,Z6566,Z1758,Z1758⟩,⟨(R u117 Z2758 117),Z7516,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z4267⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4692 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R (R Z5509 u93 93) u96 96),Z1103,Z1103⟩,⟨Z2053,(R Z6834 u104 104),Z2053,Z2053⟩,⟨(R u64 (R u62 Z3268 62) 64),(R (R Z7823 u99 99) u104 104),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4833 u76 76) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1317,(R Z5662 u127 127),Z1317,Z1317⟩,⟨Z2258,(R Z6987 u104 104),Z2258,Z2258⟩,Z3589⟩,⟨⟨(R Z572 u16 16),Z4996,(R Z572 u16 16),(R Z572 u16 16)⟩,⟨(R u126 Z1546 126),(R Z5868 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7222 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3833⟩,⟨⟨(R u20 Z879 20),(R Z5350 u96 96),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1822,Z6719,Z1822,Z1822⟩,⟨(R u117 Z2863 117),Z7575,(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z4350⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4742 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5565 u93 93) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,(R Z6856 u99 99),Z2136,Z2136⟩,Z3373⟩,⟨⟨Z440,(R (R Z4858 u76 76) u127 127),Z440,Z440⟩,⟨Z1361,(R Z5701 u127 127),Z1361,Z1361⟩,⟨Z2295,(R Z7046 u99 99),Z2295,Z2295⟩,Z3647⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z5045,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u64 Z1615 64),Z6130,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2623,(R Z7270 u116 116),Z2623,Z2623⟩,(R (R Z3995 u76 76) u93 93)⟩,⟨⟨(R u20 Z926 20),Z5391,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1842,(R Z6743 u104 104),Z1842,Z1842⟩,⟨(R u57 Z2947 57),Z7602,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4420 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4468 u96 96) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z982 20),(R Z5428 u93 93),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1931,Z6775,Z1931,Z1931⟩,⟨(R u57 Z3021 57),(R Z7728 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z297,(R (R Z4786 u76 76) u96 96),Z297,Z297⟩,⟨(R u20 Z1195 20),(R Z5611 u96 96),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2189,Z6884,Z2189,Z2189⟩,Z3439⟩,⟨⟨Z491,(R (R Z4897 u76 76) u127 127),Z491,Z491⟩,⟨Z1398,(R Z5767 u127 127),Z1398,Z1398⟩,⟨(R u126 (R u112 Z2390 112) 126),Z7128,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3725⟩,⟨⟨(R u7 Z722 7),(R Z5242 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1741,Z6494,Z1741,Z1741⟩,⟨(R u20 Z2676 20),Z7384,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z4102⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4584,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u117 Z1053 117),Z5471,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1987 7),(R Z6811 u99 99),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z7780 u99 99) u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4811 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1265 121),(R Z5638 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2239 u99 99),Z6920,(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3533⟩,⟨⟨(R Z544 u76 76),(R Z4965 u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u20 Z1414 20),Z5826,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u112 (R u80 Z2493 80) 112),(R Z7163 u104 104),(R u112 (R u80 Z2493 80) 112),(R u112 (R u80 Z2493 80) 112)⟩,Z3776⟩,⟨⟨(R u1 Z817 1),(R (R Z5327 u93 93) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1762,(R (R Z6634 u99 99) u104 104),Z1762,Z1762⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7529 u116 116),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z4294⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4708 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R (R Z5513 u93 93) u96 96),Z1108,Z1108⟩,⟨(R u57 Z2089 57),Z6839,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3317,(R (R Z7830 u99 99) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z387,(R Z4838 u76 76),Z387,Z387⟩,⟨Z1331,Z5670,Z1331,Z1331⟩,⟨(R Z2268 u48 48),(R Z7004 u104 104),(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3595⟩,⟨⟨Z621,Z5013,Z621,Z621⟩,⟨Z1556,Z5986,Z1556,Z1556⟩,⟨(R (R Z2582 u54 54) u58 58),Z7244,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3859⟩,⟨⟨Z899,Z5361,Z899,Z899⟩,⟨Z1826,Z6727,Z1826,Z1826⟩,⟨Z2884,Z7588,Z2884,Z2884⟩,(R (R Z4372 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4748 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5586 u93 93) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6860,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3384⟩,⟨⟨Z458,(R Z4863 u76 76),Z458,Z458⟩,⟨Z1366,Z5711,Z1366,Z1366⟩,⟨(R (R Z2319 u46 46) u61 61),Z7084,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3661⟩,⟨⟨(R u80 Z680 80),(R Z5056 u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u1 Z1672 1),Z6194,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2637,(R (R Z7285 u104 104) u116 116),Z2637,Z2637⟩,(R Z4010 u76 76)⟩,⟨⟨(R Z964 u84 84),(R Z5396 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1866 u99 99) u104 104),Z6751,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u121 Z2952 121),(R (R Z7616 u99 99) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4434 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23057 ok23057)
