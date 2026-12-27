import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s15884 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1130488177992351752) (lf 90117) (lf 90117)) (lf 1564849) (lf 1859683) (lf 837769590141796359)) (node (node (lf 5436088337) (lf 1130534359092019232) (lf 5436088337) (lf 5436088337)) (lf 136901614297269) (lf 16175186096) (lf 1116987273641459756)) (node (node (lf 102265051635858) (lf 6494001586253917896712) (lf 102265051635858) (lf 102265051635858)) (lf 15503909065) (lf 3293443) (lf 1116992771602710582)) (node (node (lf 810742502000967812) (lf 792724800862027814) (lf 810742502000967812) (lf 810742502000967812)) (lf 1744981) (lf 3506491) (lf 963880277460566088))) (node (node (node (lf 872488965) (lf 1130494775330652172) (lf 872488965) (lf 872488965)) (lf 3959873587) (lf 13134550210374361710628) (lf 8412490002516081475612)) (node (node (lf 29139004465157) (lf 1130534359494672422) (lf 29139004465157) (lf 29139004465157)) (lf 12684992669) (lf 1859763) (lf 819754094268170292)) (node (node (lf 88521223348365) (lf 74773770731528) (lf 88521223348365) (lf 88521223348365)) (lf 13490495625) (lf 3293455) (lf 1053944574500356154)) (node (node (lf 3825524745) (lf 855785090176237624) (lf 3825524745) (lf 3825524745)) (lf 53332287348821) (lf 3293521) (lf 8265105231896812109908))) (node (node (node (lf 13221666949) (lf 1130488178931875862) (lf 13221666949) (lf 13221666949)) (lf 9002857885867424759956) (lf 7584161893) (lf 954848888547180572)) (node (node (lf 10256777031044682629126) (lf 1130507972423172152) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 35737953509409) (lf 16577781975) (lf 1026919679543509044)) (node (node (lf 6375858207) (lf 855765298430066708) (lf 6375858207) (lf 6375858207)) (lf 44535388921869) (lf 3440925) (lf 1117004865827602496)) (node (lf 10994520700901422022666) (lf 1558297154224275530) (lf 3318163) (lf 1053965465221333082))) (node (node (node (lf 80999653353768227677749252) (lf 1130504671874973722) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 9076653869361651925142) (lf 69826572574823) (lf 1035913684658733084)) (node (node (lf 12416458889) (lf 16845176912) (lf 12416458889) (lf 12416458889)) (lf 125907571876035) (lf 69826438225983) (lf 1026920777310011446)) (node (node (lf 12013854883) (lf 6789149504627947126816) (lf 12013854883) (lf 12013854883)) (lf 53331750395977) (lf 3457325) (lf 123153758814272)) (node (lf 1351106279510458380) (lf 105785658223678075989245982) (lf 3252619) (lf 9150639028225121796196)))) (node (node (node (node (lf 286739) (lf 1130496974085505032) (lf 286739) (lf 286739)) (lf 1958059) (lf 106993846205060452603936802) (lf 123151745286155)) (node (node (lf 1812111379) (lf 1130504672546062372) (lf 1812111379) (lf 1812111379)) (lf 1531963) (lf 1666396739890462770) (lf 9150503889449974857772)) (node (node (lf 18143888236557) (lf 765686709349597192) (lf 18143888236557) (lf 18143888236557)) (lf 15436792002) (lf 3211529) (lf 1008908577555349562)) (node (node (lf 1026919682631049348) (lf 828753596270444582) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1531270608053633044) (lf 3350935) (lf 1008916274136957000))) (node (node (node (lf 1409392645) (lf 137998105182220) (lf 1409392645) (lf 1409392645)) (lf 12148170899) (lf 134155788124324) (lf 8412526031313100505116)) (node (node (lf 10182981059645083369476) (lf 1130514568553513002) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 69823350956087) (lf 2007269) (lf 9150422829054728552500)) (node (node (lf 8117414157133615939724) (lf 828739302619283468) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 58829979639883) (lf 3227925) (lf 1008908579568877626)) (node (node (lf 3288637449) (lf 1071961172301643838) (lf 3288637449) (lf 3288637449)) (lf 66526963769431) (lf 3178841) (lf 8855473099850629562452))) (node (node (node (lf 319495) (lf 1130500273559961622) (lf 319495) (lf 319495)) (lf 34638441930775) (lf 108807751488355205487820872) (lf 1053928081825726492)) (node (node (lf 14429642899) (lf 1130514569895690302) (lf 14429642899) (lf 14429642899)) (lf 6644392003) (lf 66527500640313) (lf 1116991672091082804)) (node (node (lf 10625612834976808796176) (lf 81370840498196) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 112713566560397) (lf 3211553) (lf 1117009263874179136)) (node (lf 12550774955) (lf 15101305037) (lf 3457381) (lf 1080992560946430042))) (node (node (node (lf 94568470126724) (lf 137999044771866) (lf 94568470126724) (lf 94568470126724)) (lf 1515577) (lf 13503521126143666995278) (lf 1116978477951549468)) (node (node (lf 101165137297544) (lf 1130534363252768862) (lf 101165137297544) (lf 101165137297544)) (lf 125907840344261) (lf 1040481) (lf 100064014368822)) (node (node (lf 1351717) (lf 6789149506826970382372) (lf 1351717) (lf 1351717)) (lf 101553901283135817486237712) (lf 3391797) (lf 1080990361923141696)) (node (lf 103915728511147) (lf 15034212566) (lf 3416479) (lf 9150639029324633423974)))) (node (node (node (node (lf 1204357) (lf 137997836746760) (lf 1204357) (lf 1204357)) (lf 4362477613) (lf 15369789603) (lf 8456241163)) (node (node (lf 10403094675) (lf 1130500274633703462) (lf 10403094675) (lf 10403094675)) (lf 9224227824150620029098) (lf 2056439) (lf 1026915281496997932)) (node (node (lf 1279039888305635348) (lf 828737105206640648) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 44535120437257) (lf 3178765) (lf 1116994970222854202)) (node (node (lf 126456052375714) (lf 8781478932684030279718) (lf 126456052375714) (lf 126456052375714)) (lf 1098999269653364884) (lf 3227973) (lf 1080973870188331080))) (node (node (node (lf 9463472261) (lf 1130488178797658132) (lf 9463472261) (lf 9463472261)) (lf 12550824083) (lf 16040911075) (lf 9150404801462079504412)) (node (node (lf 12147990677) (lf 1130534359763107882) (lf 12147990677) (lf 12147990677)) (lf 11732696719620923932702) (lf 8523800679) (lf 1053941275965259828)) (node (node (lf 2214846487) (lf 7010456383720266088468) (lf 2214846487) (lf 2214846487)) (lf 99740291233317385788735498) (lf 3227927) (lf 1053944575842664506)) (node (node (lf 7046733833) (lf 1071964470836527172) (lf 7046733833) (lf 7046733833)) (lf 66526426865737) (lf 3342681) (lf 1117009264277127252))) (node (node (node (lf 13422895236) (lf 137998776270870) (lf 13422895236) (lf 13422895236)) (lf 101717107957927) (lf 58830516477995) (lf 8265042150715703230492)) (node (node (lf 10134659209) (lf 138001460822078) (lf 10134659209) (lf 10134659209)) (lf 15235326147) (lf 2056427) (lf 8412553067204515938358)) (node (node (lf 15033704604) (lf 7010510428015306260502) (lf 15033704604) (lf 15033704604)) (lf 120960038027404) (lf 3260711) (lf 1080981565829988416)) (node (lf 15772115115) (lf 14832738461) (lf 3457387) (lf 8855473106447699329120))) (node (node (node (lf 1140957193) (lf 1130494776672829472) (lf 1140957193) (lf 1140957193)) (lf 4362543159) (lf 1974385) (lf 837764092986343468)) (node (node (lf 50031738724379) (lf 666607517547266056) (lf 50031738724379) (lf 50031738724379)) (lf 8412670172896167502018) (lf 991297) (lf 954863185017077814)) (node (node (lf 3557072901) (lf 792723701350400036) (lf 3557072901) (lf 3557072901)) (lf 5839167571) (lf 3522869) (lf 1117021358502264896)) (node (lf 103915460010125) (lf 53332690018337) (lf 85766202163207) (lf 1117019159881777254)))) (node (node (node (node (lf 1597587) (lf 1130485979237498892) (lf 1597587) (lf 1597587)) (lf 16174686381) (lf 15772442787) (lf 123153758814219)) (node (node (lf 12013756563) (lf 1130514568285077542) (lf 12013756563) (lf 12013756563)) (lf 12685107381) (lf 2056419) (lf 1053936879261270060)) (node (node (lf 88521223397525) (lf 882780299661443080) (lf 88521223397525) (lf 88521223397525)) (lf 57730333810761) (lf 3162383) (lf 8412670162993851039802)) (node (node (lf 7046750245) (lf 828759095439196208) (lf 7046750245) (lf 7046750245)) (lf 52232775720983) (lf 3195211) (lf 9150593979034708475980))) (node (node (node (lf 10000375941) (lf 1130500273425743892) (lf 10000375941) (lf 10000375941)) (lf 1387137825643986964) (lf 7047274597) (lf 837755298638151708)) (node (node (lf 14295670933) (lf 138000521101360) (lf 14295670933) (lf 14295670933)) (lf 4362592313) (lf 7986798647) (lf 8265042163909842763828)) (node (node (lf 4228112411) (lf 747678908983590932) (lf 4228112411) (lf 4228112411)) (lf 128656552321218) (lf 3162395) (lf 1080973869248479296)) (node (node (lf 7046897673) (lf 1071978764487688286) (lf 7046897673) (lf 7046897673)) (lf 12691900403601495457864) (lf 3490139) (lf 1026938371241181270))) (node (node (node (lf 614411) (lf 1130493676758532122) (lf 614411) (lf 614411)) (lf 135802102669479) (lf 1126029114627145898) (lf 8265105201110486532124)) (node (node (lf 12416376969) (lf 1130525565817438282) (lf 12416376969) (lf 12416376969)) (lf 1613893) (lf 2007229) (lf 837769594705231926)) (node (node (lf 11208532131) (lf 792718202718519322) (lf 11208532131) (lf 11208532131)) (lf 7449747535) (lf 3195179) (lf 136347495645248)) (node (lf 26941055131685) (lf 69825498701911) (lf 3359091) (lf 8855473108646722584676))) (node (node (node (lf 2214731785) (lf 1130514567882424352) (lf 2214731785) (lf 2214731785)) (lf 66524816023605) (lf 62129454063665) (lf 963864884029161516)) (node (node (lf 102814874558611) (lf 6493992579054663139336) (lf 102814874558611) (lf 102814874558611)) (lf 8412670172895966150788) (lf 3187075) (lf 1026920779055136822)) (node (node (lf 125905692565667) (lf 6789167522324991524902) (lf 125905692565667) (lf 125905692565667)) (lf 14430150867) (lf 3473719) (lf 136347898544192)) (node (lf 846771849111306380) (lf 15101313244) (lf 94566456066059) (lf 1117024657439916144))))) (node (node (node (node (node (lf 155653) (lf 1130491476527284232) (lf 155653) (lf 155653)) (lf 1958065) (lf 6913040483) (lf 100059853537291)) (node (node (lf 5436219409) (lf 1130494776941264932) (lf 5436219409) (lf 5436219409)) (lf 16711622839) (lf 1974448) (lf 94566456229932)) (node (node (lf 12483518610) (lf 6789149491433807593480) (lf 12483518610) (lf 12483518610)) (lf 14362935490) (lf 3318163) (lf 918836583665762362)) (node (node (lf 1026919682631049378) (lf 7010591501604692099110) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 48933972369429) (lf 3522875) (lf 8265105225299742343240))) (node (node (node (lf 1409359877) (lf 1130496974353940492) (lf 1409359877) (lf 1409359877)) (lf 12282405043) (lf 134155788370116) (lf 8486276978811053899804)) (node (node (lf 46732801187861) (lf 1130500274902138922) (lf 46732801187861) (lf 46732801187861)) (lf 1564735) (lf 1728691) (lf 9150404814656219037748)) (node (node (lf 103914654638221) (lf 6789149493632830849036) (lf 103914654638221) (lf 103914654638221)) (lf 13490487432) (lf 3326223) (lf 1080966172667232314)) (node (node (lf 7046897703) (lf 7453367412465659838520) (lf 7046897703) (lf 7046897703)) (lf 48934106603593) (lf 3342673) (lf 9150548947436481200212))) (node (node (node (lf 13221798021) (lf 1130491477466808342) (lf 13221798021) (lf 13221798021)) (lf 9002857884217955877012) (lf 8121032805) (lf 85767947288604)) (node (node (lf 10256777044238822162438) (lf 1130514569493037112) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 4362477601) (lf 16577650871) (lf 9150639001836842729524)) (node (node (lf 1318945) (lf 855765298966937620) (lf 1318945) (lf 1318945)) (lf 42336231399437) (lf 3490077) (lf 116554273030208)) (node (lf 10994736873683535806474) (lf 1558297154224275482) (lf 3514795) (lf 1080987063388209242))) (node (node (node (lf 81000833945388945089052676) (lf 1130507970409906202) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 9076626847213796245654) (lf 69826438324327) (lf 8855491083462813499420)) (node (node (lf 828750302433935496) (lf 138004682096720) (lf 828750302433935496) (lf 828750302433935496)) (lf 117111747289283) (lf 14093884494345342271550) (lf 1053942375476887606)) (node (node (lf 12013887651) (lf 7010510433512864399392) (lf 12013887651) (lf 12013887651)) (lf 62128917192781) (lf 3506477) (lf 1053967664244621376)) (node (lf 1351104630041640972) (lf 15034212566) (lf 3449251) (lf 1053967665586847844)))) (node (node (node (node (lf 548883) (lf 1130500272620437512) (lf 548883) (lf 548883)) (lf 1564839) (lf 15504023779) (lf 128649974513671)) (node (node (lf 1812127763) (lf 1130507971080994852) (lf 1812127763) (lf 1812127763)) (lf 34638576050203) (lf 2023669) (lf 8855401020266358947884)) (node (node (lf 15944730714125) (lf 6789194527430081380360) (lf 15944730714125) (lf 15944730714125)) (lf 1646665) (lf 3227913) (lf 1026922976333267002)) (node (node (lf 6912663591) (lf 828753596807315494) (lf 6912663591) (lf 6912663591)) (lf 117112149942421) (lf 3547567) (lf 109959619231816))) (node (node (node (lf 4630618117) (lf 1130525561656688652) (lf 4630618117) (lf 4630618117)) (lf 12282388643) (lf 1892455) (lf 8633886960198017777692)) (node (node (lf 10537312403) (lf 138000118448170) (lf 10537312403) (lf 10537312403)) (lf 69823216705591) (lf 2007253) (lf 837768495193604148)) (node (node (lf 8117414155484147122316) (lf 1071933684510949388) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 58829979607107) (lf 3277077) (lf 1026922978078392378)) (node (node (lf 7046832165) (lf 107758045757508) (lf 7046832165) (lf 7046832165)) (lf 66526426882121) (lf 3211609) (lf 1035944470984310868))) (node (node (node (lf 1122313) (lf 1130504671606538262) (lf 1122313) (lf 1122313)) (lf 31339772698647) (lf 1925227) (lf 1080949679992602652)) (node (node (lf 14429905047) (lf 138001460625470) (lf 14429905047) (lf 14429905047)) (lf 1614019) (lf 16712122612) (lf 837769590544482358)) (node (node (lf 10625756950164884652048) (lf 1071938082557329428) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 121509793849485) (lf 3244321) (lf 116556688949312)) (node (lf 15772000427) (lf 15101304989) (lf 3539301) (lf 128651317035098))) (node (node (node (lf 112160656171140) (lf 1130525562596212762) (lf 112160656171140) (lf 112160656171140)) (lf 35737953558581) (lf 13503584177088541540430) (lf 9150395803058917769260)) (node (node (lf 101165808402568) (lf 134706147213416) (lf 101165808402568) (lf 101165808402568)) (lf 125908377215173) (lf 1040449) (lf 918834385582129206)) (node (node (lf 3557072931) (lf 747687705076613156) (lf 3557072931) (lf 3557072931)) (lf 101553901350691461298487312) (lf 3424565) (lf 1117019159478976576)) (node (lf 97318390292621) (lf 1827030) (lf 3383707) (lf 1053968765098475622)))) (node (node (node (node (lf 1335429) (lf 1130525561388253192) (lf 1335429) (lf 1335429)) (lf 7583703085) (lf 15772475619) (lf 116556688949259)) (node (node (lf 12013707411) (lf 1103483074916057126) (lf 12013707411) (lf 12013707411)) (lf 9224227824150620029082) (lf 2023651) (lf 1035922480751755308)) (node (node (lf 1279039888305635340) (lf 855758701897170952) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 57730333745221) (lf 3195149) (lf 102263037624378)) (node (node (lf 3288653861) (lf 855775194571587622) (lf 3288653861) (lf 3288653861)) (lf 1098995421161226388) (lf 3260741) (lf 1117002667207360584))) (node (node (node (lf 10000343173) (lf 1130491477332590612) (lf 10000343173) (lf 10000343173)) (lf 1482805) (lf 16577847527) (lf 819740902544556060)) (node (node (lf 14295474325) (lf 1130504673351368752) (lf 14295474325) (lf 14295474325)) (lf 11732696719070832541726) (lf 8523800663) (lf 1080962874132135988)) (node (node (lf 4228128799) (lf 693635712381304852) (lf 4228128799) (lf 4228128799)) (lf 129206375243971) (lf 3277079) (lf 1080966173606936634)) (node (node (lf 3825606665) (lf 1071967769371410506) (lf 3825606665) (lf 3825606665)) (lf 66526963769417) (lf 3359067) (lf 1080981565830021206))) (node (node (node (lf 106507) (lf 1130525562327777302) (lf 106507) (lf 106507)) (lf 105015777091751) (lf 1630363545429098570) (lf 7896161312436369653788)) (node (node (lf 12416376981) (lf 1130534361105285182) (lf 12416376981) (lf 12416376981)) (lf 1663171) (lf 2056379) (lf 8633913996089433210934)) (node (node (lf 1335331) (lf 1071939182069088278) (lf 1335331) (lf 1335331)) (lf 120960037978252) (lf 3309863) (lf 117656200593472)) (node (lf 129205167022243) (lf 1826911) (lf 3285391) (lf 1080987064327864416))) (node (node (node (lf 2214731789) (lf 1130496975696117792) (lf 2214731789) (lf 2214731789)) (lf 66524816023607) (lf 62129856913489) (lf 7527109346167288709164)) (node (node (lf 85231410240267290920763402) (lf 7010456377123196321800) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 7822338331541218279556) (lf 925793) (lf 1053942375477100598)) (node (node (lf 6778429477) (lf 855774096133701668) (lf 6778429477) (lf 6778429477)) (lf 6107603027) (lf 3359031) (lf 128651317035072)) (node (lf 846773498580123812) (lf 53332689952801) (lf 85766202163211) (lf 9150666053121420951658)))) (node (node (node (node (lf 1597603) (lf 1130488178260787212) (lf 1597603) (lf 1597603)) (lf 16107577516) (lf 8634112179769926238370) (lf 136347898544139)) (node (node (lf 7748434236364146507923) (lf 137999850012710) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685107373) (lf 2056403) (lf 1080958477025542188)) (node (node (lf 88521223397517) (lf 882780300735184904) (lf 88521223397517) (lf 88521223397517)) (lf 48933703852041) (lf 3211535) (lf 9150539925943575281722)) (node (node (lf 3825606695) (lf 855780692129726512) (lf 3825606695) (lf 3825606695)) (lf 14967038163) (lf 3178833) (lf 9150611993433217990732))) (node (node (node (lf 11074117765) (lf 1130514567077117972) (lf 11074117765) (lf 11074117765)) (lf 1387139475112755220) (lf 7584161895) (lf 8633913981795782049820)) (node (node (lf 7822230220957683957892) (lf 1130525564072607792) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35738356162593) (lf 16712130791) (lf 9150503893848021368884)) (node (node (lf 6375596059) (lf 792714904183635988) (lf 6375596059) (lf 6375596059)) (lf 15705137346) (lf 3195163) (lf 109959619084352)) (node (lf 10920940896786848202788) (lf 12691900407449987498056) (lf 3539291) (lf 1035945570495938646))) (node (node (node (lf 1155085) (lf 1130494776270176282) (lf 1155085) (lf 1155085)) (lf 105015642742935) (lf 1957999) (lf 9150548916650155622428)) (node (node (lf 10805747849) (lf 138002266128458) (lf 10805747849) (lf 10805747849)) (lf 97926090784102505085681668) (lf 1810621) (lf 918834384642506806)) (node (node (lf 11476967587) (lf 828746999737548826) (lf 11476967587) (lf 11476967587)) (lf 6375989323) (lf 3244331) (lf 8456454208)) (node (lf 26941055131661) (lf 69825364451415) (lf 3391859) (lf 9150621013826612281444))) (node (node (node (lf 3288473609) (lf 137999447359520) (lf 3288473609) (lf 3288473609)) (lf 8120639541) (lf 1974510) (lf 1026915279751872556)) (node (node (lf 102265051635858) (lf 6789140484234552836104) (lf 102265051635858) (lf 102265051635858)) (lf 8412670172896167501956) (lf 3227907) (lf 9150639002936354357302)) (node (node (lf 125906229436579) (lf 765703202024013862) (lf 125906229436579) (lf 125906229436579)) (lf 14295916739) (lf 3359035) (lf 7896161336625625464904)) (node (lf 846773498580074636) (lf 123709958095008) (lf 98960341893131) (lf 1130480481410842632))))) (node (node (node (node (node (lf 548869) (lf 1130493675550572552) (lf 548869) (lf 548869)) (lf 1400999) (lf 7181475939) (lf 954863182198259723)) (node (node (lf 1204243) (lf 1130496975964553252) (lf 1204243) (lf 1204243)) (lf 16711622837) (lf 811091) (lf 9150485875051465343020)) (node (node (lf 1286173) (lf 7010510420318724866056) (lf 1286173) (lf 1286173)) (lf 15436677314) (lf 3350935) (lf 954865381221597242)) (node (node (lf 1026919682161262724) (lf 7231952430489609371686) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 48933972254741) (lf 3211583) (lf 9150548940839411433544))) (node (node (node (lf 2483101701) (lf 1130500272888872972) (lf 2483101701) (lf 2483101701)) (lf 12550840499) (lf 134155788370084) (lf 6715425576528734748700)) (node (node (lf 46732801122309) (lf 1130504672948715562) (lf 46732801122309) (lf 46732801122309)) (lf 35738356244535) (lf 9224480056518695862450) (lf 819754096684089396)) (node (node (lf 121506840682637) (lf 7231952416195958210572) (lf 121506840682637) (lf 121506840682637)) (lf 1663051) (lf 3178773) (lf 1116994970223067194)) (node (node (lf 7046750217) (lf 882806687403638840) (lf 7046750217) (lf 7046750217)) (lf 66526426882133) (lf 3490133) (lf 1026937269984641108))) (node (node (node (lf 73735) (lf 1130494776001740822) (lf 73735) (lf 73735)) (lf 1499191) (lf 8121098345) (lf 1026906483658850332)) (node (node (lf 10256777044239291965446) (lf 138001057972280) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 1597507) (lf 2039929) (lf 1053941277307781172)) (node (node (lf 35736342749213) (lf 855765300040679444) (lf 35736342749213) (lf 35736342749213)) (lf 44535388872717) (lf 3522845) (lf 1053958868151468096)) (node (lf 10994736881380184383498) (lf 1558295504352788506) (lf 3309923) (lf 1117018059967332442))) (node (node (node (lf 81000834017446539126980612) (lf 1130514567479771162) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 9076653869361651826838) (lf 69826438324303) (lf 9150638988642703196188)) (node (node (lf 87970997764232) (lf 138003608223832) (lf 87970997764232) (lf 87970997764232)) (lf 125907840311491) (lf 1040505) (lf 1080963973643763766)) (node (node (lf 15235113123) (lf 1071944679627227168) (lf 15235113123) (lf 15235113123)) (lf 62128917192777) (lf 3309873) (lf 1080989262411497536)) (node (lf 1351106279510409228) (lf 15034212566) (lf 3187075) (lf 9150666049822886068324)))) (node (node (node (node (lf 548899) (lf 1130507969201946632) (lf 548899) (lf 548899)) (lf 1958055) (lf 15772459235) (lf 131948912050187)) (node (node (lf 5570224147) (lf 1130534359360454692) (lf 5570224147) (lf 5570224147)) (lf 1414164371814629418) (lf 2056437) (lf 1116987273641672748)) (node (node (lf 18143888187405) (lf 7010555456314998652936) (lf 18143888187405) (lf 18143888187405)) (lf 48933703852101) (lf 3260681) (lf 1053944574500143162)) (node (node (lf 10847144912192639614982) (lf 8191183122324250886182) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 121510330671253) (lf 3178821) (lf 9150593976835685220424))) (node (node (node (lf 4630683653) (lf 1130534357749841932) (lf 4630683653) (lf 4630683653)) (lf 12282388627) (lf 61029942616103) (lf 9150395794262824747036)) (node (node (lf 12147925139) (lf 138000118513706) (lf 12147925139) (lf 12147925139)) (lf 69823216705567) (lf 2007221) (lf 954862082686713908)) (node (node (lf 8117414157133615890572) (lf 7010438369321756573716) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 99739700883462732043010058) (lf 3326229) (lf 8855491099955487916090)) (node (node (lf 3825508361) (lf 107759119499332) (lf 3825508361) (lf 3825508361)) (lf 53332287332425) (lf 3227993) (lf 9150666041026793046100))) (node (node (node (lf 9740205138888510980100) (lf 1130507970141470742) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 34638307581975) (lf 61030076801099) (lf 1116978477548437532)) (node (node (lf 117659959222418) (lf 138001460691006) (lf 117659959222418) (lf 117659959222418)) (lf 13624713411) (lf 136905708437688) (lf 7527109351664846848054)) (node (node (lf 10625756967207516225552) (lf 1071938082557460500) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 121509793800333) (lf 3277089) (lf 1035945568885194816)) (node (lf 129204227498147) (lf 14832804045) (lf 3457383) (lf 131949851967578))) (node (node (node (lf 112161729912964) (lf 137999044902938) (lf 112161729912964) (lf 112161729912964)) (lf 3825655861) (lf 132507192090855) (lf 810742499382820908)) (node (node (lf 101165808386184) (lf 138004682096744) (lf 101165808386184) (lf 101165808386184)) (lf 117111478853765) (lf 991345) (lf 9150503894947532996662)) (node (node (lf 3557138469) (lf 6789194542823244169252) (lf 3557138469) (lf 3557138469)) (lf 101553901350691461298454544) (lf 3473717) (lf 126452293746752)) (node (lf 95119232770189) (lf 1843297) (lf 3408255) (lf 9150666050922397696102)))) (node (node (node (node (lf 1597573) (lf 1130534357481406472) (lf 1597573) (lf 1597573)) (lf 7583834161) (lf 15504007331) (lf 117656200593419)) (node (node (lf 14161191059) (lf 1130504672680280102) (lf 14161191059) (lf 14161191059)) (lf 9224218816401005428890) (lf 2023635) (lf 8855491092258906521644)) (node (node (lf 1279038238836817932) (lf 855758702970912776) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 48933166948361) (lf 3244301) (lf 918836584605384762)) (node (node (lf 3825524773) (lf 855775195645329446) (lf 3825524773) (lf 3825524773)) (lf 1098999269653250196) (lf 3342661) (lf 112158642487372))) (node (node (node (lf 11074084997) (lf 1130494775867523092) (lf 11074084997) (lf 11074084997)) (lf 1387139475112869924) (lf 1108016365720846502) (lf 837755296893321244)) (node (node (lf 12147925125) (lf 1130507971886301232) (lf 12147925125) (lf 12147925125)) (lf 12819316918) (lf 8523800631) (lf 1116991671687970868)) (node (node (lf 6375612447) (lf 738671709728833556) (lf 6375612447) (lf 6375612447)) (lf 13691871426) (lf 3293463) (lf 1116994970625966138)) (node (node (lf 7046897713) (lf 6980042832) (lf 7046897713) (lf 7046897713)) (lf 12691792317210438565960) (lf 3440987) (lf 8855446079352376918102))) (node (node (node (lf 221195) (lf 1130534358420930582) (lf 221195) (lf 221195)) (lf 105015777091735) (lf 131407411765419) (lf 8265096193911231774748)) (node (node (lf 10805764233) (lf 138002265931850) (lf 10805764233) (lf 10805764233)) (lf 1728707) (lf 2056413) (lf 8855274924974350483510)) (node (node (lf 2885984291) (lf 6789149501329412243482) (lf 2885984291) (lf 2885984291)) (lf 5436465227) (lf 3457321) (lf 123151745499200)) (node (lf 1053944578930204834) (lf 53332690034775) (lf 3309935) (lf 1117015861346893920))) (node (node (node (lf 3288473613) (lf 1130500274231050272) (lf 3288473613) (lf 3288473613)) (lf 8120639543) (lf 62129856716849) (lf 837764094731173932)) (node (node (lf 85232590957989897477251082) (lf 693629115311538184) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 8412634141899923931268) (lf 925761) (lf 1116992771199811638)) (node (node (lf 55528894341157) (lf 999889284209819684) (lf 55528894341157) (lf 55528894341157)) (lf 6107619411) (lf 3408183) (lf 1117024657037197376)) (node (lf 792728653582860428) (lf 53332287299617) (lf 85770362912779) (lf 1080992561886003306)))) (node (node (node (node (lf 106663500726404) (lf 1130491476795719692) (lf 106663500726404) (lf 106663500726404)) (lf 3691421747) (lf 57731139018789) (lf 6641602571436743295004)) (node (node (lf 1220629) (lf 1130525563401519142) (lf 1220629) (lf 1220629)) (lf 12685107357) (lf 2056371) (lf 6863008549512073887796)) (node (node (lf 86322065875085) (lf 74772696924168) (lf 86322065875085) (lf 86322065875085)) (lf 57729796874249) (lf 3244303) (lf 954865384040333370)) (node (node (lf 3288653833) (lf 855780693203468336) (lf 3288653833) (lf 3288653833)) (lf 16577716439) (lf 3211601) (lf 1035940072937799756))) (node (node (node (lf 13221601413) (lf 1130525562193559572) (lf 13221601413) (lf 13221601413)) (lf 101716973625493) (lf 8121032807) (lf 9150422815860589019164)) (node (node (lf 1237015) (lf 138000521297968) (lf 1237015) (lf 1237015)) (lf 4362592305) (lf 16712130775) (lf 1116991671688183860)) (node (node (lf 4228112407) (lf 792714905257377812) (lf 4228112407) (lf 4228112407)) (lf 1679437) (lf 3244315) (lf 1008918473160097856)) (node (lf 1400875) (lf 12691900407449987481672) (lf 3162463) (lf 1053959969005453398))) (node (node (node (lf 24740152582149) (lf 1130496975293464602) (lf 24740152582149) (lf 24740152582149)) (lf 7010591510958326464662) (lf 62129856929895) (lf 9150593952646429409308)) (node (node (lf 12416458901) (lf 1130534361910591562) (lf 12416458901) (lf 12416458901)) (lf 97926681115943860034904068) (lf 137455329837244) (lf 954863182198341686)) (node (node (lf 12013838499) (lf 855768596964950042) (lf 12013838499) (lf 12013838499)) (lf 7449731147) (lf 3260715) (lf 1080987063388209216)) (node (lf 26941055082509) (lf 105785658228184424664121374) (lf 3424627) (lf 1035953267077333092))) (node (node (node (lf 5435957257) (lf 137999447425056) (lf 5435957257) (lf 5435957257)) (lf 8120705081) (lf 16175186096) (lf 1053936877918748716)) (node (node (lf 10470252690) (lf 7010501413119470108680) (lf 10470252690) (lf 10470252690)) (lf 14430052547) (lf 3252619) (lf 1053942376819408950)) (node (node (lf 125905692565637) (lf 6789194543922755797030) (lf 125905692565637) (lf 125905692565637)) (lf 14295916691) (lf 3391803) (lf 8265096218100487585864)) (node (lf 1450155) (lf 123709958095008) (lf 1080962874132037643) (lf 1130484879457419272))))) (node (node (node (node (node (lf 155655) (lf 1130494775062216712) (lf 155655) (lf 155655)) (lf 1564843) (lf 7181492323) (lf 1008906378532012043)) (node (node (lf 1543675923) (lf 1130500274499485732) (lf 1543675923) (lf 1543675923)) (lf 136351858475188) (lf 679987) (lf 8855355984270085161004)) (node (node (lf 18143888236565) (lf 747672311913824264) (lf 18143888236565) (lf 18143888236565)) (lf 126458200129730) (lf 3178761) (lf 102260621705274)) (node (node (lf 8412526040113556504708) (lf 7453313359374526644262) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1531272257522515988) (lf 3277119) (lf 963880279876485192))) (node (node (node (lf 4630585349) (lf 1130514566540247052) (lf 4630585349) (lf 4630585349)) (lf 12148170915) (lf 1099004218327990436) (lf 810733699129049116)) (node (node (lf 10182981046450943836164) (lf 1130507971483648042) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 69823350956091) (lf 2040053) (lf 837768491032854580)) (node (node (lf 8117414157133615939732) (lf 7453313345080875483148) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 58829979623499) (lf 3195157) (lf 102263037837370)) (node (node (lf 3825606693) (lf 909828285167910968) (lf 3825606693) (lf 3825606693)) (lf 53332287348809) (lf 3539285) (lf 9150593983432754987092))) (node (node (node (lf 188423) (lf 1130496975025029142) (lf 188423) (lf 188423)) (lf 34638441930791) (lf 7584161865) (lf 1035913683047809052)) (node (node (lf 84023517546408279781031942) (lf 1130534360702631992) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 5033730115) (lf 8121032793) (lf 1080962875072053300)) (node (node (lf 53330676293661) (lf 81369766690836) (lf 53330676293661) (lf 53330676293661)) (lf 121509793849541) (lf 3178785) (lf 1080980466318344256)) (node (lf 10994736881380117200906) (lf 15101305045) (lf 3375461) (lf 1080990361923141722))) (node (node (node (lf 112711552966797) (lf 137999044706330) (lf 112711552966797) (lf 112711552966797)) (lf 9076653868811560468630) (lf 69826438291535) (lf 1080949680932519964)) (node (node (lf 101165808402580) (lf 138004682096728) (lf 101165808402580) (lf 101165808402580)) (lf 117111747322053) (lf 1040497) (lf 1116992771199598646)) (node (node (lf 8338730055520019054755) (lf 6494001601647080685604) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 101553310987325458780586000) (lf 3375413) (lf 125352782102592)) (node (lf 97318390292645) (lf 1835231) (lf 3219847) (lf 1080989263351119972)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1130514566271811592) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1958079) (lf 15369789635) (lf 136347495432203)) (node (node (lf 10134659219) (lf 1130496976098770982) (lf 10134659219) (lf 10134659219)) (lf 1414164371814629402) (lf 2007267) (lf 8855464070661142249516)) (node (node (lf 10477894764999764770828) (lf 792708308187611144) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 57729796874309) (lf 3326217) (lf 1080966172667019322)) (node (node (lf 15503646887) (lf 828753597881057318) (lf 15503646887) (lf 15503646887)) (lf 1098999269653364932) (lf 3195205) (lf 1008916276150272072))) (node (node (node (lf 4630814725) (lf 1130485979774369812) (lf 4630814725) (lf 4630814725)) (lf 12550824099) (lf 13208400238713586335782) (lf 819740898383806492)) (node (node (lf 14295408787) (lf 1130525563669954602) (lf 14295408787) (lf 14295408787)) (lf 11732417495893935570974) (lf 2023543) (lf 98962086821940)) (node (node (lf 2214846491) (lf 675621313871790100) (lf 2214846491) (lf 2214846491)) (lf 99740291179273090748661770) (lf 3162391) (lf 9150639005135377612858)) (node (node (lf 7046897701) (lf 107759119564868) (lf 7046897701) (lf 7046897701)) (lf 66526963769429) (lf 3277145) (lf 1080980467258097748))) (node (node (node (lf 13490004101) (lf 1130514567211335702) (lf 13490004101) (lf 13490004101)) (lf 93696104730989123407855654) (lf 61030076604459) (lf 85770363207708)) (node (node (lf 10805764245) (lf 1130525565012131902) (lf 10805764245) (lf 10805764245)) (lf 14161584323) (lf 16712106168) (lf 837769592289312822)) (node (node (lf 15100813469) (lf 6789149499130388987926) (lf 15100813469) (lf 15100813469)) (lf 120960038027460) (lf 3326241) (lf 1053959967663112256)) (node (lf 129205167038635) (lf 14832803997) (lf 3228009) (lf 136347898544218))) (node (node (node (lf 9961593097067841011718) (lf 1130534358689366042) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 66524279136309) (lf 131957436268774) (lf 819749698637578284)) (node (node (lf 1269787) (lf 7010429355525432049672) (lf 1269787) (lf 1269787)) (lf 125907840311429) (lf 991329) (lf 918834387998048310)) (node (node (lf 6778363941) (lf 7010555471708161441828) (lf 6778363941) (lf 6778363941)) (lf 101553901350691461164236816) (lf 3506485) (lf 1080992560946430016)) (node (lf 97318390243469) (lf 53332690018385) (lf 3539327) (lf 1080990362862747750)))) (node (node (node (node (lf 1335443) (lf 1130484879725854732) (lf 1335443) (lf 1335443)) (lf 11216124835161333661712) (lf 15772442819) (lf 8456454155)) (node (node (lf 10403111059) (lf 1130507971215212582) (lf 10403111059) (lf 10403111059)) (lf 9224227823600260169882) (lf 2023603) (lf 9150638997438796218412)) (node (node (lf 1279039888305586188) (lf 882780299124572168) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 57729259970569) (lf 3326221) (lf 9150503897146556252218)) (node (node (lf 2617548809) (lf 792726998811541546) (lf 2617548809) (lf 2617548809)) (lf 1761367) (lf 3162443) (lf 8486511192379956658252))) (node (node (node (lf 13221568645) (lf 1130496974890811412) (lf 13221568645) (lf 13221568645)) (lf 1387139475112869908) (lf 62129454243941) (lf 7527109337371195686940)) (node (node (lf 14295408773) (lf 1130514568956166192) (lf 14295408773) (lf 14295408773)) (lf 35738356228145) (lf 7986798679) (lf 98964502741044)) (node (node (lf 2080595991) (lf 6789149498030877360148) (lf 2080595991) (lf 2080595991)) (lf 15705145547) (lf 3326231) (lf 963880277192015936)) (node (node (lf 7046832137) (lf 130849266532440) (lf 7046832137) (lf 7046832137)) (lf 12691900407449987498068) (lf 3473755) (lf 9150593984532266614870))) (node (node (node (lf 352267) (lf 1130491477735243802) (lf 352267) (lf 352267)) (lf 101717107859607) (lf 1126030764498763946) (lf 9150539909450900865052)) (node (node (lf 12416458903) (lf 138002265997386) (lf 12416458903) (lf 12416458903)) (lf 1859779) (lf 2056381) (lf 9150422830154240180278)) (node (node (lf 2886000675) (lf 747682206444732442) (lf 2886000675) (lf 2886000675)) (lf 6376005711) (lf 3162411) (lf 131948912263232)) (node (lf 1417261) (lf 69825498701915) (lf 3482023) (lf 8634112179761805312100))) (node (node (node (lf 5435957261) (lf 1130507970812559392) (lf 5435957261) (lf 5435957261)) (lf 4362543157) (lf 7584161873) (lf 8633913990591875072044)) (node (node (lf 85232590957989897410068490) (lf 6125057697579801018376) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 8412670170696942895236) (lf 794689) (lf 100064014581814)) (node (node (lf 99517413499043) (lf 1071946878650482724) (lf 99517413499043) (lf 99517413499043)) (lf 5839151171) (lf 3424567) (lf 131949851967552)) (node (lf 846773498580123788) (lf 123710025212065) (lf 94562295316491) (lf 1117021358905032810)))) (node (node (node (node (lf 1089541) (lf 1130493675819008012) (lf 1089541) (lf 1089541)) (lf 3959857203) (lf 1603338648727339044) (lf 6715389547731715719196)) (node (node (lf 46732801122323) (lf 137999850209318) (lf 46732801122323) (lf 46732801122323)) (lf 12685058221) (lf 1859795) (lf 819754092523339828)) (node (node (lf 103914386186381) (lf 74773770665992) (lf 103914386186381) (lf 103914386186381)) (lf 57730333745161) (lf 3260687) (lf 1008908577555562554)) (node (node (lf 7046832167) (lf 7453340390867895566392) (lf 7046832167) (lf 7046832167)) (lf 14967038103) (lf 3244369) (lf 1080976069211586636))) (node (node (node (lf 11074183301) (lf 1130534358286712852) (lf 11074183301) (lf 11074183301)) (lf 9002857885867424759972) (lf 7047274569) (lf 837755301054070812)) (node (node (lf 10256632915856606773254) (lf 1130534360165761072) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 4362592289) (lf 16712130743) (lf 9150611980239078457396)) (node (node (lf 6375596055) (lf 828743701202665492) (lf 6375596055) (lf 6375596055)) (lf 44535388921925) (lf 3375389) (lf 1080976068271767616)) (node (lf 58827831877675) (lf 52232909840411) (lf 3277151) (lf 1080981566769725526))) (node (node (node (lf 42334217805837) (lf 1130500273828397082) (lf 42334217805837) (lf 42334217805837)) (lf 9076653869361651925158) (lf 69826572574827) (lf 1026906485403975708)) (node (node (lf 12416360585) (lf 138003608223824) (lf 12416360585) (lf 12416360585)) (lf 117111478853827) (lf 8523735103) (lf 100061598449718)) (node (node (lf 15235063971) (lf 855768597501820954) (lf 15235063971) (lf 15235063971)) (lf 7449862223) (lf 3309867) (lf 1117015860944044096)) (node (lf 11068262641749675245580) (lf 105785658228184424395685918) (lf 3539315) (lf 8855491123045232099428))) (node (node (node (lf 3288604689) (lf 1130525562998865952) (lf 3288604689) (lf 3288604689)) (lf 12416639157) (lf 16175186096) (lf 1080958476085624876)) (node (node (lf 12483526811) (lf 738665112659066888) (lf 12483526811) (lf 12483526811)) (lf 15503794371) (lf 3260675) (lf 1080963974583681078)) (node (node (lf 125906229436549) (lf 7010555472807673069606) (lf 125906229436549) (lf 125906229436549)) (lf 14430134419) (lf 3440955) (lf 9150539933640156676168)) (node (lf 1450151) (lf 15101296800) (lf 98964502642699) (lf 1130485978969063432))))))
set_option maxRecDepth 524288 in
private def p15884 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7bc50d46e3891a124426884cd0ee11b0e04e849d09ae123412084d10dc61b0c27286c48dc7123424884cc8a0b14142d145eb90b6067442f457b8ada15562eb8554816302c437e8a568203053c1ff40b189a2134c05889bf09d61c32058c4d10af61b8c2bd84d109a608842f5810102d20ad405882690df6278c35846fb816213441428a468163218c26b848d093a134c46086fb016209023b9c20109ae123424e8a3d0d0e108c1208017002228340c0425b84b62242080c4d7091a12743b9824309a60ad443180b1815a02c408047738af6123424c84d109a60ad4358888b02e610943b146fb891a1244268826904ea09b426686c28bd715ec26887728af7123424c84d109a60ad437d88c114a60884147857b0bd6159c2788a5f050a13ac362823502d205cc21287e294bf134427587f694a7134452946fb891a1244268826904fa09c426686fa94bb218c4fa884c94b7087c11b4a51843e0a3a37ec4d109a61bf452889be94af13442698a5694b311d43964a578dfa1c3252ac85b10c6127424884d109a62104133824d0da61bf626886fd054a0aac3b946fd89a21bf415386e294a713ac37e4a5185521b4a527c21f0469293626884d303aa292e00b8686949302440814a4789ca1dc2522c77309e21fda521c4d3012204740804a4184420aac14745278a4e179c284486590ba113c4324a3f90b6066c430417f82fe2002441c1a9110528f60488686906720040db886c902f20cc51e8817020e206a51ec10d021220c2419c83310ae042c40e4a3b90f204c44274a39843e278a51bc0bf0116021c4184a3580fe21ea40fc5e50aad07760ee881f104528ce1ae8359140e2352517c4d113a222a24f9c07b00ea1fea442c193033a20120eec1dd03b6221234ac54b0a171784285425b89a627cc1058a2f144e06bc268884504b604c409b887110b61a1c211820700322834410847f1136223c19d81db08ea22642278694945f015c103888e944f01fc517887084b7082c4228a27008e06bc51984d304b528ce1ac889a9463011c0378503018d28be03d8a2d81c2201a513c0850116289a515c08300dd278e11a89e3051d28a62f5857a944f1a1c42d4a2580fe01ec4014a2381c22022510c131026e215a40fc1d9103d287e2f38512943b282446f45d9941220aa2e3c4890bb2171a50dc03b00d1148e2918a029433179c2ac4a178a3217942884a03806201a2291c4d709aa0354501450580de14142914a158a3a01ba264c4d30991284e2118874942327444324217842e0d6440849f18a0601ba41fc5e10a61159626887770ede118c3b445038a62178428e4217907e204403784750a42085c281856493df21840d9880093d7015402b885c907f020c03d88108d2f217c09b884889fb048434644f98bca14ba131c06f0d2e141a12dc06f0a3a13f42988263056906be12d84f9107e231c44681af11d920fe2698253056913e612d888d1142066447644c9848a0ad2131c245017d096e131810513fa21bc508825b03de22fc10588a1033a066c40a88c701c2037c4408107107d098e508825b03de22fc131881513d606740d984c91141108e08d89fc84c7134c15a842311020384105849d0922035413144239422096c0f788bf13de01fc10588a1009227ac122819b118e095442a88e7084602fc29784f90a8e052c1f683f113e1284612d8a0f8402283626b820703ed282e1aa88e294130e7c1f54a0789a22742500c4f905c3151c0a5425b85c227ac500825b1142231c0cd8201117d28160a4806f0d2e151a501c0d1024d280617089eb093a12444ffc20b04c527f626980fe93f7067445042e1840e22c41708201117e076444681db105a00ec034820b114227ec01d8181002e1a1c4fe819d01be20524fec4d709aa049c070819d102927ee13f89ea93f315244fbc5e70a4d0b8626982b505c2082c10088a1117e066c0c988c7111a09fc0c145d98bd61762211c0850116108a4fac4d313d906260a783e68307060c009818893e7095415a49ef89a604bc09889ee93e30f9c47449ef90aa21bc4f6c09702051a5e2f285188d1b00e4034468989a20d6c342c9d111b90b8626982e1056900de01b80508993094c46342e18922123447384c905c2132c47686850632238a211c68710dd0b8626884990922123421184cb05d20b8434b868d0d120ce419388dc8d0f134c08144c98992134424c8491091a109421188ed086a010c4e882cb11ba0c14471847b05d2080403688bf105a11e41a086868993239c12988c7099223b24f5c4d3056927a625582e7079a0e3a4f1c9e30af5279e06582628ad317a42b4468f842a1a3a2b9c5eb0ae527962558379079e02cc1c849e38bd6159a1c3c373070d278610e818b049d17762ee84888b6716cc2f5853e93bf0f0c14785b90b8616024eec5eb0b65276e25384ca93b315042b5c5e30ad5275e00b80190835273e254842282bb05740ad89ce93ab0a4c10389ce93a70b4c19a49d185a60cea14ac4d305360a524e7c4d3052927361cf83e293970c1426083029393174c299415f82ba057c25249c789a20cea4e2c47b0406120a4e1c3c906a116f62f285bc93830f241a946818d020a6c38844cf894e133a4dfc4d109a61cc24dec0ad02ee00720bfc80f077e204a0bdc17f02f600724ddc3d1054213721bec3d109b90dee1bd837d0039) (q (ReplayFast.packedGroup 6 0x8344714a398546127424884d109a62824133863a9067199409c82b100aa0114037851d0bc214c451c8731141220cc4274a3980aa04e4022806f0a3a178429882b11442083451c4a2187d60e5c0228831144128e615883eb072e015409c804500de14742f08531146e227c51082031179214650e8850917b06740d288bc9443282442a489f8272015444f48e1834a2382002c045000919965038a210cca0d641ae88d48ccb04e41588055008a01bc28e85e10a6219941028a091066211a332c2b1142e07f4158813900aa0114037851d0bc214c43328a37808a2824422883390660faa332c04500de14742f0853105460fac1cb8a09033a03160228665018a212250bc0550272223c5048a17108d28861588a0f11ba282c4588205114204e402a8a0910aa285e1f5808b049a0e5c51847459162081445081970e89283e1068203041227be447819d1145278e1f58397027201545048209111e211c44fc08b049a28c2158c4d113a20ac444f807d11bd227e15888d9113e233c4f1820b1139278e158820113c5227e44f82b111d227bc1028731115d27be44f82b111d20d7402a8139008a01bc28d85e70ab222744f788af089e0a2c0ab81c693df0ac444e81fd13c7067445d48d380f601f4465820111711ca60d788d2856313444e882b08b0f008403242b1913e0efc1af813b00aa011446a807d00de147c2e9858713c622a415888c90416080444642b1877e235446e84d30516138415881ff0e510ac61df82b111b9278e10281fd11191ca623f88b708ea1cca159c8d509aa134c1fe887907e61ca2158c28b0276138415983bf11320ac4126824710f221a406b88c2913f227c101820d1176067444e49bf80f601c4412489f841a080c1df84d113a2223645b888b833a2262444c0030099221e10288aa800b00140264817909a213c40b833090df147c2e985bf114e21cc45788b109c20f741f988aa8e630a2c26884d30e6121a642983bf109d219e47483bf0d09219642a835d109d1a16268868490c3134446789d1077e232242cca2f077e22ba42bc04b106b21944374331889e0cc2419c3971063022c060481b8a16167a398c44f09be1cc240bc28b0016003407b832b038d1bf626886fc9003146403742bf93a20d5446c41e783ce065c42c42b189c20a2c15f82b08bd3113c39045db8bd2176c24446b189a61ac415282a90e4d1dce26986df0eb60aac38342af85160aba3a7c891036e227a3a2c8b103ce223237ec9d111b11b8e01080231042290c41a46c5914e092445246c391920924461468993a223221afc35f0d111ac626986f7054e1b3a34cc1a511a119f61ad806e8ccb22d412688488c771bf4386462b8c5621ba0f3c15b03cd18ae14588b08b2317842c84557942e01ba140c51b00dd095e451828b1169079e26884d303ce0752129c50b0a29077604580be81c713bc3c7404b81c602c406981dd009627d426b849d0922108c507863a8097139402540e383ba139412980e301a627d4058849d0922095c1308889040206cc443425783ba155c058425383ba034c05884d7091a127426884d304a6292c0c0862b009603fc08c82410502095a315c4e503b9094e26980110205077606980b109ae123424e84d109a6094c07f811903ba1b14120828114890776069825308461344269873101c627d4058849d092208cc0ee86990c5619943b982608ccb135c24e849104d228e4151863b84ce08140ff81f683bb1a1c0088017084627d424e849103ae29340c081dd110e08040ff826681c7034c26b848d093a1344269816901c6094c07f84230232090c31586c502da1a62071c4e502d2034c26b848d093a1344269804b01fe108c08c824301c605b4315869909d619f2315c4d70afb07ec0fe81f881c7134436284eb0d61012e12980b101a6012c07185578506134412bc4eb0ee1094e05880d30096038c14184d11489038e4fa8a3d01c508f62f4857c828b20fc2a540d3847a217c0a2883101a6037406d89ee81a708f442f8145106202c426888570aae034c40080df01a2218442082c104ae1d3a069c0b1028a20c411e855710ae217c26881b3033a218442d80d304a62104431825705761d3a2abc85f1066032c42f849d0922037c51f820b04c108f60a2883101621274248823d01be0344100826084ab135412a423d847a200224dc5a30b12145a11ec869093608f4436425790d213541cb839910d609561ff83e4847b01140a28831016209140dc81b1034a218442c885b047a00fc0ac82570302210406e81d703de079c5108857103621744f580790042013428385e50a5e155c05f8009038505160588245013a1b0c0a280d701c221044008869008e008c12a8863027a28dc29785e50a0e126c026807d10cd126e18d886684ab094c10085ea828b051442f84d709aa027409386c301620a0c12a88170df6216424d81ff0d86216c52a819701b2200224dc1450402217a12ac4d10c9213c4332414589ae135404e812710ae02c4361827f04d2134426981450c56192431d82bb1472218c0c9825310b5051642b807f09ae135404e812701621b0c13f8245091a134424d881707221b8c15d8215028e0514431825304aa216c42080e5009228dc018852f00a201ac2f2830b067a219c2cd836e8dc71d1435846c390c21b0c13b827b0dc51d1605187448df7) (ReplayFast.packedGroup 6 0x27d402280f7109e20ec454802300ae062451f806e8313011428c851d0bca17842838531031103de1b180c5040a0d8426981030122021400c80c300f627d4002804b06ca011402c80f703da01ba07bc0050096081412d80450a3214742f285e10a0e14c407b844f106e008c0c4c04d01820c2c0a0c397060503de0db88ec818b030c00280f713ea27f40a0813d026603140c488428283030c4468363018603dc0df814103db0d745054141949a075c02c84d3020602144fe810500f627d4022806f0a3214742f285e10a2214c40a0819d0dc6018441081ed110505060228849028222420dfc2c5037d119609e80c5141221021eec2bb0291096e12d885486cb22dc451844f117d0d8e10680c30e9e079e06188bc81ef00142f5407b80f201ec50989be8187001402584d10406030c39480f7089e1a2207bc0c303fa229a061c1ff09a2274410180050096011424e849109a6079c4fa810304ce02140fe80f707d60e5c0df8363089e22644278157049a030c29985d30aa2063421688da86c727d44548847027a0b120dfc8a1034a23b207bc1fd09a6040c04289f5000a012c02280c501ee0b1451786fd1132213c0ab84e1049a1b6405f81bf0a6619bc2e982190aa21bfc22e818c858b134c081808513ea0014025804500b20d74227888f108e093405f85330ba6147c037807900e221cc211882281ef001406284d3020602144fa8045116223a4162805706be14cc2e9851f01ee01ba0f3c00510b6079c1b040f780f201c407b4361800a215a162c04510aa050445042b1827a2154427825b889e211a0a0c24d017d03de44084231059031609e814110a627d44354005800a01ec03e88b904020ac4002807b00fa031426884d31172232c4718a3905161c8422780f6818b001403e807b040622e2002c0c5058a001445c820d04b50afe3588772818b031400284d111c60d7407bc9d111a9031616280c5057e222410580f6857f001446582bf1062001416282b10516134c39384d10e4211fc3a288e2857f001444380c5000a096e0ce889a818b001416288b8800b0ac424e849109a2134c002835906aa0afc3428833041e274450488c91132283c133884f051609343674005858a2224002820b018a03de0d9819d04b62252062c2c5000a082c4284005858a222423f82b100aa0114269800506ca08141b1813900de14742f0853101ee11d4062872306c20a2c23283ea81ef22241b2820500aa011415882c508fe00141b1813900de146c2f385590a7603bc07b43658bd20014456888900aa0114037851d0bc214c400282c508fe0ac41b280c5033a28dc44e4365911227ec002436389a21ca4453847513a2205a07bc8b10c5603da062c47509c21f32002c2c5111211fc1588055008a134445a88bf0f8e04e44e88205116e01bc448851d0bc214c406288bb09c21f2c00240c587d60e7c1cb80c4800b04e402a804500de14842e085d50a3e174c2df851b0bce166428c85e50a0e0ac427083dd08d60d941b1800506591f2e3e5845d0f9922261078831841a20c42f4c139026e17a2418c889106222b60ce889690630b142418055008a2224037851b0bce156429d8831051603da418c889041220c2444c2c5041a214645e88908d3311d434c4831833a223a40bc8c9089e1f2207bc2b100aa134c07b87230012084c0e047c789a2134c12b88bf0e421c9c3a2c45f0e451a6626887cd0f92118c3e342c583fe0b1234bc4d30516138439345e986621326504884c88cb0e5c022839f1062211a1b0c4d109a622bc47489d1051617a446c4331827204ec46742c584020b14470889a858b0d8419882c500aa01141f5839714390f862f3859886630cc41b0c35906aa080c342433182720b141588055008a13441f58397040601bc28d851d0bce178429d85590b3214c45108a3713a2282444f881703fa285a162c2bf058a1a6444b42bf89a20d5c15f42c5840613444e8805502720114037851b0bce166415884d308ca0c6c162836105161c9c19888e686c3147c2e985bf0a36179c2cc8139056201541b08744858b0c2c02a8139008a01bc28f85d30b7e146c2f3853b05620b14005830301ee0e5c14583e10e89119628d85e70a7614642f2850702720ac402a804508ca0a2c44480f686630cc426444658a3e174c2df813905621d1423284e107ba0fbc0fe88ac8993138446c436188ca13841ee8361065a07f4517446583fa22ba1f0c8e509c20f82158c46511a60ac410584c885630ac434b889b033a22e234bc2010993119446582b188ca0ac4106872906b2082c52242b185620fac1cb846510a21ca41ac8a45040228242648697026e0674422469786b20154022806f0a3a1784298819d146d132602a80ef0d2e212404584c91461291615883eb072e119402a8045143b2824426808b026e140e037850301812146101820f08ca225c0ce88b488cb0ac4232807b00fa22e451c828b03fe281c15183d3093a124426884d311aa2874428889b04ce093410186d3089e238a51cc1fd115520ce1ac820d0d09119650384648ccb0c441b344658cca0a2c09c82b100aa011441983eb072e28e4504884f0116030429985d30aba119451fc20d11ba0d6446a4465909e0a8c24e849109a622641338157049a071c36c8465033a237410188b694730ac4332883305160d741aa83291472))) (q (q (ReplayFast.packedGroup 6 0x14742f0853101aa0384427807b03b9055e063801f01ea11fc24e8491042e05fc0ab825f057a095c23a81d51135095e26982478e1e1ddc15586e483ab295c23a845f118a091c374415781ea001451680550272007c06380f508fe085c0ab817f03aa0384002849d0922134c408847501ae099c3ff824d0daa0a9c37f417f893a124444882b104be22cc12382b902fd031606282a70ddd055e00f80c701ea085c24e849102ae095c12f82b3058a223a159c4d109a60a2c15942c5858a229212bc47f06be085e45f88a104ae066c46341d581c2001426884d3100e012410b81d703aa056c442435f81c20cae00284d109a62024408828b089e2962162c2b7048e05fa158c00501c2202a12bc00501c220520c6c4d109a60d9412b863a825313442698707031a1c3207ac01f018e04e402a80f5113222dc46e887900920aec03f82b111b20f9c094854d0ba6147c519806e856321e446e813900aa134c1af84e100de1d6c389851901e217942a38148855f117c23f870e81eb007c26a82af037e03d20bfc4df0dd104a61f6814c81eb007c06381290932124421a80f48253001440a880302fe204c15d84e10eb503d626a847f07fa03d4440887f10f60efc34c40f588fe0aec09480f50aca11d446f412991c604a447442af800a135440580f5037e22ea07ac49d092203d20abc8a30e6222fa063c209003e001424e849109a6031c40788b711520a2c0ab80e104be230c03d81e7856e1b2a0e0c08306ae01ba0abc8a9051622dc26a8879057606fc26987070e26135446c83d707f61c22093c005144503d61df82b1057e036413340c7803e123424e849109a6031c07a888f11220a2c09380e104be133444a82b70d9609d4388412781ea223c145801f11221354269887105761c1c1df81bf113903d600f80c70272015402480f5024e0f9c16281e70516055c1b081d70656070407085590abe179c2e085210b0a0d8c46282b7048e0aba1b1c35514550d860a78a028657055c145813900aa123424e849109a6075c0e080e10ab2097c26688b30bce091c2c282af04fa1b5a0f3c8a31156020c0f342c587d60e5c1e984d709aa134426981f706a20b14145832b117220a40ed86770cea0c9c339432b86aa0cac4128083113e176440c432b86aa0a2c26980770682227c33981db01aa2122162c8a3104622ac03a81e786aa278a093c0490272049c0f3828b02ae0b1446f835500aa22ec041806f0a36179c29d85590382075c50184fd020a20f404480f283cf0b14457412789ae135426981f706a2049c145832b03ce22e446f81db077e19d2195c82b058b0efc07082b1893a124412f82be83cf134c1a086730e2a076c1df88ba824f127424884d3104622bc45583bf06821c543ca82ab01c2097c37540f5803e031c26a8127037e012409c8055035e0a2c0ab81e70a36179c29d85590382075c5018523020a03d4079808b10d1079e0ec88b910f6237c03f867c83b30d540378083010221d20d7c4d507fa228c43988af11560aec094c3bf07e61d52093c4d7003e13541a88129037e135c0fb84d509a60ff40d7828b024e0efc31c87150e3e1c1c33a805f028e20720d7c4d507fa228c4118873115e22ac1a082bb07e61cf2063c13900aa001440388111012202c024808306aa0a2c0ab806f0a36179c29d85590382075c0ed81d90ff6201401d80c709fa1ff40348089020a03ca063c28b09aa06fc063418d889e219a0c4c3bf0d2e0622093c4d3105621fc46f8109068218da063c4d507fa0014269817f1026204440183f30e3d031626884d30da61b3c19386cc80cb037c093401f83fa007a02ec55700c9007e00f85e908ca218a00fc9eb000a135424e8491018a099c10180d3035e007c40688c9112e1ca4426844f00ba092c46080e1037e21840f3405d8116055c02484d10de621841f58397018e14cc2e98551031a10b4468401f893a124413384d109a60a2c00f8899109e237402481570116093436c86d309c2118c46c818d07d6154c1cb85c10a6a031a00fc49d0922099c00f82b1049a1cc442a401f8516134426986010d9e1b4c19483bf04b6113c195808b114223a40ab83eb072e227c06385330a62174c2f084ff0aba14f400781c101e6007c02e81d7020a01a441642b3889e18ea158c731114106be10180d3093a12440628267114e22a44478847116209341ae81af07d60e5c44f83e7000a202426a88ab07fe01dc411803105620d3c1908050856300c40a7806a835f22bc42c84e10ded03de422824710950316062820301a603dc06a80c50406034c50481af11922184394844f03cf233c43b84d509a20ff446583f30f8106be50480d30516079c39881af0df9079e5048867031323a426a8188837f0ffc1f3418987fa062447140d3906a034a0d7c4e105650626269828b0d2e1c7c1f9888081ef001426884d3101a203c40a828b089e1c84504817e818b001440480d51152080c458835d111e012442e89eb10e6031450488b106ba22bc1df886e818b01bc04088aa80f7226412388c28097174c2954005940e01ec10580050096031403d8207041e0d940d789ef089e222a062c20100f7134403d8689000a01ec02581e7112e030e10288a7089e0834394407b89a22744002804b06c60314102836113ea0ac41b180c5040a0d8426981030122021400c80c300f6) (ReplayFast.packedGroup 6 0xc12161c2cb05ed048e091812509b90b0616882cf094909962b9856684bb097424b8264816b02d44de42bf80fa199215ec4d313a90ae60298586809b011402640f380aa03ca0e1c05703850ace02c832e8183011c06042b180b20cb2031c05300c5071e02b81c6838b015c0e24061894e0182157c5e30bb90ab62f18576838317840e042978bc2173a149c5e10b590a462f0852884cf1794400425f8bca165a12dc58b0b05095e2c5857084ab162c2a2424d8b8616e2125c5c30b4909262e185428487175c2e842418bae173211fc5d70b91085e2c485b083e316242d141ed8b1216520eac5c103a9079e2e085d483c7174c2d741dd8bce163a0ecc5df091107562e28408801f140400741c189f6003a0dfc4a9084906be2688456831b134c149418989560e420bfc4d108b1055e2548428829312a4213413d89560e52094c4ab0725049e255838e81ef12b412040ef895a08fa069c4a70999031e2698296818b134c148405d864a0172061c4bb13b502fe1698302800b001440740b183e2137203dc417003901d60f1806f8ada01962eb856080c312f4265405d8402007a024c5e50a71007e0328049003e22dc46181b511b5007e00f80ef093a12444fa804904c202c402e80c300ba225c024805d118201940cd88b480bb007c4fa80650092018421189fd023203bc24e849104c202c415f8329064e01ec102805d00de034c10682490d8a113c463405d89ae08140fb805909a6212c424882f1032211c15b802900ea076c05f86830ce20ab402e407b803e03bc24e849113ea012413080b100c2108c26a80c706a2034a030c01f00921a1c4fa806080df13541a840618122039a024c065003e001402480e1101e203402c89fd0232041421189f5000a202c3ff89f30ff61ff4023813d005201bc03085130bce146c1b1881080df00140eb81db149a2022024c049119a007c0778a5d10ee019445a88c90262011c09389fc8093019400f80050092203c45b887901be01fc15d88d713ea213c41d8087008e21e451d89fd020a05242a585e10a6203041cb839904aa2362024c0650092007c03780df003e0194062813d008e134c0818085025201ec0ab80f70181055e43e83970732095443f4129841a07b203dc01f13fa0414062813d008e016403d807f0576281203dc01f008e019410280ef107208341b280b1048a01ec07bc5330ba6147c07b40c580b2019400f89f51086212415d80bf018a083443240bf840a1344305820d04b501be4fa8005101628943ff8803027a0aec51e87fd010e00144fa87ff008e01644fe81050292152c2a685e10ba614c428f80c100de0e5c1ad83eb10250126032801f13ea03bc05f8a5d119222d44fe88cd10ee04c40248127820a232c03f805906c60fd45008518817f007c4fa804900ca001405f880f113222dc51d8879109e037c126807f057620ec03d852f11ae17942a3814d07ea235205fc01f00ca27d424e849104ce0afc07780b1065227d40248059018a04f407b89f50092134c4fe8103020a021405f40f780b207640378a35117102fe09e85190a3a17942f085470a6202fc126889110e2289c1ee40c593ea210c424813300fe0aec03785190bca151c0a4810513f901ee04380be80cb07fc0fe801f00ca27d424e849104ce001403d880d112e038446081a311a101ee2698103010a108c07780b113ea03140638203009213541a8807b1152237442788d5104e015c09e80bf06b201dc4f840d381a60afa063c0c701ed031607082bf000a1354403880f0ffe09341938351018903d627a814c80cb07f400f89f5093a1244133820300ca049c23d89f509ae03d410d412788f6134c524812880f70afc12d8327024e0312032c06501be135c246849d092201ec03280df08f604a626b84d5043607bc09689fc824f0934447844f114103d60fc8a4301cd034e19380c4818f09241268894818b031436d407b8486132c1434049808e0124422406581de02c4002880f0406205422781fd1011007e00f820500ca0834069406580f6007c0ff8205114e2324032820d0e52113c39488c1116a123424884d108fa232c26684750ede09f43f9406580f6055c032407b80f60a2c0638065003e081424e849109a603d407080d504c208340c681290566049c427412989a6231c42a82b704921b2a093c8c30d86079a07ac0c7003e081410680051016203c40a847f065501ee0328005003e081440480c71146135c246849d0922049c45282b701aa211c13080db0d8a133412086e704f61a7a032c07b1192007c10288a7018e0834394844f10ee22d4002880d09ae135426884d308fe232c23a876f0e5a1f2416080f111820194331407b818e007c10284d109a601ec45b887911520aec14587130e1a083415788dc80f7007c063820500f603d40d78189051622ec43f82bb0251031e0ff801e80f7083400fc07b003e217c42d819f10d901ee00f800500aa01ec40688c9112e22d402480c7037e232c0e0836302ae14740bf88c0838304dc26441bf916a225c0ab88c1119e0cc4002880d0092015446581c10a3a05fe2f0853101aa2134045824b017d055e00280e11019031e03d801f1192031c07ac4d5037d031e43b88b5119e0efc26a88cb07fa0fcc161875480f7015400f80050272031c07a8157101e226445b88dd11aa01241ac808300de)) (q (ReplayFast.packedGroup 6 0x13222eec38505b5176620681ae886f05cc21b43fb85360fea2d2c409039e169207bc29f044609fc07b454587920ffa243c3cd090d0a6614d8544844b0a6411245d78622009c02644ff80aa13fa26ec29f09b9174e2e986e904de1ada139c2730d5e09bc36f427384f209cc350409b892a125c04d45d58e021de413586c88ba709cc13c86a484c312842498260837f10440bc81be8b47168c3bc418d803a03e40c6427b89a60a7413d417182e2293a236c46d035d160e26085828b6f16dc18145d183fa080c0d7425180560942112c22501ed173e04380c08b9b113c0e145c9938e007a076c11b023a03b22d1c735054a1c020dac1b50b910cae19585a28b8f05b40dd4229837e12840774227844e08a400e422b84561732195c5c706551736116801c8b97267448a819d1329172638882ab0dcd171e0d48193120517164888999033a263a1bfc4c306fe08b425245c38986279a27ec0cb04b90cae4be832b121506e638282ab0db906d615482a70dad068e27e81b9036a068c48040958126025425245c189a2137213ac27512fa069448545bf8dfe0a943994275833e06dc481427184ea09c21bec37d081a073c4e9817e87470a84268827a84e30e8c35182710d6909ee1e584dc84eb09ec13a45b98b7213ac273867e8b731a6c27a86828b6f130421a45b387960ffa2d8c4eb0d910c1e16583068b4723ec4b4819d12d915763c884eb0e7104061e581008a3f147c27584f50f99147e3ad84e70ead126e2e3855c890f0b9c1a743c3890e0f0a229c75904d61bd2157c21d096a0aba1d9c49b06cd07560ea8388876305cc33643ad87ae0f643d943ab8a3e114a16ac17504ad060616a83088087273c021818084fb08740b685a284eb09d413e869e874709b42d8423187460eb41d98230874f08bc06243a387560e9c1d143ab8f421e9c1d5877c874f0e941d8878287471e341d187b684631e8c1d3877e831b0634117c22f046200722d8c2770dcd16be05389f9029516b625484dc8b4f0de4093437d89520df219cc15f03010b06269801d045e0b02166c2cd0671169625080c48b4709b411a437d89a60df22ccc79309d21e32214c269099d0bbe0ab81bf05de10a212bc21d046908e612b82388b2f00ec0354595939e0612132c24f04ca14622c7c3a50cb113de27b84e90c21109626984248b17006419d45898b1213bc27884e50ec116262c484eb09ee1f522c4c77909d21d7a22cc58909e211622c4c6c909d61ad22c3c09701f90ece1d483b30ef5161600e82310b070dfc2524577894e13ea066c0cd01d515c627584f10e69157e2af874b09ce1d1a2afc4eb09ea1eba279c4f309ea13dc2af44f389e613a4273875c89e71ddc27987608acb0bbc0be81488ac3158427384f50d6d158636384eb0d65157e3e984eb0eb908ee4ec823a875b0eb41d783a10f09116627286b6886f10dc22c4145826a0512054c02d015114e60398538894701e40a5432b8342128a128c077065505860b0825085630d54158453b805214ea299c3d10a65157621b846a8ab3015426880591421155e0188050830f00ec0c3455389ce13d4308450382e6140a054c38501510946128819082b305640c840cd819a03b22a8c03f017510561e3818885831294160841500390ac6163833f056115362a6861d02e618822a6c16d02de18a22a2c1cf03e5150e08d806a8a7b046c07e4539805214e229dc10d00e6018a29cc10d06610cb6014807306590dae282836a80bb03741ff400580ba001229ac40b037d14a62948906865b0434196453380ce0d4a27fc13709fd14c60b98a4e865b018c19680a6897f12fc14180d288b31164235452f843a05cc201846b0972171a295c1dd05b514a60c9890e8a4f075452d44a3833a065c4b64167893e128c0b3452386921486166833486fb0a741be451f848616da28ec5b30225072e20681cb035d107e4bc8987089e2642202c405083e116622c85ca86a30f441a8451b847e15b228cc21d046d144e1e384308a230c9c22945038882107a0eac2570b4d003e0ea800e857308f42ba42538042013412982b88a0312f40694165807a01b20b1c16302ca129227fc08b091907ae0f5806c89fb13f448781a1130113f60da819b0366241a240c48109f713b427d84e709d61dd227dc7f909ea1de2276c4ed09ca13c43bb44e1877e0ac2266c19d12ad0bde01682f6899701f418d804c89930c541c2804d0a4e029a246c0470a05122614280f688fb0f1c1ff446b8806107a17dc3c7024d03ee04880fa85e30bc400a82fa88cb276c24981be88b3095c11a445789860982219c379025110c61bc8188852b073c14a442988220072213c411081e0072212c29b09b9108e0518114882f28a429f4409839e06ba1fec40d037d0fee0e780c4872b0154029814702250e4e1b983c486bb01641ae8266872300f4035412d879604b21c7c03100d50d96165839f060501ee20c807a85af00640498095061210c421984a485ab0b5c16a84a486c70d5c133413984a6018a079c35904cd01261458049103e03cc00481c681e70a2c09c80f286c30de44f440cd811e03321afc42b06090cc60a58063143e1522197c40d02fd0cb61488514843f087c146432b868a018a194c3f5029505161f883990296051406042e184ce0b8217bc385014d0b461658308859f0f3426e42c58596) (ReplayFast.packedGroup 6 0x3e0eb829f0542013c26d83ff028606d4280826905360ad407f83d307da0e5c05083c30c8617cc31786270be219040f48373096a027c052800f051a067406583c10b6a15ac1568a4f0c0205a40b986470a6a19120cec4b505420a6c28b85ed09ce138c332845b0339032e19281bd080211440bf8648801f12d42bf858104b615ac15682af049a17bc52786010782138c0b581730592113400740a1819606e43a186ad076e07a407881e301422574479850d0995032e0fa869f0dbe028c06541f584420aac0f48383014618ac35741e99262250449688ef0bc60c6c31b8536836b1a0432686b50eb21d2437380f10d12105c52041118d961464353403f89b60ffc0a1829b07a60a8414f81d7050600fc134811109ca063e32787130d6e1d6c33e80ca82231a0432686b50eb2113c065c0f1022100fe26d803f07fd013e14d81d7036a0a0c06582790542136c1ff81b50506032c14f822d009e09a413984e5031d067610c847e831f19b435a8759089e0e1a065c1b50506032c0f482090901032e0da828304c20a6c150804f0196063c10c84fa831f136c1ff80e101fe063c10781f5045609741458909033a25ea12ec4cd11e908ae4ac828b132d07d64cd8913033a264a0c7c2830901032e10681ff0901013e26d83ff036a08b401fc1f5019603a401f801505fa014201fc0cb045600fc0278031060a063c12e82010ce108b6065829d0a260bec06e822c84c306d406584db07fe09bc06e81f5053a0bec116c2cb045708ac1f041f581ba0a8414f82610402081c10585c3045a0efc2a881f484c3037406582a1053e136426b826109fa0dfc10283bf0aa207fc0fa426f836a0a0c14d84db07fe0a8407f829f0a2609bc2a0852709ca1aa4051871a84df032c1cb8933125e251c02a81370bc620fc13782011276083c04184ff06b2252a137c0cb125e011c4a1826f11e2038449f84fd056e07fc49d426f80fa11544a58949040606dc49d41b585360a8414f81d7036a018413745418d5618fc051871c84df0ad426d83ff07f20f4c07f826f0ae209e634084e50e2509be1378279054a13c44af853f89d61a1a13cc26f028609e437b86a50c6603c44af895b0222037405185130c7109e627282a70c621bd4078895e84df09bc37484e50dcd09be13780dd0a2609cc15584e5089e250a139c75b0d6e1d2c33e838684df256c4d083c3055603c43ad41b585420a7c14d81d704d2140413981b50a7e03c413c862f0c4e09bc326427984f213c4135862c84f3189413c86308a7f14fc2a0869d04f21b5a2a0c4f104d61aa229fc6cb0d4e09bc34041b585360ad415080ff12be0a7c13485010369130e41f85e28787168c1e1864e87c3130c4ff83e0836b174c27281b487870aac31742fb86f20bea088c1110a8214fc2b589dd078608da293c4e50c790e1e29383868ce3081c0fa45a3854e0a94319459d8b3a168a332c70f0dca1d5c338864a816f02bc05b801c829704bc0a545e9804e1992010c0710041179608c85c8853b0de42f2418d853a06321ecc7810f160f643c44453830606140ad85e884e709cc22986bc8d33279407e414b80e6052a2f1c1370bc516de2db83048d2f12e430042ed816e0bb4094468981460442343c7cf01e219a22eac5d50fda118c3f945d588be11843f445d38ba61752342c7f10ff211743fb467d8e96028c327467785d2273a33ac3cd024d19ce07780d3892e034a338c0f1051d19be1bc8431024e010416582f48a2f08842ed406380560b6c28b80628cdb1d24141c2830a01076620184b703b119ae17481568ccb0c54331c5df0d2a175a32cc32913f20bda264c089099113861ad84e08b93024407e44ad807201aa113c4ad044e1724252446d93a2104c236403f807e00d4074463b87aa1efa11ac7c3075a1f32037c1df00de08d226ec4ad09b90d8e040836287bf0fcc1ef445586b2285221ac33d13a5104e2098455086904b614e812c8c6f085c1dd4629810611e41b645c5864200da2d1c6f90ece0a94395459d8b3a1b84155870a8b3b0aa415386d088af06d42d1444f8e92193405186b487c308ac22b43ab86ea0eaa090c121077d094e0388252877f00e405d42b3867e0efc227859d07c20aca294c04101750efe19f83be84eb01f418d836d103601320d1c1a304ea17120ccc529033218a431b8529033218a447c46398de21c74152874a833314a40d581b10332240231bc19f11ed18ae07889de868f0d1c2904511880e14421d5c32707560f02314c1a5036e06c44b3414b8212052a310c06b03f118760ff84348c171afc0b7866a8baf01e4026453b943e14ea277c3b509de0ee22e3c07d0bad15ee2bd85c6880b05cc136821d080918060c58221049d17ae25481228a5317ac29488fe8bd717ac0ce819712e117ae4b581a9130116be04381310b5d17a626d81f68bcf00c403645e58a260f1c0208126851b0aac110828c88db104c236413d879a04f2221c5e5087a110c22287d8867300d419c45e58bca1f9421d87da8bcb10e422087ec804b009402645e381160302010c02100990a3e110828e8b9f050c23e451783da145a2cac0350b290ca6040832886ef0b4c18441c1907e07041bb85ce8a33028c28c43bf86aa0da212cc0b9025106061df895482c305841848181003609640c845e1827e0e642e745df87e204d425144c98046)))) (q (q (ReplayFast.packedGroup 6 0x50c0a083b50b52078c27c850d0bc60084012823b021d03ee15b82cb071a0e2c4c48181120601f44c58167017e253c0288893112a0fd41f78961131a0c1418189cb072e03ec4aa85e313921434012896903620aaa07dc0410232024416080fa856f060448189891316059c05f894f00a20e044c285c70a0e13e414983f5046a25841cb82e68527171c28781f10a1a078c1da81ab072e0e0a0c0c16700650146186831b130a240c0208050817f262c4c480bf0636034448140bf931626240b389cd131a0fbc05980d10302240c14980be8303261c4c687890b0e0602149c98b13120c6c1c08397073e26341f783b5019e16a414989610b7a152c09a82b709d60b8a173c5e304d317944aa423587de0f8c4c641678616262c4c483810166059c1b08501095a248c11a81e30a1a0084481832101b625841fa8376846b0e5c2774167899e02cc4c7898b13120b9c4c2832301b625841fa826905fe02dc1bb83cd13d212541a789d108da104c1a983e502ce1bec4c6823512f90dde1c789d304ba0a2c3cc426986ee261c243833f04d21e62173c0b3131e262417383910642248c1858903004214340f1898b07020f8c4c683ef098e0ef21c1c0bf130d0dfe2e3833f058e14ac28443518bc62552195c3590633080c4c84063868a018a172c34507660942129c355130d07e6290898683b70d6418c41a787de262a0bcc0cf129d0006022859f0b36142c15e8001009904ae19e834113a6261a081c25303b608244bc40f98306086c4b8406787a20a8425485c100ce0f44150853306a20b940d3812b03f205e407c8102834f14cc17280ab034d07de2e881f685c301e4170431988e60da2189c54b107e0c3e2f182cf872e0f92152c28b02e6182a138c3130aba139c39d4239881a159414d81cf08120c3c10783a68447062c135827d042215ea0dbc43b0426062c2bd827c835b0a9439b417d835a1d94109867a82f305f40bc801c834b066c138419f84460c620cac5cb032a06dc0d2897e832b24340cf8904813f0654195405d813e01720d8c39d0736057a0d5c355067e0afa0d4c1ab12e626740d48914835706ac48681b112dd06fe0df82390ea106ae0d581b711f90a3e0c58622837f085416741ad84221a3a0d3c1bf003a05f41474149882205e40a441a188c21f8a0cdc9c506fd06560ca81a1033623da0cac1a7032a06b4480437f897e13ea093c167024d058e0b186208207162c081418d831a074c1d3437b895a15f20f2c3db07550236023808c807300e40f242b3858e0aca105c20b033108861bc822086e7136c1ff41d58146075428c4363938a13ea193c717064e1c921a6c0e107fd0cbe3cd87c5064e1f8218fc7410ee20c9c3ac41ef807607ba18cc65d0cae0e8432d42a989ea1f9a153c2a705521b5218bc76b09d61fc2189c4f509d61e42156c45d055908d623c8234861f0ccc19742ef861e0bbc18f83130632245a187c2ef061e0c54186891e861f246c18d89ac85df0bbc18b830f0622248218bc91d062e26d200fc2cd003e165c506419792e626540cb891485f701ec0d742ef935e26ac18e891881c7038c2cc41b3862226220d0c1b3035a06844b3427784ee0f6408b878e85c701e40a6423585c61ed43e983db04690b8e1d6863b046907060e0817b051d0b3e108868a8473084c33c41f9847207f40fc41b9810216ba041c08303710ade1ab82b6851f0bbc0e0c40f051d023604681c085670d5415942c989a6161215ec13506c50ade09a83de8447088c1d783a90ca507be0f7806c855f036c1ff42ad88be1f720fbc1f703e50aae05b8430854b13ac3c3429d854216b2147c2e5139d0a2e4e284ec8507111421e87d1075e1ea213fc37b016e1052134c43d0f2d088e2c7865483ef165c0fb41898956129426a818881ef07cc13481f681df037c19140b5853e088c07b827f016a03ba13cc29b0b49038e27280e284ef0f641eb83db0f0509ce1e484dc84df07dc0af826980760612130c51d0789097612e826106820cfc492426193460d14493425d9252269c1a189a483f30a840fc425b86e2096a04fc51b013d096e20184b7093507e603381f883cb0efc00e837b05c619d202fc05f03c9093621c852e84730a8403381fa8337066c47c403380660142116c69b04221dda062c29b018908ae155870e844302dc09441f58ea6139c3a841e9806a0614205859483b313ac3df41b986b211d41b641b582e608e40ec419d869a0e420c7c419039a06ba0b7c3990bc5027e2018173013d045e1eb83d50f0d044625582ce81bb05bc1d840cb856a08bc15e40a58baa1a1204fc4390841017613b8530801f01842c482a1053e003c030805d09e20274289845909d61ec4051866880bb027c007805d054a088403082a1053e02942d8826b046e159c514853f051d0296278800e80bb0a6c030805c813f003c04f806109d613c4380409f814a120c04f40a58432027e14184fa80bb15c4007c00f09b6017404f84fa8143033c1ff409f8432120a02ec51300ba1402027c76709ce1d92007c4db001e0fe201fc4c30a95003e1e982a1053e0a6c26d83ff028600fc007818f04d214042e9400f853600fc26d83ff02860f4c150829f03ae13940da850104d2037406b80e1001e18d435387070e0a044405183730ace15bc4ee824904960f0408b8389064a016c1a189c30e05) (q (ReplayFast.packedGroup 6 0xa6c1078201039603da006c9891316000c4918523130a0c340008937070a00b4014894f010e0bdc292852d103e07b44e989d1067a0b6c006802b01fe046c4b083f5037100ae225828903a2071c4bc40298006248c2c380ed0006248c2c3811f13da025c01882d3067607440c6820f05f5002e481807d0051000e0008937000600ac4b0400380b6240c4c580010006255400581050b0e03a2001c071000224dc08584c9000600dc4c2405b8b8a016c4c5898901aa253c03b898d13a627041f3407780ee0d5c1cc807e810b000449b802b821a002a014c98b130e000449b890313120c6c1f78029130a0e140154029931626241f7890306360d5c00089370046013428781f106ce0cf4290400b810a024c04289030016000449b89890052022a042c5c50015018e06a8960801726244c2800b061a262a005c989130a000449b898b04a214541488077070a0bdc00580628007000449b8029086a000a01bc30b006e024a03fc053000224dc043813f0919010603f83dc805f00bc2e28041005d014619e834105e600f4491404185960c0c4c4890300fa000449b802307da0c2c026898f0a1e07c4055803f86da18a401cc473063225f2019c5c7103606aa017c9851312262c0008937070a263c267828b138a11dc3d6402b86460a4a012c1070b0e2552000c001017200944c2802b129e023c4c48095005e034448180c101d6248c1ab83550d1a0efc4c68987019e0e7c16980b5019900be1e380a0805726240178903005602444aa8025130a224c44a80eb0b8e0d64283899109f20b5c1cb85e2805f00ac019809112aa009400c8017130a262c05c8893112a036c056896113120254040898f00720b5c1848991085607a423981db12d2167c017841d107e164414b82dd0bc60e9422440398056000405c80db12c202444aa83ed072e00fc0208922806700944c2898b061a2622015c025130a262c015830b062a00cc481402b80a2255409b803912c200944c280b900020fb44c4809501020104491802b02120cc2020c545095900e60128985017200044498895008226341fb8989012a036c48180c101d6248c1ac868d095a264413980b1041204840938038808301444aa898b00020fb41cc816f0a6e272410b850d076a0e0405980b90002225401089230d1a0104256405181721722013c0270bad010613983be807f00fc0a54025800200941e4838d09b6010405c82cb010a0be4294822902f602ea012c98b017200041f682cb010a00944818321017e03441c0894f0282262402883b50b5213e42e48350804b26240128923025603064c5831b0042143c0f8807100020fb41b383591322040c195897c804b262c05c89890182240c03e831b0232167c285802512d21bec0d140c1855e0002042c2cb017200041f68085011e02444a78955008e015409b80f3124612b44c4810f0282030429b81f1023200dc481411981722624256898b00020fb403e831b01c5043e1a4898706aa0c2c190890300fa141407140f3811e253c0488955026e015402382cb11262254087830b0642240c4c480710042141c27c85e3072e0b5c0798990821f023c4a7809112aa04dc042898b00020fb40a080c1107e27242a5850d0296258406d890300420c6c4c440fb9126225405840eb817200041f680950b8e206c15f40e3867a0d241298366817300042d9814f0001024e4c489030636262a045c003067a0d040fc4003804201c409c4001811626144c480930006033c4a78001064202ae19581a2800300044c682cf0006022c4c2898901260c84481807d09fe02e44aa400381162614049832101d600044e6898c8003262c4c4809306160fbc1ab8001020a000c4a780d1120601f405589610bbe152c2a7850b03e200840128367124625a419e81ef034502ae0bc8003800204144c4898b01260c2c09f839901f6240c05584f901c603044b080030cc503ee04589850642024a000c9891316024c0008961019e253c07180b301570e6418580ab131d038e27c816f04d102ae03e835707de166c2d4836d088a0eea000c08b130a024c0008143064203aa000c98901020d5c4c583ef01162614049830b01a2240c022800106ce0cf41c8892300a6008415e850680030204000408b93162624049830b015626341f7835701c62584045894f01a2240c2e385e90a1e04140f88095057d022e040835707de03ec4aa808b02de051429b810503e202541b340fb812203f4082811d05ca248a071c269015626344c58989019e253c0b789c90a1a171c059c0db120502ae055896101b602ac4b080cf129e262448185c70a0e13e42f2830f12a902ae05589cd129d02ae05580b30b922552059c98901560254049898b07ea020418580b307d20e5c2f1853703e2085c180836f0776263c2388282815704c44c4898b020a0ca42a48a1f04a2248c08e831312a9025619e8345095a248a049c093130a262c0198903062a038c04a850107c902564c685011316024c4c2809512060c5413b409581262614068894f13120e6418681ac812701040598893112a0b0c05580bf01260b142058583012a12ec118898a817f010416182cb05e6070429440ab815602cc02082c3084e0b2c01b81a3040616da05cc11902a102ce04e83811312262c0b380bf129e01440c0890300fa0adc16580fb017202cc07586b90ca2) (ReplayFast.packedGroup 6 0x130425e8361059a066c00f82df05d60b641bc82ed003a05dc145831708ae06941438459133e0cbc18f805d002900c6018801c803f0c841bc82ed05be066c007801f002e1a64065401f86f20bb44f2827f016e0074064815101c900161b0800f06f213442488499093a13540c485a7059a279400f84ad000a07ea00fc4d1059a007c002c321000900de007837a806b0cd40bf4033801e12ac2e0403181fa0572017c30705dd004600b801113ae0b22016c1fb006a114a015c18b004b09b40124001831609b4000402989d61d32013c40d03ed009610e826480470f2c14e402184da06da00cc3c908490056193872e801b0374348816d0d81002627a86fe800f25344d98953136226e44b2892b136e04fc1f880188007080c30e4001800e2584006833d0042261400a89890006261c1a0892307222254165803d0012240c1858001126e008c03e804d0a1227dc082854312aa022405383810bd60be2006c009120600541858001126e008c4c4807d009a143c0f88003130e0d544c7800d06d100864c580150616000449b80091206008c0018987070a0dfc4c440158012240c00a8985036600544c28003130e00e40138001002a24dc4c2898b070a002407480c90006261c012898d058e240c011800712c20b6c2c681ed04be143c270802112aa14f44914025804e002401240279312000c4c38015130a002448183110b8e00cc28383ed04be0f94158811713190096000839f01d100564c4898f000224dc00489030046000c4c3835500fa0c74026850f03e200544a78365007e069c4c640158012000405e80e8801317144c589890006261c0008937130a00b4163830d067e0e1416d859303c60a2c1de83b907da0e5c11a4007931202144918025130a001c19e8391007a01b415080090006261c44a82cb00a20bd41e785ac800f02144918009000e011400a4007800e26241f980810006261c1ad813500b20af41b5854701e9009600480851246001c4c483f30006261c01980148013001c4c483f30102000c4c3835b000224dc1858009130a00b4163833f06ce167c2c885dd1315002618580851246001c4c483f3026a000c4c38059000224dc1908903008a00240878105072100661a185388013008c2eb86950945001e0018987000e0d544c44007931a050c0158019130604cc001898700b2000449b8029005e00244c5898d0286000c4c38001126e011c003894f1312009c4c28385067e0092004c009132200644c181331316000c4c3805904ce151c101897d057605341fa8988801326340a18009005700ac4c440098032260c0998003130e01640008937001200a64818045004601e413185d6801300244c2898d02860004013c3210051002600c89830266262c001898700b2000449b8385004e240c0048047000e253c01b89230062009401cc33f131100960018987058e000449b802d05b6164c02580a7020a009201bc34306590026001898700b2262c00c89830266009c4818001126e0024018892300e60d0c29d828080630c2c2ab4009931600644c18009005f02044c440098006261c02c8133004e240c1638001126e0e140168a1505020d7414885911432151c16d833d0686248c018838f0bce04140eb804105ee25f400481eb0b9a25e2013c045062a01e413180268033262c0018987000224dc4c4808501020fd4491820f13220064481802300660c6c2eb8275130a141c2878475007a207c0f8897d01c601b40f581ef03ae25e44b481550b9900664c5898907ea02044c681430056083c4c88003130e0064103820112f225f404184750b420acc0f3898508d20b2c190835e8057262c000830b061a2614014c36501cd0066001820f040e107a00ac5571205003623c803880170154097810705c1000e00189230016148c4c2400b80320414005800d12aa00544c6813b000224dc044898b05ee149427c85e1129e262432c80628033000c491800b006200544c6800d12aa262c000893700d60d2409e8989130a0c341f7838500320ed41de839707321314017894f033e035408389608033000449b80890b5616a44fb84f905ee17840838018801700544c683250016262200cc063129d005600a80031246000449b898b069226141c2802d13120c3419e8019001a2554044802912d200ac17b852d03da263c20e82dc8057000449b8969131626141c2813d131e055c20e871901e21e92014c0150006248c014834b01f500a600089370006248c00a8349130a262419e800d12aa02244498895005201a4082803702462582014c001126e262c1c2802d061a00c401d890312d2171c28481dd13ee0b740b980a8802b000c4918029002a01b2014c01500522614001892300d6041401b8961024a00ac19b4037800224dc4c5800d12aa02240978659131100ae15088930b8100a60018923112605941a382cd07220a842e0401993a2112c00089371316000c4918523130a0e140168225051200344aa808903a225e400c80a70a4a207c024802b038a260c0a9815503ae083c4b485d9030d00660018923020a00640358015802a0cd200cc00d0006248c08283330032128411785d1006200ec04f401983a2000411280c7052a083c1008a1b0bb225f423f83eb12d205f428082a4801b000c4918001001a041407e80ff002e004400c8099044a01a419d83fb0392))) (q (q (ReplayFast.packedGroup 6 0x83c10381ae803b086c4b9899d02e605f2003c06f00e2086c00685e708de0074041807f00fa016401d83eb066e007c0318006803b00bc19082f0801b082c0d44009800616e426f816d12ed000e01a856109e6008c004803500b201bc0388003043600740c1800d12e2013c0228041004201b2001c02f006201bc03880590046002402080510012008c02c806f00e201040148003043a05cc220840500c101063df87ef0fce0dc41264029805e01bc03880590046002410e80310052021c051856d047e010402687bf0fde06d43f3404d80e20874026805189ea1d9a026c4f5009a1db2020c48506e21ee428187be8053197c333804d0cc1008e0178009008213cc02c806f00d601cc248849302d2008c4e7803105b202242b6856f0aaa092c02980550052062c02882150092015c32740298052015c33040538ade092c02984f500ab1efc02b866680a71ddc21d876c808b00bc3d7843b0f550106279804500d6013c0b68040809f1a6c21d86928083002404485670ae600d403784af043a01ac248804500aa01040298079009e1e7421d879e809f0024044856d00ca00740cd85b9009e017c012803d0ccd014e0c58074808b01ac0048045009f13d42dc80210ed901163bb87ef04461a6a020c6770cd60ba424f8493008200e2004c19b0011010e02c8043009100960128246808701640ec4025854e16fa00bc54d01f100560178030801701dc027400189d60002002c19b0dc900060cd800108c2116c23d86e4800300d4275800108c227143594001831613ac002800108060874231846108b6005400b847b0015005e25880790af20904217401588720002005c2a30ede19fc13c8014800b000410e84b1010a05d42b68567047e15cc235842d09be01e2000c46108b613ac000847b0ec90006275846108c627143b7845b000217640de827d0ace28a4146870f002e10340eb823300860ff2000c46308ce118422d84eb000227143b7867f0bb200440de80150e1e087c15c8026800308cc122818b043a12c421587650ec619ec0c78191000a1c2c2ce8053004a15d42b4823d01120114005828d14a205ac0de81c3026e06bc2ad84010002176a002c4d108120a6c0e7849f09260864002400b8cf61d8c122821d00f602240b4805d056a1c2c2ce895114a2020404184e912c6002c482405d8532080413c4047808e0172007c00f03a9022e1a6805c8113003c12b4087801e1462042c00f05a9020e06c805c8103035c02e407f81be017203ec0e100b901ee007823680f3003c127405b89d6016a03bc4eb055101d63b684f50fdd005e00b801300f6074c0d7400980121ba2039c46506c501c625d836280df276c1b1406d88821f7202ac05500661fba035c0c306c501a625884b30051018e0b9803680c31ef43f587e304b61fd202ec4cf06c500d601a8362805f0d8c02c89db09761254168802e803f086c4b8801f12e900be1b1812900b2133c4ed84bb01de037c017405b82e6191202bc0a300ad0166030836280af0dc41c44033887e00ca02ac4470065009e25c802680a7003c34b4051801e06ea022c00f02e1002e022800a809b003c21b402f805e00ca01cc323009900b61c7802c806f00dc01c404d85de00ca025c04b0422084c325404b851e187a024c9c503e9000e00183a2808f000c0b0400580060012020c003067100fe00189ba807b000c13d401f803e007201dc9c50a3d006600c80038aee120c24785d1051612a4247848b094e000c4e28443094e11bc05288ea806f00dc231845d0fcd00e63eb82ad0fb100de0d087de80672714138401185360df4008402980521eea018c9c50abd009e00789e0803f0f6c0df40018002023200ec22d04260854341401584561dda007c42906c5000600084f1001d00460e78239004d003e00084e50c21000601b800f0bf600cc30180010bee014c02b827d02da01d2007c0010022014c02b8211001e00ec0f0400f801e051c00e8031003e05a40b68143002a0a141b98672803f0844019800f00aa014c02b81df0ac609241ca803b028600e4211801f0c0e11f4302403b801e158c124805500a6044a01cc015006f00c401ac285099d00ce25f8030803f09ac10e805300ae08440b6806e801f007c2f984eb0be90006018801f00aa016402980330c2e17d40008613072616ec12a8423022a17fc04e829f050a034c244400189ee00cc30c801f0bea185c007805500b2014c1e380010c2a0dd42e782608067271427585530c1900c630784eb0c35007e08084f70c1200762758618802b271427a85fc802313ac2fc400f93fa1562002c26f03e500060078111000216b4337400186c2003c1bc89e505da00142d3843304b2000417e822102920dec2cb845280030de4176836113ca01ac002819b03fe0c044e98259051601840d28287062e097435d80010dd900161b082df000a0054008838d06f20bb400e80c9007200541e389e502a1004620c8010802b00cc0024011839a00d2002c01f00760de44f28361002a00441768005001e12ac0b1401f8a2627941b08011006d005616f82ab00222794007819d0af9004600f82df05d60de417689e5001e12ac00a83a702b600c4180827f002200ee25e8588802b001400f82df05d60de417684ab002a057c180841b044e061200ac9e5002a032405780ff013500e619080e4802b) (ReplayFast.packedGroup 4 0x10c005803106e213ac01780310d66003c325400b83360f2c01e808b056a00940ca4009800a000a000c003000200162758004800301ac004800b001a1d940cd800702d202242b38573001a1da401380250006000439f856d048600443b785110075002e004802f001600c4001819b09e613ac02c806b00321b9432580690ed20094051802a8017019c0054007800e000c006801509ce1d9400983fd0ede000c0008033080e016433580490e7e079401d4015801a001c00184e70872004e0358768801b13ac0014007806a001c2b04009806a1582003c0070006066c00484e70049002600382a300de125c00481c90189002603984f300de01c40cd821b002e003403e807f0bce04b4004400d805e06640c8801300360be401c400980e6001c03f800d041a0022006c02f043601bc038800d002a00c200bc21b00de1244038801d00b2011c0cc4015814624e449a819312790036001819b006a016c00b804b12d5001e03984f3000e0054100800d003b01f42a2401580de124c2488071000625cc00e8173007e008400a805b032e028c03f8944800f01cc279806f092601c4003801f12e605cc01089950326267410189a903fa06bc01b4021840a08340d780371351007e01a819b056a080414d800d00fa0ffc1e5802c800f01bc2498007003a)) (q (ReplayFast.packedGroup 1 0x15840178031000600140038001000613ac02c806f009201c41b8824d0ed1001e279802f0336001c01a818300d6056403784930012086c00189cf05b2) (ReplayFast.packedGroup 0 0x271400184e7006a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15884 : (runProg 6 (evenMask 217) (s15884,get4 s15884 0) p15884).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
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
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h84 h87 h96 h99 h104 h108 h109 h116 h118 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u35 := (R u99 Z1765 99)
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
  have good : Claims4 f s15884 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5968,(R u1 Z4 1),(R u1 Z4 1)⟩,(R u87 (R u71 Z1163 71) 87),Z2507,Z4313⟩,⟨⟨(R u7 Z343 7),Z6348,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1424,(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z5245 u96 96)⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z6807,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,(R u99 Z1799 99),Z3325,(R Z5508 u127 127)⟩,⟨⟨(R Z911 u84 84),(R Z7586 u116 116),(R Z911 u84 84),(R Z911 u84 84)⟩,Z2136,Z3595,(R Z5672 u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6052,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u57 Z1248 57),(R Z2584 u58 58),Z4931⟩,⟨⟨Z457,Z6448,Z457,Z457⟩,(R u126 Z1546 126),(R u121 Z2962 121),(R Z5319 u109 109)⟩,⟨⟨Z689,(R (R Z6879 u108 108) u116 116),Z689,Z689⟩,(R u99 Z1848 99),Z3388,(R Z5562 u109 109)⟩,⟨⟨(R u20 Z978 20),(R Z7737 u108 108),(R u20 Z978 20),(R u20 Z978 20)⟩,Z2243,Z3694,Z5754⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6172,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1337,(R u20 Z2679 20),(R Z4981 u96 96)⟩,⟨⟨(R Z515 u12 12),Z6536,(R Z515 u12 12),(R Z515 u12 12)⟩,Z1623,(R u121 Z3058 121),(R Z5407 u127 127)⟩,⟨⟨(R u7 Z725 7),(R Z7140 u104 104),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1928,Z3454,(R Z5606 u96 96)⟩,⟨(R Z1044 u23 23),(R (R Z2316 u46 46) u61 61),Z3756,(R Z5819 u109 109)⟩⟩,⟨⟨⟨Z268,Z6256,Z268,Z268⟩,Z1390,Z2830,(R Z5050 u127 127)⟩,⟨⟨(R u76 Z589 76),(R (R Z6684 u104 104) u116 116),(R u76 Z589 76),(R u76 Z589 76)⟩,Z1741,Z3231,(R Z5437 u96 96)⟩,⟨⟨(R u65 Z851 65),Z7413,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2041,Z3531,(R (R Z5637 u96 96) u127 127)⟩,⟨(R (R Z1100 u30 30) u54 54),Z2427,Z3854,Z5858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5984,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u87 (R u71 Z1171 71) 87),Z2530,(R Z4443 u96 96)⟩,⟨⟨(R u1 Z392 1),Z6364,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1447,(R (R (R u57 Z2948 57) u58 58) u61 61),Z5266⟩,⟨⟨Z654,(R Z6825 u108 108),Z654,Z654⟩,(R (R u99 (R Z1817 u67 67) 99) u103 103),Z3352,(R Z5514 u96 96)⟩,⟨⟨(R Z916 u84 84),(R Z7592 u104 104),(R Z916 u84 84),(R Z916 u84 84)⟩,(R (R Z2161 u46 46) u58 58),Z3613,(R Z5680 u109 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6084 u104 104),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u121 Z1271 121),(R (R Z2612 u116 116) u118 118),Z4946⟩,⟨⟨(R Z464 u12 12),Z6472,(R Z464 u12 12),(R Z464 u12 12)⟩,Z1560,(R u126 (R u121 Z2996 121) 126),Z5338⟩,⟨⟨Z702,(R Z6996 u104 104),Z702,Z702⟩,Z1885,Z3415,(R Z5571 u127 127)⟩,⟨⟨(R u20 Z982 20),(R Z7796 u116 116),(R u20 Z982 20),(R u20 Z982 20)⟩,Z2248,Z3725,Z5780⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6192,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1347,Z2687,(R Z4987 u96 96)⟩,⟨⟨(R u76 Z523 76),Z6580,(R u76 Z523 76),(R u76 Z523 76)⟩,(R u1 Z1678 1),Z3091,(R Z5417 u127 127)⟩,⟨⟨(R Z779 u12 12),(R (R Z7168 u108 108) u116 116),(R Z779 u12 12),(R Z779 u12 12)⟩,Z1957,Z3470,(R Z5615 u96 96)⟩,⟨(R u87 Z1051 87),(R u126 Z2388 126),Z3780,(R Z5832 u109 109)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z6280 u108 108),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,Z1394,(R Z2848 u23 23),(R Z5056 u127 127)⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z6708,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,Z1750,(R u64 (R u62 Z3267 62) 64),(R (R Z5442 u96 96) u127 127)⟩,⟨⟨Z864,Z7491,Z864,Z864⟩,Z2053,Z3564,(R Z5644 u96 96)⟩,⟨Z1104,(R (R (R Z2452 u79 79) u103 103) u127 127),Z3875,Z5864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6012 u104 104),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u20 Z1193 20),(R u121 Z2542 121),(R (R Z4467 u96 96) u127 127)⟩,⟨⟨(R u65 Z418 65),Z6408,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1495,(R u121 Z2954 121),(R Z5302 u127 127)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z6846 u116 116),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1831,Z3372,(R Z5519 u96 96)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z7596,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R Z2185 u108 108),Z3635,(R Z5706 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6108,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u121 Z1280 121),(R u99 Z2651 99),Z4964⟩,⟨⟨(R u76 Z478 76),Z6492,(R u76 Z478 76),(R u76 Z478 76)⟩,(R Z1577 u23 23),(R u57 Z3029 57),(R Z5348 u96 96)⟩,⟨⟨(R u7 Z710 7),Z7059,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1897,Z3425,(R Z5583 u127 127)⟩,⟨⟨(R u20 Z986 20),(R Z7817 u116 116),(R u20 Z986 20),(R u20 Z986 20)⟩,Z2256,Z3732,(R Z5788 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z6216 u104 104),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,Z1369,Z2738,Z4995⟩,⟨⟨(R u76 Z574 76),(R Z6596 u116 116),(R u76 Z574 76),(R u76 Z574 76)⟩,(R u65 Z1695 65),(R u126 (R u121 Z3155 121) 126),Z5425⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),Z7218,(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,(R (R Z1974 u104 104) u118 118),Z3503,(R Z5622 u96 96)⟩,⟨(R u87 Z1064 87),(R u126 Z2394 126),Z3806,Z5844⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6300,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u20 Z1399 20),Z2878,(R Z5222 u96 96)⟩,⟨⟨Z609,(R Z6744 u108 108),Z609,Z609⟩,Z1759,(R u64 (R u62 Z3277 62) 64),(R Z5472 u127 127)⟩,⟨⟨(R u20 Z878 20),(R Z7520 u116 116),(R u20 Z878 20),(R u20 Z878 20)⟩,(R u57 Z2086 57),Z3570,(R Z5648 u96 96)⟩,⟨Z1119,Z2461,(R Z4069 u96 96),(R Z5868 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6036,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u87 Z1212 87),(R u121 Z2551 121),(R Z4671 u127 127)⟩,⟨⟨(R u65 Z430 65),Z6428,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u126 Z1533 126),(R u121 Z2958 121),(R Z5309 u127 127)⟩,⟨⟨Z679,(R Z6859 u108 108),Z679,Z679⟩,Z1835,Z3382,Z5545⟩,⟨⟨(R u20 Z974 20),(R Z7695 u116 116),(R u20 Z974 20),(R u20 Z974 20)⟩,Z2196,Z3663,Z5736⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6128,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1313 u30 30) u58 58),(R u20 Z2670 20),(R Z4971 u109 109)⟩,⟨⟨(R u76 Z482 76),(R Z6516 u104 104),(R u76 Z482 76),(R u76 Z482 76)⟩,(R u64 Z1613 64),(R u57 Z3033 57),Z5356⟩,⟨⟨(R u7 Z719 7),(R Z7105 u116 116),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1922 u69 69) u109 109),Z3441,(R Z5595 u96 96)⟩,⟨⟨(R u20 Z990 20),(R Z7852 u116 116),(R u20 Z990 20),(R u20 Z990 20)⟩,(R Z2266 u12 12),Z3739,(R Z5806 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6240,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1376,(R Z2770 u118 118),Z5022⟩,⟨⟨(R u76 Z580 76),Z6664,(R u76 Z580 76),(R u76 Z580 76)⟩,Z1712,(R u126 Z3206 126),(R Z5430 u127 127)⟩,⟨⟨(R u65 Z840 65),(R Z7349 u108 108),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1987 7),Z3519,(R (R Z5630 u96 96) u109 109)⟩,⟨Z1077,Z2407,Z3833,Z5854⟩⟩,⟨⟨⟨(R u7 Z339 7),Z6328,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1407,Z2897,(R Z5238 u96 96)⟩,⟨⟨Z631,Z6795,Z631,Z631⟩,Z1763,Z3318,(R Z5498 u127 127)⟩,⟨⟨Z897,Z7568,Z897,Z897⟩,(R u121 Z2112 121),Z3577,(R (R Z5652 u96 96) u127 127)⟩,⟨(R Z1127 u118 118),(R (R (R Z2501 u104 104) u108 108) u128 128),(R Z4251 u127 127),(R Z5872 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5972,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u87 (R u71 Z1165 71) 87),(R u57 Z2509 57),(R Z4319 u96 96)⟩,⟨⟨(R u7 Z344 7),Z6352,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u76 Z1430 76),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R Z5246 u96 96) u127 127)⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),Z6808,(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,(R (R u99 (R Z1813 u67 67) 99) u103 103),Z3326,(R Z5510 u96 96)⟩,⟨⟨(R Z912 u84 84),Z7588,(R Z912 u84 84),(R Z912 u84 84)⟩,Z2140,Z3596,Z5673⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6056,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u121 Z1265 121),(R (R Z2607 u116 116) u118 118),Z4932⟩,⟨⟨Z459,Z6452,Z459,Z459⟩,Z1553,(R u121 Z2963 121),Z5325⟩,⟨⟨Z692,Z6961,Z692,Z692⟩,(R (R (R Z1870 u104 104) u108 108) u116 116),Z3390,(R Z5563 u109 109)⟩,⟨⟨(R u20 Z979 20),Z7742,(R u20 Z979 20),(R u20 Z979 20)⟩,Z2244,Z3696,Z5759⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6176,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1339,(R u20 Z2681 20),(R (R Z4983 u96 96) u109 109)⟩,⟨⟨(R Z517 u12 12),Z6548,(R Z517 u12 12),(R Z517 u12 12)⟩,(R u64 Z1626 64),(R u121 Z3060 121),Z5413⟩,⟨⟨Z758,(R Z7141 u108 108),Z758,Z758⟩,Z1931,Z3456,(R (R Z5609 u96 96) u109 109)⟩,⟨(R Z1046 u23 23),(R (R Z2318 u46 46) u61 61),Z3763,(R Z5820 u109 109)⟩⟩,⟨⟨⟨Z269,Z6260,Z269,Z269⟩,Z1391,Z2836,Z5051⟩,⟨⟨(R u76 Z593 76),(R Z6688 u104 104),(R u76 Z593 76),(R u76 Z593 76)⟩,Z1743,(R Z3237 u61 61),(R Z5439 u96 96)⟩,⟨⟨(R u65 Z854 65),Z7414,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2044,Z3533,(R Z5639 u96 96)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z2449 u79 79) u103 103) u109 109),Z3861,(R Z5859 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5988,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u87 (R u71 Z1172 71) 87),(R u121 Z2535 121),(R Z4453 u96 96)⟩,⟨⟨(R u1 Z398 1),Z6368,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1461,(R u121 Z2949 121),Z5282⟩,⟨⟨Z657,Z6829,Z657,Z657⟩,Z1818,Z3353,(R Z5515 u96 96)⟩,⟨⟨(R u20 Z926 20),(R Z7593 u108 108),(R u20 Z926 20),(R u20 Z926 20)⟩,Z2171,Z3620,(R (R Z5686 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6092,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u121 Z1276 121),Z2613,Z4948⟩,⟨⟨(R u76 Z467 76),(R Z6476 u104 104),(R u76 Z467 76),(R u76 Z467 76)⟩,Z1566,(R u126 (R u121 Z2997 121) 126),(R Z5339 u127 127)⟩,⟨⟨Z703,(R Z7036 u116 116),Z703,Z703⟩,Z1888,Z3417,(R Z5576 u127 127)⟩,⟨⟨(R u20 Z983 20),(R (R Z7808 u104 104) u108 108),(R u20 Z983 20),(R u20 Z983 20)⟩,Z2250,Z3726,(R Z5782 u127 127)⟩⟩,⟨⟨⟨Z141,Z6196,Z141,Z141⟩,Z1349,Z2719,(R Z4988 u96 96)⟩,⟨⟨(R u76 Z529 76),(R Z6584 u104 104),(R u76 Z529 76),(R u76 Z529 76)⟩,(R u99 (R u65 Z1689 65) 99),(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z5418 u96 96)⟩,⟨⟨(R Z780 u12 12),(R Z7169 u108 108),(R Z780 u12 12),(R Z780 u12 12)⟩,Z1959,Z3471,(R (R Z5616 u96 96) u127 127)⟩,⟨(R u87 Z1053 87),(R u126 Z2390 126),Z3783,(R (R Z5834 u109 109) u127 127)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z6284,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,Z1395,(R Z2850 u23 23),Z5206⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z6710 u116 116),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,Z1752,(R u64 (R u62 Z3268 62) 64),(R Z5456 u109 109)⟩,⟨⟨(R u20 Z866 20),(R Z7499 u116 116),(R u20 Z866 20),(R u20 Z866 20)⟩,Z2054,Z3566,(R Z5645 u96 96)⟩,⟨Z1105,(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),Z3881,(R Z5865 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6020,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u20 Z1195 20),(R u121 Z2544 121),(R Z4587 u127 127)⟩,⟨⟨(R u65 Z421 65),Z6410,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1496,(R u121 Z2955 121),(R Z5306 u127 127)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z6852 u108 108),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,Z1832,Z3373,(R (R Z5520 u96 96) u127 127)⟩,⟨⟨(R u20 Z971 20),(R Z7601 u108 108),(R u20 Z971 20),(R u20 Z971 20)⟩,(R Z2186 u108 108),Z3637,(R Z5707 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6112,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1288,(R u99 Z2656 99),(R Z4965 u127 127)⟩,⟨⟨(R u76 Z479 76),Z6496,(R u76 Z479 76),(R u76 Z479 76)⟩,(R Z1579 u23 23),(R u57 Z3030 57),(R Z5349 u96 96)⟩,⟨⟨(R u7 Z713 7),(R Z7064 u108 108),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1903,Z3427,(R Z5585 u127 127)⟩,⟨⟨(R u20 Z987 20),(R Z7842 u116 116),(R u20 Z987 20),(R u20 Z987 20)⟩,Z2259,Z3733,(R Z5793 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6224,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1372,(R (R Z2740 u54 54) u61 61),Z5012⟩,⟨⟨(R u76 Z575 76),Z6600,(R u76 Z575 76),(R u76 Z575 76)⟩,(R u99 (R u65 Z1698 65) 99),(R u126 (R u121 Z3157 121) 126),Z5427⟩,⟨⟨Z811,(R Z7292 u116 116),Z811,Z811⟩,(R (R Z1976 u104 104) u118 118),Z3505,(R (R Z5624 u96 96) u127 127)⟩,⟨Z1067,Z2401,Z3823,(R Z5851 u127 127)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6304,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1401,Z2884,Z5224⟩,⟨⟨Z620,Z6770,Z620,Z620⟩,Z1760,(R u64 (R u62 Z3278 62) 64),(R Z5484 u109 109)⟩,⟨⟨(R u20 Z879 20),(R Z7537 u116 116),(R u20 Z879 20),(R u20 Z879 20)⟩,(R u57 Z2089 57),Z3572,(R (R Z5649 u96 96) u127 127)⟩,⟨(R Z1124 u118 118),Z2463,(R Z4071 u96 96),Z5869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6040,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R Z1234 u72 72) u84 84) u96 96),Z2556,(R Z4731 u127 127)⟩,⟨⟨Z436,(R Z6432 u104 104),Z436,Z436⟩,(R u126 Z1535 126),(R u121 Z2959 121),(R Z5311 u127 127)⟩,⟨⟨Z680,(R Z6861 u116 116),Z680,Z680⟩,Z1836,Z3384,Z5549⟩,⟨⟨(R u20 Z975 20),(R Z7701 u108 108),(R u20 Z975 20),(R u20 Z975 20)⟩,(R u99 Z2226 99),Z3689,Z5741⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6148,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1314 u30 30) u58 58),(R u20 Z2673 20),Z4975⟩,⟨⟨Z491,Z6524,Z491,Z491⟩,Z1614,(R u121 Z3046 121),Z5371⟩,⟨⟨(R u7 Z720 7),(R Z7124 u108 108),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R (R Z1923 u69 69) u103 103) u109 109),Z3443,(R (R Z5597 u96 96) u127 127)⟩,⟨(R u20 Z992 20),(R Z2267 u12 12),Z3741,(R Z5810 u127 127)⟩⟩,⟨⟨⟨Z247,Z6244,Z247,Z247⟩,Z1384,Z2825,Z5027⟩,⟨⟨(R u76 Z583 76),(R Z6668 u116 116),(R u76 Z583 76),(R u76 Z583 76)⟩,Z1734,(R u126 Z3209 126),(R Z5432 u96 96)⟩,⟨⟨(R u65 Z843 65),(R Z7358 u108 108),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1992 7),Z3521,(R (R (R Z5631 u96 96) u109 109) u127 127)⟩,⟨Z1079,Z2413,Z3835,Z5855⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z6332 u104 104),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u20 Z1409 20),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R Z5241 u96 96)⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z6796,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,Z1764,Z3321,Z5504⟩,⟨⟨Z899,(R Z7574 u108 108),Z899,Z899⟩,(R u121 Z2117 121),Z3589,Z5663⟩,⟨(R Z1128 u118 118),(R (R Z2503 u108 108) u128 128),(R Z4263 u96 96),Z5956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5976,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u87 (R u71 Z1167 71) 87),(R u57 Z2512 57),Z4331⟩,⟨⟨Z387,Z6356,Z387,Z387⟩,(R u76 Z1436 76),(R u57 Z2945 57),Z5256⟩,⟨⟨Z652,Z6809,Z652,Z652⟩,(R (R u99 (R Z1814 u67 67) 99) u103 103),Z3328,(R Z5511 u96 96)⟩,⟨⟨(R Z914 u84 84),Z7589,(R Z914 u84 84),(R Z914 u84 84)⟩,Z2151,Z3608,Z5678⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6060,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 Z1268 121),(R (R Z2608 u116 116) u118 118),Z4937⟩,⟨⟨Z460,Z6456,Z460,Z460⟩,Z1554,(R u121 Z2964 121),(R Z5326 u127 127)⟩,⟨⟨Z693,Z6993,Z693,Z693⟩,Z1871,Z3412,(R Z5564 u109 109)⟩,⟨⟨(R u20 Z980 20),(R Z7743 u104 104),(R u20 Z980 20),(R u20 Z980 20)⟩,Z2245,Z3713,(R Z5762 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6184,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1341,(R u20 Z2684 20),(R Z4985 u96 96)⟩,⟨⟨(R Z518 u12 12),(R Z6552 u104 104),(R Z518 u12 12),(R Z518 u12 12)⟩,Z1659,Z3071,(R Z5414 u127 127)⟩,⟨⟨Z761,(R Z7143 u116 116),Z761,Z761⟩,Z1937,Z3458,(R Z5613 u96 96)⟩,⟨(R Z1047 u23 23),(R (R Z2320 u46 46) u61 61),Z3773,(R Z5826 u109 109)⟩⟩,⟨⟨⟨Z270,Z6272,Z270,Z270⟩,Z1392,Z2839,Z5052⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z6692 u108 108),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,Z1744,(R u64 (R u62 Z3265 62) 64),(R Z5440 u96 96)⟩,⟨⟨(R u65 Z856 65),(R Z7488 u116 116),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2047,Z3550,(R Z5640 u96 96)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z2450 u79 79) u109 109) u127 127),Z3866,Z5860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5996,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u87 (R u71 Z1174 71) 87),(R u121 Z2538 121),(R Z4459 u96 96)⟩,⟨⟨(R u1 Z402 1),Z6400,(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R Z1469 u30 30) u61 61),(R u121 Z2950 121),(R Z5290 u109 109)⟩,⟨⟨Z663,Z6830,Z663,Z663⟩,Z1829,Z3355,(R Z5517 u96 96)⟩,⟨⟨(R Z943 u23 23),Z7594,(R Z943 u23 23),(R Z943 u23 23)⟩,Z2180,Z3632,Z5691⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6100,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u121 Z1277 121),Z2620,Z4950⟩,⟨⟨(R u76 Z469 76),(R Z6480 u108 108),(R u76 Z469 76),(R u76 Z469 76)⟩,Z1569,(R u126 (R u121 Z2998 121) 126),(R Z5342 u96 96)⟩,⟨⟨Z704,Z7044,Z704,Z704⟩,Z1893,Z3420,Z5581⟩,⟨⟨(R u20 Z984 20),(R (R Z7810 u104 104) u116 116),(R u20 Z984 20),(R u20 Z984 20)⟩,Z2253,Z3727,Z5786⟩⟩,⟨⟨⟨(R Z163 u12 12),Z6200,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1358,Z2731,(R Z4989 u96 96)⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z6588 u108 108),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,(R u65 Z1692 65),(R (R Z3120 u108 108) u128 128),Z5420⟩,⟨⟨(R Z783 u12 12),(R Z7172 u116 116),(R Z783 u12 12),(R Z783 u12 12)⟩,Z1968,Z3472,(R Z5620 u96 96)⟩,⟨Z1056,(R u126 Z2391 126),Z3789,(R (R Z5836 u109 109) u127 127)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z6288 u116 116),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,(R u20 Z1396 20),Z2852,(R Z5207 u127 127)⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z6712 u116 116),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,Z1753,(R u64 (R u62 Z3275 62) 64),Z5462⟩,⟨⟨(R u20 Z875 20),Z7512,(R u20 Z875 20),(R u20 Z875 20)⟩,Z2055,Z3568,(R (R Z5646 u96 96) u127 127)⟩,⟨Z1108,Z2454,Z3882,Z5866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6028,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u20 Z1200 20),(R u121 Z2548 121),(R Z4619 u127 127)⟩,⟨⟨(R u65 Z422 65),Z6412,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1498,(R u121 Z2956 121),Z5307⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z6854 u116 116),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1833,Z3375,(R Z5534 u109 109)⟩,⟨⟨(R u20 Z972 20),(R Z7603 u116 116),(R u20 Z972 20),(R u20 Z972 20)⟩,(R Z2188 u108 108),Z3641,(R (R Z5731 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6120,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1310 u30 30) u58 58),(R Z2661 u116 116),(R Z4966 u96 96)⟩,⟨⟨(R u76 Z480 76),Z6500,(R u76 Z480 76),(R u76 Z480 76)⟩,(R (R (R Z1602 u79 79) u96 96) u127 127),(R u57 Z3031 57),(R Z5350 u96 96)⟩,⟨⟨(R u7 Z714 7),(R Z7093 u116 116),(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R (R Z1919 u69 69) u103 103) u109 109),Z3428,(R Z5586 u127 127)⟩,⟨⟨(R u20 Z988 20),(R (R (R Z7844 u104 104) u108 108) u116 116),(R u20 Z988 20),(R u20 Z988 20)⟩,(R Z2264 u12 12),Z3737,Z5799⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6232,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1373,Z2761,Z5014⟩,⟨⟨(R u76 Z577 76),(R Z6656 u104 104),(R u76 Z577 76),(R u76 Z577 76)⟩,(R u99 (R u65 Z1700 65) 99),(R u126 Z3198 126),Z5428⟩,⟨⟨(R u1 Z817 1),Z7322,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1981 7),Z3512,(R (R Z5625 u96 96) u109 109)⟩,⟨(R Z1074 u69 69),Z2402,Z3824,(R Z5852 u127 127)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6308,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u20 Z1403 20),Z2888,(R Z5227 u109 109)⟩,⟨⟨Z623,(R Z6775 u108 108),Z623,Z623⟩,Z1761,(R u64 (R u62 Z3279 62) 64),(R Z5486 u109 109)⟩,⟨⟨Z882,(R Z7564 u116 116),Z882,Z882⟩,(R u57 Z2095 57),Z3574,(R Z5650 u96 96)⟩,⟨(R Z1125 u118 118),Z2472,(R Z4119 u127 127),(R Z5870 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6044,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u57 Z1239 57),Z2576,Z4921⟩,⟨⟨Z440,Z6440,Z440,Z440⟩,(R u126 Z1536 126),(R u121 Z2960 121),Z5313⟩,⟨⟨Z683,(R (R Z6874 u104 104) u108 108),Z683,Z683⟩,Z1837,Z3385,(R Z5550 u127 127)⟩,⟨⟨(R u20 Z976 20),(R Z7703 u116 116),(R u20 Z976 20),(R u20 Z976 20)⟩,(R u99 Z2232 99),Z3690,(R Z5746 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6160,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1328,(R u20 Z2675 20),Z4977⟩,⟨⟨Z493,(R Z6528 u116 116),Z493,Z493⟩,(R u64 Z1615 64),(R u121 Z3047 121),(R Z5395 u109 109)⟩,⟨⟨(R u7 Z722 7),(R Z7126 u116 116),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1924,Z3445,(R Z5601 u96 96)⟩,⟨Z1023,(R Z2268 u12 12),Z3750,(R Z5813 u127 127)⟩⟩,⟨⟨⟨Z259,Z6248,Z259,Z259⟩,Z1388,Z2826,Z5040⟩,⟨⟨(R u76 Z584 76),Z6672,(R u76 Z584 76),(R u76 Z584 76)⟩,Z1738,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z5433 u96 96)⟩,⟨⟨(R u65 Z845 65),(R Z7365 u104 104),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1993 7),Z3522,(R Z5635 u96 96)⟩,⟨Z1088,Z2425,Z3837,(R Z5856 u127 127)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z6336 u108 108),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u20 Z1412 20),(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z5243 u96 96)⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),Z6797,(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,(R u99 Z1793 99),Z3322,(R Z5505 u127 127)⟩,⟨⟨Z909,Z7578,Z909,Z909⟩,(R u121 Z2119 121),Z3591,Z5665⟩,⟨(R u87 (R u71 Z1158 71) 87),(R (R Z2504 u104 104) u128 128),Z4303,Z5960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5980,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u87 (R u71 Z1169 71) 87),(R u57 Z2518 57),Z4343⟩,⟨⟨(R u1 Z389 1),Z6360,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1442 u84 84) u96 96),(R u57 Z2947 57),Z5265⟩,⟨⟨Z653,(R Z6816 u116 116),Z653,Z653⟩,(R u99 (R Z1815 u67 67) 99),Z3351,(R (R Z5513 u96 96) u109 109)⟩,⟨⟨Z915,Z7591,Z915,Z915⟩,(R (R Z2159 u46 46) u58 58),Z3610,(R Z5679 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6080,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 Z1270 121),(R Z2611 u118 118),(R Z4939 u96 96)⟩,⟨⟨(R Z462 u12 12),Z6460,(R Z462 u12 12),(R Z462 u12 12)⟩,Z1557,(R u126 (R u121 Z2992 121) 126),(R Z5327 u96 96)⟩,⟨⟨Z701,Z6995,Z701,Z701⟩,Z1879,Z3413,(R (R Z5565 u109 109) u127 127)⟩,⟨⟨(R u20 Z981 20),(R Z7754 u104 104),(R u20 Z981 20),(R u20 Z981 20)⟩,Z2247,Z3715,Z5772⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6188,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1346,(R u20 Z2685 20),(R Z4986 u96 96)⟩,⟨⟨Z519,Z6568,Z519,Z519⟩,(R u1 Z1666 1),(R u64 Z3088 64),(R Z5416 u127 127)⟩,⟨⟨Z774,(R (R Z7163 u104 104) u108 108),Z774,Z774⟩,Z1955,Z3469,(R Z5614 u96 96)⟩,⟨(R Z1049 u23 23),(R u126 Z2386 126),Z3775,(R Z5829 u109 109)⟩⟩,⟨⟨⟨Z293,(R Z6276 u104 104),Z293,Z293⟩,Z1393,Z2842,(R Z5055 u127 127)⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z6700 u108 108),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,Z1749,(R u64 (R u62 Z3266 62) 64),(R Z5441 u96 96)⟩,⟨⟨Z859,Z7490,Z859,Z859⟩,Z2052,Z3563,(R (R Z5642 u96 96) u127 127)⟩,⟨Z1103,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),Z3868,(R Z5861 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6008,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u87 (R u71 Z1175 71) 87),(R u121 Z2541 121),(R Z4463 u96 96)⟩,⟨⟨(R u65 Z415 65),Z6404,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1470 u30 30) u61 61),(R u121 Z2951 121),Z5300⟩,⟨⟨(R Z673 u30 30),(R Z6837 u116 116),(R Z673 u30 30),(R Z673 u30 30)⟩,Z1830,Z3359,(R Z5518 u96 96)⟩,⟨⟨(R u87 Z961 87),(R Z7595 u116 116),(R u87 Z961 87),(R u87 Z961 87)⟩,(R Z2183 u108 108),Z3633,(R Z5692 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6104,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u121 Z1279 121),(R Z2637 u35 35),(R Z4953 u96 96)⟩,⟨⟨(R u76 Z470 76),Z6484,(R u76 Z470 76),(R u76 Z470 76)⟩,(R Z1574 u23 23),Z3018,(R (R Z5344 u96 96) u109 109)⟩,⟨⟨(R u7 Z707 7),(R Z7049 u108 108),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1894,Z3422,Z5582⟩,⟨⟨(R u20 Z985 20),(R (R Z7813 u108 108) u116 116),(R u20 Z985 20),(R u20 Z985 20)⟩,Z2254,Z3729,(R Z5787 u127 127)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z6212,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1363,Z2735,(R (R Z4990 u96 96) u127 127)⟩,⟨⟨(R u76 Z573 76),Z6592,(R u76 Z573 76),(R u76 Z573 76)⟩,(R u65 Z1694 65),(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z5423 u109 109)⟩,⟨⟨(R u76 Z797 76),Z7217,(R u76 Z797 76),(R u76 Z797 76)⟩,(R (R Z1971 u104 104) u118 118),Z3475,(R Z5621 u96 96)⟩,⟨Z1058,(R u126 Z2393 126),Z3795,(R (R Z5837 u109 109) u127 127)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),Z6292,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,Z1398,(R (R Z2872 u103 103) u127 127),(R Z5221 u127 127)⟩,⟨⟨Z599,Z6739,Z599,Z599⟩,Z1757,(R u64 (R u62 Z3276 62) 64),(R Z5463 u127 127)⟩,⟨⟨(R u20 Z877 20),Z7513,(R u20 Z877 20),(R u20 Z877 20)⟩,Z2056,Z3569,(R Z5647 u96 96)⟩,⟨Z1114,Z2459,Z3886,(R Z5867 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6032,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1206 u23 23),(R u121 Z2550 121),(R (R Z4647 u109 109) u127 127)⟩,⟨⟨(R u65 Z424 65),Z6416,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1499,(R u121 Z2957 121),Z5308⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z6858 u104 104),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1834,Z3380,Z5540⟩,⟨⟨(R u20 Z973 20),(R Z7639 u108 108),(R u20 Z973 20),(R u20 Z973 20)⟩,Z2189,Z3661,Z5733⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6124,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1311 u30 30) u58 58),Z2667,Z4968⟩,⟨⟨(R u76 Z481 76),Z6512,(R u76 Z481 76),(R u76 Z481 76)⟩,Z1611,(R u57 Z3032 57),(R (R Z5351 u96 96) u127 127)⟩,⟨⟨(R u7 Z716 7),Z7097,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R (R Z1921 u69 69) u103 103) u109 109),Z3430,(R Z5589 u96 96)⟩,⟨⟨(R u20 Z989 20),(R (R Z7851 u108 108) u116 116),(R u20 Z989 20),(R u20 Z989 20)⟩,(R Z2265 u12 12),Z3738,Z5800⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6236,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1375,(R Z2767 u118 118),Z5019⟩,⟨⟨(R u76 Z578 76),(R Z6660 u108 108),(R u76 Z578 76),(R u76 Z578 76)⟩,(R u99 (R u65 Z1701 65) 99),(R u126 Z3199 126),Z5429⟩,⟨⟨(R u1 Z823 1),(R Z7328 u108 108),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1986 7),Z3517,(R (R Z5629 u96 96) u109 109)⟩,⟨Z1076,Z2404,Z3830,Z5853⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6316,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u20 Z1405 20),(R u64 Z2895 64),Z5231⟩,⟨⟨Z625,Z6793,Z625,Z625⟩,Z1762,(R u64 (R u62 Z3280 62) 64),(R (R Z5487 u109 109) u127 127)⟩,⟨⟨Z895,(R Z7566 u116 116),Z895,Z895⟩,(R u57 Z2097 57),Z3575,(R (R Z5651 u96 96) u127 127)⟩,⟨(R Z1126 u118 118),Z2484,(R Z4203 u96 96),(R Z5871 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6048,Z35,Z35⟩,(R u57 Z1242 57),(R (R Z2582 u54 54) u58 58),Z4922⟩,⟨⟨Z450,(R Z6444 u116 116),Z450,Z450⟩,(R u126 Z1544 126),(R u121 Z2961 121),(R Z5314 u96 96)⟩,⟨⟨Z686,(R (R Z6876 u104 104) u116 116),Z686,Z686⟩,Z1838,Z3386,(R Z5559 u109 109)⟩,⟨⟨(R u20 Z977 20),Z7735,(R u20 Z977 20),(R u20 Z977 20)⟩,(R u99 Z2233 99),Z3691,(R Z5751 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6168,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1336,(R u20 Z2676 20),(R Z4978 u127 127)⟩,⟨⟨(R Z514 u12 12),Z6532,(R Z514 u12 12),(R Z514 u12 12)⟩,(R u64 Z1616 64),(R u121 Z3048 121),Z5406⟩,⟨⟨(R u7 Z723 7),(R Z7133 u108 108),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1925,Z3451,(R Z5605 u96 96)⟩,⟨Z1032,Z2310,Z3754,(R Z5815 u127 127)⟩⟩,⟨⟨⟨Z267,Z6252,Z267,Z267⟩,Z1389,Z2827,(R Z5046 u127 127)⟩,⟨⟨(R u76 Z586 76),(R Z6680 u104 104),(R u76 Z586 76),(R u76 Z586 76)⟩,Z1740,(R u64 Z3220 64),(R (R Z5435 u96 96) u109 109)⟩,⟨⟨(R u65 Z847 65),(R Z7366 u108 108),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1997 7),Z3524,(R Z5636 u96 96)⟩,⟨(R Z1097 u30 30),Z2426,Z3841,Z5857⟩⟩,⟨⟨⟨(R u7 Z342 7),Z6340,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u76 Z1423 76),(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z5244 u96 96)⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R Z6804 u116 116),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,(R u99 Z1794 99),Z3323,(R Z5507 u127 127)⟩,⟨⟨Z910,Z7579,Z910,Z910⟩,(R u121 Z2125 121),Z3593,Z5670⟩,⟨(R u87 (R u71 Z1161 71) 87),(R (R (R Z2506 u104 104) u108 108) u128 128),(R Z4311 u127 127),Z5964⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15884 ok15884)
