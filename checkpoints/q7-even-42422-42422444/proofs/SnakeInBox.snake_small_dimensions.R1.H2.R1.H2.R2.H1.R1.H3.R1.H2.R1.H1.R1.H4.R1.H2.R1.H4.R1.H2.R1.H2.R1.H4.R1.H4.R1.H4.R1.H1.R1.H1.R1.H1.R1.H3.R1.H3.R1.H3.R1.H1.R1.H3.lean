import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s37057 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195211) (lf 7674611231267590848538) (lf 90117)) (node (lf 123705863954589) (lf 1080992560946429963) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535120437257) (lf 126458870415456) (lf 44535120437257) (lf 44535120437257)) (node (lf 13208400242012121219142) (lf 1103458883646619656) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 9740205152083120300038) (lf 3252619) (lf 909828291610361904) (lf 9740205152083120300038)) (node (lf 11611234467) (lf 12214255656) (lf 11611234467) (lf 11611234467)) (node (lf 62127843418185) (lf 109956263641152) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192058063) (lf 1103492970118201376) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14026940553) (lf 14228217940) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 1117024657037197352) (lf 1466419) (lf 1466419)) (node (lf 14430036119) (lf 9371909869724328706120) (lf 14430036119) (lf 14430036119)) (node (lf 16712130775) (lf 5903651732698609958920) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269787) (lf 131950455947328) (lf 1269787) (lf 1269787)) (node (lf 1441187619047604256) (lf 125356540198966) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025195727) (lf 9371981933915436531796) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227925) (lf 936849886958714892) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204359) (lf 3490133) (lf 96767761055776) (lf 1204359)) (node (lf 11476983971) (lf 117658213859356) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 139653681234026) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1925227) (lf 16442785800) (lf 1925227) (lf 1925227))) (node (node (lf 80999653353768227677749252) (lf 3506559) (lf 909834889216999492) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 1116992771199516712) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353681) (lf 128649974612032) (lf 132506252353681) (lf 132506252353681)) (node (lf 9372022478413690945710) (lf 1103489671985922086) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14161207443) (lf 15704342539) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 139649520484396) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711852233) (lf 9371999941716876279880) (lf 16711852233) (lf 16711852233)) (node (lf 2007277) (lf 909828288926007304) (lf 2007277) (lf 2007277))) (node (node (lf 2214830107) (lf 119852807847947) (lf 2214830107) (lf 2214830107)) (node (lf 55530236715075) (lf 16643981376) (lf 55530236715075) (lf 55530236715075)) (node (lf 9371954918371161129118) (lf 8855446079352376918102) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244321) (lf 122055186694156) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 93469494558756) (lf 2483134469)) (node (lf 125355869642884) (lf 7822320292945868685340) (lf 125355869642884) (lf 125355869642884)) (node (lf 1495239061920104516) (lf 8486403093894271664182) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1071986469458690218) (lf 1103472078591655956) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1187979) (lf 327691) (lf 8191291221909447508030) (lf 1187979)) (node (lf 3154468903) (lf 126450682921000) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 1026940568519524416) (lf 14698586323) (lf 14698586323)) (node (lf 974931) (lf 1103489673596534846) (lf 974931) (lf 974931))) (node (node (lf 47832446984211) (lf 100060658843659) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819259547) (lf 8043681230626878980140) (lf 12819259547) (lf 12819259547)) (node (lf 122610379350171) (lf 1144031961552699468) (lf 122610379350171) (lf 122610379350171)) (node (lf 140204243140798) (lf 6124985642184786214924) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 990879889489084564) (lf 1035944471856726100) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125907571875973) (lf 15033172044) (lf 125907571875973) (lf 125907571875973)) (node (lf 1013431976714698912) (lf 9150593986731289870426) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3244331) (lf 936849887495585812) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1105927) (lf 3506539) (lf 882806693175001126) (lf 1105927)) (node (lf 1035923583015338118) (lf 9150566931048665137180) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027448523) (lf 8855401025763917086774) (lf 14027448523) (lf 14027448523)) (node (lf 69826572574823) (lf 16442900502) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1140957193) (lf 1053936880133685292) (lf 130855843250256) (lf 1140957193)) (node (lf 1450033) (lf 1117012562409111592) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 981894675969966152) (lf 117112149942421) (lf 117112149942421)) (node (lf 2040053) (lf 16443490398) (lf 2040053) (lf 2040053))) (node (node (lf 1237141) (lf 109960491499584) (lf 1237141) (lf 1237141)) (node (lf 69823216672799) (lf 8855419034664868462636) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101304989) (lf 1144042956669141068) (lf 15101304989) (lf 15101304989)) (node (lf 3260681) (lf 7305631306099873546252) (lf 3260681) (lf 3260681))) (node (node (lf 10805829783) (lf 1026940568519524363) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768159698950) (lf 119861129461846) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8634112179769926238370) (lf 9371999954911015813216) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522881) (lf 12349259798) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155659) (lf 3391821) (lf 891813891624452122) (lf 155659)) (node (lf 15100813457) (lf 10469310492) (lf 15100813457) (lf 15100813457)) (node (lf 13490512069) (lf 139653010145376) (lf 13490512069) (lf 13490512069)) (node (lf 131407143526567) (lf 1103469878763061256) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 900799099506311300) (lf 3449251) (lf 104465416306736) (lf 900799099506311300)) (node (lf 15771984035) (lf 14227767336) (lf 15771984035) (lf 15771984035)) (node (lf 62128917192777) (lf 1008916274136809536) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773485287) (lf 1103512761327796256) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 7674638256168252833928) (lf 14630838362) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1499315) (lf 11543248940) (lf 1499315) (lf 1499315)) (node (lf 14430150857) (lf 9150566955237920948296) (lf 14430150857) (lf 14430150857)) (node (lf 17114783927) (lf 7305631303900850290696) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671595675) (lf 109960223096904) (lf 10671595675) (lf 10671595675)) (node (lf 13356277955) (lf 136351656640566) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862863) (lf 9372026969911710318676) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211543) (lf 7674701295563557027852) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335435) (lf 3490135) (lf 12349341728) (lf 1335435)) (node (lf 15235113123) (lf 126454307012636) (lf 15235113123) (lf 15235113123)) (node (lf 129206509461699) (lf 900819985864589366) (lf 129206509461699) (lf 129206509461699)) (node (lf 1630363545428901930) (lf 1103466580496564236) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 95117487743109) (lf 9060319243) (lf 909835988728627270) (lf 95117487743109)) (node (lf 130304007577741) (lf 123151745286184) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080987069898670224) (lf 963886874261880896) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 202317723713584) (lf 1103489672254357546) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1220629) (lf 16643981319) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 8043600165833586163756) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843401) (lf 981901273039798348) (lf 1843401) (lf 1843401)) (node (lf 2089087) (lf 7305766411889671651336) (lf 2089087) (lf 2089087))) (node (node (lf 2214830101) (lf 125351037075467) (lf 2214830101) (lf 2214830101)) (node (lf 55530505183301) (lf 117661166649416) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332689952801) (lf 8855473100950141190230) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162407) (lf 6125012668180596998164) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3424613) (lf 936849888569327652) (lf 4630814725)) (node (lf 56628003282983) (lf 9150485866255372320796) (lf 56628003282983) (lf 56628003282983)) (node (lf 1495239061920055308) (lf 9371846809433940754486) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16175177963) (lf 1103489670777962516) (lf 16175177963) (lf 16175177963))) (node (node (lf 1695889) (lf 5100601351) (lf 108864805060676) (lf 1695889)) (node (lf 7449468967) (lf 139646433067048) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 1035951066443415616) (lf 14430134467) (lf 14430134467)) (node (lf 1666396739890462770) (lf 1103503967650562116) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10256777044239291965446) (lf 981884783385329718) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12752142490) (lf 963864884029259820) (lf 12752142490) (lf 12752142490)) (node (lf 122610245066907) (lf 1144034160575987788) (lf 122610245066907) (lf 122610245066907)) (node (lf 3187075) (lf 828744804203675660) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 1144030862041055239) (lf 1302559) (lf 1302559)) (node (lf 1026930679425286276) (lf 16107044940) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6778806339) (lf 9371972930014716657754) (lf 6778806339) (lf 6778806339)) (node (lf 3178801) (lf 108861583835156) (lf 3178801) (lf 3178801)))) (node (node (node (lf 581639) (lf 3309935) (lf 8191246172719034187814) (lf 581639)) (node (lf 26940786663461) (lf 9150593952646429409308) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893198023) (lf 8486484158687564480566) (lf 13893198023) (lf 13893198023)) (node (lf 61030076833871) (lf 1103473178505953306) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 2214731785) (lf 524295) (lf 2214731785) (lf 2214731785)) (node (lf 62126769446957) (lf 1080987063388209192) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761367) (lf 1053952271081635912) (lf 1761367) (lf 1761367)) (node (lf 8523817079) (lf 5903588682303826657288) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237129) (lf 116553870213131) (lf 1237129) (lf 1237129)) (node (lf 12819292335) (lf 8855464070661142249516) (lf 12819292335) (lf 12819292335)) (node (lf 53332690034775) (lf 8634040113371674230868) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195149) (lf 90169349013516) (lf 3195149) (lf 3195149))) (node (node (lf 12819095707) (lf 1117012563684425818) (lf 12819095707) (lf 12819095707)) (node (lf 127008023060679) (lf 128657222615126) (lf 127008023060679) (lf 127008023060679)) (node (lf 1603336999258325028) (lf 9150621013826612281444) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3293509) (lf 8191291199919214952470) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 548899) (lf 3178833) (lf 7674701303260138422298) (lf 548899)) (node (lf 2885984291) (lf 1116978477548240924) (lf 2885984291) (lf 2885984291)) (node (lf 13490512009) (lf 136354743648356) (lf 13490512009) (lf 13490512009)) (node (lf 131407143297191) (lf 1103478674856214536) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 352267) (lf 3187075) (lf 114361021104176) (lf 352267)) (node (lf 26941055131661) (lf 15301640232) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901283135817486237712) (lf 1117002666804314176) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140203773485231) (lf 1103489671851704356) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1812127763) (lf 15033171979) (lf 1812127763) (lf 1812127763)) (node (lf 1466515) (lf 117659287601196) (lf 1466515) (lf 1466515)) (node (lf 16711950551) (lf 9150593976835685220424) (lf 16711950551) (lf 16711950551)) (node (lf 9372063017957162926262) (lf 6494001586253917896712) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14698127515) (lf 1008916276754251848) (lf 14698127515) (lf 14698127515)) (node (lf 13624729795) (lf 14227767360) (lf 13624729795) (lf 13624729795)) (node (lf 122610245099679) (lf 8486484176279750525014) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326231) (lf 108861046964236) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597603) (lf 3473755) (lf 8191246169420499304480) (lf 1597603)) (node (lf 55528357437477) (lf 139648446742556) (lf 55528357437477) (lf 55528357437477)) (node (lf 1053955576127045770) (lf 981884780365217846) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 131407546245323) (lf 1103478675124649996) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 774698310208405636) (lf 10469212171) (lf 936859785516154954) (lf 774698310208405636)) (node (lf 1062946280693907596) (lf 109956263641128) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5839167571) (lf 1035944469373550656) (lf 5839167571) (lf 5839167571)) (node (lf 132507191877809) (lf 16443113520) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14295408787) (lf 17046757502) (lf 14295408787) (lf 14295408787)) (node (lf 135802505322647) (lf 963864884029161516) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794139) (lf 1080980466318344268) (lf 1794139) (lf 1794139)) (node (lf 1720444884563509310) (lf 8191246156226359771144) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 121506840682651) (lf 131948912148491) (lf 121506840682651) (lf 121506840682651)) (node (lf 55531042021381) (lf 126457259802696) (lf 55531042021381) (lf 55531042021381)) (node (lf 193520556703776) (lf 9150639020528540401750) (lf 193520556703776) (lf 193520556703776)) (node (lf 3326247) (lf 7305631310497920057364) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 3359079) (lf 8191246171619522560036) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 1116978477548535836) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6376005711) (lf 1008906378532192310) (lf 6376005711) (lf 6376005711)) (node (lf 16175177901) (lf 1103472078725873686) (lf 16175177901) (lf 16175177901))) (node (node (lf 1302663) (lf 123154362794024) (lf 8191264204709729747014) (lf 1302663)) (node (lf 12819243183) (lf 1053958868151468072) (lf 12819243183) (lf 12819243183)) (node (lf 8043744303020015894674) (lf 1144037459110920256) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007219) (lf 16443293766) (lf 2007219) (lf 2007219))) (node (node (lf 14429642899) (lf 1035927978913873974) (lf 14429642899) (lf 14429642899)) (node (lf 532525) (lf 1080958476085723180) (lf 532525) (lf 532525)) (node (lf 999920078253867162) (lf 1144037459110920268) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3285391) (lf 6272586616372495335436) (lf 3285391) (lf 3285391))) (node (node (lf 6375612447) (lf 1026938369496236043) (lf 6375612447) (lf 6375612447)) (node (lf 1630279) (lf 119860995244116) (lf 1630279) (lf 1630279)) (node (lf 15772459235) (lf 9372026973210245202010) (lf 15772459235) (lf 15772459235)) (node (lf 3359031) (lf 6125012669280108625942) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1630343) (lf 3441009) (lf 122056931524646) (lf 1630343)) (node (lf 1333091880732508196) (lf 9372062967922403770396) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16040714439) (lf 8412724203990356328502) (lf 16040714439) (lf 16040714439)) (node (lf 110620845065368920025317422) (lf 16442933274) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5436088337) (lf 13422878792) (lf 5436088337) (lf 5436088337)) (node (lf 132503030849709) (lf 1144039658134208552) (lf 132503030849709) (lf 132503030849709)) (node (lf 12618104422856248672326) (lf 8486457146985404858440) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8523800679) (lf 5903624711100845686792) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416360585) (lf 119852807749643) (lf 12416360585) (lf 12416360585)) (node (lf 17114325151) (lf 9150666019036560490540) (lf 17114325151) (lf 17114325151)) (node (lf 69825498701911) (lf 9150566961834990714964) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162383) (lf 828755799320117260) (lf 3162383) (lf 3162383))) (node (node (lf 14966841503) (lf 1053965465221333003) (lf 14966841503) (lf 14966841503)) (node (lf 8486430125394151096454) (lf 123159932829786) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1099008066820260036) (lf 9372026978707803340900) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3260743) (lf 6125039693076896153626) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 114359544709146) (lf 1204357)) (node (lf 11208532131) (lf 10469507100) (lf 11208532131) (lf 11208532131)) (node (lf 14027399305) (lf 136354877866086) (lf 14027399305) (lf 14027399305)) (node (lf 1071983720075411622) (lf 1103490769484300296) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1400971) (lf 3383707) (lf 909831590682116158) (lf 1400971)) (node (lf 26941055082509) (lf 16643981352) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353743) (lf 119852807848000) (lf 132506252353743) (lf 132506252353743)) (node (lf 9372026984762366017710) (lf 1103503965503078436) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12013707411) (lf 15436144742) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 126455380754476) (lf 34638307581975) (lf 34638307581975)) (node (lf 2040023) (lf 9150611991234194735176) (lf 2040023) (lf 2040023)) (node (lf 25233924214) (lf 7305676339897124077576) (lf 25233924214) (lf 25233924214))) (node (node (lf 8043492070650799079562) (lf 1117002667811340360) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235375299) (lf 15301640256) (lf 15235375299) (lf 15235375299)) (node (lf 140202699579551) (lf 9371927891819419615318) (lf 140202699579551) (lf 140202699579551)) (node (lf 3277083) (lf 8781559983183671934988) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 130852622024736) (lf 1409359877)) (node (lf 94569074278532) (lf 900805692213428252) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921925) (lf 1080963973643763766) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411962027) (lf 1103496267310956556) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647185) (lf 963856091224653852) (lf 14899675230) (lf 647185)) (node (lf 3288719403) (lf 116553870311464) (lf 3288719403) (lf 3288719403)) (node (lf 5839151171) (lf 1008923970718318656) (lf 5839151171) (lf 5839151171)) (node (lf 1085498367919390896) (lf 134703731900490) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14295408773) (lf 100059853537291) (lf 14295408773) (lf 14295408773)) (node (lf 9076653868811560468630) (lf 1116987273641459756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224209946) (lf 1026938369496236108) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 140204310257855) (lf 114358336749576) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 88521223348365) (lf 963886877550231636) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907571876035) (lf 139651399532616) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025113761) (lf 8412724223781565628506) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457321) (lf 8191102047635353419796) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074183301) (lf 3359083) (lf 130852890460196) (lf 11074183301)) (node (lf 100617059360931) (lf 8486457122796149047324) (lf 100617059360931) (lf 100617059360931)) (node (lf 7449731147) (lf 8043735279319965663286) (lf 7449731147) (lf 7449731147)) (node (lf 62129856929895) (lf 1103486372377247766) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695903) (lf 11543085063) (lf 8191291228506517274698) (lf 1695903)) (node (lf 16040452267) (lf 1117010363385823272) (lf 16040452267) (lf 16040452267)) (node (lf 186922681647124) (lf 1144039658134208576) (lf 186922681647124) (lf 186922681647124)) (node (lf 1859795) (lf 1103512764146368586) (lf 1859795) (lf 1859795))) (node (node (lf 100615985488019) (lf 1144014369970962486) (lf 100615985488019) (lf 100615985488019)) (node (lf 35738356211759) (lf 8043744281021662281772) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305051) (lf 1144039658134208588) (lf 15101305051) (lf 15101305051)) (node (lf 3383707) (lf 7674539165976971395084) (lf 3383707) (lf 3383707))) (node (node (lf 4228112407) (lf 1080981567373705302) (lf 4228112407) (lf 4228112407)) (node (lf 56630687899719) (lf 128657088397396) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007363) (lf 8855473106447699329120) (lf 15504007363) (lf 15504007363)) (node (lf 3309887) (lf 6494001593950499291158) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9740061023700435124228) (lf 3359091) (lf 108863060230186) (lf 9740061023700435124228)) (node (lf 10994466657705893576714) (lf 1026915279751708712) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 62127843434573) (lf 9371972910223507357750) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203907735787) (lf 134702523744288) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11879456909) (lf 622603) (lf 11879456909) (lf 11879456909)) (node (lf 1080961229026328720) (lf 1144040757645852712) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134471) (lf 8265105225299742343240) (lf 14430134471) (lf 14430134471)) (node (lf 7986798647) (lf 81372987424776) (lf 7986798647) (lf 7986798647))) (node (node (lf 1319049) (lf 125351036977159) (lf 1319049) (lf 1319049)) (node (lf 4362592305) (lf 116560447045686) (lf 4362592305) (lf 4362592305)) (node (lf 69825364451415) (lf 9371972926716181774420) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293455) (lf 7674638245168773726220) (lf 3293455) (lf 3293455))) (node (node (lf 53330676293649) (lf 1053967664244621323) (lf 53330676293649) (lf 53330676293649)) (node (lf 1646665) (lf 131956025983066) (lf 1646665) (lf 1646665)) (node (lf 1099008066820014244) (lf 9372063008604333998182) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3424585) (lf 7453223280784909303834) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 155653) (lf 3244363) (lf 8191120065332397817882) (lf 155653)) (node (lf 10805813393) (lf 1117021359777448042) (lf 10805813393) (lf 10805813393)) (node (lf 1477224663142154308) (lf 128657893703776) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 13208400242012121219110) (lf 1103463281693196296) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 9731907717) (lf 3375481) (lf 936849889374634032) (lf 9731907717)) (node (lf 129204227498147) (lf 524328) (lf 129204227498147) (lf 129204227498147)) (node (lf 62128917192781) (lf 954873077803057216) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058031) (lf 1103496268653133856) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879587985) (lf 14362402902) (lf 11879587985) (lf 11879587985)) (node (lf 3691405347) (lf 1144046255204073512) (lf 3691405347) (lf 3691405347)) (node (lf 122609976631447) (lf 8265123239698251857992) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130743) (lf 828747002958528520) (lf 16712130743) (lf 16712130743))) (node (node (lf 10404098780955983101962) (lf 131948912050187) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4765294659) (lf 126456051843126) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862875) (lf 8855491114249139077204) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277077) (lf 999900281742016524) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335431) (lf 3359063) (lf 909828290536620064) (lf 1335431)) (node (lf 12013854883) (lf 119857237147676) (lf 12013854883) (lf 12013854883)) (node (lf 99740291179273090748661770) (lf 136355548954736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076604459) (lf 1103512759717183496) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000833945388945089052676) (lf 85770966892555) (lf 936856486981271620) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 5100797992) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080987069898670280) (lf 131948912148544) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1974385) (lf 1103490771497566246) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 15704612970) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091751) (lf 7379517379178834346028) (lf 105015777091751) (lf 105015777091751)) (node (lf 1745097) (lf 9150666034429723279432) (lf 1745097) (lf 1745097)) (node (lf 2007261) (lf 936849886690279432) (lf 2007261) (lf 2007261))) (node (node (lf 15944730714125) (lf 123154362794060) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505150531) (lf 17046683712) (lf 55530505150531) (lf 55530505150531)) (node (lf 9371954918370892693662) (lf 9150593984532266614870) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3277089) (lf 130851279847436) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 7453277329477995986980) (lf 4630618117)) (node (lf 1368103) (lf 7896107269240841109532) (lf 1368103) (lf 1368103)) (node (lf 12248998395249496195084) (lf 8633977046484216512566) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1071986469458493610) (lf 1103473178103300116) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1187975) (lf 1138728) (lf 114361960628286) (lf 1187975)) (node (lf 4228243499) (lf 128649974612008) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 1080983764853276736) (lf 14295916739) (lf 14295916739)) (node (lf 974899) (lf 1103496270666399806) (lf 974899) (lf 974899))) (node (node (lf 10256632915856606773254) (lf 954863185621057590) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819194011) (lf 8265042159511796252716) (lf 12819194011) (lf 12819194011)) (node (lf 121510733439179) (lf 1008926169741606988) (lf 121510733439179) (lf 121510733439179)) (node (lf 140203706269886) (lf 7305577262904345001996) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 990879889489084556) (lf 1053958868151468043) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377182341) (lf 15301640268) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859683) (lf 9371954915616207143002) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 12349243412) (lf 3309867) (lf 3309867)))) (node (node (node (lf 73735) (lf 3539307) (lf 12349390886) (lf 73735)) (node (lf 1035927981061849222) (lf 9371927859933582409756) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027448519) (lf 9150548930943806783542) (lf 14027448519) (lf 14027448519)) (node (lf 69826572574799) (lf 1103512760656707606) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2214731789) (lf 1116987274916986924) (lf 130856782774366) (lf 2214731789)) (node (lf 62125695688745) (lf 1026943867054456872) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832804037) (lf 1008916274136842312) (lf 14832804037) (lf 14832804037)) (node (lf 2007269) (lf 16443621486) (lf 2007269) (lf 2007269))) (node (node (lf 12416458903) (lf 5100797959) (lf 12416458903) (lf 12416458903)) (node (lf 11732417495893667069982) (lf 8412724198492798189612) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832803997) (lf 1144046255204073548) (lf 14832803997) (lf 14832803997)) (node (lf 3293449) (lf 7453205258689818394636) (lf 3293449) (lf 3293449))) (node (node (lf 12819112095) (lf 1053962166686400523) (lf 12819112095) (lf 12819112095)) (node (lf 118210990497987) (lf 123159664394326) (lf 118210990497987) (lf 118210990497987)) (node (lf 1876069) (lf 9372026976508780085344) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 107762206408726) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286731) (lf 3440973) (lf 936849887898239002) (lf 286731)) (node (lf 1008894837821505680) (lf 85767007567900) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 110514274869385) (lf 126459138850916) (lf 110514274869385) (lf 110514274869385)) (node (lf 127008828350631) (lf 1103472077786349576) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1138699) (lf 3473785) (lf 107763951239216) (lf 1138699)) (node (lf 8633859947400709554314) (lf 14362001448) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750363153) (lf 1026930672914726976) (lf 53331750363153) (lf 53331750363153)) (node (lf 131407411994831) (lf 1103473179177041956) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1204243) (lf 14630469643) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 109962706092076) (lf 12282388643) (lf 12282388643)) (node (lf 16711868629) (lf 9371927884122838220872) (lf 16711868629) (lf 16711868629)) (node (lf 16577781975) (lf 87970057289736) (lf 16577781975) (lf 16577781975))) (node (node (lf 120407194837147) (lf 954873081225707592) (lf 120407194837147) (lf 120407194837147)) (node (lf 13624713411) (lf 139650191573046) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862815) (lf 9372062998708729348180) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227927) (lf 104463000387596) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597579) (lf 3359067) (lf 104464342564896) (lf 1597579)) (node (lf 8338730055520019054755) (lf 128653330300956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129207314800843) (lf 100060658925622) (lf 129207314800843) (lf 129207314800843)) (node (lf 1630361895557480490) (lf 1103469879031496716) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 95118293082253) (lf 131950455947275) (lf 936857586492899398) (lf 95118293082253)) (node (lf 130303739076749) (lf 126450682822696) (lf 130303739076749) (lf 130303739076749)) (node (lf 8855446076609906933904) (lf 981901273039798336) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1657386792661942320) (lf 16443064362) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1243008891726479364) (lf 16644104312) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 135802102669479) (lf 8264961094718503436332) (lf 135802102669479) (lf 135802102669479)) (node (lf 2040033) (lf 1026937269984591948) (lf 2040033) (lf 2040033)) (node (lf 69826438225983) (lf 104462731952136) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214830093) (lf 126452897726540) (lf 2214830093) (lf 2214830093)) (node (lf 55531042054213) (lf 119860189937736) (lf 55531042054213) (lf 55531042054213)) (node (lf 193520556818512) (lf 9150621006130030886998) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227943) (lf 7305604288900155785236) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 3457381) (lf 12349374500) (lf 9463472261)) (node (lf 56628540153895) (lf 9371846795140289593372) (lf 56628540153895) (lf 56628540153895)) (node (lf 1695823) (lf 954863182198439990) (lf 1695823) (lf 1695823)) (node (lf 15906726117) (lf 1103492969312894996) (lf 15906726117) (lf 15906726117))) (node (node (lf 1302667) (lf 9060319272) (lf 114362363281476) (lf 1302667)) (node (lf 7449600047) (lf 963886874261880872) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 1053965465221333056) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 16443277380) (lf 2023669) (lf 2023669))) (node (node (lf 84023517546408279781031942) (lf 981884783653765174) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12752076954) (lf 981879282807177260) (lf 12752076954) (lf 12752076954)) (node (lf 122610245001371) (lf 1035951066443415628) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 82472767504396) (lf 3195139) (lf 3195139))) (node (node (lf 2214846491) (lf 1144030862041055243) (lf 2214846491) (lf 2214846491)) (node (lf 8412670170696942895236) (lf 16643981388) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778806307) (lf 9150621008329054142554) (lf 6778806307) (lf 6778806307)) (node (lf 3244337) (lf 8191291198819703324692) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122439) (lf 3342703) (lf 108862791794726) (lf 1122439)) (node (lf 22542605918217) (lf 9371954881531346681884) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972619) (lf 8634058111277509328950) (lf 14966972619) (lf 14966972619)) (node (lf 61030076833839) (lf 134702523695130) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3288473609) (lf 1105984) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446953) (lf 1117015860944044072) (lf 62126769446953) (lf 62126769446953)) (node (lf 47834326425623) (lf 1117002666804346952) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147495) (lf 7674476113383164837896) (lf 8121147495) (lf 8121147495))) (node (node (lf 1515671) (lf 116557561364544) (lf 1515671) (lf 1515671)) (node (lf 12819292319) (lf 9371972904725949218860) (lf 12819292319) (lf 12819292319)) (node (lf 53332690034767) (lf 8855401042256591503444) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244301) (lf 7305658327697637818380) (lf 3244301) (lf 3244301))) (node (node (lf 14966579355) (lf 1144034160575987723) (lf 14966579355) (lf 14966579355)) (node (lf 118211393151171) (lf 131955757547606) (lf 118211393151171) (lf 118211393151171)) (node (lf 195719848296484) (lf 9371981942711529554020) (lf 195719848296484) (lf 195719848296484)) (node (lf 3342661) (lf 114359276273686) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 108861986488346) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 94568469331996) (lf 2886000675) (lf 2886000675)) (node (lf 14027399365) (lf 139653278580836) (lf 14027399365) (lf 14027399365)) (node (lf 135805189808295) (lf 134702523547656) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 614411) (lf 3219847) (lf 130853695766576) (lf 614411)) (node (lf 3020251173) (lf 15435874344) (lf 3020251173) (lf 3020251173)) (node (lf 101553901350691461298454544) (lf 1144024264971190336) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 140203773452495) (lf 1103490771363348516) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3422773267) (lf 15033524320) (lf 3422773267) (lf 3422773267)) (node (lf 1499191) (lf 119858310889516) (lf 1499191) (lf 1499191)) (node (lf 1843415) (lf 9371954905720602493000) (lf 1843415) (lf 1843415)) (node (lf 2039929) (lf 7305658325498614562824) (lf 2039929) (lf 2039929))) (node (node (lf 10671579283) (lf 1026930675263766600) (lf 10671579283) (lf 10671579283)) (node (lf 14161600707) (lf 14362001472) (lf 14161600707) (lf 14161600707)) (node (lf 140202699612367) (lf 8634058128869695373398) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162395) (lf 7674755338759085572108) (lf 3162395) (lf 3162395)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 108862389141536) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 7896026204447548293148) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1053962173398212746) (lf 1008906378532094006) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 131407546245291) (lf 134702523580428) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 774704907479523466) (lf 10470121500) (lf 13557497930) (lf 774704907479523466)) (node (lf 1062944631225090188) (lf 954873077803057192) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107603027) (lf 1080980466318344256) (lf 6107603027) (lf 6107603027)) (node (lf 132507057660081) (lf 134702926594110) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 117108525670547) (lf 17046683659) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 1008900880973955116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 1117009263874179148) (lf 52232909840411) (lf 52232909840411)) (node (lf 1720444884026638398) (lf 108860778528776) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 86322065875085) (lf 131950724382796) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926090784102505085681668) (lf 128656283091016) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321437) (lf 9371999949413457674326) (lf 15101321437) (lf 15101321437)) (node (lf 3375401) (lf 87970862596116) (lf 3375401) (lf 3375401)))) (node (node (node (lf 10000375941) (lf 3408231) (lf 108862657576996) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 1144000075715411996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449747535) (lf 1035927976699068470) (lf 7449747535) (lf 7449747535)) (node (lf 15906676909) (lf 1103473178237517846) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433735) (lf 125353386082344) (lf 111063962566726) (lf 1433735)) (node (lf 16040468655) (lf 981902372551442472) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 1035953265466703936) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 1103496271471706186) (lf 2023651) (lf 2023651))) (node (node (lf 12282224791) (lf 1053942375476805643) (lf 12282224791) (lf 12282224791)) (node (lf 532509) (lf 1144008871808434220) (lf 532509) (lf 532509)) (node (lf 999920078253801626) (lf 1035953265466703948) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3318163) (lf 7231817308207136849932) (lf 3318163) (lf 3318163))) (node (node (lf 2080595991) (lf 1035945571099918422) (lf 2080595991) (lf 2080595991)) (node (lf 47833655337027) (lf 123159530176596) (lf 47833655337027) (lf 47833655337027)) (node (lf 15369789635) (lf 9372063002007264231514) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 828747003898052630) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3457393) (lf 130853024677926) (lf 1122313)) (node (lf 1333091880732508168) (lf 11543085096) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 16040845519) (lf 8855446061760190873654) (lf 16040845519) (lf 16040845519)) (node (lf 110621361578709332567638062) (lf 1103472079396962336) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5436219409) (lf 13422362635) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833297) (lf 1053968763756265512) (lf 132503030833297) (lf 132503030833297)) (node (lf 12618104422856248672278) (lf 9150539933640156676168) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8523800663) (lf 828743704423596040) (lf 8523800663) (lf 8523800663))) (node (node (lf 1220745) (lf 119856096297024) (lf 1220745) (lf 1220745)) (node (lf 140200551833775) (lf 12214337590) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690001951) (lf 8634103163766457532500) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211535) (lf 7453250294686092181516) (lf 3211535) (lf 3211535))) (node (node (lf 1318945) (lf 1080987064931844192) (lf 1318945) (lf 1318945)) (node (lf 8486466154191170060422) (lf 125358956118106) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1099008066820260004) (lf 9150639029324633423974) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3293511) (lf 6272613645666841002010) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 90170691190816) (lf 1335429)) (node (lf 11476967587) (lf 109961632350236) (lf 11476967587) (lf 11476967587)) (node (lf 936859236700815496) (lf 139653412798566) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1108012517094375590) (lf 1103492968507588616) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1663115) (lf 3408255) (lf 999903583229689918) (lf 1663115)) (node (lf 3020201997) (lf 17046683688) (lf 3020201997) (lf 3020201997)) (node (lf 132506252353737) (lf 123151745384512) (lf 132506252353737) (lf 132506252353737)) (node (lf 8855513644349823500462) (lf 16443015204) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161191059) (lf 15435874315) (lf 14161191059) (lf 14161191059)) (node (lf 11437260579116744491030) (lf 128654404042796) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101239497) (lf 9371972920119112007752) (lf 15101239497) (lf 15101239497)) (node (lf 3080313) (lf 96766150443016) (lf 3080313) (lf 3080313))) (node (node (lf 1286173) (lf 1144024265575612488) (lf 1286173) (lf 1286173)) (node (lf 8338874188302428700867) (lf 15435874368) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9371954918371161194702) (lf 8412724221582542372950) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3293467) (lf 8191291194421656813580) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 828753601907441700) (lf 2483101701)) (node (lf 125355869642914) (lf 1035913683047809052) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388921869) (lf 900819986133090358) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411765419) (lf 1103503963892465676) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 385035) (lf 1053928081825431563) (lf 15973417070) (lf 385035)) (node (lf 3288719399) (lf 117653516156968) (lf 3288719399) (lf 3288719399)) (node (lf 5839151123) (lf 1026938369496236096) (lf 5839151123) (lf 5839151123)) (node (lf 132507124760752) (lf 134704134553680) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 117108525670533) (lf 900819990092513334) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622839) (lf 900814488574951468) (lf 16711622839) (lf 16711622839)) (node (lf 1558295504352788506) (lf 1053959967663112268) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 140203773386943) (lf 122054918258696) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 121506840682637) (lf 1008922873824018516) (lf 121506840682637) (lf 121506840682637)) (node (lf 125908377182403) (lf 14227767372) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101305041) (lf 8486511200076538052698) (lf 15101305041) (lf 15101305041)) (node (lf 3522857) (lf 91269397528596) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13221666949) (lf 3391851) (lf 7231916401692590342182) (lf 13221666949)) (node (lf 127005875298467) (lf 8043744272225569259548) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989319) (lf 9150539923744552026166) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574827) (lf 1103489670912180246) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695919) (lf 11543085067) (lf 122059347443786) (lf 1695919)) (node (lf 12819226791) (lf 1144031961552699432) (lf 12819226791) (lf 12819226791)) (node (lf 1531270608053633044) (lf 1053968763756265536) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1859763) (lf 1103503968455868496) (lf 1859763) (lf 1859763))) (node (node (lf 118209782145171) (lf 109955995140103) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823350956087) (lf 8412679162496524402732) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853205) (lf 1080990361923141708) (lf 14832853205) (lf 14832853205)) (node (lf 3178761) (lf 8191048000041778364428) (lf 3178761) (lf 3178761))) (node (node (lf 6375596055) (lf 1144031962157006934) (lf 6375596055) (lf 6375596055)) (node (lf 98530627489893313900199942) (lf 131955623329876) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007331) (lf 9150621011627589025888) (lf 15504007331) (lf 15504007331)) (node (lf 3350935) (lf 91269531746326) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205138888510980100) (lf 3391859) (lf 111062083518506) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 1035922479140667432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750412361) (lf 9150620988537844842550) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192090831) (lf 1103486373048336416) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14026940557) (lf 1138764) (lf 14026940557) (lf 14026940557)) (node (lf 1080961229026328720) (lf 1080992560946429992) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14967038151) (lf 8486466154184659615816) (lf 14967038151) (lf 14967038151)) (node (lf 7986667575) (lf 828744803935240200) (lf 7986667575) (lf 7986667575))) (node (node (lf 1515681) (lf 125353654517824) (lf 1515681) (lf 1515681)) (node (lf 4362592289) (lf 117659958689846) (lf 4362592289) (lf 4362592289)) (node (lf 69825364451359) (lf 8634112170965712289876) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326223) (lf 96766418878476) (lf 3326223) (lf 3326223))) (node (node (lf 10625612834976808796176) (lf 1080989262411497483) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 44535120453701) (lf 136354072559706) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 9150666053121420951658) (lf 1892455) (lf 1892455)) (node (lf 3457353) (lf 6494001596149522546714) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 286725) (lf 3293515) (lf 7453277323980437848090) (lf 286725)) (node (lf 15100813469) (lf 1117024658043895920) (lf 15100813469) (lf 15100813469)) (node (lf 1477224663142137864) (lf 131956428636256) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 13208400238163494748198) (lf 1103464381204840456) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 13490004101) (lf 3408249) (lf 999900284157935664) (lf 13490004101)) (node (lf 15772000427) (lf 13422362664) (lf 15772000427) (lf 15772000427)) (node (lf 53331750395921) (lf 963880277192015936) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735759) (lf 1103503965234642976) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14027071633) (lf 14362001419) (lf 14027071633) (lf 14027071633)) (node (lf 3691405331) (lf 1144050653250650152) (lf 3691405331) (lf 3691405331)) (node (lf 9076798001593970114710) (lf 8634058121173113978952) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783975) (lf 7305604282303086018568) (lf 17114783975) (lf 17114783975))) (node (node (lf 85232590831888008332066826) (lf 139647037456448) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033730115) (lf 128655075131446) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195679) (lf 9150639019429028773972) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293461) (lf 12349177868) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597575) (lf 3408215) (lf 936849888300892192) (lf 1597575)) (node (lf 15235080355) (lf 123155772080156) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 139654083887216) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630363545429098570) (lf 1103463281961631756) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 81000834017446539126980612) (lf 1105931) (lf 999906881764573252) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 117653516058664) (lf 130303739125901) (lf 130303739125901)) (node (lf 1008921229322158224) (lf 136347495530560) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 62129856716849) (lf 1103496269055787046) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161240211) (lf 16107044875) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091735) (lf 819749695282135084) (lf 105015777091735) (lf 105015777091735)) (node (lf 2040021) (lf 9372026963314640552008) (lf 2040021) (lf 2040021)) (node (lf 1941725) (lf 999900281473581064) (lf 1941725) (lf 1941725))) (node (node (lf 1946378253) (lf 123151745384459) (lf 1946378253) (lf 1946378253)) (node (lf 55531042021443) (lf 13422395464) (lf 55531042021443) (lf 55531042021443)) (node (lf 9371950412022486253726) (lf 8634103164865969160278) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3227941) (lf 82473304375316) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3375461) (lf 96768029491236) (lf 2483200005)) (node (lf 30239321546787) (lf 8265042150715703230492) (lf 30239321546787) (lf 30239321546787)) (node (lf 1495239061920104460) (lf 8855337975369133785142) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1062978719843958954) (lf 1103475377126588436) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1302673) (lf 9060220968) (lf 122058542137406) (lf 1302673)) (node (lf 7449468971) (lf 131948912148520) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 1117012562409111616) (lf 14295916691) (lf 14295916691)) (node (lf 811091) (lf 16443228222) (lf 811091) (lf 811091))) (node (node (lf 10256777031044682629126) (lf 954863182198259723) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12013887643) (lf 9371846803936382615596) (lf 12013887643) (lf 12013887643)) (node (lf 121510733373595) (lf 1080983764853276748) (lf 121510733373595) (lf 121510733373595)) (node (lf 1148553160883421374) (lf 81373255860236) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 990878240020267148) (lf 1053958870366240852) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026937276696404162) (lf 15435874380) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6913040483) (lf 8634103167064992415834) (lf 6913040483) (lf 6913040483)) (node (lf 3440941) (lf 104463537258516) (lf 3440941) (lf 3440941)))) (node (node (node (lf 188423) (lf 3162479) (lf 104464745218086) (lf 188423)) (node (lf 1035927981531652230) (lf 8486511165991677591580) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966989007) (lf 9371909859828724056118) (lf 14966989007) (lf 14966989007)) (node (lf 69826572574767) (lf 1103469879971020826) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3288473613) (lf 1144008872681259052) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605737) (lf 1035951066443415592) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295802005) (lf 1026930672914759752) (lf 14295802005) (lf 14295802005)) (node (lf 2007253) (lf 5460866824533992112136) (lf 2007253) (lf 2007253))) (node (node (lf 1319063) (lf 9060319296) (lf 1319063) (lf 1319063)) (node (lf 11732696719620923834398) (lf 8855446056262632734764) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1008927827197329564) (lf 1144050653250650188) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3326217) (lf 87970325725196) (lf 3326217) (lf 3326217))) (node (node (lf 14966595743) (lf 1080983766396960858) (lf 14966595743) (lf 14966595743)) (node (lf 127007083520195) (lf 125358687682646) (lf 127007083520195) (lf 127007083520195)) (node (lf 195719848542276) (lf 9372063005305799114848) (lf 195719848542276) (lf 195719848542276)) (node (lf 3195205) (lf 8191246163922941165590) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286739) (lf 3457357) (lf 999900282681540634) (lf 286739)) (node (lf 1335331) (lf 1008892084880736284) (lf 1335331) (lf 1335331)) (node (lf 14027399367) (lf 128658162139236) (lf 14027399367) (lf 14027399367)) (node (lf 135805726941383) (lf 1103473177297993736) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 106507) (lf 3506553) (lf 8191246178216592326704) (lf 106507)) (node (lf 1417261) (lf 14630469672) (lf 1417261) (lf 1417261)) (node (lf 62128917192721) (lf 1053952271081603136) (lf 62128917192721) (lf 62128917192721)) (node (lf 131407411994799) (lf 134702523777060) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1543675923) (lf 14630871130) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 11543347244) (lf 12282388627) (lf 12282388627)) (node (lf 1761493) (lf 8412724213885960978504) (lf 1761493) (lf 1761493)) (node (lf 16577781943) (lf 828752500516749320) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361555) (lf 963880280480464968) (lf 10537361555) (lf 10537361555)) (node (lf 14161584323) (lf 13422362688) (lf 14161584323) (lf 14161584323)) (node (lf 122610245099727) (lf 8265123247394833252438) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277079) (lf 107761535320076) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3391835) (lf 7674728328156437577760) (lf 1335443)) (node (lf 1351717) (lf 131951865233436) (lf 1351717) (lf 1351717)) (node (lf 129207314768067) (lf 954863182198341686) (lf 129207314768067) (lf 129207314768067)) (node (lf 13355938164155175485482) (lf 1103472078054785036) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 95118293049477) (lf 10469212167) (lf 999907981276201030) (lf 95118293049477)) (node (lf 792728653582860428) (lf 128649974513704) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069898621072) (lf 1008922871206674496) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 202317723467824) (lf 1103489672657010736) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10182981046450943836164) (lf 16643981323) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015642841255) (lf 94563100786732) (lf 105015642841255) (lf 105015642841255)) (node (lf 2040009) (lf 1035944469373550668) (lf 2040009) (lf 2040009)) (node (lf 1720444884563640414) (lf 107761266884616) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1946329101) (lf 128649974611979) (lf 1946329101) (lf 1946329101)) (node (lf 55531042086981) (lf 123158724870216) (lf 55531042086981) (lf 55531042086981)) (node (lf 193520556818464) (lf 9371981935014948159574) (lf 193520556818464) (lf 193520556818464)) (node (lf 3260711) (lf 6051252713483388846100) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000343173) (lf 3506533) (lf 1071957877390688292) (lf 10000343173)) (node (lf 56628540137507) (lf 1008892084881031196) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436465227) (lf 963870381587398710) (lf 5436465227) (lf 5436465227)) (node (lf 15906726061) (lf 1103496267847827476) (lf 15906726061) (lf 15906726061))) (node (node (lf 1433739) (lf 116557292929064) (lf 122058944790596) (lf 1433739)) (node (lf 11879702699) (lf 1026937269984591912) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 1080987063388209216) (lf 14698569923) (lf 14698569923)) (node (lf 2007267) (lf 1103512763743715396) (lf 2007267) (lf 2007267))) (node (node (lf 10671546515) (lf 1008906381149601846) (lf 10671546515) (lf 10671546515)) (node (lf 11946770586) (lf 1008900880974053420) (lf 11946770586) (lf 11946770586)) (node (lf 120410684874907) (lf 1080987063388209228) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227907) (lf 6051225687487578062860) (lf 3227907) (lf 3227907))) (node (node (lf 2214846487) (lf 981902375571374166) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276495052932) (lf 17046683724) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7181492323) (lf 9371981937213971415130) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 114359142055956) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1237127) (lf 3375473) (lf 8191291208715307974694) (lf 1237127)) (node (lf 26940786663433) (lf 9150638988642703196188) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714443) (lf 9150566945342316298294) (lf 16040714443) (lf 16040714443)) (node (lf 69826438291535) (lf 1103489671180615706) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5435957257) (lf 524299) (lf 5435957257) (lf 5435957257)) (node (lf 91880723694654925561987088) (lf 1035953265466703912) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232641372183) (lf 1144024264971223112) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147479) (lf 76974940848136) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416458901) (lf 117656804573248) (lf 12416458901) (lf 12416458901)) (node (lf 17114325175) (lf 8634112148975479734316) (lf 17114325175) (lf 17114325175)) (node (lf 69825498701915) (lf 9150548947436481200212) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260685) (lf 7674593209172499939340) (lf 3260685) (lf 3260685))) (node (node (lf 12819095703) (lf 1026943869403299936) (lf 12819095703) (lf 12819095703)) (node (lf 127008023044291) (lf 136353804124246) (lf 127008023044291) (lf 127008023044291)) (node (lf 125909316706469) (lf 8855491123045232099428) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162439) (lf 122055857782806) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 7674755346455666966554) (lf 1106053)) (node (lf 3422871587) (lf 9150359765465805717532) (lf 3422871587) (lf 3422871587)) (node (lf 114912455598217) (lf 128658296356966) (lf 114912455598217) (lf 114912455598217)) (node (lf 1108016365720846534) (lf 1103486371437723656) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1155211) (lf 3416479) (lf 882809992917844030) (lf 1155211)) (node (lf 24741897609229) (lf 15704342568) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573321) (lf 116553870311488) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773452463) (lf 1103492970386636836) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10134659219) (lf 15301640203) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680279) (lf 123156845821996) (lf 34638307680279) (lf 34638307680279)) (node (lf 16711868617) (lf 8486529204579442917448) (lf 16711868617) (lf 16711868617)) (node (lf 25233924214) (lf 8191102041038283653128) (lf 25233924214) (lf 25233924214))) (node (node (lf 14698143899) (lf 1035937874518523976) (lf 14698143899) (lf 14698143899)) (node (lf 15235342531) (lf 14630469696) (lf 15235342531) (lf 15235342531)) (node (lf 140202699612319) (lf 8855419057754612645974) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195163) (lf 8191264172823892541452) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1089541) (lf 3277151) (lf 114359947362336) (lf 1089541)) (node (lf 125905692565667) (lf 8043600157037493141532) (lf 125905692565667) (lf 125905692565667)) (node (lf 1053962173196812426) (lf 1026920777310011446) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 130307900137643) (lf 1103489670241091596) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 139275) (lf 954848891969896476) (lf 999913478834339920) (lf 139275)) (node (lf 1062946280693858444) (lf 1026930672914726952) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5704933395) (lf 1117009263874179136) (lf 5704933395) (lf 5704933395)) (node (lf 132507124990160) (lf 134703329247300) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10537312389) (lf 100059853537287) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 1035922479140831276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224275530) (lf 1144030862041055308) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 140204310388959) (lf 8781541966586139164680) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 121506572230805) (lf 136348770959436) (lf 121506572230805) (lf 121506572230805)) (node (lf 97926681079912863791333380) (lf 131954818023496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025212113) (lf 9372026971011221946454) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408169) (lf 8191093040436098662420) (lf 3408169) (lf 3408169)))) (node (node (node (lf 11074117765) (lf 3424615) (lf 114360215797796) (lf 11074117765)) (node (lf 88859811120685952419553286) (lf 7896161312436369653788) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5302214727) (lf 1080963973643862070) (lf 5302214727) (lf 5302214727)) (node (lf 1080994218402152620) (lf 1103475377260806166) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1695879) (lf 126452897726504) (lf 114362497499206) (lf 1695879)) (node (lf 11745452199) (lf 1035945568885194792) (lf 11745452199) (lf 11745452199)) (node (lf 46734814781461) (lf 1053967664244621376) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023635) (lf 1103503968053215306) (lf 2023635) (lf 2023635))) (node (node (lf 14429708439) (lf 1080963973643681803) (lf 14429708439) (lf 14429708439)) (node (lf 368669) (lf 7896161321232462676012) (lf 368669) (lf 368669)) (node (lf 990912328639266970) (lf 1080989262411497548) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3482023) (lf 7305604284502109274124) (lf 3482023) (lf 3482023))) (node (node (lf 4228112411) (lf 1053959969609433174) (lf 4228112411) (lf 4228112411)) (node (lf 56629748359235) (lf 125358553464916) (lf 56629748359235) (lf 56629748359235)) (node (lf 15369789603) (lf 8486529217773582450784) (lf 15369789603) (lf 15369789603)) (node (lf 3473719) (lf 6125039690877872898070) (lf 3473719) (lf 3473719)))) (node (node (node (lf 40134925950981) (lf 3482023) (lf 96768432144426) (lf 40134925950981)) (node (lf 1333091880732491784) (lf 94562295316520) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 8781650092566125297862) (lf 9150593966940080570422) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110621361578709332299202606) (lf 1103473178908606496) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 9731940489) (lf 13422911560) (lf 9731940489) (lf 9731940489)) (node (lf 97318457409680) (lf 1080990361923141672) (lf 97318457409680) (lf 97318457409680)) (node (lf 12618104419007622332438) (lf 9371900862525073948744) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523800631) (lf 7305577260705321746440) (lf 8523800631) (lf 8523800631))) (node (node (lf 1515669) (lf 123154362794048) (lf 1515669) (lf 1515669)) (node (lf 140200551833759) (lf 109963377180726) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825498701903) (lf 8855464092651374805076) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244303) (lf 93467883945996) (lf 3244303) (lf 3244303))) (node (node (lf 53330676293663) (lf 1080987063388209163) (lf 53330676293663) (lf 53330676293663)) (node (lf 8486466157489772093574) (lf 126458467762266) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1099004218327990436) (lf 9371999958209550696550) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342663) (lf 7305631313796454940698) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 91270202834976) (lf 1597573)) (node (lf 12013838499) (lf 10469605404) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 131957099724906) (lf 1663051) (lf 1663051)) (node (lf 1108016365720617126) (lf 1103496267042521096) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1155085) (lf 3441023) (lf 12752191550) (lf 1155085)) (node (lf 11068262641749675245580) (lf 963870381587218472) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 123709085524113) (lf 125351037075520) (lf 123709085524113) (lf 123709085524113)) (node (lf 9372026984762365821102) (lf 1103512761596231716) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10403111059) (lf 15704342535) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 131952938975276) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711950549) (lf 9371981927318366765128) (lf 16711950549) (lf 16711950549)) (node (lf 16712130745) (lf 882806691161735176) (lf 16712130745) (lf 16712130745))) (node (node (lf 18143888236565) (lf 116557292929100) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 15704342592) (lf 1613893) (lf 1613893)) (node (lf 8265145767599913156766) (lf 8486511197877514797142) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3178785) (lf 114358605185036) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 91270471270436) (lf 4630585349)) (node (lf 125355399856260) (lf 1116978477548437532) (lf 125355399856260) (lf 125355399856260)) (node (lf 42336231399437) (lf 8043681236124437119030) (lf 42336231399437) (lf 42336231399437)) (node (lf 129207851638955) (lf 16442818572) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 385055) (lf 1116978478555529244) (lf 107764890763326) (lf 385055)) (node (lf 4228259887) (lf 123151745384488) (lf 4228259887) (lf 4228259887)) (node (lf 6107586579) (lf 1080981565829988416) (lf 6107586579) (lf 6107586579)) (node (lf 132506990543024) (lf 134705074077790) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 954848892909928580) (lf 100060658843655) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16644513974) (lf 7822320301741961707564) (lf 16644513974) (lf 16644513974)) (node (lf 12765570287405265141786) (lf 1080981565829988428) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 140204243271902) (lf 130851011411976) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 121506572181645) (lf 1026937272333533268) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377215173) (lf 14362001484) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101304993) (lf 8634085152666482901082) (lf 15101304993) (lf 15101304993)) (node (lf 3162411) (lf 96766955749396) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221798021) (lf 3441003) (lf 7305703377987562766374) (lf 13221798021)) (node (lf 127005875364007) (lf 9150548916650155622428) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449731143) (lf 8043744286519220420662) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929871) (lf 1103496267982045206) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7600842271574581133446) (lf 954857684640038923) (lf 122059750096976) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 1026940568519524392) (lf 16040452263) (lf 16040452263)) (node (lf 186922681532436) (lf 1080992560946430016) (lf 186922681532436) (lf 186922681532436)) (node (lf 1728691) (lf 16443375696) (lf 1728691) (lf 1728691))) (node (node (lf 7896026205551422750854) (lf 109960223064128) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 69823350956063) (lf 9150548925446248644652) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832853149) (lf 1144040757645852748) (lf 14832853149) (lf 14832853149)) (node (lf 3211529) (lf 6051252709085342334988) (lf 3211529) (lf 3211529))) (node (node (lf 6375858207) (lf 1144031961552699403) (lf 6375858207) (lf 6375858207)) (node (lf 98531217785703672605851654) (lf 136353669906516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772442819) (lf 9371981940512506298464) (lf 15772442819) (lf 15772442819)) (node (lf 3408193) (lf 96767089967126) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760605864921497911300) (lf 3424627) (lf 8191291210914331230250) (lf 79791760605864921497911300)) (node (lf 10994736874783047434250) (lf 1080958476085461032) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62127843434569) (lf 9150666024534118629430) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192090799) (lf 1103489671583268896) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10805715081) (lf 14228185172) (lf 10805715081) (lf 10805715081)) (node (lf 131953275027600) (lf 1117021358502264872) (lf 131953275027600) (lf 131953275027600)) (node (lf 16577716439) (lf 8634040106774604464200) (lf 16577716439) (lf 16577716439)) (node (lf 17114800375) (lf 7305586267904576503816) (lf 17114800375) (lf 17114800375))) (node (node (lf 1515657) (lf 126452897726528) (lf 1515657) (lf 1515657)) (node (lf 35738356162593) (lf 119858981978166) (lf 35738356162593) (lf 35738356162593)) (node (lf 105784551419033653416149022) (lf 8855473099850629562452) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178773) (lf 882806691430170636) (lf 3178773) (lf 3178773))) (node (node (lf 10625756950164884652048) (lf 1080990363466727526) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 40136939708425) (lf 139652607492186) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029808365639) (lf 9372063010803357253738) (lf 61029808365639) (lf 61029808365639)) (node (lf 3490121) (lf 7453232287984164061210) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 548869) (lf 3375437) (lf 882806692369694746) (lf 548869)) (node (lf 123705863938193) (lf 1144046255204073483) (lf 123705863938193) (lf 123705863938193)) (node (lf 114912455614661) (lf 136354475212896) (lf 114912455614661) (lf 114912455614661)) (node (lf 108203214782563297027211302) (lf 1103466580228128776) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13490069641) (lf 3424633) (lf 12349472816) (lf 13490069641)) (node (lf 15772016811) (lf 622632) (lf 15772016811) (lf 15772016811)) (node (lf 62127843418129) (lf 981894675969933376) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203907735727) (lf 16442982432) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14027202705) (lf 14362435670) (lf 14027202705) (lf 14027202705)) (node (lf 1378131176212152338) (lf 100067101294636) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 15101255893) (lf 8855419050058031251528) (lf 15101255893) (lf 15101255893)) (node (lf 17114783959) (lf 84671522357256) (lf 17114783959) (lf 17114783959))) (node (node (lf 87421711769747) (lf 139646432968715) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033746499) (lf 131953610063926) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862871) (lf 9371999948313946046548) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162391) (lf 7453340366678639755276) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204363) (lf 3424599) (lf 999900283084193824) (lf 1204363)) (node (lf 12013887651) (lf 125354795368476) (lf 12013887651) (lf 12013887651)) (node (lf 120410416439491) (lf 139654620758136) (lf 120410416439491) (lf 120410416439491)) (node (lf 1630363545429098538) (lf 1103464381473275916) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 86321394720901) (lf 9060220939) (lf 13154844740) (lf 86321394720901)) (node (lf 97318390243469) (lf 119852807749672) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080978823360086160) (lf 139646433067072) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 202317723713616) (lf 16443031590) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 7748434236364146507923) (lf 16107266160) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 7822239236948668891180) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711950537) (lf 9372062992111659581512) (lf 16711950537) (lf 16711950537)) (node (lf 16376496348) (lf 12349145096) (lf 16376496348) (lf 16376496348))) (node (node (lf 18143888187405) (lf 125353386082380) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734412161093) (lf 116561655005256) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 9371972927815693402198) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 6051225691885624573972) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3391845) (lf 891813892295540772) (lf 4630683653)) (node (lf 30239724216359) (lf 8412616103305648078876) (lf 30239724216359) (lf 30239724216359)) (node (lf 1495237412451287052) (lf 9150485880549023481910) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1071985919098699946) (lf 134702523645972) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1433745) (lf 109960223064104) (lf 130854635290686) (lf 1433745)) (node (lf 4228243495) (lf 136347495530536) (lf 4228243495) (lf 4228243495)) (node (lf 14698602707) (lf 1026943867054456896) (lf 14698602707) (lf 14698602707)) (node (lf 811059) (lf 1103496271069052996) (lf 811059) (lf 811059))) (node (node (lf 10256777044238822162438) (lf 963870384875814966) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12752142506) (lf 954857684640301100) (lf 12752142506) (lf 12752142506)) (node (lf 122610245066955) (lf 1117012562409111628) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162371) (lf 5682272791614206427148) (lf 3162371) (lf 3162371))) (node (node (lf 990879889489035404) (lf 1080980467862077524) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 954873085387358340) (lf 15704342604) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7181475939) (lf 8855464095949909688410) (lf 7181475939) (lf 7181475939)) (node (lf 3522861) (lf 107762072190996) (lf 3522861) (lf 3522861)))) (node (node (node (lf 319495) (lf 3285391) (lf 107763280150566) (lf 319495)) (node (lf 8486322024707295297670) (lf 8855446047466539712540) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040730831) (lf 8412697182392592056374) (lf 16040730831) (lf 16040730831)) (node (lf 69826438324327) (lf 1103472078994309146) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5435957261) (lf 12214951990) (lf 5435957261) (lf 5435957261)) (node (lf 62125695672361) (lf 1053965465221333032) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002017000365523092) (lf 1035937872303718472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 5682227753418909384712) (lf 2023543) (lf 2023543))) (node (node (lf 12416376969) (lf 5100797963) (lf 12416376969) (lf 12416376969)) (node (lf 11732696719070564040734) (lf 9150593961442522431532) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1826911) (lf 8412679184486756958292) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 7674584201973245181964) (lf 3178765) (lf 3178765))) (node (node (lf 10671579287) (lf 1080983764853276683) (lf 10671579287) (lf 10671579287)) (node (lf 127007486189767) (lf 126458199326806) (lf 127007486189767) (lf 127007486189767)) (node (lf 195719848542244) (lf 8855473108646722584676) (lf 195719848542244) (lf 195719848542244)) (node (lf 3227973) (lf 108861718052886) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548883) (lf 3490125) (lf 12349292570) (lf 548883)) (node (lf 2617548835) (lf 1053928081825529884) (lf 2617548835) (lf 2617548835)) (node (lf 114912455614601) (lf 131956697071716) (lf 114912455614601) (lf 114912455614601)) (node (lf 135805726941351) (lf 1103475376321282056) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 221195) (lf 3539321) (lf 108863462883376) (lf 221195)) (node (lf 26941055131685) (lf 15033172008) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553310987325458780586000) (lf 1080973869248479296) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140203773485263) (lf 1103486373316771876) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1812111379) (lf 15033491552) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 116559775957036) (lf 1466531) (lf 1466531)) (node (lf 15101255881) (lf 8486511190180933402696) (lf 15101255881) (lf 15101255881)) (node (lf 16577650871) (lf 90169080578056) (lf 16577650871) (lf 16577650871))) (node (node (lf 120407060603027) (lf 981894678989979720) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235326147) (lf 622656) (lf 15235326147) (lf 15235326147)) (node (lf 140202699612375) (lf 8412697199984778100822) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293463) (lf 8191246158425383026700) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597587) (lf 3440987) (lf 107762877497376) (lf 1597587)) (node (lf 55528088969251) (lf 136349911810076) (lf 55528088969251) (lf 55528088969251)) (node (lf 981897982089117834) (lf 963870381587300406) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407546245347) (lf 1103473177566429196) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 702640716170477700) (lf 10470088732) (lf 13289062470) (lf 702640716170477700)) (node (lf 1062946280693907620) (lf 136347495432232) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728595) (lf 1026937269984591936) (lf 1728595) (lf 1728595)) (node (lf 132507192107185) (lf 1103496269726875696) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10537312403) (lf 16644137080) (lf 10537312403) (lf 10537312403)) (node (lf 105015642841239) (lf 954857684640202796) (lf 105015642841239) (lf 105015642841239)) (node (lf 1117015867253227720) (lf 1053958868151468108) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1720444884563640382) (lf 7453376393276635529224) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 88521223397517) (lf 131950455947340) (lf 88521223397517) (lf 88521223397517)) (node (lf 55530505150469) (lf 125357748158536) (lf 55530505150469) (lf 55530505150469)) (node (lf 1585320401457250336) (lf 8855491115348650704982) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309863) (lf 6125039689778361270292) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 3539301) (lf 104464611000356) (lf 11074084997)) (node (lf 56628540203047) (lf 1080949679992700956) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436465223) (lf 981884780365316150) (lf 5436465223) (lf 5436465223)) (node (lf 16175177957) (lf 16442884116) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695883) (lf 117656804573224) (lf 7674755370644922777670) (lf 1695883)) (node (lf 11879702695) (lf 1035944469373550632) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 1117015860944044096) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 1103496271203270726) (lf 2007251) (lf 2007251))) (node (node (lf 12282159251) (lf 1008906378532012043) (lf 12282159251) (lf 12282159251)) (node (lf 104465551409306) (lf 1053936877918847020) (lf 104465551409306) (lf 104465551409306)) (node (lf 999920078253867210) (lf 1117015860944044108) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260675) (lf 6125012663782550487052) (lf 3260675) (lf 3260675))) (node (node (lf 4228128799) (lf 1008923973335646294) (lf 4228128799) (lf 4228128799)) (node (lf 1026937276696404100) (lf 117661971955796) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15504023779) (lf 9371999951612480929882) (lf 15504023779) (lf 15504023779)) (node (lf 3309875) (lf 122055723565076) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1368199) (lf 3408241) (lf 114360350015526) (lf 1368199)) (node (lf 26940786647049) (lf 9371999917527620468764) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972615) (lf 9371927874227233570870) (lf 14966972615) (lf 14966972615)) (node (lf 69826438291503) (lf 1103496268250480666) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3288604689) (lf 1138752) (lf 3288604689) (lf 3288604689)) (node (lf 91882494649641645491191824) (lf 1080989262411497512) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 65426780905495) (lf 8265096218100487585864) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147447) (lf 5682263782215928414216) (lf 8121147447) (lf 8121147447))) (node (node (lf 1319061) (lf 119852807749639) (lf 1319061) (lf 1319061)) (node (lf 17114325167) (lf 8855491092258906521644) (lf 17114325167) (lf 17114325167)) (node (lf 53332690001999) (lf 8634058127770183745620) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293453) (lf 91268860657676) (lf 3293453) (lf 3293453))) (node (node (lf 14966579351) (lf 1035951068658057312) (lf 14966579351) (lf 14966579351)) (node (lf 7896134315035445444742) (lf 139652339056726) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307497435301) (lf 9150639028225121796196) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211591) (lf 6051252716781923729434) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 8191291202118238208026) (lf 1138821)) (node (lf 6644097059) (lf 100066027552796) (lf 6644097059) (lf 6644097059)) (node (lf 13490495625) (lf 131956831289446) (lf 13490495625) (lf 13490495625)) (node (lf 1108016365720846502) (lf 1103489669972656136) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1269899) (lf 3359103) (lf 891817192172601406) (lf 1269899)) (node (lf 3020251149) (lf 16107044904) (lf 3020251149) (lf 3020251149)) (node (lf 132505178595529) (lf 117653516156992) (lf 132505178595529) (lf 132505178595529)) (node (lf 9372026984762366017742) (lf 1103496268921569316) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10403094675) (lf 15301959780) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 125355869110316) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761481) (lf 8855464086054305038408) (lf 1761481) (lf 1761481)) (node (lf 25233924214) (lf 91268592222216) (lf 25233924214) (lf 25233924214))) (node (node (lf 14698111123) (lf 1053952271081603083) (lf 14698111123) (lf 14698111123)) (node (lf 14161633475) (lf 15033172032) (lf 14161633475) (lf 14161633475)) (node (lf 140202699579599) (lf 9150566962934502342742) (lf 140202699579599) (lf 140202699579599)) (node (lf 3244315) (lf 111060070252556) (lf 3244315) (lf 3244315)))) (node (node (node (lf 872488965) (lf 3318163) (lf 122056528871456) (lf 872488965)) (node (lf 125905692565637) (lf 8264961085922410414108) (lf 125905692565637) (lf 125905692565637)) (node (lf 8634058124478159274122) (lf 1053942375476887606) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411962059) (lf 1103492968776024076) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 253969) (lf 954848888546885643) (lf 13960151120) (lf 253969)) (node (lf 1433647) (lf 1117002666804314152) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 981902372551442496) (lf 6107619411) (lf 6107619411)) (node (lf 132507124990128) (lf 134703463465030) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14295474325) (lf 100064618348598) (lf 14295474325) (lf 14295474325)) (node (lf 9076626847213796245654) (lf 1053936877918748716) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224275482) (lf 981902372551442508) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 140204310388927) (lf 111059801817096) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 121506572230797) (lf 139646433067019) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111478853827) (lf 136352864600136) (lf 117111478853827) (lf 117111478853827)) (node (lf 15101321425) (lf 9372062999808240975958) (lf 15101321425) (lf 15101321425)) (node (lf 3424553) (lf 90169885884436) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221601413) (lf 3457383) (lf 122056797306916) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 8043735265026314502172) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989323) (lf 1116992771199696950) (lf 6375989323) (lf 6375989323)) (node (lf 1957999) (lf 134702523662358) (lf 1957999) (lf 1957999))) (node (node (lf 1433759) (lf 136348770959400) (lf 122059079008326) (lf 1433759)) (node (lf 12819226795) (lf 1053959967663112232) (lf 12819226795) (lf 12819226795)) (node (lf 186922681647172) (lf 1080989262411497536) (lf 186922681647172) (lf 186922681647172)) (node (lf 2023603) (lf 16443326538) (lf 2023603) (lf 2023603))) (node (node (lf 14429905047) (lf 1116992772475125814) (lf 14429905047) (lf 14429905047)) (node (lf 1564735) (lf 8043735273822407524396) (lf 1564735) (lf 1564735)) (node (lf 999919527894007962) (lf 1117018059967332428) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3514795) (lf 7453178237092054122508) (lf 3514795) (lf 3514795))) (node (node (lf 6375596059) (lf 1053959967663112203) (lf 6375596059) (lf 6375596059)) (node (lf 47834058006599) (lf 126458065109076) (lf 47834058006599) (lf 47834058006599)) (node (lf 15772475619) (lf 9371972933313251541088) (lf 15772475619) (lf 15772475619)) (node (lf 3162431) (lf 87970996813846) (lf 3162431) (lf 3162431)))) (node (node (node (lf 40134926016521) (lf 3506545) (lf 12349423658) (lf 40134926016521)) (node (lf 1400875) (lf 1008900880973791272) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 8855464076158700388406) (lf 1712209) (lf 1712209)) (node (lf 132507192090855) (lf 1103475377931894816) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10805715085) (lf 622599) (lf 10805715085) (lf 10805715085)) (node (lf 131953275027628) (lf 1117019159478976552) (lf 131953275027628) (lf 131953275027628)) (node (lf 14967038163) (lf 8043744296414825070664) (lf 14967038163) (lf 14967038163)) (node (lf 7986798679) (lf 8191020976244990836744) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416458889) (lf 123151745286155) (lf 12416458889) (lf 12416458889)) (node (lf 1144019320927797406) (lf 12214435894) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 69825498701855) (lf 9150611997831264501844) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260687) (lf 7453277316283856453644) (lf 3260687) (lf 3260687))) (node (node (lf 53330676293661) (lf 1144037459110920203) (lf 53330676293661) (lf 53330676293661)) (node (lf 8486466157489704943750) (lf 128657491050586) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074083391570215076) (lf 9150666050922397696102) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408201) (lf 7453205266386399789082) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1138823) (lf 3473749) (lf 828759099197227040) (lf 1138823)) (node (lf 15235063971) (lf 116558702215196) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 136355146301546) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870067985174806694) (lf 1103503963624030216) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 42334217805837) (lf 3473791) (lf 891820490707484740) (lf 42334217805837)) (node (lf 97318390292645) (lf 1008906378532012072) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178546321) (lf 126450682921024) (lf 132505178546321) (lf 132505178546321)) (node (lf 9372026984762097385646) (lf 134702523793446) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12013723795) (lf 15704580202) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503480342) (lf 136350985551916) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1843413) (lf 9150639012831959007304) (lf 1843413) (lf 1843413)) (node (lf 136905708437688) (lf 891813890416492552) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 18143888236557) (lf 117656804573260) (lf 18143888236557) (lf 18143888236557)) (node (lf 46734143692867) (lf 16107044928) (lf 46734143692867) (lf 46734143692867)) (node (lf 9371954918371161194654) (lf 8634085150467459645526) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3211553) (lf 8781587004781436207116) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1409392645) (lf 3473761) (lf 6494019616045590200356) (lf 1409392645)) (node (lf 1026915284114751620) (lf 1144000075715313692) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 8265042165009354391606) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071986469458690250) (lf 1103512759985618956) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 81605370723245044590002182) (lf 1105960) (lf 108864402407486) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 125351037075496) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 1008926169741606976) (lf 14430150867) (lf 14430150867)) (node (lf 974947) (lf 2007224) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 100064618446902) (lf 1237015) (lf 1237015)) (node (lf 12819259563) (lf 7896107278036934131756) (lf 12819259563) (lf 12819259563)) (node (lf 122610379350219) (lf 1117010363385823308) (lf 122610379350219) (lf 122610379350219)) (node (lf 140204243271870) (lf 6051198665889813790732) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 720662262378037388) (lf 1035944471588290644) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 117111478853765) (lf 14630469708) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101206689) (lf 8855446081551400173658) (lf 15101206689) (lf 15101206689)) (node (lf 3195179) (lf 891813891221798932) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7231862348606289805445) (lf 3457387) (lf 96768163708966) (lf 7231862348606289805445)) (node (lf 819750800901554310) (lf 9371909845535072895004) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449862223) (lf 8486466144289054965814) (lf 7449862223) (lf 7449862223)) (node (lf 62129856929839) (lf 1103503964563554326) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1187857) (lf 1035922481624170540) (lf 8781650092559614853200) (lf 1187857)) (node (lf 16040583343) (lf 1035947767908483112) (lf 16040583343) (lf 16040583343)) (node (lf 14295916741) (lf 1117024657037197376) (lf 14295916741) (lf 14295916741)) (node (lf 1108019663920054450) (lf 1103512764549021776) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10805764245) (lf 109955995140107) (lf 10805764245) (lf 10805764245)) (node (lf 69823216672815) (lf 8412697176895033917484) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101305045) (lf 1117021358502264908) (lf 15101305045) (lf 15101305045)) (node (lf 3227913) (lf 6125039685380314759180) (lf 3227913) (lf 3227913))) (node (node (lf 10805829787) (lf 1008926169741606923) (lf 10805829787) (lf 10805829787)) (node (lf 98531217821732469624815622) (lf 139652204838996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772442787) (lf 9150639026026098540640) (lf 15772442787) (lf 15772442787)) (node (lf 3506497) (lf 936849887629803542) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740205152082650513412) (lf 3506547) (lf 122057199960106) (lf 9740205152082650513412)) (node (lf 11745468587) (lf 1116987273641295912) (lf 11745468587) (lf 11745468587)) (node (lf 53331750395977) (lf 9372062982216054931510) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735783) (lf 1103490771094913056) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11879456905) (lf 14227767307) (lf 11879456905) (lf 11879456905)) (node (lf 131953275011216) (lf 1144042956669141032) (lf 131953275011216) (lf 131953275011216)) (node (lf 14967038103) (lf 9150548940839411433544) (lf 14967038103) (lf 14967038103)) (node (lf 16712130791) (lf 82472499068936) (lf 16712130791) (lf 16712130791))) (node (node (lf 828750302433935496) (lf 128649974513675) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 4362477601) (lf 123157516910646) (lf 4362477601) (lf 4362477601)) (node (lf 123710025195735) (lf 9150621005030519259220) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195157) (lf 909828289194442764) (lf 3195157) (lf 3195157))) (node (node (lf 10805829789) (lf 1144040758250029158) (lf 10805829789) (lf 10805829789)) (node (lf 44535120453641) (lf 125359358771296) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029808136231) (lf 9372063014101892137072) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162443) (lf 7453250302382673575962) (lf 3162443) (lf 3162443)))))))
set_option maxRecDepth 524288 in
private def p37057 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x219c41a47a390ce1e8a3a5c8930e951f3e44987e48d9321fc364474f90f21b22183c7cf060d004e3a780128e9b1d34009474b8e96004a3a3c747002545be033916ea40b04448c0c065230145162b19144a3ff072c8ff519f80de467a898c099226144be04c912ea1ff01c487f442f813610ba058c095016117ce37185f284bf01bc12f4431813610c221ac09b0869099e037826684c701bc131426180de0982132c06f04c90a2e04c828a87e301c41f8415d80da0572057c095015d02ce04a80b28be31b8c2f845f98dc617e22fac6e30be917de37185f689cf1b94273408980d6022238fc6e10e3d43c604b90f08333025c0cc43f380e20fca1fac07107e90fbe03883eea2270e44889510b809e442a876c06f21d9480e3d081faa4030a3411c51ff811e043c0ce8182a3fb1774019518381d6460a8d6c1d500ce0c648d643f780e20fda8fdc5a10b4647e62638554a3ef193415851f58cf21d0a3ecc8370fb147ce3b3879391221e4a8f8c10d028547be01783cca3db025c0f591de882b00bc00c8415079547ae0f080dca3d300c41e651e7843208f28f2c14f024d478e16c86a08eef01ac0278088817f1ddc05f51e1820e118c06e51df820e477623280dc8ea71d4c05251db82561e0e4338782a3b30df40fd51d789361af28eac7ed0eb5474e6e78dbd0ae2364a12ac255017d45be160916ea3a31fbc400c8931001461e04c82cd01b910ce04d843296070bcc06e4afb817e461c0a24437813610da57acaf515f6199c58151cf80de0b3c06e448f8802123a0a5c1d5011e052a8e6c5a70925472e23285a480070c64001414b82220c640a551c981920bf28e3c037014947162268063070e0ffc1ee4811902212423bdc77b017d0d9e3958366a387018c0a251798c46109240ac75f10291dc63b880be90f7225443d86c88f5f018c135803b00f11ea63af87ca8f1f16a4249400d818a035c39586750d460bf2001c063000620dc3d78251001a00148bc400380c61d8c3c7800284ab1ea412a51c18f161e5a8bec013017e45f43a547c3906e1f0a8dfc2d30d4146f606d84aa8fcf22043f351bb84360ac23fac7db0fe91d4e3a980bea373015415191b7843608e23b9c773017d46d616986b4a36703e417a479984321e628d8c06301c2028403d91af8ebe1daa8d6c111028546ae25b85690a6d46a62b48dd6a2d301bc8b451a78966135a13cc09104f1469613887b911151dbe3e188370edd468e07c82a705e94686374856d22c1467e167825e8f7321d43dc47578eae20828b4c2cf22d1467625685aca337226c416c8951059466632b8616a32f16b42568718910f222444347798ef202fa40dc8951035465637985710e61464e20986bc912f226444b9156a323119c06e47bd91221ef28c2c2130bfe095a3d5c8810f551d7e440875ea307019c13691828297019405f91870295460e01c80788ed3224c3b447f3a1e621123dfc8930f7d1ea68c287aa8ea71dc444887668e931ea43d787490ea61d6c3f991828eeb1dd405f5183a30601f28c7c7af106e1fca001c0790006050a8c6c09b2317118406e5189a30e02fa3a8c751017d1e2e440878aa30f1e2c8c2c8810ee91d463a887768f9b1d4c3e65183800e0f723c3c8910f0d1e6616d806f0646097a3c6c8670f311d463a8878d028545d68ba87a8a303074c0a1517f91221ea23cac8930f291fb644887eca2fb224c3b9479d8f3a07f28b6c0ef03f602fc8b6879ca2f7031417a47ad8f1a219c3d65179828601e48bbc78722eb22443ad477f91261dfa8b9c7530f5d45c6312885b9136090644a885a847708ec00d8240a2df084c12847c985da02fc3e4916d91221dc28b5c06f05b645a610c825e90e7227c35487558eaa21ca8b3c01d22cb00c411c510380a2440a87bc6e921ed458e33f873ea2c31224894515f8446089436f515d90421c643abc75711191d663ac8896a2b7055c19b51598dd61c528abc6e90e611d663ac88830e31455624485aaa2a71bdc1ec84f0a2a3036c2d1514f8dd21c628a6c2eb0d51452e37a87308fa322643e851498b56206c44a883aa28b080c8a2514783e6451609b81c0a28712dc29b514188ee1ad289fc4b309b121f643e86c8903b222440e513d8dfa1cfa89dc81910572264415513982060bd289bc4f11032208e44c8822a26b0d241a5830f051544ce36f85e1805a00bc2f0513184520b64145512f85aa0a2a896c72d0d4e44ae44b889910d944a638a91278b5612b644388891079128e25180c90959449637a835b0639448e25884d6a243006401783c6a23f087410d834ca23b0d241a6809904360b5c14551078722441a1b2c09b08d20e4421b42ef857a0bbc1b287c90faf22443eb511b80e20fc438583eea233219c3c65117819e03540195115843a087c36f511380e211a41f751118d6a1af4169910f88e60372886c0d70415442e03580ff01114426169869ea20f026c234842ea20b16d4393459f88c601c4203838907e1166e2cf80d90b35440e0358101082a0222880c1e50b7211942d050ff88c6103c1f750fd883e18a287dc7170bce43e64428847912a211a24ec41f0a75125624a849d01b943de38b872f21eb220c879c899112d43c60928198a1df1bbc38c44c58986131401950ed84420b5413350eb8ad243a625b8534a1cb11fc87250e7849609c2872c3d90805) (ReplayFast.packedGroup 6 0x4d9e8d780a0a6cb188c339536381320b5c06e536184da3dba9afc2db04bd4d763a5875c95f7019457d51c183a6060c8e08144a6b7017401953598bb24d5e38686dea6ab079c08e815ca6a713ec9a8c46f07e94c8e2349322a31307348c48148a69f189c9a6c357269709dc1a342ff9066228441888590cb6189435f872c85530aa407c80b085ef0bfc06382f6a6930c241a353478b8214a4253534588e644229a1d0f30e594d062e285e6a67f12c426c533d906e211299bc4b1266d4cee2b89195267316b442088a0a66f465426c9335903a2272999c55f0e4d4cc6381871ea65f131c2a8532d8cb61cba995c6d90be14ca616b8376a64f1924393532581f612a2991c39107e14c863298726a63f179498ec84310b94c6e32786bca5d3193439343cfa5d2111a1e2c3c5003a0f3a98cc7550d594c5e02b931587160f1a989c80d088d4c462b685aca61f22148a7530d9036211c2f286c509ad4c2e1d68446a61312c440d84d6a60f130427353058dc61c9a981c19103894c06404883aa5ff055c3878504a5fb4ba497852fb8ae216b297cc6d90be617c402e838d078d4bde2b39156a5eb1c3c0ab8334a5e70a141a652f18cb618a2977c5d10c7d4bb63688726a5d7174c2f852e990a2201a973c81b0ae24b9641d85aaa5c715b429c52e1911a1c62409c3b50f9e204a96fc8850e314b762ae92db8322154296cc5d50ba600ca96bc4770b614b56260854ea5a71b542a752d1812602443144b0385e22c0a967c6cb0e4d4b3625085c0a5971a1c06e4201840e080406e52a1a5421702964c69b0c621c9a963c2850c814b160ba81c0a58717442f952c1850a0d1a95fc80d10614af610d828aa577024c04692b2a573024c04892a6a56f1c5495ac88710b94ace2418444a5631ce41a452afa3564ab641792ab910e1c62954c46509420372953c5c70c554a96259853aa5471c1c3a252a1812a03dc06e529f803208e294ec38908120fba91ec1fb247a028294dc057015d493e082924ea5331da43f74f7981da03840758f78a52f0f748ea807ca3bb079408291dca52b00fc03280e3252221ac949c7870ecd4a460d380a0a51f1b8c11e528d8bae18fa945c2bd06fa4a263bc92878fb20d8a942c561038d4a0e02580aea5030b4c358927f88ce1a6a93ec54921e149ee383873ea4f3076418c8142a4ef131c2ac857f0a9d1dbe16082130edd02960738043087e029291cc64b2471470e3b487bf238509f61608213063209f293ac5bb0e4d47f601d807ca1a3177c8fe50cfa1a2114422d90cea1a3436422790d0a4e71b943935271812a0712937c5630e4d0e5616882fa87270e541c986de8f5b0c648d687ad04a149b61c783c69103118c1f8427d910209f2935c6850e7949a62598534a4cf15a40fe5265841e1ebc931d17504a1498623783f6a4bf1c1c2c38740a4bb00dc200843f00f646bc051479d8f0e1e7292dc5d10be1496632492578cf2190a92ac2d305e947ae03691eaa4a71acc393525181b61292927c5b9041549361bb924b86120d32924c6510565491e16881f123bd443e0f8910ea48b1a7c34e92438bae1912920c38307b548fe33d80dca47b1da43cf523b871e0f2a917c473245d0cc6198832f0dbd443e16f910ea47317443225237814248d609592338f021daa918c6490c8948be39d9216a45b00dc070876ea45710fc05152298792489e018823ca44b118c1f7522388c61292910c5ef0e4d487e1c483c6a43b00c41e442ab85561c9a90dc6e10e4d48663b8879c90231dc4408521785be1a7a90ad11f0471484e0a291c1030948463c18012a41f0e241fb51798f5645e211fd115047d4836238838907e1220644087c0a4170e0c1ee52098e0e1cf2903c64d055d47c639d82df06ed478641486c8a38f20ac29a51c38142001413d51b18ece1e4c0c14895814222543b5518f81f602c28c2c38907951dbe050876f04f506ee0dd8726871f0e3c1c686de8557015415580b0a2f3075c228877491331c1c2c3873c912b1d7c03c4893908216aa448c1050949222625983a709ad22063d5916e90ff463c1ee400d88be00323a9c08d0ea5095603382548e9301a43a4448f81da123a3c7c4510f1d21f6049917882970b1c0a5487980d2461243ac08d236121ae0e691f090d301c48f04867839a470a432c08d238d01f6031807c80f3018c03c407f80c601fa03dc06300f5020603180808307023c0c1425180ce0942052c08d014909ee048827a830b023c0c243df80d20f7a1eec06907b9028604680a08847024c21143db80d20f6a1f0c06907c1095e033825684a7019c129414580ca05120a3c065028d05260328148828701940a1442181261082051c08d0145217e241844084fb024413e44258126109242ac88910f921264448854904f222441347f991121fe23e9c8890fa51ede44487b6908722244244809912a20223a6c8810e991e9644087a48f0322043c0477191221dc23a3c8910e8d1ffe44888648fc722443ff47e18fc61f823e3c7e30f8d1eee3f187ba9083210c4204833908620ca414c843105120864218820901f210c40747fd90861ff242cc87510bd215e43a8856901b21d440647fb90ea1fea425c87510951d3e44c874e90a3226442c4837913221423edc7db10d5205e3ed88168fd71f6c3f54307906e0c1a41ac83710d11e9e41b87a68fcb)) (q (ReplayFast.packedGroup 6 0x9400a864f079126ae1ff806b02ea3be4465894d135605ec46249ab839a14c40869213028a3c1c3c4854b100226ac79b49ed8e0a51024ddc72900d601bc78b80610ea21dec18c87db1e5619d439d8f3c93570e1c210499f83a64e1a4c0c55b0e4d25d64ba8ef11dca067c777497592ea3ba40d18f0092eb069c0ce8ee6927f028c49bd233025924664a88f1e91ab01ac79348d18022001494b48cb80da01ac77f48c580d63c2a38ec71d213e253446a89ff289a146419d88cb12ea24dc462896d09122604a20944f12f9232e38e909f129a14644ff833b0a4a513446a83f901a6030c0128015119626ec46889cf12322334a2083cb13da0bf44f983ab05d6422a48cc9ef123250f2465c48908fe267c49f89af119651044d5944f849650f2a26c71d213e253406a80d1289714642d153438dfa1c7a871c1f302fd427e29688f093ff1c7c46a90b89323193c2f847cf807a01ec1da87cf0eb925662e285e492a30ffc200909e929b01c403590d712870ffc79d48d581aa034438088d4923325344f7824b11a1235637e85a291a7035406184a4918f41c486b85ff21c51c76469807100de14b4292851911aa1c7419d88c71286254448c861d12b2195c4ed89cf0dea511a4acc6fb00e201bc30e86571262511c487495180e201bc4a6894712b22544379861d0b56195c9a18838928717ec4a1899091ab1464292852d26624f5c4ff88d512a127fe46993d72662034406a85190b4614b4069944b06ee426c4ff944f0df20f64a26544f93360d6c4ae49ff92fa0d6c4ff544d81a203542d1806f13b6273c4e985ab107243cc39685ff20e1512e03890aca893224c39854478e5a224e44988a0a88b09a478d54438aba06440e0544180e201bc33f861ca85350a4785543f853e0bd2a1cc55d0e4d26fe037806d06da0c2419c499580de01ac79c906f04d64152469c6fd0e3e1464292852d0dfa0354061807100de0cec46989910c3a19fc255906e932301bc0358991132a27bc4df89d312a212c437d85ab107620f440d882709ae13c41fe8f1693232644481435986b20c724c8d43d1322262ca1c85aaa87b01c4037943b87b241aaa1cc4b1107a209c8a988f0a867194c2fc48d3918e234c48c89438496235649d894d128e50cc4a148d381aa030c038806f00d60054011861d119a19fc11e84ab20aa233e1358f38919b01c40379436918f01c403788d1119e231c46684b10b5620ec41e881b104e448c8a983ab11aa234ca1bc5cf0c3550d69fd92e4a3c31bdc8f09152a86712c48a985ab104620e231ec63b0c7a18523a4c74904a550c61848348a3e7039c0eb81a30a6648ac8f99422a85f083ca16c2c904a50ece226843908420ecc401c7e7100550ae23883f0a8534084136901ca84f1a2c2eb8614a84b0e2c2175423821e068c0c254218e121cfa41ad15f04bd20162118671106a20121b3c1dd05960d9aa0fc3990dbd50761608256a8370b3c15082210515484e0e98111033a484aa0cc0f50111505e3ed8670a82b36a436f4c6198c21bbc92f836d170d36a62368637073210c2630c6ed0dde1b9c6308da91b2a160c1b687409b531bb43778c6106da36a26d7c201280936a637686c10dce1bbc3758da918c21cfc32b8689061236bc1a3834904ee060469e849d21fa504e42c8830a823221442385e4a81f19fca06c7050e79502e38786dea8130eaca03c5c70bc950162b085c0a8070ea42f2540183c64d8a9fec56d27fa1b1436093ff8c4a216c39653fd8ada0bfc9f753fb87564c329fcc86f0d594fde39281c30382014c05853f58b9e17c29f9c5c50bca11049f8c80f10994c562f985f100ba4c5298fc5c7263e18929f7c56d0a694fb632c85cd0c494fae1dc83c1006547be00c91eea487026c04c9242a7d30b8435453e7845a179a9f2c84310e14f8e1259062a7c341dc7c28291210d4f7e41184f2a2c71c148b153dd846217aa9edc4810d4d4f6604d80970aba154a9ebc6ff0e3d4f5623f83a721454f4e879872ea4af192492b53d1875a1b2636493cf9042135a9e6c41f21d54f2e32b872ea77f15649df53c98cae1cfa014c095002e0264014823d05654f1e04a809905620ab432993aaa78b1c9415853c3812a025c2b1813703893cfe7d6819f1e7d4f062e385e6a77f026c04b85830aa54ef620f8624a777107c29a53b98136025c2ad93b4a76f107c31553b5898215529d9c017005208e22d7c8a1108216ba9d8d28f05654ebe32882b0a75b0acc9d5c017005208f29d4c4c70b1e155a92bc09b0132495a9d3c88d21dd4e962b68536a747026c04b91f8a74300dc03d91af10c94e7e04a80970ac208140e1539d90aa22729cdc0cd01820be29ccc6790d714e5e16a822104c14e568bb8142a7270b3c9c54acd80ae02c2559cacd15720ea45595391844e08a436f538f8dbe08a41a6538d81220ae43bc538b843209828e8c455070e0f848e88424a713019c1078746a70f044457d5385858e07743ba53838de21cba9c0c10326ff078c06e537d8206079406e537b88e20fd29bccf85007e3f0a44bc89711054dde2598536a6eb43e438b5373898e4b6a4d3c5c70bd1264e9b180dd012e0d324c4c99313120eac4d34993875a0e9c4c95371a56a189a9b7c6a926db1d5444546c3a33614da18fc4710e790c6e18d86c3063d4dae01b843b01454da60e981110305) (q (ReplayFast.packedGroup 6 0x273c1ec84ed13de1e1424089f3129a27b42d1478583f60f54123848b1345091e1fc824700d63ce2272c54b033112e611c85f687ab07ec1ea83f901aa030c25285bb0a3e12e4393806b1de63cb225cc06b0dc6267470b43d781de3c6a1eac1fb1e610f4e13c87c327190aae071923c848b16ec98241fb848a07ec1cf83fd116a05ec780902e848b07ec1cf83fd09ca0fe425c80e9021a009400a85a70b6e147c12283c7039a0434155878b0f4207f40d38f8c848b169c0e680e901860054123824505573fd48664247940a228a122c78b0f4227940fe41fb873e0ffc27288b502f601bc8348ef523e607ec837824507fe0ff401c810d07f2432c4ca9055041e1e12122c3f907fa0ffc84f80c3055507ee1ff83d51f3a0ffc037906f034e0234074803900c2005401181fb00f209143c4876924020282122c1cd01d200e4086886b10ce091c12283d307ae45f21eac0e907fe00e4086806f00c23d9c83783d520a93d9e07483ff01aa03440378f6d1ece09ac3d7875b0f0e45fc7fa886724f23e6c27483d91f12168ca17873b1f3d07ee0d381cd01d200e43ae87610ed21e8c050835103f50f5604683d4a3e70ffc81a43d5841e0f543d783d326b90f56107826b011a03843d7875b0f0e45fc9c4814507aa02f41294ef587f23bd41cf83ff23c30ff4865518389661d5a84fca051d8d4236136906ea0d3147c1ff83fd07f2085c865505189a21b7a818c8410b6122d603588b51e4d228e4ff80d5018612947b087268f0b030c0128015079202c445185e3051a1e143d38232916b0e7c1ff83f901aa030c85b88b50b7e12927fac1db09da05121cfc071073e42ba7b5c4e30e4d228e0618025002a02bc1e3819b11450e7e0bd839e9dd30a6405048a9a192100486a439f873e22a2751c35305d922a603890329147134c096439f873e122c45484011fea1394074803907f201c40128015114604340e681fd0f421e0409684d3078e4322245c5a709150e7e1cf807121a922f6278882925c122d6272812900da01ac0bf439f873e0734451c06d00e23f9a1cfc3f901aa030c25288a920621e841cf875f00e20fe403788b51d46228a45ac0e907f21ebc3cf88a38b763ba23cfc071002a008c9478e92873f22a427280390f3e1da423b812900e201bc03092851fea228c28f85130a5622d445c88bd09621bb438a888b11061fec411840309ea0e9c1cf810d01461d2c10a8f6aa063169c45480e903fa3fd603884e51fea069c7c84ff58336030c00a80ae891716a424540a3834e038c0514fe58e1e0ce27dfc03f034604b27c7c7810f2d3d8601280150abe0f1a79ac04723e523563588618915301ac0388f3289cb139446a806b1151235627288d49e6301c40358f331e5a0fec79c4ee981aa030c77484a69de70fe406a80c3094e193c4cec3f9133922a60ba8ef88c3b4db435344e59de613940ba861c89cb139403888a89e5f222c38d4ef387fa139403888a902ea3f1a272c3f901aa030c01280151de60f1c2728f2f07fe3f3428f84a49e5f01ac1fc8025002a0f1c2728ef89de73bcc30e4f29841e0942779c1751de53c6633086009e2701c403686d90da61412782c66106b64e0a469c8d308053bce7798f0187f23c044ff8f049de701c40358f0909ca3bcc7df83ff1f813c261fc82169e0b28143934f0187f23bd6012801509c60f1a778c6ed0e311d5e3ab84d693ff035406189ff094d3bbe1359264912f225c8a74ee9802a463c773c6510e4d3b96344873e940b009400a86e50dc60f2a4dec191286126764c4899d075226f24dfc709137d085e0128015078d085610b82150e9d27f638a874f110526ae2e785f2927f511478b48d38ffa2232001c2c7000518760388fc88c3318743698618915707347f848a9a14e0ff4857478387fa428a25cc3f911a5122e03888ab215e22ac038806d091626ac7f2448b915605d40388fc911520fe438e848b08fe22ac25c852f09a605ec0618071002a00e408689ab206224fc7c7878313cb066c057478380de01c4834803901a604b43c187610f5e460c82891a3211924fe0d3893e935722a41fc871d091211fc0ba852f01aa03442ce84c10ab6139c012801513560f224e3c9c71fea068c7b049c7834e06747aa49bb8e3626be3ab912293571b8c393864f135d22a625c88ab08fe122c0ba84e900e201bc0368015004641ac7f38fc902f6043481988670f1244643b487610f5e460c829908f04720a3415388651f2119d6374872c8ce70c6416391888973122423f88ab00d601c479888a900de3c4c0368efd08f6122c06a80d100c200940ba817b1dea3c2408681cd135613a42ce85a30a621ca44dd87510ee61dec18b831910021f6c794873b1e6a19cc33a86210b9a478425c842108623cba4ddc06f00e201ac78982c9058e3cd439d8f28935701ac038806d1dfa0734086806f1e2603540688afb05920b041638f351e323ca439d85a10a620d0c9098f0491571c742448ee7140a1c6c442881b07fe11ec245806b129a3c9c46581751df204344d5806b00de0ffc78b88cb1156035406880710a1a05ec4ec85a3118a0f640e689fd13761c1430e82c71dc926ae1fd847b08fe12241fc871d0a5e271c27484d7135612cc4f24ee787f60ffc1fc806b004a005479683c700d60ffc1fd8f2d09c60fe44ff8e210e4d3b9639d8f2a93ff) (ReplayFast.packedGroup 6 0x53861ce85f6a9bf041425554dd945e0d4c5d054db86ee0d22a61d4c317bd4ade97886e9256d53665fd93fd184d535e443871aa9ab221438d54d3a56a4fb2a68c35703020d22a67c5cf19b953360c0835710aa532e1808348a9930904a63c86f0d4d531637886610e59530e5ed93fd17a50216042805ea97752ec6c154c1820e0bf2a5fc353172952f61b5833499bb1bfc30a4cdb99ba198466d54bb8cc235ea842cb8d06b62dd280fd083203e16a48424d7d8cb6199c6be54b98cb6199c60b54b789664fba956c4b327de1ba495654b589ae13c41fd85aaa96700cc18894b189961b7aa57c6fd24d552b60a88504a95312cca5492a4a9572fdc6018c2109664fbca54d13b09ad4c762e3931d0bc94b3e967926a9b3b15e46ce54a7a61a2212a52c05d0479528e8799418a94303cc408549f86a6289261bccdb186e4f8c5564839905620e2a4ec33d02fd526e00e823ca93320ac952549788da1ae2a4ad15d09b912b62d884ad0e354c7698e862a9b0319646c0549387b21802a48c5cd0e9d523e32d8216a91b209c278548b843617daa44d14f0e2a1bb45f75487904222348a75485a1e651c2970c8210dda4b82a41c5510d9e1c9aa40c65b21ed51fe5168353173d51f6978865b10b2227c3975455a8aa43baa3dcb9714322e4c99b81a9267551e65188353174551de11b85f6a8eb221c8a7547390aa2172a38c661270551be0ef80dca8db28941a98b96a31301948c448f183f623c295ad2b522b151ae37490faa8d32e64a33c353144d519650f946386a62e42a30ca2b06a62e72a2fc08902fd517637e8740a8b7045c09e545985b21a72a2bc1df0415515695a862a91d722bc1a988ea900b1164402494d88da25323acc0ef0eb14ec639093b09e331bc478c43b3870a0eca9f9c3a927e54e1603393848f5b0b1c3d654538206082a77ac6ed1de9396e23b8e5a8f0b19343c24fbf821e3efa9fec65b27f948ae073922aa7030b449c051c182224702948c03f25214976073925ca8a30b0c13c478f81e21e3a43ec45910f921e6162887890eb00dc43a542d8aba50b23e3c55b0f8d48f6111923c918b07ac46244e583d61392051c03f014550661ad914aa3e307c48f853738aba4dca927c1e5249d4b0e32792c290d70194435486581c22192977c64b25dd012e0259418a4fb07ac93e51318c7244c29c6d38d289a02c2a27c433086213041c584e6a5b710cc218839725b5513600d801d288b0a2c06d8430a8831c9439e87430daa0d0c2a8543d8b9a18aa3a4c5ff0e9150be362853aa85b06442a9541d8e4a50460c885510dba0d329c6c0c701920a2c9c4c03108614e1e23982d901b94d76260932f826e139a81fc4830b55244604989d721d6278a479c6d7068d1f1e0c889ce8c6b1c7c30b861505b60c8c23784fb253a17d429ec21904bd0cce1848332853b1f1c492829d207e14f44798093011a194c3268915124223e41d483cf257114f647c853d265e24543e38925053a024c0468445100e21449ae453da65e24543e389250126023447c8483122214f440686348a7b222c293850f0a794d7695c89210c9a40fe46d82e911d918d631a844691831bb4431d2ad21d51f1e32489210c9e24543e2d2b910c2203c049808d11f2111c1d488f3075a23fc42e88870a42142429ec92d1de2241214ec08d012214f449286510c92193c46d8921122a4ae443187c7053a08c44604635875a146c47f453d918214f4496903f12421934325863511b6245447c87c50462210c9c385eaa07f4d7442e88430a7a24b481f88db0ca6245447c85c70bca4e1e1d483ad11e6148447f535da5722454997c653208740fc46d4635811a0244326864b11b62454118829c8a7b023c04988ed0c6a2484821885d10c20904443883310de1c5c8a786a90d821b9c37689330cae241439e858f0ace14f44855043a5722454329835111b540fe1a888ec8c6b230404980910c92193432582f711b6245411d8231207e18d4821529784624d02942c2cf04c94a0e42387b4a4cb00b400c823ca47b0c8413152338432098a909c42f2471480636d861aa3e7174432585f28007073400151778d5a4db438d512f81d61d2284fc6dd066d41a68bb807a87bf0e0c1ef4f9f81f602ca468c46d05b218ec34d474991a21d227c4c47303e21cec2d04f6d842650727b3c58f265d3cc602c813c9e1342cc85d862320ed3c061d689a69deb12c427a4ef386aa2c7a774c6f70dda1bcc6fc4e5b87fe22a2558c70d140b173c30a49ff81fe0bf24f9c34d053e44724f7c3ad07562ac244ac037112927962f593e50d5103d607a9282939f13042a849a381ce114c3a9499d8bb600ca10bc6e9042d26561c49224929b18ec21848cb844244ba44ac0e111292316235854b0b4122d617a865105f9228e2b08ee68f8707b41bb46998432099a34bc69701b61a623c2c285055d122e330872f113a1f4c424831d0d8e180a1eac6eb0b8a504438b439f8bfe50b20fdc3d503f60e7c24583f907fe01b406a80c3094a3faa3acc1a71dd10f560fd839f07f20f5424583fd0eb216ec036872713fe3f8a3acc06d140a396a245c1fb11950f560fd88cb073e07ec03683ff1fd5091e36786cb0a09085e3ac872c83f70fe41ea81fb0a3e085a0fdc3d503f6143478441fb848e22d40bd81fb1189091e1cf81fb07aa091c06a80d10916)))) (q (q (ReplayFast.packedGroup 6 0x1944aba864f083a284cab9957b075a0a6c95382970526551214dc3ad053555ee1aa8a1caaf30d445c74a1384521944aba8a1306a62c22abbc5710e5955d63928227283955ce1aa8a26aadb0f64ab65571832a0dc42a886d50e8155b6ab68718aadf20dc4414607862e181aab6c88b10ae1802ab5c5c50dd643eaab4c6eb1705559e12092a6aacb17343339492aac708c454451b5a36a1af28dfd1bf0d7952d6420882910421bcc25885712969558636d911caabf153436f555d86a22e72aa8c8cb066554be16c8346a59f199c60045438dfa1cf2114c543045254bc967953994260d4450c52cf8aba4b3c96d552f8a864a82a0acbc71636303460a83ad013e1714aa88446a7e34fc4a035061a2b22f12780cb17161a505458c4229845250448308a1f20c2150c78050618a8608a4a0890612a52026c20e8a31142628aca9786e3097210c406d846108da556c514866722e2216444f938306ae44d42a28726aa5f10745158a1d144e0eb42e3952f0bca0a5ca9c54118aba5042830c54320c254b2a0fc397283d556e4d586190d762ac48b450618a864184aacc4b92a9310c49eac46d2a9112e6018801d09714c7606d80c927a945c62e686670c49418611495290a86107483095590a8a0d2c1a683570db60c2498e85c706aa3bcc5908b070dea45c432b866719ba2c62aacd0610a86486c7795557820e0bd2830c2290a861074aab854520c20d2aaabc2290a86107439386d1068e4186830931caaa7126c35a50618b8e0d5c83083ad06aa2c843749551088211dcaa99171a2e21cbaaa9c6570d695546405944d9086179298ec355162d41861aa8b0c844f4184a26938d1196026c96d81910386036c06c8427222e15440e29135044e1b540af816d066e0dda114c229263a150c9c68a1f0aba0644aa6c1c302de071298ec54304523c061aa8b0e8453150c830822904ee107498e95251456549450e8a13144e0eb4953829b90ba2184421880f1e020a6c223531d8a864184114931caa6f11b406e531d84ee107498e952d86aa2c6a98ec355162e4c74586545586a22c6aa22c55924354f5617a9496a5430d4c1aa8b08a0c300b4017944484535134114803109730e641c584b8845310c41149116940b01540574543813654942a19537140a486c2a2834b069a1b6c187830920c24a84a578431004a2c0c06e952d05614a86a9b8376a0c3031406c8431003a0e2c05782b30be208f2502ca052a4a5192502c5432a4a54dc50288f306e24a848309535281e026ca2a86e30e4e0cf42a2834d0dae0c3c188926b086200941c595471606037415880fb144a28749ea8a1aa8ab515451752a1813615649678431004a037458184a125420ac2830ca050a8654d4a0795252a6e0d4ca3d86e30e4e09942a2834d0dae0c3c188926b086200941c59547067a2e3c5cd8b7315062e3412583a720c151ee5d08b99171e50545cd4a05940a5494a304a05940a5494a3d8a252a821b8caa68a2ea8f70d4ca3d95410dc655445d0547b86a62e5c502d52528c2150ca9285a72aa654a4a3d8a05143154de06380db05e210c4158801d015d54b607d86bc940b28bc51886e90e32220c879952d142e0d6ca8391950cae199c5108a05145154b6184834d068e15341ab91950e5e28843339537145151ee2a195532a5254941a98ba1083a2e8c5c78a8328f62dcc19e90ef110a54b41ce93f50bf253bc91993e2a8f751d43748309069a0d1c2a6835728f61cbc3338b9aaaa75494a30952529ba5494aa9954d944e28c4aa68a1caaab03ec057555386a655465d18b992a9a2e3aaa7c657228155362e383ad0bca43e48a7554b90421372aa2cf012a734fc4223547b86120d1c1ab947b2a6f1c340ab8504a8ab289c50e941514514c3e986930e8a875494a9b854328c25374a07953504ee1074a9c8a1728aa28a2a9cd535281e09dc20e835329de2dcca2ac5cd28a954dea9b82812a8a54e414f85f3073236a4218954988c21ad2aa3c09b27d617c42fc8399046e00caaa2d545135600bc14f9497086155162e785f30be208dc1c591170861550e50e8353171d55062ac8726a9e353c4218549788c2525aa9fc4cf032e1542a9ec47f27e554ee2308430aa5b202440d952caa731af435b846123c554de13b9525083a5194a309469254e2174a97884306a6501c1d68b8ea82b0eb41ea45438dc21bf4a2e921b0e7a0cfc2a19414aa6b0db4a99c7090e8154c61d69122aa5f2874513931d875a4c72a96c4dd035a111aa95c70b0c294d661849358a9d353a46105529872211a421855278dba0d22a92c55d29070644a415523868e1b6c2f8552183324932479c8f30e81547e184836b068d54761a6951b868e07a40cc55198e0e1b7aa8bc5790a69545606c8376aa27196c2bc8216aa2315a48b0550f8ae2363aa86c85d1086501a4ccc1fb133125760fd895caa1720b49725501804a5402a84cc2329b2301aa83c6f506b61cbaa82c1ff01b9540e35f8714aa03035421b54fd86da53f2a7fc105038527f62e686eb13f953f63848744a9f71c142e7861ea9f3208442654f7a82614eaa7ac7050c3d53ce21b94f18732538a114c229043617caa61cbd129862f62502c70b140953be5148353173553b6a629475a8ea2272a75c39d0be1079e0f3811d033153a61ad8b84a9cf0e749fa54e5a2c22ecaa71c38b0be1) (q (ReplayFast.packedGroup 6 0xccaaf1c30929fa0db438495e1868e44c436f55df871610c2aeec65b0ce9576e371830f0baa1b7aaecc41f27f9575e2b4950b21d55756241847f1a0d511e3799446a69f1734333934f2705574e22093010b55224e2b888930ce9574623f90d8ab9f193c90d55cd83021272ab0c5f12ac217e2ae5c5790ce94dbe9b7914eab93198435355c78c36185cae2c47107dd570e2b193058c9e4c12ae0c0d703e244d2adfc2390be956f62b88216ab7712dc2bc82ff0a6956e62bc872cab6f12dca8b55a58e060c241a388cb2b4956d609481f3038156ce0c095b186120db41a455af84ee56b6184836d068d56ae2ae8227282156a61c58434ab4f13c4413882ea9a3534421a838b072e4ad4114932f28c1543e2b6950ea56b08a429292b4ab4b0cec19955a386b64652a9ec2cf0d6d4ad6114851f256a5344114841d086610d406c95a3281e49ac36b870717f62f2c6038c1917da1734875883110b218ac13b95a5182254f42918bb6ab4b00bc372864f069a1c9c2b18198ab47534421a838b07320e5c018843308da036c95a836504521b9420e8bfb180e309c2b68437183256449ac958918222e2436b870b17da43ac418883310b22284953934d229537a62e68de8ab43559c5d0559f98da33141ad8dd2a63b15e42b68da2a56b53441148433263a503c93586d70e0e147c21a802f08661b9420e959f0b8e4ad42b187270ca2560c8ac88852a8a211c41682410bce4a9c1498b1321d62c4295ac0d9083a06641a68277254e4ad4a77559f87160e5c997838b073200bc06c8199295619441a69497053e17dca34554796420d54518531da9a210d41c5839704521b94997843507320e5c0178031086611b406c80db06ca10740cc94792a8e53bc9ac931d2b114cbe2b1932eab3b232c1a3559b869a0d2416b828aab3311fc2d54d9b8af2366aacbd265052d565636d8346ab2708c454d55918c9e4fd2ab6c5cd2ad9563e38586dea9a3534411487c7295556361848369068d534611486e50ca226028b8c55b0982017402c84e6a2af15b4417889d25c612e6a6891568537193c25c4229853608a45ec485b8cce45c442d93829e03193c35a4229845210cc78094af086a0e64236836519ba0a6c20e851917a22f7c5eb8bcf0af210daac2c6e106121c0c36f548ba9160a2a5aac4b716a922d645a86baa24f449c8a7550186120d3a84dd375280d3c0614d822917ba5404780909b2b0a2f5284dc29b281e2f5c2e6822917a210748ac888504824a9c31282770cae1cf444c86d7179e12dc5dd9159110a20b424e818106993c0614d8bdf045254045ee8bd106ca1074219843501b6036423683992a8e2f5c84d8f010af2144c5e75547a56a45c2a80c29b17ba08a45e8841d17a65404a078bd70b9a4564442882d048243ac3128bcf0cae4822a80c29b17a608a45e88bdf0ada107421b8bd704520a6c5e88bdf0ada0d94219843501b6036423683991e02426e38686149e032f7c5c88b7906ee0d6c19e909a886f45c442d957c853708a414d8f010dc6193c21b8727086610d406c926b292e00bc1cc838b0dae17dc14f95472a015616371864f0e4e10cc21a856101b249aca4b802f07320e2c36b819913e617da9e7d3cf280d55661d59409279f4f3c42655478ac206641a655398962365a21bc64f086d540614d82292a0252bc21955018c9e0a6c1149501086610d4aac926b006200bc38395470a5d52ae95095389e030a6ca078229086652bc780547b836e0aca780c43328f652ac1a88f00a95711b423093d58ca21ad214dc22927aa1c94328829b086611842e080db086a00c4145802f01b2081414b429ba7aa08a421984350c9e0e642368365083a52ac66e829b0a5a561214dc22927aa10d41cc843308da0d94a558cdd0c9e118420e852d0535560e5cd8351163152ae11493d50c9e1074ac18c0d2956562e1d68bc6ab0708a49ea8651086611b421a80db28820364390803105160e641cb83652b064d641bb83470dae562612f861eab0b30346018bc7182a54f45d9555daaba2c6aa45c5d52915553e20e92aca1bf1cb4aa785aa8537561486f829b108a501ca049587875a2e9214dc82b10a20a6a86fcbff17862fcc5d78c0b0ada11fc33390deab0b30246098bcd183654f45dc4a3d88c210ca3cbc3511479060e0c187970f0204aaac1c41d2afd560613b834ca6930d5c9a4557faa425514a5b856d255a20cc60c88a12af95516aa28b96aafb199c378872ca5574aac4058440aaeb0eb498655738966171c37494b70ada20bc418883310aa21644508301254e4d348ab556786a22c7aaa2c351162954865ca94db86a22c4aa20cb2106a22e8aa0ec82b296d4c7636b94da886f12e498e8436a82b1b2c3668614a7ab08a49ea8432852f066414b429ba2e22fd4a5b8c00852f54841a5422984520a5c14d906128c90a6e11486512aea0a5c5878355143d0a5e114864f0ca2107414b940f20c20a6ca0a8a2a853708a414b954505354186392941d25b611b4a20429b8e4a1c84ab9940f0c9e194420e8f0105360d445d0429baaf641841a8829b14324a9c13b941ca0c32874830941d110a09dcab3557b86a22e62780cf01163d55ce37e945d295e1cf42188da9072e15441a086deaa9709dc953554584521944950429784521944aba8297145654b6328952c9427552c42642978452) (ReplayFast.packedGroup 6 0x597e1a88b0aacbb0e9c23f9149a292469ab2dc0e30ed24a4286fc6f30ae2437ab2cc5712989595e4208876acab15740c892c52685594e241847f191d594607b938d80ae071288ec41f093a14e436285670c4a195c2a1416d8322140c2ae95ab06121c0cacd911d00364e3407b816d0e3d593e9f585f0ac9b196ca835165a2ca0f1aa25d3290dba1554235944aac83107c9f65329869a4ca41a4561d878217d2962c17b258956961b695a4a91720dc43645af85d20b9c5544503ab42058c28181912c8e58742ae95450b5e3d9cb03948b0ace544c9c884830b5656fc41d84b11036136426b8129073a03dc0e280550be9522e0c8855d0aa24f642a986dd25b64184a4580d52c8116beaa285030322591c2ae86e32b56159c393938d03e65104aae93912a26120c2d795dca71b57040e193f7012a031c0649135249a4e348fd564b8cb61bd4396564986ee44d2b23c55d260959162358430a9170d341a482d72915590e1d39122ab5706442ae95ab0aa5534e2b39372a923159ca1645038a065482a0ec88b10ae180a281d5a10a065074aa281632aba581c2599391083e5244b21882f106220b440e880d107613648d3951302520e7424194d3088a16c4ac1809d03e64fd439281c6ac87107c87585172b7d52463279491105e20c4416881d10b220ec8d3839d1322170c36986250cae1ad439e84772ac3159c2d554918c9e12cc95285350302159cab0911d281e0e7418091a72b0620643759490ac5f173cb0b557f860a0c0c908d211025550760b195452aba581cabf86db288250741ce89912c5d50768d393911032107ca0e557f82c6581cabf962faa265104aec9390aaff193c88e81812c5e20bc40e91a728824e441ce841f2b2255fab20d11d2ac20c3c18893eaac7f1a1424b86b4aa5754acb1ec2dd04bd58ee108874d0f8209e2b1cc5cf0be9585e1f4952aac07193c4d553a78c9e17e2281c1630a06580c9d38bcb176e2f745fd9633183d4e9e0b185032c0658dca9093912c2612cc1d39617234e107c41093a717094b9625983a708fe585c8d3841f1036587c972563782c6581ab01cbc1175a2dfc6038bd32c062fc2b19c4b32c65585e1d3847f2c2d58d601f81d1055558ce1d3847f083e585e26b84412c23203440f5603874e4576377915d234d140e0b186e32c2256c4af695ad0302062428195350ace585caa295210966580c41d85ab2c42544ab0bcbbb174e2f445ec961717a5584618496112a8a58cc5e58c27176e2fec60f841f074e11fca5b92bf088158cea9094d7105e5104aae93912c63107ca5b562fa74a4a945e6841f184158460b18bbb17be2e9c5e88bd917a6107c2b6847f298658bcb0840f78382071407b80b09fcb055c7f2562f8302193c88e562d89661272b15c4832c53196c353548ba9160a2c898c01b00620f1a281c70906da0c24a9a94210d0a44c42ce85030dbd4476b0e911d0be54d5e37185cf26ad4e9625993a4ac4f163c9b95371a6e21c5ab12c2e726dd588e187834689171bd4245561d8db61754acd560d8dd6306ab03cb0f2be30d445c855c181965702a84c46b0b45007e04b801f2c01522601684d12bb54aaeafe8346a28b0fbc30c41638a4a14348a283bd0ac65424a4493050dc60e7495593912c3a58840b18c1f17f657a45f6416382c65854af841638ac604dc26f8162a5572fc45f18bc11806301c6028bad083e1bb424092aaaa13158c26087c70322155423595dea91345141de83bb086a570c28695090946166cb03960b2c1a58842d5883d110e5222b10c48309122e92b0fcc210ada2fda8a2c525228958765f58bc917f230745da961b883e586623f95d6aa1746ac2b4950aac2f107c23f9610ac1f10cc9aec46b08da150a8a2c56326ba14348a255f386a22c1aaf8c715110a557441695bf2a4243acabcc41f272355e458651458ac6451498293912a8a148caf98c1f17f62edc6118bcb2be22fb2af9d6152a265574af9960f22c1585637786ed16f5584e5858351171958462d588390a71583eadf85692a4156fe5888351172545162b1914509824ee43e3819109ce1554ae0813b08d6168c27e95db2b361b6cadf51458a4a4512a46d48d107958365e48bf9183a2ed420f95d0ac17582c5fe856917dd582e2b8856d17c157ce5d28ba92be62eaa8a2c50d22891876240861c9e2703442d08f12a28b04dc8a25609977e15a45de560797e22f8c5e08c0318123014addc41f2b755816541835114e5544e58e8351173d536616680f905f145162b195c309ce1b748a281812a2658146118c1f17f62f2c20f94d8ac0b12bcb0188852911542660f8bfb1796107ca84551397e22f8c6018c09180e544c6025603905a580c1a88b9d171e12745ca560396362c3424e8b12ac030d241a580992bf957fe3769510abc7025c04c834a82c7058caf15551819216720b1c3092b62058c0c481c70b3a0324566416386da1c24af6834702c65542afec30f062200ca938c09724e157ee2ea822aabf30b1c77755f78e3257d637786ed185d57ce24195e8a28b04dc2b181c52b36451400d80b0abe31224af4c41f2bad4e46371830906da1c24ad88347031257c414595e9272157c61b68309068e57b406d82d929fa13fc2ce55ef85b21cfaaf6c30906da1c24ace8338abd711cc39f55e98dba1b541b683472bcf232caf2c33902d6))) (q (ReplayFast.packedGroup 6 0x58c1828b0e82c7044c43180b102c6057cb50944106a22e44abc9572816314340584863ab6a55ec0af81130612218c8a38b1290c755ec0af81130612218cb5055b582c655ec0af81130612066cb039441060a5a84b519390aaf7044c05886dd03225a5c96e85930aba155409b957aab271894a098538aaf7158ca2754558e161b7c4cec5d9133943e60c88348897315e425c41138226551286fc6e909721c623cdc4b309732214441882d21e612e429b43079036437a089d55d02261434a2a4113a1f2057cac981132b6256d40c092af1621044e18985c70a62582ca2086e92b7e55ec25b819b2d1a46540c0889b113a566c43d8827041a044c27983070f364da2adac3512d59564e87c815f28aa218c8a3557b86ae0d24a3ac181255d451e2b18b11160e15a487792af111a060442091470b59218eb0a835110c62e4aa2ad0f92c0e4f7ea549390a71f0af407987c8a71351d48ca50f9a1f254840c884c726e61574acd85550b1a4e2287cd38f21f14b969ef8882a1f343e4a908729032215741a4835725ca2c44587933b2b6a5a52972c19106920d5c2ae83512b7e4b945c850f9a1f24e3ea90819106921b9426087c72d2e1ce49c753a38dda1bbc62e5211883e455a87cc15f02c63084590959321f1164604e8446816315740c881630dba0c24b4b92dd0aaa4e8c2c685912c92031c218801d01ee02c40b781c291b713242ec958e91b315b49d2919b22950ec61a1833882c70ec40b18b1702c655ec1d8d4552c4e066cb03815f2d5e0ec43838b13163612cc46c96b3160d23662e386ef21de221443d830106920d1c0c082772bd90ec61b6830596262c6c46d88d9160e12cc2e386ef21de221440d887b234e13641818305074a0ec490856afac0e057ca2a96af06a2589c5ca84b30e0e2e74b5896b3ab6256b40c082772bda5352b58cb9d2c4e2e54259870716e61bbc2e387152d062214149887b299657b2b57c35102be0db45b986ef173a5a0c1188a82ad430d445ca415f82be2c7c1a896a0ad4b19fca0786b7248e1ad2797c84b1e5d5436a86969aa1f343e438d55ed905a090429b969b07a7159c32b874485730ae41e9556784ee195c3135455aa8a581cb5295672bda5154ad881810e36221441695bf23565482a2ad4552c2a57b41a88b131622218eabc8862abdb0644ad88351160e2c4487784b1110a206c26b83ad2721559eb52815f2acd56761b687092bda05acace56ad96122e745c98a830dda08c4b4156a5ac0e2e745c984b12cf64e42b50c15f17415a7e342859cad071c5487cd0f927811d5e1d68756934f5a0c4d34ce3875a0eac67153d3909e1eec87351c7a38e21123f2d3d310d915f605f87e50af95676184959d06655a3637984b70af21b0c3985473a8ba5a342ce415f82be55123fec7fd10994ce699c8730a66f564c59052e5a67656d499b4503a8e65a6a0afd3f30a06057cb50969f2722145428592e4ad3f5a949c8969f0ada5574adf841f21d620cc41688a110765aae8ca837b0b595aa637f96a786761c7ab52cba3171e5a8eaae95bf0b8e107c37984b721d620bc418883310aa216445083010c564d348ca54cb8302532ab50c15f2a412d861a88b60ad3f0d445904d958ada15c46ca569d8de61bd45bd569b8b8e189a5b5ccd906a22daab4cd4b92b83196460d415f8a0614642ae81912d2e1b5436e959b069a006c46580f7044e57042d1932901920cec058833702be070a9c7d38f2b35089e2ae8191044e154ab4bc55d03224b742aa95c12a115a56590933716215a4e1d591a6a86b1224a1a56918b9a1be432c968f8496180ab46d13d08e65172b45c46b0b395a1e9529685a8261892ae9c03109a153e626d94f9280d140e28193f382c65952281d55d0a0614b40b193f32d0a5a1c9c883a908fe0d44a908b0f0322157426095d30f8d4ed62b1819127695a269808440ad0f2e445ca8b8f0ac613043e3819108fe0ea4ae9c5550ace1074ae956858a5a584a9f9d3f32d0a4e4423f83a9083e1104403882b06a243ac588850b161d5a16b2f93f3971a1b845c88b8f0ac611fc1d4841f0e4e4fcc220865517362034a07883f2ac1140e2968502acab5a145cc45038a065954a9045038a064e44aae96332cbd140e2818b9ca953107c1d691a72952207c0c088592a960d32b42c351162d5a0e4158844ad030e4c1fb567d96be0d44660567b875a4f3ab3cc39d132158de2408440a6274c4c418548980625222ad5c2dd1069512e2f88f6780ba08e2281cb8d2c662e3a0b1d63702c655120b6c0c90b45058e28181631ece140c0c8855d2b5657040b6944a9ecf1574ae781910dc63d9c393967b0ace59e41a88b0d163a2c4424184b10b5620ec40d84d7074e59f2b3ccb8f173e2e4c24184b10b5620ec40d84d7074e59e2b3dc55d032241842a952af8dda4aba0b1d5452aba140c0b1967b2c0d59fe06c84a4acf754849c896332cf659f62968b0aacf758cc1a896798a5a2e3231ac5cf0c6959de32b85670a8559d61759176acaf595c2d556738e0a1cfab38c0d9095159be264951887c713241f1839aa1bf20ec44d90de954f0ba41738aa6acdb2d841a88cc2acc31aa4437966110d959ae2358432acd3132436f56678cb64dbab32c41d2549598e0c0962cacc30904879934ea9872eec5e88bd9083e530a973d2e722454b96b0392e52c25) (q (ReplayFast.packedGroup 6 0x5adcb85829f22164e4c97591832e16066c61b819b20ee42bc85990631e4e3e14b6592cf012201a422a82c101c20d748e18772986f30dcb65cf090d625b02b5bc64f2d9659a632796bf18b60f1c11b82b3272e014402f828d0336418c8258f271f0a09ac44a52eb8612456a02fd6b70c9e4bacb5f833d2d6e158462d864f00be14bcb5f8235046e0cf418497190c9e1b8c97c81570e1e0c242b0855d0dbe3c4c0ba818d024d017e478805ea3cb1c3cb34405f86125c6415985f705024e5c36c86d300be00cc1d8c18d02cf04bc8f2405f861204d402f817702ce0ec40df56b78dc65bbcb944ee99dd25adab77c33d061215842ae8389071e1c3c2cd96eeae572f4c8d38bf0ae535afc2b0833d18b6193c1e38237026a0acc9cb852f06123f940bd9727868606fab92c1e326515c8e64b83a719095c8633e8640ae3f193cb5d571d8776130c273571b8cee1902a58c70b29615c6604b809906995c5eb6f86baadff026cb7f57158b422314b89c1f106915c468fc85532e1f11942d1570d84de2252b5cc0c1019a0bd2402c3870c4617fc402418f831e5ae2a05c4c728154516ace9144a3f747ec2a9544b81b6512a166c2cd05a61902b5fd6bf260959fe062967eae175b4cb6f86b6ae135b7cb69570786ae43dab70c5d10be65c04b70517b81ae45ea92ad6df24a95afe2ae856101624b0cb5f91b70ba2193cb8057058c9e17caa25c0c905e948ae021922a843b1b6c10e944aa53f193c97c86b50d425644385805d078e0e242824db1805a4a7a5a3cd97168e36c2b81c82b25c55c0602e85f0adff0e2c01956fd8716525c21756fb886a174c1c585f6ac3f362cb0f8de4adb304340a256bf8ba2193c32086450cf60a6c21750cf88ae433ab0fcdfd1a4e3594b198dd2a62f0e5c2174cb58ba25afa623ccb52b3e0d6c63a856d188d316e98b8c5b2d2e02b4055864f0dc657c4ac880950be217e436d85d30baa0a8c153834d031a5b62967d0f7112e159ca68942d2c3e4b3a62dc64f0dc657c405885d10bee015411c8c5b223d41860629060adf30b6c13041e185be1a820c3c1870382078409350d781f2435ab6cd1170066129406996d89e27445c7898032adef2204a1586ba82a3054409356c38aba133c0c796c32deb59142aa56c38aba5b0c2a88431031e445aa9cc1632a7235c2b79c64f25d54b3e9678c028317062c2a8561fac3e15b43338bf4a62f193c371926f262d233636b88cd2bf95bc6099818d024e05940e056ed8cee4bba98bc64f0dc657c4b7680b1262e015cb7056ef871a331419e56ed80ae0f1c32786e32be202ac2e985f3054e5b4eb6986bcadd70cf4184838f064e0d1ab74c70d2dcf5b7436f56e5807201ea86ec33702421b7a86bd6df0d71250e86b894321b95b8e38794b0adc3174432291b70be55b7618596dcadbf031c06486a0ad7f5afc32056dd861a00cab6dc46509495b6635086baadaf4224795826d20c95b5616e8260ada7129423386b6ada311fc2d856cf8ae2365ab66c3c72d97174c2f94ccf9e4e421c136906283ff061c09781ff037d32d665a8ccea2b71c3c8ad51838e362ff48c18bde998b4bfc2974cb5998a32d2b64c2eb151d3316662856d199d3496692847f1ac5316e0db8726988f31b462b8c5b188e597463a56c78ac2486ab62c11902361b7a8a3c6e9228d54160f285a28407080ca8256a78e065a9ab61c55d0a9d5b068578f27216e3e141ff8874ad7f1744371864d0c8a11b42f8838b287210ba892c24b224932d66528cc5196a597464856bd87b242b26edcaeb0496376ab5dc6e32be15ae62678550ad6f1bac6d6560d8e2e453cb0656b5979211fc5da4ce18912575467056b386b62362b58cba118460bac54c56af81560ac2b56c7370dbd5a8e0c481b701ba0b4c15856978c9a538cb4ac6e32871538e14285d10c9a1914320846d29c610bab24c64d2be3158439355efa5ba50b4af6c4cd086155eeabd932cab6b0de487b559d8e16185a95ad66b256955e65c695638b8e500a07bc0f70a3e02c2a54c1910aa9269e4d3849ca7e7031c0628376a7bf0e241f953d18b8e18925a3c41f1a7d044e2588ad281ef5574b0380f706120c049f981130b8e2d1c9c883ad06a22c4c58384b30dde1b225a3cb9516e62e3c25986ef27a1044e05885610da21c9c36e94c72ac503deaae81132c0e03dc5a38b1329522c325a3c3510226581c07b9578964f0b441bb4113964e55740898b4727be536a5a3c11327be2e52593cbd9022656749f980b12be22d5c2e38b47164e107c8778885108e20b41209403254e2cf413b850f069a0c14ae6557ba69a5a6aabccb9529522e3aab9c4b3096232da5aac3ad16a94fce9f995a0aac70c2436e80b10ac2064496e85550b0a026cb2480c7040a4fdaa63c58325b9524e32c9492a7e30ea49f884408aff15fc9b952db84ee5432113c847298d03de0c892db265202c42b081912b36006c07b834d119600c41138581086205840ba85550daa0cda96dc0b10ac203642c292db2859520eab18b0ea7e714ac05851478de61bd46314b3f990a0d4459f46c38de615e425b86c30e59418606485a49adb0dc40c4834896ab0eac675486386de1a1c39f430589662d520b1c4b3096e35b20afc36f2bde0d1a089c0b10ac2160ca169061290502c69f995452aba218c286811310c602c40af83090336) (ReplayFast.packedGroup 6 0x6747a7474988ba1d227d8c0e100f91dee0e780f10ef53ebe34b869b08e61d027d5c46307e93ea6825908704d2418a732cfa91cca069c7144fa9834606747154f439f563d0a7a0cfa91e813eae7d8819f1f553ea67d4819f1f5d5e0e1188c10a6db4db43564b07970208c45834079807601e2bc0c03b00f55dfe16f869c86570994130832b22bd5df62af92729f933f341ff8fc8aef73f3c2768fc8aef314c40cc47a98f520bb203cc26f00f15dde1638770932b101c4ca5775870e11541ee5773806e01eabb8c091011e3d42bb7c04f047a08e4532c6530be128de32696c685ab28dc506824b14c9088611082d504bd5db6234839107ed5dae083840f01115da633094712ecf0bac439576585a64724884576388be114c2d549658c962592bb0c5590b061542bafc6630aea1cb2baec2dd04c95d6e2b485acaeb319fc30a5757889a1242baac5670a9d5d362ec83ed0c35521e258948709b15ce636c85510aaa0e64b22539da73a1cc2b08c55d2435553e383873d0b1e549e235842ea993196c11393c0a92f12041d493e58d4e4f942f254758cb6426c9e884390d4d4e3e2eb8616a563525c33d863ea52711440ee938ea513215c44f518b91a61c52300c42d0a9d0ae632d86e90b9a453c87b82172c4a221444581dd0482215c3aa860100d20ae2897c5c710962164b9c85e6a0d353243124f9f80ba5bfa78ac85f2c22448a4edc06d2c02047401949d98bfe42ba4eac2bb225d274e143827f0161273e0ef8097020a462a4e6c3850092004a3cac039021e067407481850f2a01ea4dcc455070e0f6a4c2c4611f3e02bc00e80550f0a10c2051c0a3252621aa4bec419020216dcb6d496d8c7651624b2c5d10c8124c633c86b6920719e432048af8ab6273a3fbc81b0fed2296075807c80c3243c06a80d10b4622bc48189311de2220c87991950ae2085c16588f1114a22344208823110a206c376806f00d6018429188fd09624cfc89191970b5613cc27884bb039a03c422787750ea21d7cba68f1492bb03a4435803920d124262eb92c6915f243c0fd892b115e1c72453c1912a4d19b633688a70e3a24aa45cc6d70daa064495892dc9023114c0fc8810915f14b4ba5466d8cda229e2b3890f0daa23c445389310e0e240c2b4890925ba23aa453c90f0ae21c3e28b89028cdb243c37380d501a2018438c888d10821c3c27488b906261c3438485a3115e229c4be8985112e085c165866d12ca16ac2d68485039e4a22457c7090dce1c6444688412d6e1b5c36a8931115e225c1ab92dd069251d448448b9917223c225dc10d097613ca45cc90f0dce1c6444688410e1e221440d88b90a4623f245cc71300da01ac99f88b90b59093e1278602917304a445c470f92061c3c28b895c8e1f1c3c48187070dce1c6444190f303f625b428b893a92db506428b899a917307cca4e470f8dce243c38c888d108207ec36986d501aa0344386870f0e12276c4e9896d0b46263410b86610cce5adc32b89d913aa22e4291864925ba26e431f954f1399276e387870913b55d4e20e863eaea33b9c058574f896213c2ba6c89706324b969728ef09e2b5ca478a574b931a15c44cd5749877a2642ba3c35721f15d162b6879aae8708b49a05741898e163c282573f8d524db69b68716ae7b01bc03686db0da60cdab9dc30925815ce6b4d822d04ee0abab9bc67925dd26be4d7914eae6b4b1c14295948573198437593ed0b9a189cae4936f08ae180c10982b8a58f193496342b981e60ae2b99c75f00f55cc61de93f4ae5f1844b6a4759807e1d62867c567219d5c6e324971aa9531574a54529181c64a420c7c55d031d017e329805e801b0b2c006467380ce19ca3a8c0650ea14a2e0e7928a8c6b1bfc31a572d839a5b62b94c401007a01ea4cfc08f133d5c2eaf880b0ad7f1564b5f56f18bb20fbab77c6fd0e7a0b7ca2e56ed8e0a1a5439f56eb8c9e5b9eb529162adc7195c35356cf80b60f1ab66c3a713755b2e0829190a5971a1496556c185a64df2b5fc5830b815ade0fb85aca37f46fc35a56a38ada452ab34c09701361552b0fd6dd2dc54c7619386de803f025c04c80cb019a493400f4151abfa00cc097818d09960542967c5d3077617c294fd6cd0bf1494e36d86d306691e563ca875ca387073c155460f8c1e1b7a789c461094932d6386861a988f57f46234c5b8e1a1314b734c478ac61314b78803280bf175411a85f2804b570c982805f0b9e193c98a96ed2b225afc4d58237078e0e2497c823518b61b8c2b0802500564d6462382b104fe097c30d870b0a5d311e179829f22d2186c30c86d70d025a8c4f9405f8c9e1b8c39385612d7e193c02f96972e15266698e96cf1b81017e32796bf1e260a7c65a8235046e311c02f89990be21b6c2e9971923853c4e9d38c47ad7e316c3718f13046e0a7c88583c7188e494c1c4828d03365bacb604c4780be5afc32786e31e264e4c11b95f1078e0a7c65a82f10aba1b8cb75852f2c3e4bac623909d06ee1f0c06c967f03e24a7a789c64f0dc65adc393405f80be4c1261bc5d52e090d7631d86b480bf158429796bf00be30dc11b8235132215842ae86db0ba60d74b8c8f12a38757f4019818d13e5460e019818d2c0130de02f93a686bb1b6c36c818d025e054202fc5610a5e59a41c4838b073a5afcb4b805f0ac215741468c5b0c9e))))) (q (q (q (ReplayFast.packedGroup 6 0x1cb444d881b0cda33bc67c827d224519b6378872d1136206c3368c851902322ca988c828cdb1bc439688a11082226cb5b866c829733c40a58ce7075a3452336c66d2c22291a336c7750cda5844520466d896219b23bad611148519b640d958709ad13be67a8d1d1a0233b468d84eb89620eb42e284d7060f207c42585e484fb338c6864257a66a469a10ac6490d6a19ec8da86bd2f6e14ac29285190b4603144c583c523e650fc91c414b9a1e33ec68e8cf109620c1c26b40d58c921af4336899b0296035432486b50cee4d4c13e901307fe3bfa06ac6490d6a19b47af867b236a0354bdb81ef09fe262406e414b81aa192435a867b0d7a19dc9a9827d0cda3d7c80983ff2f6e052c795910f03e23d820a5c6490d6a19dc9a9827d20260ffc33686bd236a052c18c8f1720a63c9a0a5c6490d6a19dc9a9827d20260ffc79386490d7a1ad433b935304fa035433d91b50cda3d7c9be901307fe3c2c0e680f1089e01a417097b720a63c5c163814b1e0e07ac86680dd160603e47769079011a016c3ba8ef90f1621aa0a5c2c700d2023c0a5877507b213ac27787ab04aa095c10782150f6609d2809c0d50c921ad433d91b50d7a19dc3368f5f26fa3ce481a80e9216e404c888910f039207bc0f590c31fd640648b2920522321d848308f9d234641543d7905320dd41860748037033e4184050828d05e9459618983192f6a41ba830c1112361404e32486bd0d6a19ec33697b7018a3d8617990cd20f201748f983c4931341844c485a28cdb192435a867726a609f433688a921960ff479c48a987fe0fec796466d8c921ad433b935304fa05f485b83fb214d09f632486b50cee19ec8da86bd01aa5edc86a8f611e6622a47af937d0a56149428c866d0b4641ac0f781f103d63f9c13e9012a19b147428585a2a0f30f148b291f29ebf005c01597eb1ebe0f2a829c6e10cda137c195427d81da072485f90330222023c163831904fa46b43a88f910f1611ec0cf979484fb42fc31091a320a645ec150907904d609f27b0c17d215d266e07f898f80a202224c6c52b0a32166a4c4c6490d6a19ec35e80d50a3a16145818989131736a438e4989adc20f1238ed315078919b69c991f30cda099c00d8031079519b637087030e3e098491e801b247503560fd86490e3a19b428880d501a25edc90d8f610ab2157c92d85a513162624866471d8cda1444bdb871d03f6266c4c68579131d1c763368649288919b6bdb866d0e3a159c487807100da07ec4cd974b0ada1414263898eaf6f192492b86792f6e150c35a85670b6e1c72922d7ff0c9e173c33f8705248a1852bffc5cf0cfe1c14bff8614ab1f12fcac74407880e17c2014c6510051600e06680c1012a026417e82b0b003026c04c9230aeb31b6436a9758938b120c2d849c181322714b8d89c0a493025404c9248ad0b107cb428534afff0304ac8864f0d6a101c91151fb819e032c04d809723f54916067802b0cfe226435a849b07dd490e32692429fdf1b5c36d86149f5b025404c93ae9f4f49143214f3f9e7e3e9a7aecf5d1fde068c7d64f5f819e032c9dc851d0a1616727a1c1a31ebd271e4e38f42a4031b5c90057fd82fa4d0aa80c099012e0db4a80524b8132025c92557fb879a106abfcc4c70aad5fde32d9624afeb194490d57f38dda426abf8d7ef05024aaabf7c033032e5802bf6c5d1005e0a1418892c724720d342368197085d5fae04c809b247151de32983c328ed5fa61428785056603e405757e78dc64c82bf2c3450dbd48262c79208afc70eb4a0357e19c425f8476e57ddafba2f72be6c3ff08025f3476857e187fe3b42befc2192e5d5f761d68bcaafb703b40758eaea39f473c30b4147821a051abecc33d1d7d5f5e5c9835314415f565478bff04622c52913c05d244e0f2abe9c2a704755f46371804f047a086c11d87210096442c15857cf81f6118425357cd9d960174be157cb841e094e15d8252af93475403f57c781da5ca2b90c6cd0e425c8273fc59724d5201673f8e891cee39d44028e80af8b030406784a4af871b8c3729184af830364390846522215efe3689718acd3103c02555938e461b3c06796690b3953de3868338a1fb564c20f90fd0d8a53daac9c41f2b255ef632697bb8bae1902b47c6f92d1d5ede32486792f6e1ad2bdcc64f1e025edebcd86b6af6b5d7494286b6af67418c7f0831921394dc62e6865926e15ec62eb86890c815ebe05582b4a25f0b84897526f8dca49ba96fd30d25bd5eae36f861f22be5eaabd6c2810699487600d921caf570b6c196825eaf530b6c1918834a333090c8cc57a78ca60ad2bd2c6530be518d689e86350a855e8e24086acac3f587c01956c188e65b02bd0c6890a855e7e38385990e814c3e1d3930eae2711cc235928c9e1f07acb894efd8e0a1a2430b493f9dfa24fc7874efd9dfa09b413590449dfb40f4137905e8f53018c03280691df901e603c826f0f515e763728980af37150c923913caf3315b433a57978dda15a489457958f4207f2bc9c5590ac20662401c3850846200c1da518f80aa463a8e3c4b30b8e0eb42f2841f238d4dd69ba9408a26f448c2589136af2312dc9dd555faabe0d32bc7c64d050a0d2c1a386db02461394322571b8bae5c6abc6c11702361542bc5c56309cd5e2633086f122595e1e33b928caf0b1c8c0e04f4f834e) (ReplayFast.packedGroup 6 0x21d40cd81a71c82050e02d813c80e70e2c1e640138026008e1538e9a80270a34178802300e600f400687230dca194435180131c7238b4200829f1ebe01ec3b288170f1e38ec0a18473028a38dc21785310a9638a40e181cb0f2a3cc4712414588725d5a0a1c6cd1c7e19042299645092210e471b4013801a0a340aa803d0286004c74b4143807a1b9403d88750eba066c0d387691e6202947264073807a39cc74191a3080238ac009c0130149008e36686cb05e2194435186b102aa01940118e731cfa3a248d1829f1c563d7c73b8641058a01cc206953b0c2a3a049c9843d100901cea9d8e81087a188c674402382aa1ac436686cb05e2008c30b828d1d36468c10c928f006a016403d875d0ed238f49488e4e8047008c9c98e9a804701940aa86b105e23a6c8d1829f1ebe050c0398023002a4a3a0a1c8811d963d847718ea71d563b44189838308ba21e42ff887e80e73a6c14f86d1092e262401040658dc60194a528e9a80cb1b8c372801b23d1008637182f30ca22c0c8c380952759004eb99876a801b004c0ba800c80270034009801905e6008407480e11cf238cc0dc80ae8043003408a8e5700261b8c9328e8d00e600840138b0302de39e4225810b005e006437086e505e21a8c0328ebb20f20f2c75a849908021d6c3b28787102e219c24984e90b4e14ba039c0d9001a045472b81171cd61b8c9328e8d00260084013802d0e461b3c178807303e24e0475e85511cf203a40a28eb50932050c3ad820f0f0e3a7c9028313233d051637186e523dd050e0098021004e0bc4016800d022a1b8c9328e8d022e39ac03993811cf203a472b81d3011e00ec031810b005e12643ad87610f0e1d1c0a18ff5028a0e140cf8eb709d23ae471983f706ca0a84b8d414383a644643c687a3028a499c0c240739cae1b2c36883351d66097c74f826b041e1eb2006c01300e61b8c932810b0da21b8436781ef0392053409381df02fe0cf4189800d1c82394473980390286105607491190ec2061e0aa807a801b0bc401681ef0da21b3c0a6812703d21b2c370801300e6077c0bf833d067209842fd831303d6042c01d81870d620554006875b2f0203a4743400d83921e1c3ff81431cc639640068e5e830f00b40f786d10d9e053409381e90d961b84009807303be05fc19e8339062607ac0e4810b0e461b9432884150b823b3c66283f9030e01ec9ca8e5c9d9f5cbc35a418783de1b44367814d024e004c0ef81eb0e46061c17986a307f240620f7c0130dc6499401682f103de053c0b2816b023a097c73c97851cd63a347238e9f033a09ac50441ef82161b8c932801305e200840138b0300ca1054225802f00321b9432886a303de3a5c7208e5100723b3c1fc90cd00f63a4c3ad87650f0e205c7fa84911d3211ac1e68e9508723a42767c44b0dc61b2c37086e50d9e0f2c74884012e521d9440b8491092610e42d38e950a5e11ac234850483df1b3c00982f10042009c5818065082a112c36586e10dca0bcc32886a300763b3c83c815503de1ad403d84710eca141440b91cd0a5d41e60098073005e006437186e50ca24334bfd4ecf8026042c1788021004e2c0c032841505e6194472e90790eb61e1c8668ecf1fea07bc76d50cd88e21ad283cc01309330554bc0441581da03a4207ce8302f63aea032c021004e1b2c37086e50d9e21a48ef8497093252b4297401385e6006471080890042009c178865100261ad4032868101ba05340e485fb07f2042c76e8f611cc20c4c0a187910fea103c3088ed1089e0f741c184171d95103e36586d10d9e53dc19b81e902e2049a032c2f11c4200b436586d104c23d840a7817d066d004e00c80890dc60084013802d0d9a1b2c37286b1081e105424b861501ba09840e4814d1d961b8c932810b1d361b34365861500923d847718e611da23a9c189806502860e0c10785ff2232246c00950618dc20cf470950198dc64994830803b20314186076807b0eca205c7708451005e006437186e50f1e124405783cd1c5610fc73e41ef8042009c36886cf222207bc0f58126a0a710ec0d38e80a03300e47204d1d8dc61b941e24cfba72e4e4c15949cd8da21b8437286cf0a5e3314be2924725e9055667d8d1d0d9a1944146815500c60ff47688edd1ec21ac41898ebf02d605d40bd8e611c9e3a1c086886b252a446471e82a1054e19047558e9b2a52024410889cd1dad404e231850102a60fbc015886882ab34741fc86cd0d961b443288edd1c423d8435897d10096055430a82b3272e05f40b483369ec31b84bec4f5f806200749d841559a3a0fe417982f10ca20a34be8804b011201341598017003a0552783c5132445055602586cd0d963b7471e8e4f0d6221a4440922502aa185c730822106264a540bc8e869a3b33ec2008d1b9c4234560be8ebe9a1f3b2c02b97c299f70fe437186e519eb0f147654cef858a4d92637cc650ad231ba673c6ff148f19dc9c7400f801e0f6a521d04b20c609ac793498ba50a0884b8d4989869a07a41a342159ef64d8477640d5af6e192437080d5220a08523d9c21d04751dd607d96da842b119428c82148cdb08b43c244ef8b4247ec06e427d9f7a3be41368fba842b59fc2d1414b9e1e168a06ac64901aa16cc90d40d58c92085492d80d50d6a19dc32b85672f6e14642cd979d2f6e1924277814b0de2)) (q (ReplayFast.packedGroup 6 0x229203fc2d32321001e3d8917f0fea1d6c1ee800700fd15ee0f59430893317ec9cb449388e20fda248c1ed02b9105622683850845103e16e84710d350d9635294a086bb01ac07f80dc84f7119c39d85b70b4508a61289175010108461c7935a837303b403e41b38156071a0c5c0dd259649ac23286b8830f43bc63c414d8b8a1812088c55d0315011625b9684804732ac64a97911951004e21c8802801b004c00680231c1205ec0098e13004705f400681791cf10036006802186263d82006c1f300260a3401181871a2a4184702800d02fe380c191929510d63854700878905420a9c3df8e0f0422382a006c0131a2a061c70280451c3a4184011806f001a1b2c36882f305e219440ba83350042053467d8261022200c422583f10a2e0fda0a6c25b1d9d008636586d1030e004c68a906102ea0cd470280451c3a008c037800d05e6386422781110046004c68a90610ca233ec022806f004104460e680f10dca0254150814d0366383c0cd8e070122044490287510f160b143d08e2303fa443c2d48e1e80431ad4340836b0041061e0098169030d011601180130d9a1b2c17886b1008a06e430a826502d20ca470941b98a0210340dc901320c10116011801305e20114114827b2ed6388213dc6cb0da2006c12f833502fa3882114c0130452103400e922505e63c1a114d76b20c20c8c70940458d62008c00986cd0d961b4417982f10ca218549c98cfb272e0984132801b041a011419a82290a520224710404582fa05d47028e190f52382c7078e03008a0244086886b0f121d2c1c183871c2e01cc70d422980de0c8c4e684191c2508461089450837343fc00e976a82ab1b8c8f340238026008c706817d1d3d008e009802302aa061e0b58e1282ab05a4011c0131c42008c0be80130d961b44146833720c238cc72b929502e6391a011c1f30d961b4401181550da2004c36586e10ca20cf419c81870d6a59a47104187802601c4238802103d238840b8978501e9008e150801300461ac40c38e211d56398476e8ed102e2024416081cd01e2113c00a8e4e830f1b2c3688155866e3d82011c0130ca21ad471084190095005608687508027008c0748ebf0dc20cf40c3832506460c4c00a82a1002600340aa97810eb61e1c8bf81b904d645bc75541b98dca394c43592051c8639a40d9814c80473afc370833d030e0c8c0dc8313002a0a84009803b1cee39d4135916f22fe1d6c011418783723a1c0c386e11d7e0cf40b5817503720c4c00a82a1002600ec72a8e451cee1054435418781d23b14009821100760a34a2887c10ebe061a0dcc17b1d7d01962c4926a8047055403f4015802600ec0aa801501da01ec3ad8787004638cc370833d02ea0c4c712817b02d638ac4358e26804700540768155002600ec03d875d0ed211dc328822d05660a349d080a5087601940aa828d10ea00540768013007601ec3ae8769014a4e843ad8651045a0acc031800d037205d401141ef839a0522011c155051a005407693a10876004c01d807b0eba1da405284770ca208b415986e51c92008c72541b98336023437281a702f6414c7328e7d09ca0d0c1c58e851cf607bc22881dd0c761dc41658e8880cb1b943288eb51d72008e1c5835d03dd00560aa8651002608b4159800d0dca0bcc178828d004605bc032813d002a007402d8e3d01c24e8443a97730eb606e41a18e71033e3a1a0dcc0e1011a018c37281b91d863a0c24881cf033e07bc737863b09ca3b7c76d82cb08be1dc20dcc0e1011a018c35881b9087a3b5c7438ee31d8a11840cf82cb039e461c738877103d6117c77041b9811a3b047668e7d039e0b2c0cf87711cda117c8f68ec880cb066c43a81751c65008e72781550dc20a340118ebf067a0c4c0bd806502a63a1c71e92951cc1019635881550ca2004c11682b301321b3436582f305e221a430a8cfb00ca125c8c388bf04d63a9a032c6cd0d9618545d88ee31da217fc75340239c7221d40d3840e8027055400980231c79004e009802300ca0a7c7af828d037208a421f8eca845303b49d040138046019414f8f5f0dc61b940c28012817303849d040138dc601949d5802300260bc40aa827b017238e43588e3f08be117471d879f23b902e60aa827b0172004c0328023053e3d7c1468229274221d40cd836509221ac492784931db2117c76a449388b210f476644919d8e10f4769427b804638f414680e12742008c71e802300ca0a7c7af8013051a1a8c11483651dae10f47638ea90d623b3431182c5006e0234031807b10ea1d6c0cd87bd0fc61ffc3b8924f04f633bc76480110af621f21b2c6e503dd08a614f86cd0ca219043588edc83df591411440658046004c03182f305e2194414682b31c5a026404680e1006e055403d93a110ea1d6c0cd81ef1d2e1ac4032924f1d3a3a4474c843d08be3a5423091eb1ca2076c3b882cb05923a3c74581e300de4d8a0f7c0231c5a00dc0aa80e100f61d9440b828d10ea066c9d080130dc61b9417986a3087610fc74a8e91071607bc1e68e9300b6113c72084930346169ca2b8e6683df102468e414d80a604f2039c0570dc61b94039401385e2004c07480e11ce6468c715401382aa004c00686e5051a008c0a681ef1cfa38d443a819b034e3cc472441ef853e3d7c0dcc6e30dca061602e83cc829b1b947398e911c5a) (q (ReplayFast.packedGroup 6 0x13cc0e7810d008e03c48ed80be9567399c6018c1f1de2223461086a307f2009460694b517b21304997839d1cce300c48e892107aa2aca3edce67180614b4b538bb3170a14945ce8bd90ef7568ca5a88a08e03399c6018ef1042e223432b88412a5a45042d5449997d2146460f87010d4612645f4467186ae390224ccb9d1cce300c610891d1242453c10b8897111a0b2c1ab94e9108216b42d5976306121dec7f287db068e12643384e8186120d1c73cd3971fc92ace8a7888d1082225c10b82cb224e2acc2d694170ef51c065f48e81181a1c0460f8c1d184239e4a768c149cf31c0460f870b1d12173ca1b8e790c293a2660e8e6718060fa4a724701983a30843808c15298a22844208e67180614548aa8bb28e031c0427d85cf286e337473cc2dd1cf13a065f48e810a1a2f62742c25b04553a0660e8e6718063084a1a8bb31d023a0e2418bc69d03399c60191270a2a307a73ed41905d64c6444f4e7b83ce0d2273cc4730d3939de33090f69ceb1cbc89586aa9cd71d5473586ac9ce359d454a4e67978e39c47334e738b8a5a3a738c5290a56144c5d98c1f2d9a2fa2737c4670ffd39b61d683072a6139ae1758a949cd3453c6104e678a3e2f62732c3732841398e1ce95909c87092c8354b1b96360d540588a2a847f45c411f4dff9c9a43b41a34dfb976a2ec45c68b751bef390c5424df39be637dc3338dfa9be7196c3308df29bf337e46ff86591bf9397e2e686670c0539762c592a8844f196c11394069cb3191431f82d90d3d1f963f286a69cab198470148918b7e2242729c6d70442394613282db068d393616d82669c9752144224e4985d6421a723c5c514693916116956a9c870d6cbb44e4186124bd23cac64b0f2938fe4388e3b90925a3a71bc5c30d7e4f2c3204e35847608f432891ba9c6743449184e2d8a320cf20fec1cd03f938ae0f8873b1c56070c0c88f8908e6144c2d24e2b8aba15847c446af8d5e1c9a55fc6db061a0c2c9f58990956711ec2ba91268b131c142c486930e7927be4f78ab3157d38a61c983ee9c4f2ebc712cba5075a2e9a559cab313de0e9c55a49ef93de2aca711c7f3280d387e32d969a9c3b1c143a04e1b88c210ba6f2c1c300a607020e2c05900aa0712690c3ad29f129be14297ed2d2e5472531d1e303c20d1a41cc0532aa906960d2883914c614346db4a639072142c5f74839834a20e42928d649073069441c85250a46349a52fc39307e520e641c81a50ab6157c525852508fe57a46e94a4b8a4a379241cc1a50a4a37f20d2c1a50ab6373c6b0855f1bc2148c2868d211b6611fcbcb41a5834a2f3420f8a5e834b157c604855b149606942918d0b0a1a230468041a5979a20e40d28a5f8ab62ff241cc55f1811069623f8a5f088a06943608715111a06ac81841a5835606942d888390939297e4058807101a221c415883f0e2a16c40d086c10939292e537855f1c3629c4529855b14c6107c5358e1d149614244608a5e9c3b157c529855b14c6107c535847f2bae143452f4e1b94a6156c531841f0abe29ac290850b1496586452f4d458cf249ea670cce12baa351270cc46d284938564cc8de48b0b11fcb4496d0822316140884e0f8ca24fda6ddc59b03e2458a6d7c64d050a0aca6c9c4830d4d36461cc843498d71924961805d24b531a6839905904d63cf2467c8cf2036415c2d49054919f233c634826b203a16a48384c699e1616a479d48cf919e41ba633c6790e7d18f632497872e36441c31e4c618e2e0bac8d2415382a60c24a5e4c598cee2422618c67d247d28d61d685e49293173cb0e450797e228d428386ed0dde1b9c44c89490e7d2b4e94193c08a0f141c51ac6e917f9252e1f494368a0f31a46c8867f18c22fc4377850712964e8c2878c3c9297161c32b894b0dda1c6c44587550d520bac569494b8dda32dc3778a348a0f1bb437785071b26161c63545078dde141c4a58a358b0e30c24a5c5070dda32da283c6930d2a195c37686ef0d7e141c92f8c5d06121c6c44282412696189a283c6ed0dde141c4a4c36d18b9141e39d86ef0a0e07ec1a9836d129636bc51a45078cae1bbc35f84770d4e21bc120862704ee0d4432b84770d4e21bc423850706da0dc44a589491652316406e807f281203ec158865318cd31a637686eb0dde31a26c8c6ed0dd61bbc3448c6998d236ec6c885878b0e54d2630cc611b7d0a4604d806f05ba54da147c2911ef63da41478f749b6b15a46da4e0d9b2215c46dd4e099b7e36546e84e0783d65a2a702d6d50c81380e2e293e49c03130437484e7073a426a68ad627004933ee32c86a699df0c2443c49cd8ca617da433c6d50dae1c2c43389cd19de1c1443c8bf0897312dc25c4cef8af212dc86f4ce9831a0d3415181be939b1c2c5f148bf8c960a249f5925a90ff1b5443c487d8c9a5ef4157865727d121e696e94a91e1e5422433c7051811205e0f885a2900b193414286449007266439647ff85be4dfa148c29120ea0a54822429185320a4482047c18d2e1a7c23686448f7b031c12f47b187120fba0dcc03d080206e23d6c22122d20aca3d3c26b041e00ec0dc82330f4e1d8a3d0d15f04c11e7e22783fb24151e562e885f680ff041c03f478f82460494309425184da1d2c00282508c27182c30986de8c1f1824307475f8e7a1b4c31f47518e1a096c30b474b84da) (ReplayFast.packedGroup 6 0xe746a193a323153a0e4cc8dd29a8712242408d4298bb01c4286852307de033c09c95c522261b6c62e833f0c8d3176038850d0a46444c1f983ef08de3054292851f0db61b746c78e831d1e139c39281a50be2248462e8e959d26543c2b883a91a6d3a4e6dc83a91a853a3e1ce83c318b93a0e06795fc98bb1b6c36b8c5d065a571a6c7c50d0a460fbc23783f32b8a503209cc131027200ca62ed1d31b1a3a0c6cc8c5d1b2e363c37a909a9d0715c46e497f31ba536366dc8e151b1a5fcc6de4e7fabc644d2737c1051cdd397e3788e5e834b158c0d2427b83e209ea738c6f32aed39ae372958e930b03ec4c24e678c924ac2559c02d156527b64f69162882b10e420a44998d9a12623bac2a129b1103e308840e8b6b16d43ba4e078bae3bf268ac0e12ee533de0659592984300dc7d84c1f8e165d3260ec461264925b6236896c92071924481401f8056007a52fc71314bd30562ad92d4981b192c92d4c038e0e39fa5f4c6492f0d2f660469770978f03ec94d4bb388d65c525cec30d21b92c6e077928a95670064b6149ed93da5a9200fc017003d297e3748ee894571654ab849238c9e556a490ccf71a1615c4681491f847608f410d93c49233508c7c78fbe89f311a4991911309f2184c8a248778a96381a41fc05707160f223edc6d5213d1df624b864f0d020f9caad4747923242aa24cc6d30db6297a202c2db04c90c0e2e2830286670eb496f41f5ab3220ec41e8847110e540ca0141539cce300c0a98c1f06662fa40fa86ed0e2a2234420975b17ee19c460e9461232e159ca68942c866710143388c1d066630843838e7f03ea054c60f8e671806247c491871b16362234328884106e216c458184770d7910163388c1d0666308438381f502a6307c7338c0322c61d0460a85670dd6465a199c153183e399c6018729066610140a98c1f03ea399c601919d229d10162b6874683eb10145ec81f5181a054c60f958b0b0910165ce8e67180607dc5158671183a1b942b1849883eb2e747338c0303ee28ac3388c1d02a607d45ec8523004a399c6018b9d03ea2f640fb8a2b026e148c5d9840517d219c460e891f12465bac60a87db1116220c3fd88230efa5e2c1ce90e5178d1df67338c03095e13048a9856917ed07d62028be90ce230745ce8e67180607dc5158153183e134c0fa85692c8e2fda202c77d103619c460e8b9d1cce300c0fb8a2b02a614345ec8517176634545fb8405234d1ff625786d92cf2135a3fcc51700491df63388c1d02a6307c48f89230ef91f6e0a99159183d12b61bf84ac8ce3054c60f8b9d156639c22c2d4a70e3510161d38bc682a7399c6018b1b28c2054c60a852d176610142c28bd9178e49bc3298c0d0a1617141d48be9280612ee3fe90e4880b14b45d98153182a101460e8e671806122461084bb0de2198489686a70ce215c45f445858a5a2ecc2028c1d1cce300c4908bf7178e59741d38567234e150c40f86570eaa364a202c52d176651847338b1b18061944b088bc724de2fdc5ec965d0ad214645f44153a8c2399c58d8c03123e248c0a98c1d0ca258445e396e724de2fdc6108bd90ada59743ed4153973a51847338b1b18062f1c241815317b2158c93785210ca62ecc60683a90a162fa42028bf7276a21dc20e86ad06fe1612202ce67173a2f1c1d48c0309060d441a985690b5620ec41e883f108e20243fc87550bd61124202970d0d59054e7338c0302a62f1c241852d17660e9c4908bf72cba469c2b3881f0a861d54b7149219cce1b84a308bc7074e2c6c601855d2c4e1c9c5f486531e2a303420e94912869054ea308e67180630847358bd90a5a2ecc2448e8317ee15740c88bc72e720e9c9738be926e6131c2b381532b0a2482741ce67180615b4b2e8bc69cd7399c6018e8318423a3c7338c03173a39ac2d54e8fa8c2399c60185670ada1f1c5fb4e6b9cd620fa338cc21173a21b487993830ce253a2745c55d2ea13a262b894489cfb19449374e698fa60c72720c6fb07b21714125860489772e7419d84ba90ef0ea47338c03090621bc43b880927f6210442f8bd90b5610742609754952b09849c985d50be5248637a8b84923b164c935479fa7f653523bec88522b23054b758e68897712ec6108e671806159c2b8856d17d21d1e5fb937328c112ee54a8b851842399c601833d0a5a2ecc2448e7c86b31bfca67943713560c1e16e853c86070c1c891424da3560684bad41f597b22fa425886ed1cce300c48e8921173a1c648cb8885110622340fb81f903ea206c3e8882310824cfc89184f309e212ec2d58047070604ac227877d0fda1e1c3a387710f3e21ac126830306b11c0625886ed0e32465c4428883111a206c4118841267e448c27984bb0b56011c0e6812b01e21e049014087810e02ac08444999cce3b9c58d43338ace3084374815389321c0460e8153183e399c6018ef106662232559ce671d06300a0a9c1530fb714b45d9433390823a0c73385ab1805054e3808c1d1cce12646018c210912458460f8153114252d42928bd882a72e7460e84e91842399c6019659232a30541ab94e90dfe0cec199815304ba168c54a80c908ca0bac17e90828e03399c24c84e90b36300c610891d12421f6c60f93891de2085c3808885110622341658a2b1036208c4208ab31766148c5ec84b1135e465c99f85ab2ec6)))) (q (q (ReplayFast.packedGroup 6 0x170c50482eb0a221aa4438886d109243ccb479383142e56b4a3c4511a9560a1432686570cc2190ca3c935d0a861c9c29f842e863b2864a558805258e11b432b8a29050a1934a3f88b311d61b0c513831d0d5221bc4388847110e4d0411687851b5e0b3488480f92b5a037450b8371131245641a594dd032a144218ed4ab100a23ac1708d510f0a0154116956b29ba365c18e842d2bf9292e50c94ab12121a24a3c86571b360c2450b9507113e1d5450c8a4b0d51366ea5589090d1251e432b85d7050a0d1c6cb83571b3343dca6e46c3a9562864142947f0dc6174467e865714120bac354886d0d8643cc34494792a0e285c184951f0e1a4bcc9ab955f21e11b0e50c947f29561f5450482eb19fa11b432b85d1013623ac51486c3085a0c74a6e86eb2e7d1f563c28daf0f2a03e494d46c399fa17443718285046e08d4afe92ab00664bcc90b81252d590c76a558d970dae0c0436e83531b1e285c9638657100a0a14326851106960d5c8f882df0d865e844818a2928fe1be4504824b05d60c7435487550fa91b0e1a98a23142e1074a3c87c32a0e226c41686c3144a52dc87594650a162882361c3531446107490d855f220e519428284b32a2e2882288c35314460c4420e818106821394a2e94792a0e1b0c44d8a21105a4b8c2888a249b2f363c37092c7100a0a1432692f3068e262416f872706ee151437e90f10dbd363e3708805050a561438183092a3e557c87892f2852f0a5c06c842e91570ea4b1b41d389421ae20e5c8ab0396074c7ea48ab91563f426c6c64d0bbe0a0c320403980fa308401c8f449aa30a148fb4d4f832e133c0934d4981324e1a4eac3ff13a912ae06280d90955351e604857917c5350e6cd8dd69a0315b42b48d009a7f10e43124d3ba1de43d4a834d3783a2076c7eb4223844639423dec7bd0111349e09781be93b342ec4ec90629a17160ca06436588a60d92683d6dd263916062ac85810aa5341639f96c10e81340e08384aa99ff37cc6fc48d38ca6234c02f93ea99fb0a144b24ca58dae1b6c30b4c7fa2461fdc2014c6f8b8a500a632c7090b061d0262ec3732dd91cc6378856d0e610c7e3838389063e0fc25b3c4830d592d763ca8152968f1734b474b3f88da10ba534cbc70569234e46985f094970bac504491995122f6cbb48bd6827b00bc00e813c82b7056c09348d3a5b208dc2fc48bd80be593a412d1210285188e87993828a0f1b6c186964e89e32ffc51381f71731139e33c9208863f165c18f41a1823e124209cc5712b3102ce28685230db602cc36b83f30446571a059c50d0a46444c1f780c9019e0fccae285250a3e1b6c36e83d100e204e42838d8f0c4618fc5f4864d0c8e1c94059834509ce5534184839d034213c45b3835514d113c641284b7101615a42788827107a3bcc2d58a5108fe2922412cb5d06aa29720d0c1a117c620a44128b3e90531bbc3748c64904b31745f541a18dda12dc41481a10e2a220c41188cd09e1068625b86ed0ad231742788825104e20b441e91ab2eb656640d08a4e905312dc37688291759188e6c7850700e2143429183ef019e04e4292851f0c45202e8a386fb18fd188e88983ef08de3054067922507a201c44698623123222f460a86dd149606946808d4109ce11fc20f839d21b211049f8880b1b4e221c1e190ef2dba31ba525c6e90ada292c64b8acd912e0dec8cb4a4b8ada107c86c847f175124661e888bd19fa36cc69d856d08fe449a45ec6ed096e20a62b488bc8c4720a425b85690c46357c68f8dfd2b321bcca464829968e36dc67f8d3f13325742311c5690c463594b0d8d268c4712dc379862309e2329441488a128320c2462b48d3a2260fbc2378c1507a2234c6ef8da31c2a292c6a786f30c45234e1e888d31bc2367c2bc86e9096e22f2469cbe307a21bb425b88d31aa215e445e48d38dda0f4431188cd8af23022311c4b72b4e5e42283cd8f119a01c4286852307de033c09c911308de305406480db07e6571491285250a3e141c6858d031a12234c5f48d051a12188c68548d3982a2464683948f1a09141e46680710a1a148c1f780cf0272444c2378c1501b60fccae292250a4a147c1e888d3159a37042838d3717d24bbc6df8e931a86462a69bcc151b7a34dca478dbe9a6f36f4311c2170db61b5c30b86bb21b6188c83f828b28360c2432887ac959b1434291911307de11bc60a80710a3e149491295c5019e04e446683f311a6351c2868c151a6d02ce566932f016534de184914f1106223487988412b3234dc62795a31931351e60a8d970de6351c23f94490612567a62ec4892315246660a86db0dba134c31f864d0c8e1c9467084e71f960cfc1a28acd2182405c7cd81d51231234e0388d991ba6370c37688d322c23742469c6db0dae1b745f48dcf034a139c1ce97f31b92580c1e186170d765b748b448cd80e2143429183ef019e04e4889846f182a0fccae285250a3e1b5c1e88c5d0e8a24847418e8f1d063a648e989210dba3a5c70488d3119a352423f8dc2919b248474a8e9d1b1a56441e188cc9d3b0e74ac88e929d2b15c423f8d3691a7474c74c8e971c12234c8a7888b0ff6100c1ce95911d29234e0d284e70e2a0e744694e979a863a5a74cc6ed0dd2366274bc7152316222c1ce875509ce1a9c32d81a49d1f1b6c36e863f17d21c9470484e70612) (q (ReplayFast.packedGroup 6 0x2ad476c8d229a1b3a549634ce58a263bf255acd19191634346728d17090659d455a4f3b971a3c7e1a98a1a9e0f32441a98a489dfb2ea45d78ba5176e3bee97095309de7160cbb095ed0aa53b967728c809ddf19e48fa873d0daa1b4c2a8834312053ba69698e5a9dcb54c46424edf8cf2160c72d863723ea1b5448183432ec13b6ebbd8fa49a4733ac6918b551a22120c8654ed99d3e2e9276ac3ad261a20ec437903f2cee364a769c41d17d13b3e3aa912f0d513b3627d86189d9303e40e14947a4b2251c4814ebd92623af435a4ec38c92175c5f49713220e10bc01895889d83107c98f475f80c2192433c86b51262495c3af863f248e1b4c6334ebd80c21c24a1092470e793ae620f83ad0966469c40f881910b220ac9e896770a693ade25190ca9d5300b4ae94e9faaea535274ec7051dc90c0e5d38bb11c4e2ebc1818ba89d330a14aca8804914f229ca544cf38dba52a25aaccf316aa3462300c06114fe180401946378ab2160c36c86d30a9e18dc72d4e978dbe3a5603090d09d271a244844e5b8b061cf26fec3ad190526fe1b786910e7d251e2ee952692631924498493b80c2504496e828114fd1ebe344940c817b038477787af017a4e5230ec61d0e2924ae2e69492921f060496248fda0e20c647f648f1807e0aaa245c24b09151f6e99380b08eff1934320470f8a8223ca26cc5650e4d07ee2ac9326835f156c983412ba0363c2c135901c81a750a40d3821481a345fc3ad874a80db14c4217406b8ca649ba030c06d00c201aa061c6eb018501ae03588f081871964b9f40b78cae34ea03dc6532d8d01c605b807a80d701ac037c52d067901ae037806b11f901be29188f080d701bc495806b121e01b629488f080d701ac2d3806191e2145c4df806080d701ac38788f080d701b40358ef10962221440d84d90252438c2588ef1110a206c26c9123008e04a4446884109d2169c06880c300da01ac06985b100e25f1c3ae877f02fe082c0cd925d025604340878f49035e3f4a069c947232d01c6038806d00d63bec2768f1e80df01bc03680d30fb65cf4ac240d39cb6034c068934306ee07ec6fe893a9d1f04a489f4e5b8a4e14549a180609ca3411c81d85ff209939162e2941c9bfb01bc03697b29bf312c40d484d89be71b7453f82890699016e02d938c9bdb193497692f2928f1bb437789469bc3164c45748a991523ce48f090d49bbf1b6c36b86dd0c3656ac7f74dd3883a43aa454ce5b11523cca6e8c6890c691976b48948b0d5111f632e847d0d4d373e32c8d3f9a7e1a9a6e1c6e32bb652ca6e0c5d5043217ca6dfc3752f3d36f6383886324f61ad435b873d06e2477a6d9c36d18cd219621d88648b7316e4b6d419d833a3cfa6d1c7210d69351e04b946e98b7389c5ea83a7178506767ae81a7033a3d324c2d60b1a8e2fc2459d0351f3a4a547e647bd9f0a069c814460b9fda40dc7d092951f9d1826035804f0432055436180890f7a030406380c927161824305898507125b746cc83ee8c1301ac027821902aa1b0c3de80890182031c9c588b30c1208f44c28c5b0e1a367e184926c98b70eec62d48b38432013c36187bd0112031c459938a9b3702340498f569497151c2359316833f409c7c1819f20191b0e52586c29aab37b46e38d752c5a35525b8c2e505d62dc2414c6ed105136668f2961e9a0712dc6554b018dbe29fe26784cd0065292e20b8219130b013c11e85cf2edd1e3e1f2878f00651b0e10c96f9272e013c361823891d71cfc2d248b384322ac411e47d3960229fc1748aae8d870864027806b2bc64aac1a3823d005e174c1848653117a1ef2355d4c101b6340a2a2c4830d56195c2a18567207d046e08d8f308a233cc40a185f689cb0db4ad695670e7d0c763759370852f22cca5588eb050a0a5c2a286db0da617442eb92f313120c74a3f92590cf2144439e935d09ca2c0c93287848a8b0a5ca558285258e240c3448984852f52ac50c828528f20a5c50b835b0dea1b0c96386570e5e22743e9854513120c045258c59145244945044a4ba9560a1436192c71b321934a3f8a4b0f81151650c94ab0d864b1c6cc9479052e285c37a835b0cae1cbc44e87d31b1e201414288b311d60ddc06e834706960c043688311061e066421697ef0a8a28240548d51224a1abca778a4b28fd3666346867d130b0c74a3f46c3852e52ac142864d0db6175c1a38989063a0ddca3f82df05e2190c6a889850d710a5ea5582850c9a22cc47583092a3e0d1c1b486c30f0a36bc07c80dd1b1e17742eb831d28fe30c414b86429b1f201423692c68d8752ac1428309068e0d5ca3c86c3258e363c32b8d988d8752ac142951f0c9a22cc47585df0ba2175c18e947f0d86190c33d8b031aa2365e02a823c8d87175c2e894ab050a0c241a3836925e6547c32686370a22486c2a295968a2328a4a6e831d28fe52ac142864d116623ac3218965258e289c36d86d30bba0d1c4c48511142e56b41b48e45052f0a143268785160610acbf48019052d1446189956b045a1e1458182f108d649ac1bb431d945252ac142864d116623ac351831d0db6174497983471312289c28894dd0d86195c330864328f20dbcab5822d0f0a36bc07c80dd08565fa400c81988d875374a5586eb2e7e19b6ab582e10cd9144650c94ab050a1a8c514831d0db60d1c1ab85dd0d9a) (ReplayFast.packedGroup 6 0x34ea4fdca01257227ea115c28104554b4e20f8bd0a59b539c4d748938cb6224a6f5c65b1bd54b2e1f4805f0b9e54ac4a552c3877a4e9a177c37d05dd4ac636e86d7106a3292955cfbf1e1d350ea878d42a5530d6c540529780b206fa945c6510d6d4a0e0ca919ea4f72c0c14f8988a4e700bc00c8fef1f6209fc0c980dc9fe353442a94ddf8da2377a7a1c9910db214127a0cf411e9e3d0c7f8526786e25e7a706c6ef2ad1317e3758c5e9b3b38342b68d9ca4c312cc9dd4d4f8622353a8b4c6bb22d2186292ec3e70b39252e385894a9fdb59fc7f64c5f8dda1bbc62f51d3a3a60aba888c5672221496e20f8baa9db302c476c52598b060d043a051cd8abe194493942a7854e4732923d1a717f12c7658e8355145929d61aa835314e9265635a89950c31137e37185ed09bd48fe24b931aa47b124c930873ca3bb4e5c8ee523b9b62459c11c84d1222948c602a8059038d482e10181c6a40b173ca1b83892b8d480e34286b4a3f700cc81d91e486e70dcc3439420a31b0eec8c651f78b8653aa8faca7f0a9d47be32995f0a3db0c249a751eb8ca622f28eed1dd04c10be6167810705f11b0e82681252b3517d636185f4a31b173c1e1918ca3d3097434e4a6994d217e28f3c1f10b4138169cb8e04a3c319eca1251df84c25b54a9e51dd859e0aba341c70d0d06097430b440b88161824a1b44df89be1b7a8edd64529a1474e50282b0a39b2f1c35d44d98c9e1b8c26c43358db60cd256ac3c32075087636d821c866b1b4c19a421d843a17ca19bd2e715a90cd619b91cd06690cae167832aa39b3704b7c51b18192036410550ab8e120dd485551ad8cae508275ec6490cf23af28d2c4650d69467e53f85569b732c0c35e4d439a8636e28cec0c5019216820b6c0c502d9465e1ba8373092d464637284c10dbd463637284c520991b0e361841a892f125c24f80dca317192433b86b4a30f4c2444d4087840603745818086a30705ec0b28336a2df0da48b7517586d60d228b7c36b01b9459639086bca2ab3d3435a514581ba5e4c96651418c32185c23796f0a26b0abc6cb82b0a25f00348bd45bb8e4a16ec35a512d8dd215b4894512b8e4a1ada892d4d10a9d444620e8c14847f130411f510f83e20372886c5710e01441610487fea1eb39ec19c425b84b632d2872c357271108fe372823ea0f33f3c36f44c9899241e25a0c56d0f8e2d02624c3571c6d311632b970696471934937467198822c8c5c68bb5229e220c87995070cae0d6c3778f05265a597c5d889090ce131061818bb8964731141818c490dd230a41a88b23188256d4b9f4c418cae198432d8c411212310a67cc9210ada15e467c50e38cae5672767c65b1d9d1a2e345868d01b9437e345942708d24a3286ec2b1222a365a6a2cd451e7d1f6e73e86e50ac61f6a181cb8d06a60c0a648c6790d6928e6383858f0e810c0e51c8303192239f4b094a399e3e28e27d7cfaf0e7d436e42288512d35436639282b499232e346488f1ea1a3031c88641a3834621d2866c51f0415139638484e48b2f165c06e50c1a182433421d84391ef94336850843f1efd43067c090b1087a428a855c58b0e8132461818525171a597c5da83030a3e143409b90ab191232446428c811bc2594cbcb8c86a1572edc181851f0e36222c3aa90aa9bc3158c0c893b51bc237b4a2750ab975a588425686ac83db07b4282509f855e0acc07cc0f905f93b6650d835516150c0e5d38303171937ce05894aa956b08c494b82e527a50c0e76c8ab506063c7cb138baf2cbe37cc33c8285128e150a181cf1f1db21b841818ab5213e58443248e8aa13f2ad41818ed9175e597c79f8df3974a2eac75c815280c301846f94d4980c235226a3c0611a8d2c060308b008f1f01843c74a7f80c229fa6dec0611b7936660308d989b8701846e14d0580c23412469c06111a5341e0308d06917b018445e450780c2141a737c0611cdd38ce0308e32917f018445f4abf80c22afa4cec061133941e6030945498630184618507580c24632108c06104213e7e0308f9e80ff018403f47ff80c21ffa0c5c0610315414e03097f0a09b0184b74504180c25fba81dc06125b113be03084eea06f0184a59503180c25f0280cc0612dd5404e030979aa01b0184bdc4fef80c24aaa7f6c0612d95273e03089ce9fab01849654fd380c2460a0a8c06102a1080e0308202988f01846234fd180c25bfa7e7c0612db93efe03095fc9f630184b004f9b80c24faa7c7c06128013e0e03091869eeb01849b1499380c2264a7afc06127012c0e0308b02840301841004f5d80c247727abc061221d3d3603092469e9301848ef4f4580c2444206ec06101b9125603084948067018401944c580c2131276ccbb71db22eba691c679050a348a79fc679258e0a1436d86d324b20d3443b873c9dfb19444f64ed58e120db4a9a89bd2d3e1cfa72ec24110a50c0e5c683031e3d348e4a3873c9a2f19244f64303956a4e7c289830299cb1584451932701ed0c0e030965f06061944451800d0e0a19fca0788631cba1ae255acba719ca2ad464483c509463204647848319160eb48654ab58a562ad2672cf1f176a2ad46728baf1a2e2e9268cc1912b61345e76a8bac99cb339455a463386da56b4319913c99cb2ed45d78ba52cbe28dc3388eb91756160ca16935d2bdd2ad667283c50946))) (q (ReplayFast.packedGroup 6 0x28945108a1d2f3a4f3451141c1ab8604e609c860503821bbc38b888510362f945ea8529175e590c5e14605838204e429483a58dde1c5c442884721364c2471341c18272008c0e094690dde1c5c44282410b8e426cb4192b900921bbc38b88851036220c1a99465115a0e9451041c1838204e45f28bd517fe1bbc38b888510364cfc0948917111a210441680b10b5a4b820e0c19b02721bbc0118717110a090440d88830b8e426cb4192b9009218140e0938726fa09342418bbb11ee0e9625883a5267e55fc3a741c182721bbc38b888503361814b41909b0092090495c85c7110620b440d930726fa07042588333074a4cfc3a788f72afd0706328871317760cf475f9439279a2f4209cc51f0272008c0e08bff181e1bbc2918671091209320e0c1c128fe0d4ca4f8a092cea120caa1424d895a4db20e0c6ef0e2e221484d839d108e04dc29181af0ce24dd4ab19325179254445df41398a3e37cc73e85230381008e09c8023049a14a43778717110a206c5c88b8d1726590caa145998cb64f6a2b9d5731a05093628f81398272008c3778715110a223440d8841049a15cc2cc8a19172e2e4c5c68b91173e4cfc24481a90b61166637186ef0e2a222c3aa8857172e2e4c5c68b9f24e612248b085cf0d4e5e5c44985670cae2e545d18c1509821c1488997ab0e8915ce0118139038109360e0824d0dde1c5444188231116215c442881b17262e345c89123062e0e74ac88b9a849b07043778715172e2e4c50c888d10822214416824d172a11162ad930483831bbc38a8885108e3cec2cc94688273008c09c85230dde1c5c4468841110a206caa1946514322e5c5c98b9f267e06a44e241398046070429186ef0e2a2214327871317262e444dd8139073a52ac180959100be37fca77833d27c62a0a0e0c6ef0a461c54442881b0c3904e640d84b1224647dc43d402380461bbc38b8885027215cc29484450ac208140e081c7260a206c9cf865f2c26510cab984d7074e2e3a32fd355013a20243898653036602b4380865f190a32f464b83a71de9197e40d91230cbe5382380c7772939197e0c6903a888b1bbc38b8885103604a422245738a3e1b8c8f7960682731bbc38b88850046147c09c881b0cbe219a09cc529004704e401187130a5d111699f97232929008e5cb8445027215cc37787151be6008c5c986ef0e2a2234420819b11de1c042b485ad1729008e4468841110a20b4654896b0b5a32ac2b480228ae71bbc38a8885103604a409a812f1be615cc99f8b928ae7194c4b5903b1179111609c84450ae5219e6578cbb1916590c64e465f9036211c32f86c11dc9197e64a9563190515ce3778cad198e0ccc64d44458ae604e43778715111a2104442882d260e197c4bd8cbb193a16b4222465f8dde1c54442881b26c518769b18b988ae704a437781390e2a221440d936325b111f626096f5115d11169e68cc08273148c2b186ef027232e46448445260a326c23e8ccd0c3a196c668447d8a46322438a888b10ae158c9828ccd1256332443381372e3a221441693c31936128c240861d0cae11f465f8435096e107c24e890f216111f62e78563026e5c7437284c1156606bc8c883c3016600cc8af94fa888b32249ca8cc682731c4c23e8139004a111209cc47d0dde1c544468841110a20b42b181370ae64e5465d8cd9027232722b9cc851916320464985711c025e44643447d8ac64e8498284458dde1c54446884111161d5444288090336256c2228967192e258c651847d0912458435386ad0b6215cc32f44458ac604dcb68965303e6071c04e8449088a0e7420f81af1729256e4ad895f191e3204b2989c51b2640fc35681d12ec6197e32f916ca7431bbc38a888d1082158c09b8303272a32ec0588e7d19ae12248b085b12f2e159c0f98cc1038e06bc41f8c14a72b1bbc38a8885108e558c5c7538f875a3b029c6d5f316e54e1e5ed833317914e061a98a08826704ec099903a8f4f3c9c3d390b6a6ff092c5cd537d97a60ccc5e05375975a558c5e046058c0a2f3a9b8c6ef26e214245c7833317214dc6abc8b8ea6cb2a0c1188b08a6c72e4c5c7953117214d861a98a16a527196cb3394812bba4a4c353535b89122d3277ac481089127f62448cfa8b33558caa145978b32165a18bc4b10dde0c5a335cbd526122e9a302d57517790c5e2e689fd07b2181418b8ef4849f1734335824ea64b2f94ab18bbca4e72e4c5cd892b173d009e01392728af70dac2bd493ba7b224ea405c6ed10150c7e18f93dea6070fe4be652598dae49623a8c5db0ea149162ae9302a063491480c4d9b819240c2559c02f15650cbe0478d9a83430cbc0d044f9872213e21b2c2bf06c92a561678a94917f026445f4ce9862233a2128c2bb04a14106af19040a63b1934bf4407981d601e23a4c2c90e91276eaf189daa633192cb705053abc6414a818c0cf20613fbeaf18fee92571bdc4955309aac64dd45dd530781ee59521d0c3a10b92179297ad0a7215e0fec85b46c1a6ea1b04aac50bda17e3cac1fe90bca4b31b7492c976089c31b7c1c784e12d9d264e1b8836f1325340e6818ca8a5db469c8918be08b5b1574a21930303e602b42d6856712754b865e193cd17e545763778bd522ba44a4a698bf2a5bf560431551ffa27e4c448ff93a4a5b332ec99f8caea5ab196c7384d3b8cce) (q (ReplayFast.packedGroup 6 0x15a46d649999b3a37724bdc9991c2a3a0c2b48db692eb196ca8643ed87da377a4b9c2cf106906760ce897491ef23dc57e496b84da422a4b1d03507fe40ca069c0d304f91326a5884c9006525864b0847f09122b124b0cae909022af24afc563078917de32785d50bed06760ce826b1e81256e827906504d63caa323d1130c8d254632d8e74927342dc853843f1f09191e9bd86468f831f043204935924244243e085dd222d2486320864301363a5248bc7370e210cde5728acf066e2be2487c3fd20d5240682383ff2091224e82d83fd20b9195632a92748f0733e44908d011a251d1e3a388930f063c8a45ecf27216e0ffc85748af915e22f247dd35126f6150a47bcac7083e2b82478c8371031239e2ac8ef2917b36846f185791c1122be6ca8db51c11224e4a883fb1e3921eeb2b86ac90cf0b4c34d47fd94262562380c4810e011e9e71f8d928e030e9c1ec8c7e8cd755bc38b458183221584a54858114fe08046f2461d86da31922d6c7091cb511f6260847d071615520e0c6ed2ad9043e64d83ad1959008e0118b850382043c011856f0cbe4e3225ac2dd0e7d0706011810f038214a45c08b750e361b044428c4b108e558a0e0c51f021f008c5bf856f00461c6c4468841110a20b440d8df3038212d40cd861d11ce2ddc5bc85ad021e2df230ecdf302522de489f831716f9070625a8023038215be9b08b728383008c0cd850d0ac604dc05893050e3615bc445888d126a24e46198c2b185e30e43aa8841038112d601184b526c2008c30e8b8116f23a7c5bb461d896a008c28681372be639f42b7c56f16f62dfc5bb8b871bc2120cbcb8b7c8adf20a45bd8b7f171615c456644b5804630ac61a8e9f185a1434afa852321360ea461443a58aba0644b9c424d890259d2011c02302a5075e2418d93138a40fc3569763057e07448b641c1938a120c81f8d9303a21ab42b782bf22d9060e04c8095056504e62e686672d1d008e0118513027105461d48dfc827337cc0a8813921de2234420888510362024011828d06a6527caa185171e7611fcb6881f90a1a51941d384dd0892135c01f80a1096a48d2087c4b3227e469cb16841f0a6a011c08781d70305021e24b808682a30e9409c90ef1116215c01186ef02a207045e08bc9049a588496588ae838305443358139074a43bc442881b0dde070418b8701234e0e9c5d6861d17691c065f88ce1049a2fe20a8c66b074a008c877888510361c4cb238517004a1c0447d8bbf1d1e0542380c70117e222245d647018e260cf4389802520621c1c43182650e022fd49f18a8c8e0344fcb19812911ea0542335c139074a008c28686ef0e261e9c5dd964717a2107c3358bd7259640c4012466b8a1a240487788850482173469d862b17be09dc601930524ce054458181bd27890e96011850d0cd6145c38083a517851c0637783330e022ffa335c50d21de221442386ef0a2e19aa380cbaf074e11fc8ae41399be61bbc38a888d1082221440d880902720a34011954303823cec5cb850d28ca0e9c26e959908fe5b4422481a92c690b16329979c8383145c01141398046070418b86ef0e2a0b143808b97058a2e3c3778715111a21044458755110a206c404819b051a1c4c28b8139004a05444b0963312e505463298c0324ce1c1c431874f046e08d43718b03040603740a880ab0ba659bc0df834505611d3e9248b032f5e037209cc95b2ca604e2380c885103604a489f8b95062f194cb4a42c58a1a2e420e0c02317321bbc38a8885108e4dc209cd6d12b320e9c22481d111e2137205bd2b927a24a9c162963a804702dc0e081390dde008c38b88850482206c3fe8867062e0d4ca55947f2a861c0451086530ab2448c511839d083e4fd49f68a28862f14a443386ef0e2e221440d887b177a1d3c18b487b86a62884b218a1a90cf0d4c50f47fd816e070437780230e2e221440d87fd0a5256fcb2f96072c864e423fec139016e197e2b097e6816f02dc01186ef0cbe37cc05b81c102721bbc0118717110a206c32987a70ffa448c1ce93f50dde1e9c38b888510361ff499f812922462234420888b0f72219c116887b180a249c60b8a970b5a439c5fc837f2eb521ee37787171116215c45788930b9a21ea457cbc52d222a1a449c71711161d5444282411b9e21ee30e8c0090cf1bbc3d38717110a206c3fe9123073a50ca3fecbe3177a18745f547a797a62eec30e8bda8e9f398c89144d594aa29641ec8a40816f07043898df30a5e04e426a80230e260a3402f833d0e9e1e9cac8903108261024a3c80b722d11e9e389833d04c64e049f194ee8e9f0fe42f1960320964e9c1318413082e1e9c83144d583821c4c26a852e862f1bbc38b88831046222c42b8bbb177a2e9418b8bc489ab04e401181c12c8e1bbc38b88831046221440d87131be60cf43a78bc1177623ec5de8bbf0ffa4cfc97684d511a615a40c6812909e60c4409f81268e9f1bbc38b88851036219c116887b073a56a43a7487b8dde1c5c44587b92b22429c4c88d91216610e420f8bf117ea2a3425690e690cf193c9d396fb073a1d3e85992ed25a5070628f81c08e031b8c99094aa838304e401181c10dde181432fd47f293e550c30ec4830499181609b85632e3a37cc9e186050786017c62346058ca64cac99741c18272193c01181c106a61bbc38b8885105a) (ReplayFast.packedGroup 6 0x4e242b891291ace15d41b0835f090a05048be462b875a287c779823a80a7014c1459468876719e444c4053aa86014c1a983b3144226ec77d904f1e3d0ece02983530766142450e43b380a60d4c14b94611e763cbcab14053a0a20c24a55905b17261bb44dd8f3b1df6519402994610b8e41745cb909b0e2a0ebc442888d105a090442090db28f256c4ad6818104ee46ac3158b95083a0eccab08c14a1b7220c8798885048215c425c9195224e0ecc1ab934b254d417677d851b28c901162bc8044937752ac1d497f3137651840299464a0b73a7c286946489b70eb426d4db38e1236ca676c30319d94146aa18023295619343c2828500a60b84a3283ad07aa53bcbd897bd18b251e432b936f28fd413e2918a1ea08f159c3d74a1d943e3a7c50e4d3f910a222c12087551a7d3f465ef8e9f179931362ae8c4c88fb156c23e424f8df2093a4eac26d13a9056618681589c2b176c70a480b89d2202a7e4c09722893b0e33b8ec28f1f025c3c74a698ca629a219ac5cf06693d06938920a9e5702c458e4e8981964a0a300cde10c01275622789d48a0f1bcc744430b8616141a677cd1919dd37d6a0389591be93676195833891e70a14bc788f280a70a1498e8d9d00a6006400e81af1e461b6ca8d92f29e4720146c7842e90fb0a1443e4ef38dca3bca77ac65b1a7d3bce32693329dcb31bc7414e8f8cc24f6a741d59908fe0ea4ab1856d0ae211048e884029ceb0b9c5b34e27875a17aa6f4ce9b1d4e09ac710442b885653426f0c0970136154a145c0850b9e5e9414591f314bf147c6f94605a7721304826428ba3e652ac14583b18a5202c2145c0852c0647cc6f094ab0e1a18141d883091a3256b40af948905150ec61d8955d2c0e544cb0994412c0a599ca4083a72fee0de45964605a3e6144c6f943b18e36221440d8e75095e0c249ab422b9fa247d2042cde91bc2297c302822b139a1b649258309010a0ec481d422b94be37846f4924b0c0a389c115818d0612059c36c97a49c4f297c3028de91bc25c1436d86d924920ec446946059bc218147418a5f1bd20c5c184836d2b5a54d46b694211d02382666f8d489bd347cc7418df28c0b47cc52f8e830c0a3a0c8f98df30ca617e474191f31be638243898e830e36221440d8de10612297c0128df3062e194c371839d24da02b415a82e11c4e37a2742c73d24fe5012741ce851bc247cc7418e4c810b02b409a808484b309648ee4e85a3e6297c2b08de10dc64c84742422b8ca60c241e08f9b207609641154e858612510438d888321e62214120955d269e560a741d71f14bd39d626b96069cd34f6cb1b8e638cae5d4a726c709061236861b694212a5e3eba61bc5d10c9619148f0896494bf297ca558de11b4230dc384836d2b5a38fe13f8fae986f1b8c6f094ab14be30dc1b982610e120c241b695b12a6a3b9c2a090f494bf393452f8de11b4238fc38b4e4d9bc23684726836d1d01393638d8e3f910a220c12090f328c251e48f694ee8e8b18fc525874482671b64099978a9c4f054c06196671835386eb6285109c2b0c2c7424e098da65e92700c3c107723f4a6fecae709062b0a6f5c64b2d7537a69238bda9bc73efcbd64de1a3e6008a6eec46723c5373e5e98bc1175a0e9cb954d8191161d5444288091b013736a6897f89b93107c0c092de9b6b194c4d54dad8cf225926d5c4812c422eb26d0c7952956367698e80571b5d36560f580dc9b131c2c81b4d8190be364c20e8d8084b34e5c12c909e9b03195c9774d7f8c9219dcaa94d7d8cee5c6c5f48221220e18626bbc0c52ce135d605594fe82b31c240ac4a5b9152106c18147d394b61f4a6b3c6ed25c9355e754915e9a7740ec58043758cfe34ea0acc37502b20ce266fc0c52aa12dc6991942b0c85296e5b88cdf16e2296a691d0db278133361428ccd1a453506348868f01b91d3e328874e9a771c14a0696170e7e18540f8925c9a43196420f90689a2719249cc4b39883e344a52dc2e71671295e32880c705e20b5c8e94a5594b6295425b8a569a274fb472e9690822712cc0894d03896259ea52dc4b30962296a63dcd0318c61bdc63d4d038df21bec6d549038c963704131422584c6088411289029a03041c2524cf982f65afa670c3d91c85131e2639518872b0e543a14b55917a0c0a57ccaf916a929362448481149912d61338e4d0969336670d86b4934f0eb44d34ccd8da6240a2eec6410c8617742174053a63a014c6d74cbf871e414265ecc310c8132e62398e58995f12cc6b34575aec615d410b4cad8cee175cb0b4a159f923be23cbc79716721e5c50a4c9381ae0a2c4c44c8f8cae4ffa645c34713120dda642d323241a18fa323c4990c8d169623985a498ff4dec7d586b48c5f177c3174c65a362537a317ce950c5e02644904c4da7b229fc2a84c3981b6545252ccd851afe199c6c54a13942635f4a5d439b8daa1b4c1cd4639818e032434f462f8d2e3a5431c862f019a296217dc2d305f530be37a872f1cd22272509cd891b02361a4ccca13133128561a98a1498533cac86183ff217d2be657c8d77074e0eac6ab4af987520eac6994ae98aa2155c39295488f2f0d543cb4ae59a8231341ad8c96959b46a46e44625a7a237a431241ed8dae1b740f881ec958b12cc6904a598bba248488b869e948319646f54a198d5235d2509cd9d1b9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x147c6028ef1111a210444587fb110a202442386ed17920f547da8c170a462ed47419599208e30927dad09b02a528b61a98a2c963b4c8458e4ef78b8e139252ed7b5199d0f262e785f1253a0d620c2c05d079214840c24815a2062052524ca5d07b2292257acfb51f7209ac77b466ba89645ec7c146038dd619ac3014af395e62bd2869c0ad056140f6bda903ca1274fd44d5835900ba487a847c40906b1422e20f90d29f7b125c7bdcb03263534ee2ae8d3a8cbb1964175865c864b0bdc11d80a32a260c94792d04510d70ba41738a82864b028ca89823b05ee581482282eb1611028ea89904f01460bacb0240a3acaa028c43585132faa5684b2a951322ee122428b8f248147028cad086ed0e2e221440d9655064a148c094933f2905028ead095132caa1bb49b682f71e4a421c2408489067a5f54189851f02ea05ac0bd817d1f7a3f748108f1b014610041ff8f7b2116423c02b918490d72a2c1188b10864b5684a8982f704764114192833d210d0c969b683f9210e05f47de908706263c6c0769781064a1d6c7ee878710d605ec810432586260ca4192905f2bf2422282cc2011407160c72d82df0e8120d6132870510691e5e058879693d3413441a48e3a1263cf41379058851f025404c939b051e238a4dac09b067a008c85989e91406107c4da47d38fa6421a8e7c33d13b23062579c6610cb62bca7fac0c705a6473a038c4730e760782023c04724821fc43fa91190eca01c4b6c479187f6113c7fa84ed0f221fd492051d981de4762950c10d1fe9205698d910b2e091136be3881508994a0e8d780a48f3b069c3ce972c9b833704b1e52079c9e1c9a69dc1911bd9273611a82371a75016e02d89cca0a3185c30d847128b1132e32682b5240e02b42654fb7847641427bac36d2791219e6348867127d35267db8ef904d63eea475cf751a9223aa93fc2cd23a549ce61b8c0c97673e245d98642a27f09fc158425784ae5a8a887c6f30cb656e2842c5611e7539168428bb887bb15c4a23439f88ca443a008c4b7227d001e3758e4522b1001622e85ff000e0e7c00880052f920f72938c01700560f1a715cf57012a38aa92ec5310b353d9e7b39704a4ab2a64bc18b1e87db00ac1f684c8a4a7107432b92ef02a547ee37191fa8fab5a5c3ea4faf8b9e1bfcae3853d01b60b741f794ce90cf472443348f39f5e5a5c4795251804656bc18e524794363c8a6cfc70d0dc646346cf4c5d8b1242ac62e80dca46b08dc829520b846e08d4019496392c63c2a6cec6d30db6367492940d3a852034c13e8215007e24dc9484813a11e3ccc136906a828b10e40a2838510253ca615d82691e51413e9b28b988817102c9fa4f218dca158c790851f2ea13c968278a849e431b942b193269e071924af84d7d9e423c942998f028c7b18f43868d7c9b9743cc3984d439b9631b41258ae0959b2b346a18da699b333643af4f6784761b8c32795f10162086c7b38c0ca3f350ac44086b4a3ef47dc1bf8379205547de810837b21113366324863b19b11fce3f994c4a3eb4bcc36d8804a3df171c24e944d105d47860c894390da20d326e1c3ad044d12fe25f83bb0786370a2e4c29f0475123e4428883105a43cc2e4444d889a10e4247400f8f0e1fb4276845b001e3fd288acea922292b366a18acca3a3035c8e851dd872648f28e8c0c505f9472606d91c8a0271ac480951a9a83e54ea8c3d725069145f6a0f842e9927324c0cc959aa2db031c92851699e02495498d515f85a244f2202c4052eba44f28aed35126f61cf2899d13308fe12045b25133a6b62d42893c4670d3d3856186913295fb02647848a0295ef2bdc57e85cd224d299e1408e14949b4e5cb7c8346948b29145268a66916722cc7f551458db251dc262513f8ad25a12893cad9160a2b1c570804515f9056e186815aa1df02c4aa350db8ba21f0285fc6f12671417624c93df0be12b5656a8132a0b717c42f9805d1b3124d61668934a0a30bdc82246238aba06441a6862323f1413e1188b0a9f232a341188b12875f199c1d7934d1a450efea0f8434827704ec1df978a9cc70eac5dd4e4b9c96256225dc3a9097631ba677c4c119dd388e711932c9bcb0f144544da1896255626c5d1871ce1359e1848cd11b411bde25886f70d911fce3f989589acb35941d68d8a99a30c241b692c0804f45bc0134cbda972054a65cc649197929ae490864508da1ffa265c283031d056e265815a947f0a04b114a2587560ea464a4a1f81ae03643504a1d831a0d32300ccb90c7d063e2ae818f0c01286e018949a942f12dc27a40618322157496e8de500c118ae3158fd293773dbc2ff8f90915b42fc2ff90648d1b0a14645462b85123fba311c41d2a95172e2eb86892f620fa411094f48b935e6473193ee8283178c0a04575850a24243468c8a890b33441a98a6a875f4d0431188448283550c0a08023052f0d4c14b414180460ebc0a08053045a2e8cab592a11d262e6a1d7c14100a608b4011914f2ad62e6c442888b2542211c3aa8c59121217aca3f8657075a0ea46c994651e76146c5cb43619d3e2f5a1afc657121105060a08053045a008c51f956b14763a4ca5541418dd2014c116814121f6171c0a9414180a608b48a78885108e17ac1d483ad075e223442086e921f6172c2e486c5142e22c44568a1f143618ac51285091442) (ReplayFast.packedGroup 6 0x354428886cf0daa1304270852b02360822288c1df0c6e496428886e10dfa1b7a288c559072a077c2c1854f0c62044408196bf10724efc515807f1aa23bbc31b978d0a3e144419243958ab2160c0ef8eef0c6e150c72d87430daa5d841a189650efe0c920efc1110ab2160cbc681032d7e0e5472d846703be239a1cad6bf0b06156436a854f027b04f4a9d41df8206160c3a08a031cb607a47e4869a827b147c09e41119172040cb5f81730ab2160cbc693bf1406396c23381df0a9e5d840888fc9092a3a14991842d0c6257c4bbe86e32d9e0c0c17dce2105233b441fe8eca83bf064436781032d7e396c2338a030b0615642a981df1d0a18c4af842098f2a0c920efcedf11cd040e30e8102807303849b380388207040c0ef820902064efc342910483bf3b7c2c1855903be396a104c1031dbe160c2ac874103bf1b54892410382060bec104858328ba1d0c3a086d52ec2077c9df8d41004615642a7829124be4d5420e86570a520c0c1ca817b2f650e5660c8b8518fa318c4958e5d0c490bee1048103277e0bec3ff8e6f08e214a467c817916a90bee0f1810306de22642ac85831cb61b542a7976d20ea22e4866852902f2379418141038b0615640ce85bf02065f9c17d83948b7f160c2ac89cf182a49dc2a9854f0b7e1b5436e84cd0e8248f41a181912472008c295852902f605e470c91311bfe333c54c49cf833a160c2ac8dd30a86396c3a186d52ec20d0c4b2802306de273c67c97e70fa538663a38f069ba70674371855908da4b242ac97e70b065bbc34880232b413676819902f07fa3c2a2e0cbfb0b822fb2649cd411a1917062e08bca94db374c31f4a619c6e43ea528c3bd1819292616680f892b308ec02949179ce64cf44ac45d599a256b496d81528b835e440a945bd844245ac15745bb8b9e26ac96c923a8b67130497c419d8dc6193caa0819c894345bc01144998cce04e49449506866349ec35b41a189da1e720cec529033a147c32786d30be244c496c81a10be61b5c97c852b1c321b8c19e823926ae1c2445183310e36124644190f3110a09040a99479269e53ba198c6e3033a193c36985f30a3e14a42f8913125b208e4451832b8a5653720d0c52b0a5206740d08709004a1b5c327851f25f24d5c36985f30be2448425085bd1c321b8c1958a1f03323cc40bf833128610cae32786e30655068632786e303420cae2dd87268343147c29585130a52193c0ce86d30be617c489086d7094216f40d08705004a3cc4248817e8343144c28f85290c9e067436985f30be2448496c91310dae14ac25085bd0dc6245c11c88a31e6239ec0bf419d8a3e14a4327819d034214ac97c86e30dbe0c2419e41a18c9e06742f8851f0a524b641e38389224244c42f992f90a2614ac25085b30b7a1b8c0d087410dbe0094798817f04720c2470c86e302ba377c7738a1f0b750686327819d0be2147c29485f325f2144c2949121094216f4371971f1e6205fc0d086de833b147c294864f0baa067494f832b0ac25f9c11c432b8b9e193c294819d0942147c37186db24da144c24c9275048b22a479d419d8baa1b6c70c864f003206742fc82372e3e324a0cec64f0dc657c429585cf00ba0a2c60c80570ba614a428f96cf0a26126470c8d910baa12842de864f048a05fc0f391df033a2922122c05d0516015c2e985290a3e5b3c00c85cf0a26193c97c852b094216cc2de8e190dc605ac12285c10d7a0cf41958c19093236446ce8a49033a07a4bc94a4994da29845288a49211509163278244a5b35c042f9449183ce12441a444a18a52193c37184a10be64e9c36d86d300a2147c93644a18a52193c885804f0d7a12840444f699ed23dbc1358eeca1eb0c2487a51cb89423f522d2c5a523961ae22d9c64f0dc616cc39352d3aaae1ad255bc64f0d6d16f62de9304938f0a2ca6e46a1819a033c350419d833a2adc4e35213a2ce46dc9094e199c32193c2e885f1260a15842ac96fd100a52aa70cc5d10c9e1b8c96992d92aa626440fd8e18a5b34b4c2e8864f0be25df438e52d3a3e6193c2e88645053e4c62733d44b1ccd4a9e5508aaf06b62c1255bcc1915b20f6455b4e5faafa4a2472f4b07960e2a028f8d3371825461692a904aa2ef1c9c881c6d1068d426e01194dc9aeb19440c8855d1dce56c445c86d1001a2474a9290f9132647c46ba86b89c3f064432d8e1f27a209dc20e8cf399e60d327dcc90902a51a2e34589089e57573c1e24e0581c603948104a2d970e092c54b457f8afe2fe47dc8a2d02a61744a8992c70cae38146128b1d042e15e42898bea9c0b544c7dc8a2d02a61f5454b82350ba2192c3898e9319a2305c7028b871d07092c19e9062963b3ee42e8864b0afe2fe47418bdb180a123c8a74a2d9d0628b4310871b110a20b40118309180a15fc5fc8bdb2e8a30945e496632b6128b65cf8fb92a26194c7dc86e32be228b22bfcfb91e5630142ac857f0dc62c722bfcf2b180a15647418bdb1f720a2c0c8857f223e07146268beb0ace160c6129487112e04a41ab924523720d2a795d09b1f721b8c2d38f2b0ca650e4a3f509baa26249c7dc828b208f17444028235046e5fb421680329f733a0c5ed8c0f1d3e2f22247c4b3091d3bc632b8cfc9d0751fc28f8e83181e158c93797e70c963caa741ce830a1a2faa741cbc91d060ea42918bb49d07)) (q (ReplayFast.packedGroup 6 0x196c5e089131b56128c84890e123a247247fa869c85ff13840a98bc117e2107c1ca8c0903be30145f1898505fe5e421caca8f0a16077c6028bc1172e0bac1ca852d1b55142e1128c010e0a13840a981df180a2e5c603802308c22ffc2e7828b0e362a3c116888b05d61ee43aa827123321aa2270cb97293e2f042708bd30a162ffc1d682251802175caa281df180a2e5c96388050cae107454782eb0d522794437822d101216446d7450bad2e5512270cb232a891256b26950708870d7c0a9424f90e6541a0efd545044a300462c822518022e5c4898153049e2eb42218c070a9e2f4c360949f03be2ffa221cb97293e55143289611088649bc5e9444382a62f045f8841f2a8a19441128c01122627b412784d31b9e206441592690a322612127c1532a8a19441128c01172e244c77e824f17fe12545f184430a422f4ca4f961117e226145e09791227654c2221c9132a8a08946008efd1812054c1278bff0b8e110a24ac153049e2ffc2e389132a8a08946008efd18121454221cc07229e51ac442822d108e2f0451a80531e422f4a127c24f0a2e2f8a127c22518025514328973117a656441ce877d2c06244c77e8c0909d226bc60383c908262afc93d931a844b17ec5cb82251812093c603960d110643cc2218b7f2a0e506432b85672a8a008c326828519fa5cd49638bff18721b640a092dd0bb9110eaa28495180a19442fd824f044a301cb068885048230245cb84e102a6110c87b86572a8a244c184828519fa4b1c9798bff0db21b34369956b045a0acca4f818d015a3a5a270c5cd0cce189c87b8277269112562fd824f044a301cb06888321e622141208c0928e2110c184934f02a5093e1128c090bf62e5c1278c05092a3c14a388b7f08860c240a9934f048221bc1bc8110892b125444f8755044a093c60285fb172e13840a996c9022113866048b970886138224ac89f0eaa093c6028225181212542a98bac892b2e5c1128c09049e301424a8bd316fe142c5ff889f0eaa19842fd95451226017c30e83c107723e6c354949f06fe38040c68fbf1872485c8c390388c3b3034547849902a5142e44d88471c8e2f0224ac2251812093c6028b970a162dfc782861d0929142e1278c05044a30242908bad0a16187644f87550aa73a3c5e0450b8a422eb41278c05044a3024378947108860c240a9934f10ba2124ab2850b17c5110eaa2831b86ae5cea127d6a70a5a2eb4aa28651044a30242fd8b9716fe2a3cbda84990496418c0a98e2d050a2f8c3238ce0844b08942218c052f6e0894127852d1759093e2a98b7f02a617345e082250dfa110c60289130c3a2ffca01884510561f4441b8851049e2a3c5a38e410496195c3348be3227a150c904886306ae165c5f8831b01be267c88e461d8bf6089437e954500be12d49a183f916fe2a3c716824b17c623eca1d4553ad4e08920acc37311a605647de4225888630145cb8c070dd618745e98717110a211c5e08e4717fe0894a4f93050aba18942598bf0844b301c2fd8023044a154a312d5452fce15745f88bc10c4a5a5c0a94625905a56cc24e461d888630142a7cb972a8a39f4a4f44438a9e2eb4aa2861d17fe2f042e28481075231bca4b884d108e195c32c880f10de054c356864d050a0b843218d51083a0274221461daa8a153c5cb8bc11b561874b4b949e8c3b55140a985cd0cb241a420f8bf1062e527a2a7c52d180e153c5ff86eb172e551454782eb01865cfc77881528a9f14b46039159110a211c5e08e470a9d175637e8d668b7f240478645ad847640f22c1c6ff0c96437c1e4455396fe3a0c547451187724fd2270d769151d11865e084e108c2527a270c6570cb63024270836d227913862e38bc1180e13842888be31df6153e2918bd28a23171c27085091d3e2f4a270cbad1e5e500a230c46109c2301c28886ed0a1a2f8a288c5c70c421c5c69f8fb489c3171ca4b84958a422eb2230cbd306a25f8c1d68b15108a3b044288bf10baa387c6044395972e527caa28bc108c254d4ad88cd106da3464ad694210ace06040a98bf104ee0e52230d545151e1bf43518b7f0d5a21bc43888470f6e21242308c0121ce5a4411681531b5e1e144df80f888c32f04aa286fd1d26054c2308bff0b9e18d43298dc10a3214b490285f088c31ca42f185c72fc6500c5e9852118810e5632b90fc86570bc489f42ada08e1f520efd019004905be17597a28287192433b8ce713161ada09ecfaf1355046e330936e82235a6435441038b06040c3d781112a6a008a088c32b0222040c38293bf0b124164a2141118206160c2ac978d0236044460a942d02863cc4b1c411b8ab2160cbc681031a161a543d78e1d0b12503c9df816f0a3e5afc08885530a9e07a41a186cf01ba01fc07d81911e620ab432a4111820605bcb5f85830f5e1c1408886cf0dba46a2088c1030b061ebca63813c820714ac2ac8a2b03be040cb5f93bf2396040cb5f85590a26044408d858308c21b54384976126aa0e52230d3bf02065afc2ac85130222046c2c18a0301ba040430e953f02ba52721cac33d02fe04049a3420993763e8a0efc5830a86044408187430b5a396c36a976103d222649aa85590a9e5afc1b790750202527208dc5830ab211842338ee88223077c1ca86910222040cb5f88390ab2160c777863724b24efc515807f092a) (q (ReplayFast.packedGroup 6 0x544087835f0046075c2f182ff0ce233b459d8c5909950bfe3cf815197760544087835f0046075c2f183030ce22cf43378c5919e1054608781410336075c0fa83a908fe1c6c1ea8355110a222c44684e9108e20243fd8841074217ac220844908065b4422b80e30082028494c83e0821f0d7c01181d7021e0d8464a8b2f185a320c0a8864d0dde11fc1ea871919622214445880905fe11047698cb286c33a7c6408a250b09043e087858517a50d7e1af83610a4619b40eb95f7110a1d5c4088b2d1df62cba408c82d004605044088d3b0a123262408c82d0046050477d8d3b0a1232aa3abc5230cda0d8464d8efb17a51426957850921d519b61af8361004605040eb8b310cda34ec65b466d86be0d8464b85310a4632a42b987572bed0d86291835f06ab008c0a0822506aa0d845de8d3b177e172e95788c10a13060420e91f486c3585438b888321e6008c0a08e9f179e2de469d95a317be3a4c666866c86bf008c0eb850906be172c286866f06c232b4408914f110643cc74f8b1d161e12545bc48119d3e2f7a337c3d5075a2f7c5e99159110643cc011814116f20d6cb5196071a762f421b0c50d06c20d7a2e5c50d17223a7c1afc509004605040eb835f194e326c596850d192a453c3268d3b193215b424786db0f350d7e28682250a120fe40eb835f179a05042e580230996312c1ad88970ada34ec69444cb804605048a788851106223441690f31082132c629893d128234ec627856d2f324e9489693110e6253b433781d51021063e6c6818e8997453c44190f30282008c1ad96a31a762efa0c7c55d099648c40c745cb96a62c941ad88970ace15b49b98b4a86bf4e440118509179a453c44190f316ee0d7ca834509844a008c284850d0e26178c2e58a030046139c336c0230e26383431784831d3e4db43368bd69407008c501850909ce050438985e30b9638343178bc50e2e55ac445822d0eaa589c142878505c21aa432b8a0ba3921772273c4e7199914260eb85089407075c011864d0a132c3474f85092c0d172e2e58cad0cab193419241af8caa06ba1aad6071d3e4e420ebca03044a1c6c446884111161d541aa828d0e260d446f988ed11d24e4474f8b910dca158c99381d70c5d0f4e35383d30b55280e14694aa8e03303c5f28bd50e022f0a458c3531161026e04c809b019a033c7d349ed850608f24e7d0dd055d26fe6ec824b18e526ee8dd82b4935f53744abc14128d1235e46b93e312ad1ece19e8c1921822b1c9f18c56850700c432685df0505087e326823d043e0a0e14185f68d2b378c01943d781d20f5a2fbc641167e19120fbcaaf142207dc57544d992ba398218fc31f0b1e54d218fd501063e193c2fb86950f66041c07d84d90dc65e9c11a85ed0612416a3d9d5011b7e300c7bd831f0bee136628680b109b117de60184e7284a5cda18fd3a706e6540480c85f70c9e36fc601836d063e2c0c3d98fe4863f54041b990190bee0c7c98d45f784c24e2c2fb431f93763f940ab9501063e26bc6d68709203226fc0388f42937f540434a8107156d26ee36d8990935f40649cb870906120db4af2431faa0240646018517063e5bcc1f843758b9e0dd24d5ca3f016113261e083b91f9e1b8c1f485cf04b61322405d147101636da4cfc2191b2d238e634928511c5262e1109285055d24ae06391bc923f019cbbb4913945a305a480c5cd0f4d239e15a804f123d230e7af8d0491271c24ad8836d2b5a54d40f58e090e7d21ce7ea80dd0e7e0b4435c484b85ce0bac59b4839955a283c0fb8ae6906f0b4c8af47ff849631422d7c5af14ed1f46505847f14191dfe4498f108e8b1944343c2f10d0e1ada31cc5d10efe436c31c927e8df75fd4a68855d2cd51b3e392947a8d830644679469da782054a072cf7901e60394775469b89124fec9fc4695980636fc1b980dc8d230bac5b3466985d6599a303c5712d5513d6b538a970a4a19a432784e9027a1a442968a8509ea17c436c8a890c0e0e9c543460795022a4c54486fb07b244dc2b3856925ba2a3227ac4e9027a2a6c54497b7073a2a142589123103e206442b88231502230c54981530df640341ec85cd0cae13d430386c8827b193cac8908f02791a462968669153613a454b864f20ba2a149a1817b0d2228240fb8a828d2340cc1ec8a928cd35a9c5408a830a4a2a243bd852d150919562b184c1276a4b740c8838b2c8a37b4b2842adafd60ab2323c1cf23b1102e20589aa861b039c9b54167861a059a215c46b0855176ec008cb88b7304142dc411982323cc212dc5db04b518de3248c908c63317c63d462f8afe308a313c6d50e8908ae6f0822a8c0b1b9430246258bae18ba1f6c5cf0dc6194c02f92d91b12132418483ec8c3b0c248238a6e827b193cac8813d0776424a2c8d7092255034601d80d11e51154e18791348a9f0a1436897210d19145620f96a3233652da285c29f0d6e377435e43319872298cb8c833089c3174440297ed1f3d11866ed8c74872b17349de42ff8eaa203442594030752170c7344225951e08945ff84e102a6077c60283951812196c5cb82eb08c21aa45bf886d21e65932112cb97072a13840ef8c0502a63024a4f82251802551448985cf151e0bacb338c070a1614548f58ab305fd142e1128c0103be30142708153172e2a3c17583951812599c60386ff0b9e) (ReplayFast.packedGroup 6 0x2ec4994091853a246c49289150002008c3868093011a024437185cf2c061a0c18482ed077e41ec7cb82a325790bb632785cf25b25644b0186e30002008c386808b01260244184838f1602476c10d907a853b024c048943c827f0004011836d06be04fc48d80b5110a0904000809105da0c7414e42ed85da024c048943d14010bb60008023033a54cca10831f0af6195c76a946101260244176435f827e246c05a8885048200040118093012227e42e6836d235a18b21aac281228904fe000802306da04fc05a8885122a0904000802302a64b4432b8ab0827f0e5c1b0800100461c241aa86e5072e0e4c1e8835f016a220c411813f029e0e84ad683e113c227443768a1687c30004011870901160a2c90595e6872f0004184802286ab000405a888500460e5c1aa830907430004011808f01260e841948ebf201e42cc2a686128743000401187092bc90e5e000802306120d868b18001004653dc207942086bf02d4442800100461c240ab830906da3f948b1850d06aa163cba0840f29f90d5641681b6865f024c046930a85ff14fca6842ed8b9a18b20dbc08f012606da14ec82d1012024c04682ed13c6040c14e42ed811e024c952853b096e270c28689d6853b27c495989ac84670a1431c41b791fe4a9448540bb8002024c04892b6816b1c6c000400bab621504a9a400191da22c4496829d0001002684c902306fa4202000d0430002024c046800900160cec7bf400b8002002400580b5011a024c0488f73065e0d0c0c4898d0a3251ca05ac009012602340008f9501223dcc142832f068651747c380b52fea14640db40b58012024c04680011f2a02447b9832f068651747c381b1126602d405d8f62836f002c45783a107c225dc1ad894e8013002c0008009011e023488381b7050a59ac51e8d912b5210d421994d1005e0e5c06c95850a3205741198f551eb63d4c7ac87911e8d08ce005960f05fd06de005800117b206241768233036e583cb3594d10a320bfe1af836106a908ce1a0823326ba30e2176c08d01220cec7b842338dc210cc8be8d510e061bf459341b79b5e5a5cb9a8da9248d02ee049808d0e563e642338f930b520dec4bb40b580020234049832f01223dcc1a18f8703120a14005808b0b4202d47ca97f5160624cc0d88f771ec60df44b8856d12ed02d6046809301223dcca2c85a11f323e5439583a1140d002e000808b011e0234048855d0322491469d832f03863d44140827f1566080c09a8427222d000617f81b7015602b414686e1016a002c00080bb0116023c04980912b62132c267960f1ffe0a9415182a1088206ec7fc8db5200a178c7fb90ed1ffa09a411987a50f960dfc176444181161b840db82ff099e110448a44cf815602b42ae8a2b287224ec152859306960dbc06e4441811602b405584cb0dc2023c04980912c1e3ffc152926f03761102265d2f3050a0c441a583711925110604780930122583c7ff8ff7054240141bf896712e225a475c897e85ff06dc047809305fe194473e96111266132c22089a9134a259c4d092e30ada20c4419885911424ae4a0c89ad12820c24979444188822452265ce7d0ca202b4047809301225a5c37d8fff05460a8494f9193286511060478093011a11044ef8bd3254a0eb498944419216023c049808d25c615b44188833101a2164450844725720eb44b489c328324bcc184894485ff06dc17f844109960e86047809313ee27ac4db83a12576143440394991395132e0db82ff088202ac05682250116023c04883e125e619348fa82850db60c4460e892120020d2c5358f571fe616a480143e181260f844d093fd13591106047809313ea260c50389e725c615b4418883310b22284a0c8955061250c41a692f306ae0a8c4fd87311b6a246a17fc1b708820bfc4c189b1140e14b45da847f09960d5c1ad943112a9132e2ae84cb015602b4047809301224054800901105ae24ec23584cd83e213ba17fc0ad05fd132e60e8d772e210bfe2ae808b1a7624ec55997390ace1a5426695850996259c4bf82ff130d132e49980930122132c4d689410dea0d6ca3e44cba5760bfc40394a312a511062ae81b7015a024c048897713ea27dc2208d3b12765ce44f88a4b0cb64bc4ac28859129e227ca8344418116155426784cd0d290f860478093011a4acc17f88072e06278a1eac62510090d861d0836112490e860478093011a281c4f589dd25664afc8d543618126023495982ff100e20ac4884283815602b469d8189031a0a143c2868b0506189449a435f8dc2024c048897713e227d44fb92f110b2227cb26894f03221c0c18483be86ab024c4d889b7135a4ff40c889a0836f06dc1aa429d853a5b1a1aac29d24350bfe049808d01224bf495941f58282008c08786e50ac64ba40eb8141021e0d7c0fa8b3316562d0c377871711161d547908b6522661ab417585ae83eb0bfc0eb810f06be4e340a085e30dde0d540fa8f210ce10d562b3814100460d541b08b4116890d8638b88851116223442388090ff62104772944086ab178c18183a907aa1ebcac142ff83ae050408782ff169a0d542b387c7169615a42868b4886ab05040eb802305fe0d7c59d8b25169a043c37785630dca44a4993913285ff050408785630dca4ba401141518db213042618f22821f043c5e9835f19c61612087c1511d3e)))) (q (q (ReplayFast.packedGroup 6 0x96c3718f9b02424132128c5cf196a29944c884cf05f24d0c3e9409f8b9e03b465a8609034642bc12d8145013e106a0d1c0ed034647ca076c001028a173c371870d0bf60c4c1f283e90c22418c5ce806704a2192cbf591f314a2101c96c840b241641348db90b71e4e16ec98c907701da151c2a682c11eda42e48bc900e84a354a4859840d216e0fe42f184090822429c7938385087203b43e741458026173c386861715621d4412e8251081a0512128c3e50b9e185c371864b2fd64bbc96c89e914fe441a0a2d0b70b9e185ca9484092166173c53290a7119610e478493d71abd004e00981450cae173c145825b196a42bc0d1809f14ca264485385f505f2463c465847727c23e1438d9167111654ec3aa90b30d4e10f45a8409f8c123c9c20985ef216e027c859846d29e1027e227851707f217ecbba83870fde1fc4400876922320c241de85cf0dc61c349ab81211f3632fc04a85311f0a1084432809f06190486189810b024204947f09181201d068e2e78cb50c123c9c12e825b07f21b8c386864b2fd6303486f92d90a220c2c4f48f9b16020494b62842f0bee403c7e1931923720a340d18f84828b004c32b83e707ca18442069063216e0fe42f183130812104460690a71e4e10c401e80ed216605141c284390e360ed444587e90fd61d548b9876504a21aa2009c5cf05160fe42f1870d2176185c558860907ce0f942068f27216e114c2048a65181a429c4658431007a3c2400990b2899f1c3465a91e90c2912eeb1096b488c319342ee4447833a4c140058892863b0c7460c4441a466262a21ac4732a09109ebdd8c1887c330e440b43d787ea3eac9bd82e598fe036c06488b482b338941d48e628213178c39480fd02b20fe408482e504760f847c883d687c31bf4370940f22c64f5c16883972f520c8c29284f71d52097a1cbc67f281e3b341cb43d785ca0b84084872901fa0fe40ac890d17ea404c9a0884f0f76512c8bd8a8d21ce2df41b9835d0676146447d85be85cb04242f18b95162608ec7c88a8d05ca41121dfc1e903d65172084c52b02110e5e37e940f0cfe4502084c72901fa056408483bf072e2f840ef8bf509762efa1dfc90d0e52056432883bf24061ca40ac8651077e36e2101c04b11cd04263948159077e194437e85e31806143401497f50e8a1594101926710e62c0c05588e702110efe394815901fa14941fc83bf0a5659fa1dfc3f90dc214ac1df8107020a03ec28c9473268605d477385652e4e4f121dfc4a52db652ba0accbf90a4a2f445ca815901fa1a6c295822487430f14851415985d62a3207ec0fd02b22fe21cbcdbb281d05665fe80fd072e0564181852d17f505665d5864f2c7e0564117875e82b324340ac8375833a37ca0acc19d06ea193c0ac97b50a5a3064570833d27c631b20acc05f0c9e58fc8ef8158872f54841d083970a520efc5fc95ad2a020c241b68efd1cf2224a1dfc1f5004633346e343978dc6194c1df8cd1072e0674af88366877f008c6668bf887432ed4181819d199a008c18f8892872f145c449436780461c24855836d061256c4a1090f521e2183c726422fa84a303207ec0fd17562fec5468bbf045e14a4112422f972a120cb3a41fd93563f4a096cf911f6d03f62968baa81070e441cc861e809b05cc026808301fa40a407f908701be012c7c293791f8608bc3de92910ed61db43c0878b0f46191c84e81691fc2043494a81fd2e5a04b418985a709d2134c9f993430a5d08be8438f85051a0a649f091b7209506860e685a903410136000804b1f0a02243bb804d20963f0c11790b906ce42bc22d83970ed605a40bc8fe11a6e40a408684ed01c61d649488afb210e0a3415b82f486cf08bc85c8089009a3f0c4c790a7003a012c7c2816902f23f8469b90290f7a0e841f7911321fe0d9c85990b71e6a403a1d0c0e309d2144c3ce85a9244642da117c04b011201341178fc302f21ef2117c089003a0e8411790af09f60fba117c22f12fa42da1d0c46f08ca42bc11790b6872f1e2c0b492a11fc108be000898f214e0e0c0348089009a3f0c3bb904b006a012c7c2843f24560fec3b58a850fce0ed40b48fe1045e04343a643678002112c8538f8508d211c42378463216642ec85c90b712720e14073922b0ece1f5c3f184231e120d0c84e81dd06ce247c189822120c50e4e385943686c33c5c79985ff1e790d7e6ea8ae3049631c2197cc191a8611842b4831d98c64f8c56c42ed88ca365214ec29d17f5056e0c6815a853b469c40f880d184658dc42f8bb70a52301a139c3ad262658b20dbd3d122221cb209fd413276d04e609c885310ae090444f934e817725ec05ac8c71831024e6758d091a3e0044688409187ae38147b2408b80ce018c13940018002022ca6a408da59e3c8a045d043011620b404688ed0002024411288b10a1a34ec482850912150246779808c811f0ab4537408b91f202448218093011e20b447f92a501160234000828b00a634ec4f0408b905a02340458915208e06da048c809065e20b40db808d11da0d441a988dd1a7622da046c091017626b405a88851012023419789c2811b202409f8091017626b4049808d0a36265c1d48446827f024405d89ad000223b401189f11d3e270c38d850d110a20b41a9891119de22ea05dc7c50123054c000809129ae2172048c13f0122) (q (ReplayFast.packedGroup 6 0x46fa009c01324960c7ca32818d11a65a9c012401380b60c249ab834d286256c4047865300f6173c386905125f20c8c009407b86124d5ca18836906d6023c92586532c064be44f9923e80b70c24a1883572b62016c442871b1136023c5ef96a7183229649c1405b8612023c92586e304820ed403d849d04ee0a0413f84472b62519455983a52816016cac2887925ba06742c085671b06361c6bd94ed1b09016e2ae86e30daa29fc4e6805a8b0306742c08a13083a18a2223c44700f5127603d8309069a111e0c8946480f70c243298593003208dc03d8989069a0acc056819880f7164c11b828b076a20b4184808f0b7e1b1403d95b1088e06046998d85093a35c203dc5bf0b86164c11b828b0612023ca329705298601ec5ee45bf84ee0c2404782410b75111e2ea831f888e067418f4593a496164c81d85c30612023c1209465031a0d3413b85bb9776054c9db8bd08b5f5fd40ce85648b270ed4184808f24961b8c2c9871b051608d46cc85af0e1256b41b684471c7d16be44190f3048216bc5eb934f17bd16be6c38d69097235ba2c9c5930e062f722c9c3b5048220b4184924b0dc61b7c2578bbb17ae054c02f85cd16022f446e4849c876b20b4184924b0ca61b8c38685cf076a4d5c2288bdd177636d496c83ed25f218745808bcf0a4e2f440a993cd17a511461da85cf0612492c371824d07823662079c0f308a207742c9432d8ba20cb2090c0f308a204822c9d2870241113e33085c506261c6c30194ed023655ac87b888b1e52215c3aa87ab1e32572422780f304b913e627c80228b1f090487991ec89f35a5ca3243218bae2fa4b8d86770dc24f5c6738cdd23160884190840d09f10c7619e831c8b0b06743518a9d09ea2a7a2bed37f16e5153626480dd1faa1adc168873e8a8f2dec1258be68a7f073c15e86470f4602fa29dc4f51515144696986b68a1306745e986a309ea2b2a268c0230f65133e885899b0bf1132634291a524d50dd614d8374888b1c1437e8c190e121c1c19e923313b2418c39a832f21710ec6833890f1e2d0a6e1d89737053636b42228cd887635cdc14d86792a9e0ec2210d1b723e50ec6bf58679201a17440ce852f1322104c31b4061849a018487c895880c31084126871307622564192836d003e0da41b58be90cee35fc24b842b0d76205c89c80608763108412683b112b1108612684210476014c68c871b110a595442381590bd64f7454291f115124c3c5434421962e2c3c5888efb1619101e8b38db109a10f9e8a283b5846a299a196c6e3050a363c402955f22f909361968523065a147c19686e3049a130c9ac424d844a0ed42bf824d065a0a2c38d888d1082101c8b883e6880f173c38d888d10820cb412683b50afe089430283e7ac160894b1085aa876b09342e7832d05161c340ce864f2b22077c96792d9240a1814b05859b21720c8426f424d849a40c42bf424d8e1a093411296210e362234420888b0eaa0db41e9424d876a1b8c386840707ce197c5868b0914e6093458543e78d461082196c3e7065a10be344864b0b9e0c241b6862726ad0cb61f3832d05161b8c38683e906125404ad695b126ae086c092821127e90fa63298df287cf0cb4112871b110643cc445875507ce192c327865302a615fc87792d52c562ef21f3c71b065a0894442881b09920f9c2bf9591073a173c96c86e30e1a220c87983e9232a56f41ab865715621d4430b921f0f1e50c21f4c6e30e36221440d8bcf09ae12bc18486de87cf2234420888321e6222c3aa888510360fa45de83e72c56054a1f4d19525f615c481f837b177637e488643e7977a539c6c0432d833a0fa421783e70afe0d5c38d888510360cb40a9948117de2f7c5e6964317710cb62e786e30e1a192c60692d9240a0cb493643e7833a0fa421783570b9e1c3438d88851036004c19194370c2e0f9c32b977f21ee192c264442f87d210bca20842f099e26f4a5544cf833a15fc38d888321e622144169521099e56fa217c19d0afe0fa438d888321e62214416881b0ca610bc2648509177a133c5df45098e36221440d83e90ca610bc264819d0afe220c879882d0a122f3c5f0851111122ea2288c9070b9e0f0432986e30a2247ac82681252861142626792cd17a1133e2bc95cb221e494c87444c997de2f7c218d4e7224510be2ac97e688170bac5d143e9833a1c6c1f4836d2a66159c0a981030dc62214416840b0843040c1b3440b8cbe581ca90926127210fa62c481030e1a0fa474e44079d3a162408183e98d121b8c9778e07065a45f21f2c71306490f0611b828a877b13249fa430d81e20c321dac28d10d60ed4112871b11161d545b39390876b0d4443583b50e2e1bb42c38b92876b1c2444587551eea1aa21c2c6e31c350006000891e802b000400a436580024a4a186c00124310c2e000857c85f300041b2428f800219ca12ec0012709096e000918884ab000457d425180022c6a05fc001017d068e0008772828b00043b8412180021de2076c00104a9027e00087c88027173c371801301da096c0d1809f2e0a4f5cb1c89492f4a0ee41478f9b1f9e1b0a04fc1a30b9e03b465a90af028a004c1fc85fb0c123c9c04f846704a2577c85997750fea1d9409080951a2a3e12090c0ed215e0fe42fd8145013e119c0d1801304a2577c85997750fe244641e083b90b9e) (ReplayFast.packedGroup 6 0x2402f819d016a004c61c93f307ee4a6c195837701963a247df85af0175004e04897490ca64b64a68805f2496234c01385af0025009e0cb919e8027492c0048091016a0da41b5849711a60c2432985f30dc6004c36f812513e6009a009c653012217ccba4819d0012004c2b2924b06d20dac24b830914ca0e74a6886e301a6042c93d86af081211d2085d71723a5034e19386e706120d0c14f82a30d76195cb6f830d021626140cf40b594ca0ee4ba4865325b217cc37195e31f623fbc91a88d31f7e09fc14f85af024a064c36f84970e22009e35d96df004d024600486530db6173c04883470a161b4c2e98091016a1b8c2e786d90db60d1c13f80d30f4206841a4971911a6065c96185af29b9034e00486db0b9e024405a81450da6174c37186d9068e09fc3d081a102ce5a9c38f817d07e60d249aa87a90ca6142c2fc817b02ea1494ae79719033a0a342d7929f0b22034c0ca8035160609440958f69034a431457a81a70229069613e812b119e119c0d288e284fb2f9c2b88c1a834b3da44568d490003069c00041a1804643d491a828a82cf017c0ce865302ce08dc2fc83c30a5d059e60c83f313b6414c19c897b067a0c74b5e8f06828b067411240b58db602441a3827f06925c642e785d30da61b64004805f033a194c371828d033621e47e98189031a00d411b80ad11a62b542fc874f0f420fcc0128f2b00a25a9c0d893550f5202d411281158d4604540a2858509ea0d6c56d4145889604ac7b488cf039e07e405084670ece238c1658144822b045409591c31ed102d60ce80b50449045627a8aa4816b582c86240918012045461c80c90db65c642e986d929a2194cb5380b50122155c0cb834324160acc94d85f8816b1b6cb8c86d9004a234c0c6816681231b8c773819d0122148c2b240918da61b8c2e786d9022a036c3d0800918725a9c77380c906ae174c0ce865323f214bc0d284e3274e02444c288970169045636d85cf0da61b8cb4081148177298cb8c80c506d612846ff80ba822b173c00486db14c65c640ce8653237e1adc1798a95160645bc250967f0a5a473a004c05f033a194c3718687063e3b9c01181a100121b6436d86d30ba6173cb8c8dff0992072c13e874106e2264c7de8b0323f24c6c7f680fb056a0ac49058343022a0a3c73e8525145e0cf40cf832f20c50a3e0ce8d270ac9045628685050aca04540df427dae321b8c77386530d0e017c0ce8f0f1f123ef4581859d263614342da8565056a08dc7e9400983420c7c01186530d0e0674532827d1c5a499c601934329e60a3c155867f1f12578c7de8b03102a4c6c52e85b900110aae9a18afd1b790a3e18f8e2d2686300c38392670ca61a1c02f825f25b229943718741281e306446b854d160640dc98d838f01f60cfc158427d83420c7c011819d0ca609f41b8828f0e7213242ce428f863e008c0d0827d06e2194c96c8a650be61b8c343805f033a503c14784c90e7a0aac94093c703163ef407d82b1067e1b7c8a2926c8557503c5328653033a0c7c01181a10be609f414784c906e24b6435e8b03055600ac4da8525078d0aae29689b4851f111439b859f0d6909f653286530be61a1c0ce916304fa1d0c3a08685241e111213ed5e30ca64b6453285f3033a337c0e08fb106960ee414f96d283830bb40f58f4483431b8c77382ff04fa06840e0427d8dc63b9c36d86d304fa0d242a0874084fb194c36986db2e32072c48e85cf0ba61b6418b837100e22c0c574931b032e482c53441cb8d6e1cfc8aa873c83830c7c329868700be097c53281c10cfe26520e0ca65073a194c2f992d9063e1a1c02f86e31dce0c5c12f979d05fe0a3484d852d0dfa4d0cbfe816b0b6620941e3891d0dbe05ec0158301201a09440e0828f0aae072c2ca807116060d2ca1496d704fa0a8c7a78215252200fc155876706fa1e4c7fd93691fb10a3e1a083450e1d09460ce86a30a7608920e0c1530a8e53bc12585cd0dee2de20d0ca39098e0d049d4414f8afa2a0a098cb8904962a62093c777041605fa085d0d12362351c1059175230d034e5e390d72535002655788f70011024ebf586a081230244358850d0ca64b3c29195c50eee195c0ce86e30d5e138c6068a65115206942e18ba90f06085c04940918ca6148c0ce96d2804f195c1898235033a194c14693c706120b1c269850d259e45140d0859b24164d5c085814f0262009cb6a84930a46049c225867b2362119c3bb91d3140a0d0c3d480d3150a2bdc4b18c29128620e41288999012207047ee828f20bd0c3652a84d710322084879888d0e36200c53842c7833a082637185651dcd06860ce86530a425b4a089c6530ba25fb4142923923d64c5202dc3b5073a193c0ce805b150a1f6cb088c8b186e0c0428c85090b0a044c37c86c90b9a2ab457f8ad70ef62b9a02dc64f099e01ec72285190c9e1b8c39383b50bda468c32784cf00f6016cbda819d0336158c2ae871d0b3630dc00088bd128645a486781dd02d605ec0ba828d0f52258c50a8037058e092c45980e18b520c3201bcf171ede41ac7ed906f01c20682000c6b12aae3404463820906c20a3422581dd00c600dc07080a10ece051400082cb20e50ed6327952280f7016c32797b5033a1464982855d0b3643144cc8783185222b435890c680b7193c0ce83d7264647e41f592391a02))) (q (ReplayFast.packedGroup 6 0x42c1128c0b17ca2e645e18d9316ce40fc4e287010cae0b8417485670ad207cc27880fd031e2c5a085c0b501c61b9c38c870900461c1c112810b0e12008c5c7835101762c32085c88d108240fc4e281d10906222c3aa8885103620246c98b670cae5d8c15f80ef095a4bbc4748b93083a068c99f92b310d6596a071c709016a043c0718709004615fc0498bf3173222e4a3340e38e12008c37e80e3012618ba071c70900461bf43738719110a20b45ff80e30c9218ba071c7070da615fc5f2867914d9024e049829a81a7303401140bb8da61b5c05d40cd8b8a17346f740b58dfa2f7405a862f019a034c0498c1081a71bf43828c190e0e2fb42e28e6d1795033638386fd17da1c1460c8bcb06ea13ac60840b58dfa1c243828c1902622a645ee870717da2e2411280b5163e2f2c17384eb1cea3044437887110361edc424912304e25a441ce822d16b902d636986d7016a054c05dd2c10e6e4b1a05ac6fd15321c1460c8709171219745d040938e0e3cfc000409180020dd2046cd570969021e4b08a8480f708ec8c2405babd61d0202bc5d125b2108201bcf6724e50066b538017033a37cc00c801718d6193c8bd8375164e47cc10e91b7068d006600b83750c9e1adcb538519027a1af4233821d14c6005c32786b70d7a119c1ba96a70a3204f400c92390ba2149429693148033478c31d9318802f006432986e31dce005c000855b0119009e329926f002d00662e88000802f0004009d7eb02250006371819d00be00240008013006e006400b80570db60c44469802680af017c0ce8f0f02965c3c23784731246293200bc6e3033a017c00980170db6173c526401780be194c2f983ed272e0984ac692328027026400b802b019a492c009805a806f007c01b91012c8e493a01bc0370a3207940ce8057233a1fe41054057806e07940ce858d2c8e2c0c10586bb07da5b7a01bc1e5033a10d4b878f0080330004004805f033a194c01b816d0b36015c02d88d3003200bc1888ab3015e4104787832b073e3d1202dc0cb019e168a02bc19d0012000401b8057010e194c02d80cf00f5021e900861908e6052a03dc001033a002401b816d2db6194c02d80d91e89016e0ce816d2db646fa02bc19d0ca611bc2d1814b01961b5c36d831111a62994902905c806f000400480370a32194c27d851702fa0e4c9758023183227640498a1f2dbe11cc06e804b065500de28c8001001200dc27d84ff0a2e1434012805702ea0cf41848fe5138e1b8c02f86530612492c82d85d306d200040048025033a17b49058d4f233a0e7c12240579486333c0bf82370232516c4f940378a3200042b38009033a194c27e84fb09fe145c2868393004a015c1c28175066a008c5508aaf160a0d6c01b4057800213fc0bf8517000213ec1c980090a3200940008567033a0cf47408357006e225c54d403798322bac58281f7217d00560ed82548003017c3718653002a0c24000924b20b6173c2e986d925fe145c8fc40158002017c00a935f04c6578c1f6401580460004004805f0ca60054b0185172f4a17e436c86d30ba600dc17884cf23f214143e1851902d6290c953909c806f0abc15a96f704fe015c28287c313b500560118001001206743298015278e0fb401b80c704fe0cac02d802f0ba6234c53285912536486c012405ba78e08dc00486531f7e0cc47f74037800200240118015278e0fb4329850b00024f1c1f682370012017c0ce86530dc6322c00986dd0dae1b6c18892cf14ca234c90f85910a0a486c05a87c3004a079c1a54015846e017c37182f1053e322c36e86d70db6299400a8013071214140b58519183204c4831401399161b6c36b8013206d005660f83ed00273fbc0658376800300240ce8653012217cc5328013004e000490286d70dfe1c3400a838907de571491280db0d760a7c6454015867a008cb8c85fb0c32195c340927b20c6013484390af199e3c9c4ea8aeb160a0f7456c40018122004c0138a650ca617cc96c94d10012017c0ce828d20ba021c05d95e301a64b3c29795cf0a1620542c8834706960bc48d186d726aa1c7c0ba817b00f6016c2d782511d122c0c225801520ca3eec80e8f6f20e2000401b4015849609245ba860b1a6e04540858f8b1f8a40ac0718014822b3f5c7f38fa51e960f640d38a328217182c0858ef91dda4a54785410b9a6e01dc12e80150f163ecc76d81ee80f7468c0ce94ef285a01ec4cc88fd0c15034e32992d90be6142c7f740bb810e004c0048c3903c24fcc61c819d094a3c02043c013012229943298009033a021c05d92cf071a561429740bb86d60c24925865325b229942f9819d0dc6482c05d834d031a049408e81171a0e049c17996df054e0ac205dc6530a1617ca043c3090ca602442f980090a160d1a013c05f004e098c1848a4c804f194c96c8a6500be009c9af8221068e3fbc1c48dde804f194c2f98a6500be0674371924b06121c349ab918d042204941a4879927ae14ba009c09114ca0ee432992d90be65344004805f00261df40138087246a3a2452b8fbd24960dda05ad53f0455021e0138091033a5d2410440278122004c32985f314ca0ee496c8009003e3efc469818d069a0a8c13f81ff0efa021a009c09114ca0ee432992d90be60024009801f11a63efc0c6850b0699004e0488a6507725d2432992d929a2) (q (ReplayFast.packedGroup 6 0x38c0b396c703ca074c0f08bb50346079c0f78c8d190e3224aec8c8083df37dc0d141e782ce584407141e583a607845da81a302ce038c3708c4318765b1c61f95d9287230f20f0c1a302ce038cb0881e5187a07842b6852b187d078607181672c22079461e81a303c2199c00c8baf0b8a1bc49ff841f187507960d181e101c62a140b396110496126472f8c872d8e15b464441e183a6054a0d1c1a31771074e0d181d31771077eb4b823283a72a140e98bb52c2617ec0d08dfa83a7074c5c680e300322ebcb0981670dc207841128ba51e3e49bca1c8ba71756391c2b6884521e6077ca0c8b7483c3038cb0986e12c923c7a0efc8f51b5e064c78f41d3950a038c2fd81d30626092c91981e11752077c06a907083bf038c37085710af2077c0fd8baa83c32a140e983130bf648cc1258e2d20c5074e11680e300322ebcb09816716ea3cec9a08a372c225cec422822517560d5c6e541a589664e720d1c0e30606068c00c85fb0baa584a0d1d61301c60c0c00c8bb50e522a1479d831701fa5a5c5ba81a319022ce464641a381c60c0c00c8bb50cba054a0d0cb8d0cc25da417583572e760c24b30815282cf059c5da8b8d0ca2597a0b3c6a301c6059c0d096130c9a194c0a98baf03462174120884310de501cb1481590a3a057a0d1c1670342584c32681530cb6194c0d18bae83431c940718bb9188218ccbf395a482cf06840b3815283431c940d08b75171a178c620865b2c9a226c12081a3a7a23cec70f925b174906865d797e72c25052e3df827881c7052c07181678c9a584a071cbb70e36220c8798885108e584c0b387291e76052c00f82852d2e2ebc071819fae76064c1ab8daf1c6e4f9a071cf3b0296584cb4b81670e522edc338854f01c5064e05580ad2e760c248b792f31b1e063474a41679e76052cb0996971881052e0a581671e75052e0a585e31881059e5db814b0e3622141208153108e501c374888b0eaa2e940ac94751e422ed20a5c1531e762edc0a58ed9175e194c00080233006063c0b38bb8831f0a2c11b82350ca6016c09385d3188d059e5db814b1db22ebc0008bb5229e222c3aa962902bf12ec112414b975e584c32f8f3a828b236c12641258cb60492093c3c10dc6016c384828b046a13149679078824b217444e957a823b11f499740e3975e07d4af8814080b702ec092805b0bc6047202dc05b024d02461a98a8280b7016c0928df3016a0494048802301c604f61b6830902be23ca093c0bb28d1049605d8713024e0492098c71319a236cc1924127824e02ec05a830f065a52aa093c0bb0ba2192c8f985f109c252aa02bc64b00ad038e05d80e3024e1a2467e94aa824f038c02d802308a237ca092c119135d038e05d80e3023b008c38d88850482518477b946881c702ec071811999a252aa071c713135e02ee05d80e3022e1c4c1928023016a192c2e886e3181a47cc96c821d263236c48db89212abe1a3ca124117804618840cd8713051a1934b4b8d3b050a3a4c08a8d5105664e4c19e8a1b20ee3e1483182c1042648b4793804f043d045604a80ab015a132c0c681891925038e05d8023016a19e492b8649039502ee0718db30175038e05d871319a20c9405d95ad00b6274c68c8cd12b620c241b680b50dc61744bf2828b085e4e2c7f284068177038c05d410f9606043a05dc1150176114472641158e362234420888b0eaa2214416805b016a038cad6836d2b62346413b8181022a35545ff83d309062f0a08ac71b110a090402d811502a6171c2dd41158e362214120882d044a054c74f8bbf2d364ddc32b856725465822071c0bb00b6038a087c6512d5e062a071cd7506da224c8b18e80817737cc02dc5290176043c9cf81150ac25f9c0718303040a016c08b8c5d02ea06ca08bccd11c99045605d810f0ac2008c7b092e880b7158428983f92fce02d475f83c506da54d4184805b0b6e38a497a411386a22ca2087c5130226008c05d8deb021e581a089c0e302061c6c442881b105a161c1b695352b62159c0c08113022a045c29b9143096635aa08bc58706da56c4a9a856702061c6c442881b105a0604089811501c659b208ac0b50e7e195c0c0871b11161d54442882d02060d4435485730a6e2a9a089c729022603f45ab8b592c862d2a089c3050a6d038e05d80b50226038c1b990ab016a01940ce85610e9e228c014800d0402037491880ab1c69044e03285610206008c1d9867918ce192439e85dd0b160d0c47582071d92074a071c19d017636cc98340bba95602ec66880e2821705f402640e381c602ec855810306ce56c4371819924ca014a071c19d0052194405d8373016a01948558103160603740e9867f00a64e2c1b690f48177255c0118e9312061c4c19e9063052e053a05ac0e30176024c07186cb016a192caf894aa816b042c05a8707021f59549c88efb2b7d042e37e80e301765682071c6fd0e12008c0718707012602d45f68c1102a636842948bb681c7038c37e8093033a18ba071c1530dfa024c081870518321c245c48bfb17962ce454c40b5ac0e02d438484f90dfa2f7205ac6fd17ba2f540498709004605042b086cb25d2581a049c0b50dfa038c37387190e122e445e9810f00462f54049862f1776222c3aa86911511038e38480b5021e008c38287070dce1ca407186a30e32222c44687551082) (ReplayFast.packedGroup 6 0x3ac474d8ed101461d6c3f6809509d20f7c92085fb08b61174770922f1dc5025603c83f91c420014209803d001a3ac474d80a30eb61fb413780eb081a3b4402080d10b6e09ec67b8ee30e923a9c16d8f5d073e03ec04a82991c7903462068ed108263b2c1c183f91dc2116c1ed84ed1cc205ac75f40a384de2292010c02101a101fe00686e30dc21c8415a832480f3001400686e30dca38847588e9b04de34744f78eca808338840208ebf001a3ac476282bd0dc61b840bd8e8701460df414680788083001474d403d807a385c0248e0a800b010403f840d00fe0fe475f87230e4238840ba9207000a05ac73040e7801a1b8c390821906520884007d13504750016002831312ba05ec74340059da2039c00292331d4d00160068eb101d65b943ad800f1dc21e1c086826d000a49e4771922f1d89039e36686cb282a0c1c30d407f81c60bec75f800d0dc61c842318e211d6203ac11d8a1b07e20fbc2fd84e909f614047708e6103b601fc3088ea704da039c22b8ed72f9e253415840e7857603b41898e2c80ff076c0068eb101d6018c39186cd0d961c847718617057e117c07380bf240e4464b6c404180ba1b8c3728a1b0799003668d81a100fe010436686cb034e041c7d58463094e00343588617059e555a0d3c04100fe068488986e30dc21b941e2852f0b4e3b5c76e844d1d95068603f815781c61b8c37283c5052100f601e803b1d21052675582931d35039e02c8154817b2b4c13840958e461c847108e871c7a3afc43a8175034e481a03fc3f90e461c847b083131d7e05f40bd817502d6388474384d9240d010604a86e10dca01fc0a4804100b62e2203fc09501ce00348e48721300602f4168835d298201fa020c09501ce003439086e1067a010475981491c3a5bb407c87ad20c60c6427f8e5682930254073800d2392010436892c10e461b34390917704425164ace40e7817a1b8419e86e30dca08ec7469255209e2c1c02d8b2723e20d6c7594095812a02f689791d0812b1b4404a82d1059e3f9204ac095001a555cb5c944b06ba145c05e91b30e4605d47a094aa817b038c37186e51d76384c20083c51d690256a6089ff00ff145c37186e501c63b74710840119e9010604a97bf09d21b2c8e491d11ec23afc18981571cc201044618e87039a052488c8761017a0b4c03f89ff01f206ac7108e3d07f2345205ec31309d21b2c771873f0e7a39941918f490b2e3a9c76e80df0592114c12d40418dc2025402095a10d9a5d9496386e10d2e33fc7714041812a02f402086e500b61b3439082cd0f82039c0d08b19152608c40e441a18dca016c04a80bd0d9a1c8416682850f81039e04a804105c21b8c6f3871b11161d542898dd516ce354a020c0410d9a1b9402d8095017a1c8416687c1034225b477193971d4e17fc7689323081a1b9402d896d1dc617fc76882c90dc6039c0e981ac8393072474d41d384961b8c0e9866115dd074e3718af0835b31e43308c7681cf3b741fc83130eea38f407381c91d3606b42088e2083931b8c2e441ad841e09ac93191fc83431b8c372805b012a010437586cd0e4202f4166862109d20b843008e591dae18fc2258657224e11c476e82471da20e1c0d087150fde2214445880110361d542128415234e2862020c6cd0dca016c04a80bd0e420b343e0862109d2010477191270d3e4d14238846d1dba112c1238ed11dae0e1c0d087ef1002108c21d87751c79068676889b902d25f82020c5c50dca016c04a80bd2f7e0b840209159110a222c4238755034206b43308d3483431b94a0180e30a1e2f4c5b38bda80831bac19994d50e421b3432b863f0dd61b9402d82cd0f820b840d0828d05420a7c71e8e9b00824e5c7538067059217fc7688469035a19849b689a303920d746f48ac8835b1b8431741a1908e1b8431786e500b61b8c33091f1268102f604a86e500b61a5c77182e1017a054c372805b0dc606845208de683431b9402d8a130e36221442397e31aba599c6ad40bd8dca016c0a986670cb2309204ac6e30d9a1b9400680bd01320254c0093ab03423a6c7558e3d00b60a5435088e111ca237c3338ee2817b02f407f87230e4244bc0e981ad06ba3e0c1689176835b036c6cd81ad048d074e0b480bc835b21a42388da283573b7471080e32fc248342008eca83431b8449740bd817a068400686e30dc208ec19e906120c63a341359604817b003436881a11fca0b448ad91b30dc608ec0ab831302ea3a9c7108e4f1d3638f4730810d0179068600681a1059e098400d80310a2e1b8c372872101c60f2c7658e2123f20ff476841a1859e03fc17a416788fe0e9c0b384dd103e206c406883b089206ac2d8416788fe06a40d696d12602112209fc13f2749038e071908502cd038e07196a7034106962e786ff077612fc7d7416782ce486c07141a183422e320d1c56d034906860d081a3177106861128a8516ea1bd41ad81a102ce038cb098f3b03a62ebc0f08bb52c221f6c5d58ba702b2095a0f0c495113e1d5476784432299074e07180192d2e2ed40af815305d625420d1c1a30a32038a0d1c0e30606006437e816703424fd41ac86351ba2103c90241a197623cec0d181d30342199c0a941a183a6068407181672c22054c5d580e300322ebc0b386e12be21f6c5d281591d8106860f0961303462ed40d08a8483c3))))) (q (q (q (ReplayFast.packedGroup 6 0x181c28c8be0812b2a3403e8b7d121a00dc0848bfd007202948a6886f10da211c87980b9044a39c45f0809529b602ee3268285033d02560a994070a1a02545df40b9806e029401c8bbf2a4228dc0a985c7292e149c07140a5806e04245fe865b02a619845fa8657151a0bac35189090bc604b203ec07d29b5028e32d815280fb01f45fc8a8d006e04245fe835b2ed2020432b865b1f722fd204ac3ad17a10206bb3950680ff465499a953080fb2a3401b810917fa01f424c81532a421944189803900fa17ec220824b006e04245fe835b24de419461c828517a22efc23083ad0cae245a03ec03700fa0c845fa407d97ea054c01b93d7062638b42928be117a2340c5df4073832636ba01bc03900e600dc5fe8bfb1e4202ea01bc07f007201cc5fd807d0046020414680372cf90206040807f17f601f401180392d2e2fca040c07f17f601f40118073007200dc5af407f800a2fec03e802300e600e478181f480fb5a84039807f00fa1884000808081170dec97d408197e601f45fd871b110a211c03980391e422f44bf18bbe80ff001403e862117f61c6c442884700e600e4b85864f16962d7cbf18f2116ad01f65fb8005007201f45fd80730c9257c401b8b1303ae59f203ec07d17e6054c0398039005219445fd871b110643cc374828503265cec1598357045a298203ec073004e00e2039c07317ee01f403f8bf880fb01f45fd80392a420a2c329980300e6008c5fe80bb024e17b4099407f800a548403e8bfb00720a2c11b82350ca6600c03980230e36220c879888b0eaa221412083130dd2599caee932d2c520d5c03f866906124d3c7e9814515bd01fe15e81dd12de0d8c3ec812080fb01cc5fd807d17fa01fc6608dc71b8a19a456e407f97f601f45fe86e90e36222c3aa8885048201fc5fc9475177d01fe039815280fb2fec039871b110a211c39480fd02a62fccab18bbe80e72a345ca807317f601fc03e808117fa0a2c1168b7d0dde3184121824b1c0e2fd2040c07f00fa00e404096970225020603982eb17f6453c44787e111161ee4045888321e61ba401c819b06b6541ca0c83810cc619940e880e126d901ce03f8cc300e62d8203fc07d17e60c940028bfb0c9a00e4af881f480fb01f45f980392d2e548203ec5e3064a01f45fd8bf90102016c03f8bfc81032c8c01c407f97f6113c116871b11161d5443e8bf480fb178c192864d17f61c6c44190f3110a211c2f38131050a5cec6248bfc80f30014af84073ad2e00e2038c24321c5018e2e8864b247217dc1c58429003a484c3ca40378ba200da023c30922de0d1c1a4828703120372020c6570cc2109a01ec48101c500ee1d580e2807352fc511403580a608b438d8885108e2564a34956b278253bc62c94608043016c4ab836d2a665084384857b0d0a014c28f80210a1a1672010c0050ab63b9c11f400f8626255a006c00506121c24ad683550dbd001e11097ba800b3afc0be8007006a0084002800d0e461c8435e86b71b36475c24f803a800f1b441a4803d0042001c2a5846b03d600d4002800d0e4221dc2d2849b1a2610ca003c007012e00d40108005001a1c8435e86b7093e0b6417640078da200e436686cb000e186c01087210c8a003c0388346807b145c01a4007800a003439086b7000a00d4003849b093e008423287230da20b7401d8041013200f2020c7230042001c2328005006a126c24f910300771cec16f84cc8073001c20680359c42055c0108005001a00d42db9164806b1b8437284fb0a5d008601086e30dca0f140108e21000a3b2c37286e301c60ff4006872100f21adc76889ef04da09bc75397df1d35008675f8e21000e3b84209840d07f205ac0ba87230e423b447658e61240e116c2768046801f003400287210d6d001e002800d22c900160068eb1007200d40078007000a00847108edd001a5f6c9818721001a1b8c11d9135041a17ec040875b22fe094c7534039800e01e4710826d1d4d00d6002800d0dc600ec11d821b23720a34947805d006a3abc7088e3100723ab201ac0350076086c947805d0dc608ec14691b9000e0014710826d1d4a38bc7508039887e100405c4035807646e4002821b251e017402c80350dc608ec1468007001a01040728e210dc61b940318ea51c723b1c15d89ef07f201f401c87630f9a3a8a031cecb03721d743b480a51c7901060068eaf1c2238c47569283037100ee0068eb1004338840038ea7001e001c6f48e9b007617ec00297cb22fe1d6c3a583f9012a3b7403f81b91a1d003e0038005001a38847588edd1d4e09b454b86a51dc606ac1fc800f11a23b5c02080211d350106371823b23720a3471e8c21235e2192007c00d1d6209b415d97db1d56084c7b083130451001e002800d0dc61b84390824300824e5c7108eb11dba018c0078e9b055e09bc92a8a7d14f629e43528006801f003437187210432003a031c6e3051a08ec0a44041808201cc0314095800a5f82031c6e10dc60c92020c079000a1b8c3088e211dba3b8c03186a5152e09bc75f8e9b260601044cf879901ce3b2c71e8ec5012a3982039ce2100e63b4204ac43f03b20be2039c0790bf6001400687211dba5f84071841b00820ad474d80730076028c76b91d5238901e60068eb0808301740aa403d85da0d22002c005001a010403c83f9081a104c01e8ecb1c42) (ReplayFast.packedGroup 6 0x4bcc1ab979d24de060401b968d255e1212010c04901aa00d401080710282014c38d850d045a221442393c1194647346538c971942326c872973a80e300d465180491cfa035201ac035004301242bf80d50bc639f40104035979a012406a8071009214348a7888d108200d469e8d4d0116023201ac0490bc63c8401a408d9a7a4e246a64071a39a15fa024c0490282008c06a81b903e9012602d80d50e36221442380bb009201c4326809b011a389c116807300a502360388049011a0354326871b110643cc442882d108e0c24b9d828525e60d5c0c090f71c6e195c321841d254a00dc69d93e700a5023603880bb00b6035432680490e362214416808d06124bcc0c0835314a634ec0fd9665006d01c605d871b00b6012403888870612054c2bf8bcd016f1ba409240718e3622144238a350d7e01c2046c05b039a0122038c3ad1f69012602480bb1a62016c69a844f1a5a1ba438d888701aa0c240928d2f2e763114484404981762f6c05d946501ee012401b815300b61c6c44282411c3e2f7a024c0bb28ca03dc184805b0e362214120882d108e03541468071011a27246c385c7280e107c9db8049074609dc05b834d097a5732046c71b11161d54442808d02a501c605d946501ee0c2438d888b0eaa2214423805b2782179c9a08d7b1b0e170c35f84b91ad22b445c8914d00e2318207bc30901aa492c02d871b110a20b4423864d25e601cc69d818103f608b401b841d285e179a05dc71b110a211c0c3822d03ae389c38d8885108e220c87980d50bc6550c07b802901761a720ebc71b110a211c0c3822d2782035444190f32682519407b89c10176054a0c3c71b110a206c0eb80e3030e00dcb49820b17a62eec38d888d1082222c3fd88851012211c77280f68417035404a8052830f03540c3805283af14a406a805324921c6c443830900e603dc112815303ae3a7c1059211006d082e184871b110a09044de862306ae4e245e741d7911a210444190f3110a09045dd8b8f2e8a181c01b86231779073674f8ca681ef016c7e840d5a95603dc06a94ab0ac2178c389820481ab0354b0381d71d3e2c3206ad4ab0bc61c4c790832480d3145c071404384163c6c78b82bb1026038c4548f2d0b6e128c23296db112203ec00c80d501be50a410a804300d2333c49f823b14360a34a9d8f3708aa10f43a981cd02d63bfa105c81301c624fc1fe820b0b6e128c00c820d12d60ec2106c05d2451082e1ff908d2121048637e93d7072e458ca07867f05b60c8c09081a109ee5d64237814884130e9c0714207ae4e0ac2102c145064907fea21803683f7063414283d5100a190c86985d72ec9061e3288186822b04546d741f7890656c40c0950b006e3464a344133801a17b49258709001a0db409990f483df194c184823505020964afd41eba4960c241f3935683cf2c8454d8b8b17462ad460d41e5a14a42842999006834b212c5b7412789861764093405f8ca6173c6da93f500be4b646cf81a5243e0d620f0c52300b5023612088470b8e3bd4a034005800a02320edc005139d0766002883483a7001488a41d1800a47720e4c0051c2906ee00287a083730014b2441af800a55020d5c00503f5069e002897283430014958419f800a3a2a0c3c0052871055e0028ce482ab00145804149800a38a20a2c005264d04c600286ae825b0014aaf4127800a5eaa090c0052f51045e00281ba82270014b854109800a479207ec005281503b600295e081d7001477340e5800a1b7a069c00524ea22f2042c48f006d01f603e8084816700143934085810a03ac25180e101ca034c1dd871301c6008c059810901da03f2084c0e100461c4c04284a301ca17b42f780e3190a03f2059c7130776137c05980fd867a22f2076d11b0c1a11a497740eb800a157c07080e52442034e06980e081cb0a2c070408580460384042828b01ca01741e3801322cd039660680e0810b038432780852b2200147b5408581c203940428023000a193c2e88c0d25b246dc4c08c3681cb005c070c0e1017200140fa8141004659249c686ef27220cccb0340e18172147c0fa40b981720384072850d197503960708c350dde038c0728cc70e32220c4118885105a003c05c8023026e03ac0d7803681d715a425b90eb22a6458420e8cd317d2335a072c51f017103865c080b90a1a0d44072800f01c202e40718137001e1f6c08b81af16c62d6c5b495ff006d039e33c873c81cb001400780232c925952070d65528d22e0405c850d1052008c070835b1825038638b888321e62f9469d8c13006e15e48a540b981c61c4c02d802317aa26bcb2a8d3b017200dc442881b11122f0a068cd3b006d02e68a78186814b064401b4095800a228a03ec713067a0132003c64b1b82001a01bc037172900e63a380e2806f00140528be1012a038c01b807d16fa14ac292822517a21dec5fe86fd151a00e45fa808d22ba338201cc03700722fcc04a80e30a5608940528be100fa2df42928bd10ef62ff431a869306a20f243298b12814b146401b40958a5a00da03ed6a7006d00e601b852b29b6001404a8bf9014a054c03e8b7d006e04245fe803906123b9c3ed8bbf17a202e4b548bf481730eb433383af2a1a08b413b86cf069902961128037012a2fe40848bfd00720c845fa8351162639f45df8bd11c8e211442690f31082)) (q (ReplayFast.packedGroup 6 0x1c4c32585d12d2e0094035805721b6259496c82df1fdd018633c92570395014e077853e801f00340108053144e02142bf8bc3001e2f942868bd500c206ac112851702ce038a030c0530042003c5f2850d17aa2f0c38d8885103600dc4448068801f008402994ab010a15fc006800f00c2304c04880370e36223442081ab0042089427892fa812315e418d8896810b008403080531826001c605800f2956003418d8e7680c3003c08c800c801f00840078053801a174404894aa801f003c5c04007801a00840038061017202140298d7f07c9014e04280070042018405c800d00a632b41f24053800e008403080b90a460214003823b00b601840068053017e5c6c33b863d0442291c652887e817f021406a408d806e2b3429b9143195d021600685d718b20a140428021000e286c7918d3b28d10216046800c80c30c2400380d307ca034c0428007001a1924030823b00f2014a030c70d0bae03945f48a4b01ce1074257871b110a20b40108061232202fa030c70d0bae03945f48a4b01ce1924257871b00c2030a05fc0bf006d035600383e481a700342eb870d01ca363c4029317100a0a1409640c3911a210444190f3110a20b40108037159a14d420e8be9251a195c33a8dd71ab240fc6f840bf959a14d2042c00d0bae03f40848f23001a175c07e870d01ca001c00685d70e260c945f48e67262d001e00685d72fd6192c003824d0e1a0ef40428e6b25f20392042c309000d01ae8b3828a800f021407180070e260cf4112806b0c5e122404fc4a3216d001e389833d006a0214006800700d6038c3258c0d009a333c28991c90f62034a042c00d2fd6175c04297ed23d50216006864b00d64fd400380350e260bdc19e8417199d01ae006864b0bae580cb8d92d918b246da011cd932c565702006c00d013e02140008df2801b003404f8085006a02fc2bf806b00461144a3c9461057253ba035c06b062e00dc011871b11161d5411281532986114418497450816044205fcdf3013f027c2ac80852fce02fa04fc023010a00dc04f819d001a00d4389871b110a090406a824d018618bc0a996411835030e6b08d631aba030c1758ca681ab021414580bf046e08d404f80d5001a51e206ac085273e0c248fd812f02b502fe04f800d2881027e04f8023010a02fc8a7800d0612114424840bf810a197c04fc085033a00d404f80bf01aa589432b802301e258bc12640f1afee58941a88cda81ab02fc04f8085033a0a2c116803501aa1ba40118b37034a318408d824316da252c12640d5817e027c04280350cd20ae40118b350a1e093205fc09f229e222c3aa803501c602fc06a86690b322cb206ac0e3229e222c3aa8035169e05bc59b40bfafee054a04fc085033a544a042c09f001a00846098035010a02fc2bf866902a502fe374808500461c6c44190f311161d541898021006a33544bc8cd72cce58a499695dd05c603ca042c0850ac203ac05dc0212ca90216011800d01761c6c184888321e602fc0428037137a15740c8835725ee3fc205fc0211825021644380210ada12e48ab879b010a143469c841f1b4902166b9841f1a55003602d800d010a147c05dc02117fd0036011805b01761434126800d017e014a05dd4ab001b008c02d830906da54041a4818d15aa003452f408580b6021428680230176093414580bf846a0c24a8082c5149a04ca05dc0bb00b61434011802117ca15fc0fb8bc28177016c0428e7d013f0084a3440858b4e37ca01ad605006a02142e88091855a027a045c05b19a201f2042c035010a000405d809100fa0c2492581eb03de29340458aff0e120db40c782c521e9022e05d809100fa1c6c4458755006a07ac0718001152e022c4fe8a928177021402d8a9a812300d40008a970116169c28680911bfa2b5cbcb80b7858a00da048c03500022a5c329808b2e621c6c445888d0eaa21040488483138a2d9c67d837f155502460428ac924a22b02042c0350116024414680b7055a00048a78a971116220c3aa90f3010a43dc6c98ac32cce0de44648364810b024401a80b7055a000454b80850ca61ca4579865b15a25cc40f5807c816f021401a80910ca61ba4394808b006e15b4a718001042e2a5c579865b22c22b44b9880e2813f363c1178804810b00d404886530116453c04f85d1055a021204fc1530dd2022c8a7888321e6024401a8001152e5d7c4458755051a58acaee9629265a599c4648577091a0de415e809e8123022c048914f110a220c446881b105a43cc42080b7006e15b48d391ff274a4ab489697992622225c3c681d508b210e416580f1119202fa05bc035051629d40248a08812300d41458a750116169c5048a890162012401b809114a2038a024c55d03220122048c08b229e223442080350b4e15b48d0912d2b322a5c3e895c31571022e0488a0900422a4454785612fce5812024c1c5242900d654880218042022c02480d502a2054a010c71b110a211c01080492ac600d2046c64d055e2924159408b8116014c0248137011a012404580530e362214423978b073a501c0a9408d81aa022c0298b230091022e38d8885108e0084024822d0bd601c61d480358a46038a010c021006a008c38d8309110a221c12080710b8e02dc2728bcc80e3054c01ac0490a1a2ef406a864d00925df406a864d009207d466883092e76) (q (ReplayFast.packedGroup 6 0x14b403e8efd004e345c078407380e61944090808a80e7458ca0780731e9a19fc35a40738cfe009c06080cf094a1ad492b802700cb19446f940278a56009c031404f816a1d02013c52b004e040c01b852b02a6013c05a80650e7a159c0ce8007238e0122032c52b020600dc0a9841f033a001c32b867f27a2034c42e884318de14a4071404f8a565df4328808a804f009c33c83b3020606746d9804f016a039c39f894706de0cfc1448ec304ce0744069823b01860cf4728404f8c925df2013c1031999004e009806501ed004e0328027012a009c0428d3b0132009cb8d80d300261f5400385c50ca20abc17882b3030601941ab80bf00e602b47198c8b164e441c0f6804e804f194404c8013055e0acc04e82f105e6060c03281530002001c0138091017600dc95a8085015a029c1b5924d03020124031841f04e5029e01b8c8b18722c9c19e86db0682479c0f68fbf07120f8c05381e4817702ec6458b27068207c46e64091804e194404c8013055e0bc4179818300ca024405d8c8b07c21b741a094d10aad02ee8b7808508561b02048c08500ca009c04c83570002054c00385c7009e0d3400986cf01d5013e1808309012200d2013c6510132004c15782f30306019405d401381320194013801306e20dbc1b68093012a000407e80850ca202fc8f0815d03a608f419e8059009e05fa07ec0290126300c087808481c311fc071409589ce3cfa009c09900ca0d5c04a8013006a5c6c0698007045a171405c82250bd202144228d3b21e61cc401b4095810a026432891e1045a054c0008007006e02540c0804900c612cc4d34095810a0264013834d012a02b494b40bf8622287204ac001061e08f2048c037012a0244070939c81330264150828502a60d0c0138001000e02140e181bf0ac61574094803700c62b1402440bb86e2024c2a64099810a02fc01b80bb0686009c2ae8099038502fe14280010176038c14080270ca20214003815304ee042415a809d017e018a04cc28500020cfc140834305ae026403283a51aea157455980ab015a1f6c7f8869502aa0f140f884ef08d611bc1cd40bf8b8e107c9db83a9079d02ee042828502a60004003828106860b5c04c827700ca009c1ab865102120ad405580ad01fa1f6c08c836b22de125c35d86571c561a04b4d8c4d01a6217442c80bb006e210c44f8731017e37d208cc6510b7a0cf47d4800e82130a8c11e8059040d03f61b880fc80cb1944088402786ae078c0848027164e0bc417982e103e601f402d80dd0702300c3ef806910820194a2982251aea5d6c01b406580ca473405a40278ca2009c088c0790109009e0f1810905e20bcc92580dd06120db417081f306ae514c0138111000e00d402d822502a61f6c1c080490fba4cec416824100c601a43119631006d0446184924b050a30c4b8d8d8d1b1e293436991828213194435e8fad1cde1ada07ecfad0ca20dbc73e8093031503de3ed808481e700dc26081910239001e0038c108083001c02040cd800e033203dc00700f503c6003879681df001c14e40ed800e0cba070c0071015035600385c081a7001c60c40c3800e495205fc0071ac902ee0038c068173001cbee40a7800e2be2051c0072a710256003897a8123001c0b1408d800e5ac2045c0072b41021600394dc80fb001c497406b800e24a2034c00717d9018e0038bca80b7001c5d04057800e2e22024c00717b900d60038c26804b001c517400f800e2a62005c70906da54cc2bd916306120d2400480eb24fa002c0e48198801b001c61380a30c5d001e00681e1000d0036006800f000e016c2b181450e26022c03e832500ae56b2003c035001a0094003828b001e5a5c0318db1117d00d600680070516003cb4b8048804308841118262800f02ec034800f000e003401087130c9a0a142208035012a01ac17882f319160cf469d86db20c600dc40292c70bb60d7c88386570312172c1a5835703da43dc6d3406b850a19343c290d31a7627b201ac713000e0084006864d00d2110401a833d18164f8c0d68c77186a42ecbb28e4880d3003c003800d249601a42b08145010a023469d8285032601ac6a8408d8e26003c00680690ac20812042c713001e00340348561028a1952034c00d00d2193432483e480d300340108007001e009438d8885105a02ec92583091a760a140c992f3006e547c6a88181031a01ac581867b1b1e343432186d90276107495285391af2011e2b68bd2804b003c0cd8007001a00d4010871301c60094070871b0612492c44587b9008e0a343268d3b050a01cc0c9973b045a286c6a88b7105c209c413a807700ea01ac04a8bb300d23c8c28686d9198901aebb28a0a80d318845d98acd20fe1dbc7d04047804a0384184800d000e011c36985df149a5794034802501c2003438983250c920da42884069808e1b4c36c802501c20c2432b80ed06ae01a2023c00f001a00940708713064a192403c871b110a20b49258309000e0084035801b149a021432b867d0cf601a40238357014e43e41a48fe5030204d47a0856301190216012800d0e260c94324808480d700340128713064a192403580858c820a1c288406b801e003401280e10e260c9432480790476492c18480210cae19ec023806906ae43e4315919d02122b3410b91f120ad01a601090f716d500960078007001a) (ReplayFast.packedGroup 6 0x19647018d2120d202e401b841d276a0212006c00b000e018c00481530002000c3178103006e107c00680d30cb24e3c98f807100910036031800902a600040818037083e002c00385c7000618bc006865727a2525c42e80e3103a143c03485232a620122006c0010012054c001862f0016001c08887250b12018c0818037083e01f444c9673281a01a41b783710ace12dc06e80d5105e20c4042881d101a080445581b301c604a428d84db0091002e32980110002000c317800b01a6018c0048153090600342868069010a57a4079400d8002016c329800902a601f4024800f10360d4c00680252c4e004c01b963301c5003e00080030c5e016c007886f0d2100460888224801b01a421880488017018c0078001001602d4001862f0012054c32c85cd0ca6003402b8b390f4e00dc0d78224801b17ec001813c80170004001862f0012054c32c85cd0ca61434bbe8069044a004405b4001801618bc00480008017018c01180370d46005c003800b001201240a9800d271d008e2988041006a034c3308017000e018c035800b0012012405c815309d639543f98e4b2a1a120c23c848703ba0b0c185400b80c600d43518017000e00240a9800d0b8e013c071850d00d21bcc02280370082002c28d886d00460892020c06300de005c00386a30082013c071850d00d200d428d805080df005c0038035009200240a9807300d21bcc258806f010901ce03186a30082012400b80070012054c02780e3006a143c11284831b8501be2e38e1f10ba216442a889f06025d1c99640418cae24240064017806a005c31780410012003400481530c5e018c329807d07da01a403781af2b7600da037c06900a3089424183dc8083034c0318653006a1a8c33081df02a6003c0208225035e5df401b80270091010606985cd006a19843d3802300ae21bc2c7886c804f17343788395083e12cc42e9687299a216a009c653077a4b2a000c08500b6000c01a8651002601e411280f70092009c453803700020d2c1a3818106125acc02b40018026009c45380370006016c328807901ee012411281530002001c2e3803504ee010402b86f506b6068ca6588d88083004c01388a7006e000c328807901ee012411281530002001c2e380352862060409f8062804f004c32880791356054c00080070b8e000c01a841d23b653441cc83910ace231421b8349069650c406986d713a6015cac486f5191d002603e8285004e18bc00980851d325cd41a5846d1b520624581800901564eba013c0850d4619340208847004e01bc20e81fb23e9010602d86a30f6a010401a8e9319a204540698057045a0234873800e808321bc3268285008245340074027804e00dc423882d00de00d4adb805100d101beb4b80071d260454ba180d280a3143402492a5296e060411285611bd9013e240803527b621b487983a9044e054c027805b06ae541cb9d8056809f1204a4b86bf0fc9010e1a581910109009e69d8084801743cc42881b68013600461840058832042a001c003000a194407580910d6a1af43428b0306e200242ad8595009d002600280910006194435a86850d7a2c0c9338637001203ac03780510016138c52d852318fd002e00180050122194435a86850d7a2c0c933802711260dc41798657236a18dc004806f016a010c005830103820d2c13b80730131014601380050122000c32886b50d0a1af4581926711260dc41798657236a18dc004806f00a202d4021800b02fa0c040e0871f0696054c13b809480a3001400186510d7a01bc01380910d6a1a1458192671126110417986370fb614940a9833d256a03d483184d101da01444c783b7255642e2039c71f0a5a0184716807280c3149429683c48087002c7878fd480171cf43a083711fa9001601380030c6e37ca001c06f004e000c002800b0e120dcc1ba950106da0c2475e9535069202c42bd807b0a9206ea005c00300de002c43182648017000c0378e52800b000c3288687000a1b5438481d8800b001432886870122000c03780610396002c35890ed0d320aba002c6510d0e03ac001806f004e15743ed80b509920014933938b0e9d001605a88930009000e03780270006499c1b880431a8a00040498d6d033e1f6c0c4967f06021b5c184834b0e7e09dc32b852d0133054c04ac0d3000e033431880a30a05024e0218003004e024cb3f802706e2351400580010a4226ba049c02700060dc402180eb016a1d042ca85648087000c1b880c501ae032c02186b30d62072c3a186d705da19ac1a7404380060dc406b893100860efc73f4043804e24c40784003804e000c8b68863004e148c0494003804e025424b809d01320a34328800901d6029cb6986b701be041407d81010cae4ebc86c8277045a030400181531a46001a001c22d017601bca2e935301c6009c39486a3033e257ca398d9d217a010c27f80c30efe3c6c0018fdc8187073c17740c181d6194401396d301f6436411693af04ee26ec35b8657020a002408480bba8c2348ca3440a780de3d24940901300261d0a04ec9310ebe041c83a4099804e37ca03dc19921e2048c03d4095804e495c6f98091a4ae0024014407b8bc20392039c8fb02fa296a037c67f00e62adc945802700de495c6f9406f80de4f5c03d406f80e6458c33f86bb00de04841b6833c80df465c037407380e6)))) (q (q (ReplayFast.packedGroup 6 0x1240de88951ef9012678e819b112a05fc08b8f7c802f0274012800500360064024804d0476286c0758ccf0016006406f82f30096220478996db002e06c40da817e8097012c01c404d813a001400d80190092290a025c06d07e50126132826301b645b4018921d0105006e25190b7009a008483140058122027401280bb00da05cc0bc801b00320f141128005216e000c0708049011200741f98005216e000c02581bf012e07fc0c481c724ba014c59380f715ca03cc856804f2149014e39280050032080c35c8c310225012685b80e10092066c06380c901fe4fcc0b6826507ea407c07b906315ca019c0ff80f300a6409a00dc01b018e040413290b720c60136026808500f658843ff8d4a810b2a5c6ad824b18a90136070803d137e2a5a00dc04b037e0624044801b04c61ddc02581bf009a3ea403d8a96809b472417b8f830d9e02b2012c091004a0064a3f809d004a03bc05d801900ea01340b98085216e1aac667892b04c9021605d962128d9013604e80bb009a42dcb108224809b027401280bb00323194026817e804b027403a80bb00da03f4077808b011a51941128025010a51a401d84dd103243cc41197d72b4615c40478b9a804b306c5f78c1304961be4012933f11e20532045cb791706022c5c040fd817601d409480fd01de040e831810316f22e0401d810b214e489c5214103849653ba07ec09d04ca098c06390d10036517a07bd095009e425a04fd1d1164d01ee03d809e81eb29140709621149d03ce2b488cc81e3010c86540b7816e3f32077d3811505014656080511575018601d820919390006030800081db20dc000405f80be0002073c3210001006600c800081cb160c00040e38286000206fc18500010376849800081af101400040d5a6620002069c8fb0001033e2a28000819b0d6400040cb8a860002062c6ff000102ce19d8000815b071c05980ad0551030e00090b70676008e00085190002028c011809b2d3a030c5b98b930ae20f7425885ab0cae20f4413974f09e60f4418a88550b8617f466e8b9a81870004b4e80a30046026c1ad8b7b0ae20f7425885ab0cae20ec41e881b104e135cba783d10176009401d8b83299e2e0205dc52d0001024e049835b173e2e6c72a8b988047430c85b816b0002028c05b80bb0186008c85b833b06ae2de405286f50ada5122011c00103d21ca41a1818106ae169c85b8507067630e41bb80a5056e0b6c2b6802311b23f2c7f4906d20fa2dcc0a383510426052c3c440c386ae030c05140bb86ae028c05d80c38a0e000406083530a322882060c0010a322e4a05dc00103360d5c05185a70e5242dc19d8c39017615b40118fe9202e141c8e040bb80164b1205cc919172102de0ba90b6816b02941a540afa5522a0a055c62b03f902a646c80a4814f24fc46781f1164d028e112809d8a56000204dcb9106b62de204cc56922910256b53800080c701b403184a3181230945d1800115360254175809902f60cec81a909123a22c9c1bd90c281332a6c04a82eb06a642d484182f717de28c45e68bdf0ad2082400597e7074101b628c800080c72a6c6048095094605b403682fd0132012c0bc817302d205f43bb80891f0240947e08fdf2106018c824801b252a09a4189825f20c502660b6806d05fa302404a84a31e722a6c848826d04de0004b53906f0a7a415204ad6211a49024e5c08b871caa2e0a048c5250001023e012974e811b4d0c000408b80761ff2035c5670ada002c03540858de21bcc5f3408387e200e203ec15918b5011601d930c80830104796804f1e65010e86a80451e71010602080432191005e00b81e480f7588401e8abc8027004c8574077abc6193408a82851b5e5cd43c2834b0d9e04c4141402d84ca098c06b802d02b901d69eb800080e73f9c0218fea80e341bc021906a802f35f4022801680df0004b6384a280db035c8a8402383e2008a02dd1230fee01460128050801f1744047800f1009015e02d8d7d0086005e85690090a6642a2009c0571e4d00460099645002d001e14297351d3211b41a5864d013601bc0038011015e00740364007850a5cd474c846d0c9a001c88491d280df0a141a3831106963a6406280a92ef2003e0078fbe80d7029400b4047ac4221ea000c0010115009e20f8027008e10da02dc05b216101a681a903300863c2a031cf8121060a64824405ba16a14cc8054057808642da028c40301c5013e1fd80e2809311ec071404587fa038a021c3ff01c5010620080e2806f01d4071403580ee038a012c3d901c5008e29885a0802f154401b40138aaa00da008c195006d003e2168036801b065c01b400b8aba00da004ce930ae9001e921868a800300240a98001000618bc031800b000e00341128483001e00dc20f80110a1a575c034401180c6054c01b841f009202e4077400f8002003cb138084801f0044034800d044a002c00380630002000c317800f009202e478a400f8002003c0098657001202142608705295234643e396452a52020c09382210085004e00080030c5e018c00682250012054c00580070b8e525c071801127a22184407885f0a4602e2008c001001e1c14031800902a601f420e841f006e016c1a98025074a52a42ae86c10dba02cc152828102aa04d4922400f8002000c3178063001a0894241800902a6002c00385c701a6) (q (ReplayFast.packedGroup 6 0x197c60b8cbd0db2174c013800b0021008e0488007003a2e7c04a8b87013a08941ad8bdb179201fc03240218946008a003c091003a02540188007004a054c32d8021229a02044378b79108e5f8c5bb4021800e00940a98031012a010c010946926c236d432e94ee8043010c00e8007004a054c32d803105d6025401c8db52f4a197c01088670db6089402980572cc207fcaec8bc480730074003802502a6196c01882eb012a093c5c04025800e0a5c018803d01220bac00e809500024e3417b835b21124fcc61c809d2a8a4e4425484830185001e01c85e3000e0bdc012400781222e4401c801d007e2e3c1d6800704ee25d40a9400781222e4401c801d000e00fc5c783ad008a0d5c04e806d17261bcc03f8e23199501160488b91075a02d41a584b3030247bc0a9403f812a0004326828500ce1e14169909e807b1e1404a8001013e01da003c09100722e4400e80950002550c01e94611b5e1e1404f8006807b370c05d803c8073010c01c8031003a025464e91f31b6a5e946508c9f007e30aa021d655295647cc04e80b0807300e4018801d012a02745ff8c3323e636d4bd28ccb199200fe36d8138807302445c8801d0b4e120c01c80bb00c20f1475b403981222e44a19839d25ce0302018d605003a02540578a81007202740188224807301d40168a9280631bd43f28483150d00b632b865b1f7100ae5c1835b173500968278f251611007604880010176027403140158122026c5ef400f812201f2000c0bb00da00040078015012202741129621005600745448a91004a2a2a015c09117262e445cc80258ad200ec8a4401d813a0894175801d17ca15a4023401d8122588402386ad0ad221bc0228bce802b02440008015001e02741128bdb181e15a401d815f229100560368bea801f0244051800f000201b404e815f17b62fac04c809d0946003c027806d073a082401289b301a600b41f78031003a01ea007c001013a003c01c84a3044a0244024804f009601b404e80952c4202dc7f58f39206a0434074802b1e72025406980d7008601c48a4856b0ad200541248be68073003c000806d013a00e45c98aa90ad258848a48209154500e6048809d0002003c024804f00da025425180872c0a194c06e80d300d2010c8d3881f10361fec3aa883b00a22a3c1bf80ce801f02445448091172201b4175805b01a6003c02f806f01222e4404e8bd32c420d4c024804f009a012c03480391f9a42440fc810d01da03e41a8803f1f39017e04e864b07d1016e048809d00da0254015c0dd01ca0fa2007c091151202545bc946301a6035c5eb84d51c850006024804d0056003c0ff8073013a128c024804f00d200040af81a9016d0006048809d0946013c012839d24e20254000806d01ea518407794ab28fe550c329805f08824354837805b29de17fc16a890126c1016e5c9805b1475003e048804f013a128c0158025226249c400091f300ba003c11c402b8092013403680d3005a4a741f781ff006200ac00e807900f758e402f823880f30274251804900e601e4a34803b02be02dc0d4902c80f3027425180f528d200ec865407381225192032c00517d5006e03d865700e6027407180bb000a024403c808306b608940328bcf0076095c00d40658a0e11dc03286b481072e4c5c8803b09624f3c0a94079813a001403d865717320d6c1128be50a0e0d4423b93d5162d01ce042807b00ea195c041872929de00a4075807300f249bc0058b9b06b6054c5e282250a2a2f5a042c0752b05020e328958280f72e0403d80751706038c048806d02a62dec5bc8d0316ed01ee32b8b870cb601ec03a8b8280f7054c484938c80eb025405d80910bf6020c010801900ea2de41e286570bf601b403d8019010a00ec5c04085a19217fc8334083812a01d43308b8680f73eac17283f480eb01d43308b9f0cce054c32b80191732192447783130bf61ca4541814f00f601cc584407b80320c4c2fd828d046216b203ac3510cce198432b835b06261ca40a9829700ea01ec3268297124e5cd414292c7017e1b6c74a868d05a2434a03dc019005201ca03ad513003219240a2807924de59549c8800b044a2c3c1d6825680e71924b9a92c7050a019c61c86d90db61b4c93d81da80cf1e14b9a92c7050a2c9c36d8988807f00fc49b80a0800b38b4002405782e20012029c1770009013e0be8004809b05d4002404b82d60012024c17b0009009620d802480830a141a5401380262e3a01cc0731dfd00b6349846f01950026a30800529560a1432680b301ce2424004947f0cae154c17089e4804b0104078401389062e7a002c0d5017600940098075000a01b4016935502ca05840b48091003200e40df81028073290cbe98cce804b004c03a800500da00b49aa816502c205a404e8091004a006400180ef037e012c92e804900721ac423b89d9066e2bb401d8ace809700140b2816103fd012603680130006027492e800526aa05940b0816900ea009400c81bf007203ec70796d28073012401c40258a020092024c83f00ad004e03680050176027400984ab02ba047c04693552651004e00280bb00ea00940098169000900961f983f5005e03640ae4011814a004200dd5bf06a603ac0058a20802f002c075400580ea02ec0028025013a006c00b96050032066c14686511cfa03ac1e289ef1e3a) (ReplayFast.packedGroup 5 0x2445c18b790b8a00ec2b785e5002e213441091a6801702442f1801b017600240ac938d122e560a004c0bb013a039c6f98651001208b402780950092000400591f70b7a24fa005c001012a013c004822d0092002c006837b0006089406282f100221b740d081a70d62029c4ad4011800202540278009045a0124005800d06f6000c0368225018a00444ad8c39014e052446a401185e2000c1108c8a801b000c02480c5204204ac1788221034e1b74645400b84de0dfc7854009844a039c0a98001278221346f988410ca20024170837f25ae1af2004c09101ce054c2f18df300524f0442787bb00020d4c026804b00da002406280bd04ea090c01b80350016499450d92272b8e267402a81591fc63f1c7c6810d246d002e001809501ce37cc02782250092000480d904506f60bc44ad83772cfe029a004c35100030024001800080132e8c0048b9900162e6c04a80070122038c05d806d0105002e0488b9915062e4403a809516e639cc42988471c8e2e3a004c019000f028c0488011000e08b400e8095002a52ac07794650ade1bd4004801f29de00b4397889b108e002ca348e272a85002e00580068013024404a80150ade52ac2d38007003a0d5c1ad95e3001208dc00680211f6100260488015002251a404a856f003a0d6ca328007045a550c00983ad29920024049400d812200541ab95e3012a15bc00e835b2956169c0088007001a008601785d3002647ac010400d812252ac11b81812bc651949058fef001a0a142b693a528c220cc450964a802b02442d38007003a025400a823b2c0e459c9d9938d1be6303402e921501560d5c011401faed2122c5b94015803a004404a8001004e02bc00a801f030202949d2856d106220cc3aa88a1298a00ac016872d0dea45345b9401f804e0d5c000801f0b4e0044003801d012a00941a58349008200bc50d85d304421b7436b905123d601ac015815f2f11009e0488001003a00440038095004e2dcc5408b792ed22e0c0168031004a002c50d4031830202949d2856d106622843994027812200042d38011000e007437a8027004a008c54480b9005a02045c84025a23e0092013c001003e0044003801d005e286c2e99697001647ac65e815f0fc90096012805900aa01240df4025803e02540198fd3025e33a405f93f318723e3a008c095013a08940088064804706040544011812202545c3801d173e0d6c5ed9513002201fc5e44011812a2e1c6078a97000e007404a800b173e305c489835b00ea4e0c617889d0d8e38ea005c091046e194c04a93f5019a0e2405d83c6800f0244011800728fe544c01e801d181e054c5e48db52f4a))) (q (ReplayFast.packedGroup 2 0x2f540028be5001e362a000c0070122000c004800118362f7c0058e471799002e0488003000202ec0058bdf0076213441091a7002e51e2005c0030002002404a81e680030254048800b0bc6006c00080bb00120034a83889b113a211c40d88491ce62f5c01d940702a602445eb8001234e0d4c0688a28801b) (q (ReplayFast.packedGroup 1 0x3bc0488001151202ec112800315360064548803b002e15b48a480e1150d000605d8007000200640018c13012a027400d82250122000400380031826) (ReplayFast.packedGroup 0 0xe000400180ef000200640ab8a9080070004b028001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37057 : (runProg 6 (evenMask 217) (s37057,get4 s37057 0) p37057).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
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
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h52 h64 h76 h84 h90 h93 h96 h102 h108 h116 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s37057 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3663,Z7338,(R u1 Z4 1)⟩,⟨Z788,Z4711,Z788,Z788⟩,⟨Z1831,(R (R Z5398 u26 26) u90 90),Z1831,Z1831⟩,⟨(R Z2634 u52 52),Z5954,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R Z166 u12 12),Z3854,(R Z7691 u28 28),(R Z166 u12 12)⟩,⟨(R u93 Z1054 93),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2042,(R (R Z5587 u96 96) u102 102),Z2042,Z2042⟩,⟨Z2857,Z6326,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4276 u26 26) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,(R Z5190 u84 84),Z1235,Z1235⟩,⟨(R u108 Z2224 108),Z5679,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u121 Z3047 121),Z6764,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z599,(R Z4458 u96 96),Z599,Z599⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5321 u26 26) u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2429,Z5782,Z2429,Z2429⟩,⟨Z3415,(R Z6996 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3713,(R (R Z7442 u52 52) u116 116),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R (R Z4943 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,(R (R Z5414 u26 26) u90 90),Z1893,Z1893⟩,⟨Z2719,(R (R Z6022 u52 52) u116 116),Z2719,Z2719⟩⟩,⟨⟨Z268,Z3885,(R Z7742 u28 28),Z268⟩,⟨Z1105,(R Z5100 u84 84),Z1105,Z1105⟩,⟨Z2076,(R (R Z5604 u96 96) u102 102),Z2076,Z2076⟩,⟨Z2877,Z6418,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4299 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1369,(R (R Z5207 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u108 Z2282 108),Z5704,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u126 Z3204 126),(R Z6842 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u30 Z655 30),(R Z4523 u102 102),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1715,(R (R (R Z5350 u26 26) u90 90) u96 96),Z1715,Z1715⟩,⟨Z2451,Z5799,Z2451,Z2451⟩,⟨Z3471,(R (R Z7034 u52 52) u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R (R Z7510 u52 52) u116 116),(R u1 Z41 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4992,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5449,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2767 u125 125),Z6114,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4127 u26 26) u84 84) u90 90),Z7788,(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R (R Z5143 u84 84) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),(R Z5626 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2940 57),Z6570,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z509,(R Z4327 u102 102),Z509,Z509⟩,⟨(R u93 Z1485 93),Z5250,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2325,(R Z5724 u102 102),Z2325,Z2325⟩,⟨(R (R Z3260 u125 125) u128 128),Z6888,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z701 u94 94),Z4572,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1754,(R (R (R Z5366 u26 26) u90 90) u102 102),Z1754,Z1754⟩,⟨(R Z2504 u128 128),Z5821,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3521,(R Z7132 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z88,Z3808,(R Z7589 u28 28),Z88⟩,⟨(R Z966 u84 84),Z5034,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2007 71),Z5478,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2830,(R (R Z6226 u52 52) u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z335 7),Z4240,(R (R Z7848 u52 52) u116 116),(R u7 Z335 7)⟩,⟨Z1182,(R Z5170 u84 84),Z1182,Z1182⟩,⟨Z2171,(R Z5655 u102 102),Z2171,Z2171⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6702 u52 52) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z4424 u96 96),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1572,Z5289,Z1572,Z1572⟩,⟨(R u126 Z2390 126),(R Z5749 u102 102),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3355,Z6939,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z736 71),Z4627,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1791,(R (R Z5382 u26 26) u90 90),Z1791,Z1791⟩,⟨Z2556,Z5849,Z2556,Z2556⟩,⟨Z3619,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3672,(R Z7355 u28 28),(R u1 Z12 1)⟩,⟨(R u76 Z802 76),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u108 Z1846 108),(R (R Z5402 u26 26) u90 90),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2652,Z5970,Z2652,Z2652⟩⟩,⟨⟨(R Z190 u84 84),Z3861,(R (R Z7703 u52 52) u116 116),(R Z190 u84 84)⟩,⟨(R u93 Z1067 93),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2047,(R Z5591 u96 96),Z2047,Z2047⟩,⟨Z2862,Z6346,Z2862,Z2862⟩⟩,⟨⟨Z386,(R (R Z4282 u26 26) u90 90),Z386,Z386⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z5195 u26 26) u90 90) u96 96),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u108 Z2270 108),Z5685,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3057 121),Z6786,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4470 u102 102),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1689 65),(R (R Z5325 u26 26) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2435,Z5787,Z2435,Z2435⟩,⟨Z3424,Z7004,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3722,(R (R (R Z7451 u28 28) u52 52) u116 116),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R (R Z4947 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1909,(R Z5431 u96 96),Z1909,Z1909⟩,⟨(R (R Z2743 u54 54) u61 61),Z6038,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z285,(R Z3931 u102 102),(R Z7748 u28 28),Z285⟩,⟨Z1118,(R (R Z5120 u84 84) u96 96),Z1118,Z1118⟩,⟨(R Z2080 u102 102),(R Z5608 u96 96),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6462,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4305 u26 26) u90 90),Z440,Z440⟩,⟨Z1375,Z5214,Z1375,Z1375⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z5709 u102 102),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3211,Z6849,Z3211,Z3211⟩⟩,⟨⟨(R u30 Z664 30),(R Z4531 u102 102),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1724,(R (R Z5354 u26 26) u90 90),Z1724,Z1724⟩,⟨Z2463,Z5808,Z2463,Z2463⟩,⟨Z3498,Z7055,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3778,(R Z7526 u28 28),(R u1 Z45 1)⟩,⟨Z924,Z5000,Z924,Z924⟩,⟨(R (R Z1950 u46 46) u54 54),Z5453,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2800 126),Z6138,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4145 u84 84) u102 102),(R (R Z7801 u52 52) u116 116),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R (R Z5147 u84 84) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),(R Z5633 u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6618,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z518 u12 12),Z4338,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5259 u102 102),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2334,(R Z5731 u102 102),Z2334,Z2334⟩,⟨Z3318,(R Z6907 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z705,Z4585,Z705,Z705⟩,⟨(R Z1761 u102 102),(R (R (R Z5370 u26 26) u90 90) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z2515 57),Z5827,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3545,(R (R Z7156 u52 52) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3824,Z7615,(R u7 (R u1 Z101 1) 7)⟩,⟨Z971,Z5040,Z971,Z971⟩,⟨(R u71 Z2016 71),Z5483,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2837,Z6242,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4261 u26 26) u90 90) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1197,(R Z5175 u84 84),Z1197,Z1197⟩,⟨Z2189,(R Z5659 u102 102),Z2189,Z2189⟩,⟨(R u57 Z3019 57),Z6716,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z4431 u96 96),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u93 Z1590 93),Z5300,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2402,Z5757,Z2402,Z2402⟩,⟨Z3373,(R (R Z6957 u52 52) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z745 71),Z4644,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1799,(R (R Z5386 u26 26) u90 90),Z1799,Z1799⟩,⟨(R (R Z2585 u54 54) u58 58),Z5855,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3639,Z7284,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3689,Z7365,(R u1 Z17 1)⟩,⟨(R u1 Z817 1),(R Z4919 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 Z1853 108),(R (R Z5406 u26 26) u90 90),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2658,Z5986,Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3866,(R (R Z7725 u52 52) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R (R (R Z5082 u26 26) u84 84) u90 90),Z1079,Z1079⟩,⟨Z2053,(R Z5596 u96 96),Z2053,Z2053⟩,⟨Z2866,Z6370,Z2866,Z2866⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4287 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5199 u26 26) u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u108 Z2274 108),Z5691,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3069,Z6807,Z3069,Z3069⟩⟩,⟨⟨(R u93 Z635 93),Z4486,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1698 65),(R (R (R Z5342 u26 26) u90 90) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2440,Z5791,Z2440,Z2440⟩,⟨Z3430,(R (R Z7020 u52 52) u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3738,Z7471,(R u65 Z33 65)⟩,⟨Z877,(R (R Z4951 u26 26) u90 90),Z877,Z877⟩,⟨(R Z1920 u102 102),(R Z5435 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2748,Z6058,Z2748,Z2748⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4059 u26 26) u90 90),(R Z7754 u28 28),(R Z296 u102 102)⟩,⟨(R Z1126 u94 94),(R (R Z5127 u84 84) u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2086 57),(R Z5612 u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2914,(R (R Z6526 u52 52) u116 116),Z2914,Z2914⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4310 u26 26) u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1386,(R Z5238 u96 96),Z1386,Z1386⟩,⟨Z2295,(R Z5714 u102 102),Z2295,Z2295⟩,⟨(R (R Z3234 u61 61) u64 64),Z6866,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z682,(R Z4543 u102 102),Z682,Z682⟩,⟨Z1732,(R (R Z5358 u26 26) u90 90),Z1732,Z1732⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5812,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3506,Z7075,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3784,Z7549,(R u65 Z65 65)⟩,⟨Z938,(R Z5010 u102 102),Z938,Z938⟩,⟨(R u7 Z1986 7),(R Z5457 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2813 126),Z6178,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4162 u84 84),Z7820,(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),(R Z5153 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2131,(R Z5637 u96 96),Z2131,Z2131⟩,⟨(R u121 Z2953 121),(R (R Z6646 u52 52) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z523 76),Z4350,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5265 u102 102),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2344 u125 125),(R Z5737 u102 102),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3324,Z6920,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z714 7),Z4599,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1765,(R (R Z5374 u26 26) u90 90),Z1765,Z1765⟩,⟨(R u121 Z2538 121),Z5836,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3572,Z7175,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3828,(R (R Z7630 u52 52) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),Z5056,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2022 71),Z5488,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2848,(R (R Z6286 u52 52) u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4266 u26 26) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1212,(R Z5182 u84 84),Z1212,Z1212⟩,⟨(R Z2210 u44 44),Z5667,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u57 Z3029 57),Z6733,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4439 u96 96),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u93 Z1595 93),Z5310,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2407,Z5766,Z2407,Z2407⟩,⟨Z3382,(R Z6972 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z751 71),Z4659,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1814,(R (R Z5390 u26 26) u90 90),Z1814,Z1814⟩,⟨(R Z2607 u116 116),Z5861,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3647,Z7294,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R (R Z7390 u52 52) u116 116),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R (R (R Z4939 u26 26) u90 90) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 Z1862 108),(R (R Z5410 u26 26) u90 90),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2662 u116 116),Z6002,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3881,(R Z7735 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,(R (R (R Z5086 u26 26) u84 84) u90 90),Z1088,Z1088⟩,⟨Z2064,(R (R Z5600 u96 96) u102 102),Z2064,Z2064⟩,⟨Z2873,Z6390,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4294 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R (R Z5203 u26 26) u90 90),Z1358,Z1358⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5696,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6822,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z647,Z4506,Z647,Z647⟩,⟨(R u65 Z1704 65),(R (R (R Z5346 u26 26) u90 90) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2446,Z5795,Z2446,Z2446⟩,⟨Z3446,Z7026,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R (R Z7488 u52 52) u116 116),(R u1 Z37 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4979 u96 96),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1925,(R Z5440 u96 96),Z1925,Z1925⟩,⟨Z2758,Z6082,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z306 7),Z4086,(R (R (R Z7766 u28 28) u52 52) u116 116),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),(R (R Z5138 u84 84) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2097 57),(R Z5618 u96 96),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2928 u128 128),(R Z6546 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4319 u96 96),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1393,(R Z5245 u96 96),Z1393,Z1393⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5719 u102 102),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3256,(R (R Z6876 u52 52) u116 116),Z3256,Z3256⟩⟩,⟨⟨Z689,Z4554,Z689,Z689⟩,⟨Z1741,(R (R Z5362 u26 26) u90 90),Z1741,Z1741⟩,⟨Z2489,Z5817,Z2489,Z2489⟩,⟨Z3512,Z7104,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3801,(R (R Z7566 u52 52) u116 116),(R u65 Z69 65)⟩,⟨Z954,Z5016,Z954,Z954⟩,⟨(R u7 Z1993 7),Z5465,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2826,Z6198,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4189 u26 26) u90 90),Z7834,(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),(R Z5163 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5642 u96 96),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z2961 121),Z6670,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z531,Z4366,Z531,Z531⟩,⟨Z1558,Z5277,Z1558,Z1558⟩,⟨(R u126 Z2377 126),(R Z5742 u102 102),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3341,Z6927,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z722 7),Z4610,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1773,(R (R Z5378 u26 26) u90 90),Z1773,Z1773⟩,⟨(R u121 Z2547 121),Z5844,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3611,Z7216,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3833,(R (R Z7671 u52 52) u116 116),(R Z162 u12 12)⟩,⟨(R Z1044 u29 29),(R Z5067 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2033,Z5498,Z2033,Z2033⟩,⟨Z2853,(R Z6310 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4271 u26 26) u90 90) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1231 u84 84),(R Z5186 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u108 Z2217 108),Z5673,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u57 Z3033 57),(R (R Z6746 u52 52) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z4445 u96 96),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u30 Z1608 30),(R (R Z5317 u26 26) u90 90),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2413,Z5778,Z2413,Z2413⟩,⟨Z3388,Z6987,Z3388,Z3388⟩⟩,⟨⟨Z778,Z4679,Z778,Z778⟩,⟨Z1818,(R (R Z5394 u26 26) u90 90),Z1818,Z1818⟩,⟨(R Z2612 u116 116),Z5868,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3654,Z7314,Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,Z7340,(R u1 Z5 1)⟩,⟨(R u76 Z795 76),Z4716,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5399 u26 26) u90 90),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2635 u52 52),Z5958,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u76 Z178 76),Z3858,(R Z7692 u28 28),(R u76 Z178 76)⟩,⟨Z1056,(R (R (R (R Z5075 u26 26) u84 84) u90 90) u96 96),Z1056,Z1056⟩,⟨Z2044,(R Z5588 u96 96),Z2044,Z2044⟩,⟨Z2858,Z6330,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4278 u26 26) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1250 57),(R Z5191 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2228,Z5680,Z2228,Z2228⟩,⟨(R u121 Z3048 121),(R Z6769 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4459 u96 96),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u1 Z1663 1),(R (R Z5322 u26 26) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2430,Z5783,Z2430,Z2430⟩,⟨Z3417,(R Z6998 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3716,(R Z7447 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R (R Z4944 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1894,(R (R Z5415 u26 26) u90 90),Z1894,Z1894⟩,⟨Z2735,Z6026,Z2735,Z2735⟩⟩,⟨⟨Z269,Z3899,(R Z7743 u28 28),Z269⟩,⟨Z1108,(R (R (R Z5116 u84 84) u96 96) u102 102),Z1108,Z1108⟩,⟨(R Z2077 u102 102),(R (R Z5605 u96 96) u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z2878,Z6422,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4300 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1372,Z5210,Z1372,Z1372⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5705,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R u126 Z3205 126),(R Z6843 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z657,(R Z4526 u102 102),Z657,Z657⟩,⟨Z1718,(R (R (R Z5351 u26 26) u90 90) u96 96),Z1718,Z1718⟩,⟨Z2452,Z5800,Z2452,Z2452⟩,⟨Z3472,(R (R Z7036 u52 52) u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,Z7516,(R u1 Z42 1)⟩,⟨Z917,Z4993,Z917,Z917⟩,⟨(R Z1947 u54 54),Z5450,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R Z2769 u125 125),Z6118,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4128 u26 26) u84 84) u90 90),(R (R Z7789 u52 52) u116 116),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),(R (R Z5144 u84 84) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),(R Z5629 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2941 57),Z6582,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4330,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u93 Z1487 93),Z5251,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2326,(R Z5725 u102 102),Z2326,Z2326⟩,⟨(R (R Z3261 u125 125) u128 128),Z6894,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z702 u94 94),Z4575,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1758,(R (R (R Z5367 u26 26) u90 90) u102 102),Z1758,Z1758⟩,⟨Z2507,Z5822,Z2507,Z2507⟩,⟨Z3524,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3809,(R (R (R Z7595 u28 28) u52 52) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z967 u84 84),Z5035,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2010 71),Z5479,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2833,Z6230,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z336 7),Z4248,(R (R Z7852 u52 52) u116 116),(R u7 Z336 7)⟩,⟨Z1189,(R Z5172 u84 84),Z1189,Z1189⟩,⟨(R u108 Z2173 108),(R Z5656 u102 102),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6710 u52 52) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4425 u96 96) u102 102),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1574 u29 29),Z5292,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u126 Z2393 126),(R Z5751 u102 102),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3357,Z6940,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z739 71),Z4635,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1793,(R (R Z5383 u26 26) u90 90),Z1793,Z1793⟩,⟨Z2560,Z5851,Z2560,Z2560⟩,⟨Z3620,(R (R Z7270 u52 52) u116 116),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3674,(R Z7357 u28 28),(R u1 Z13 1)⟩,⟨(R Z808 u96 96),(R (R Z4910 u84 84) u102 102),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1848,(R (R Z5403 u26 26) u90 90),Z1848,Z1848⟩,⟨Z2655,Z5974,Z2655,Z2655⟩⟩,⟨⟨Z194,Z3862,(R (R Z7710 u52 52) u116 116),Z194⟩,⟨Z1072,(R (R (R Z5079 u26 26) u84 84) u90 90),Z1072,Z1072⟩,⟨Z2048,(R Z5592 u96 96),Z2048,Z2048⟩,⟨Z2863,Z6350,Z2863,Z2863⟩⟩,⟨⟨Z387,(R (R Z4283 u26 26) u90 90),Z387,Z387⟩,⟨(R u121 Z1276 121),(R (R Z5196 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2271 108),Z5686,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3058 121),(R (R Z6791 u52 52) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z629,Z4474,Z629,Z629⟩,⟨(R u65 Z1692 65),(R (R Z5326 u26 26) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2437,Z5788,Z2437,Z2437⟩,⟨Z3425,(R (R Z7007 u52 52) u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R (R Z7459 u52 52) u116 116),(R u65 Z30 65)⟩,⟨Z859,(R (R Z4948 u26 26) u90 90),Z859,Z859⟩,⟨Z1911,(R (R Z5432 u96 96) u102 102),Z1911,Z1911⟩,⟨(R (R Z2744 u54 54) u61 61),Z6042,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z287,Z3963,(R Z7749 u28 28),Z287⟩,⟨Z1121,(R (R Z5122 u84 84) u96 96),Z1121,Z1121⟩,⟨Z2081,(R Z5609 u96 96),Z2081,Z2081⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z6486 u52 52) u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4306 u26 26) u90 90),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1376,Z5215,Z1376,Z1376⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z5711 u102 102),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3231,(R (R Z6854 u52 52) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u30 Z666 30),(R Z4534 u102 102),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1726,(R (R Z5355 u26 26) u90 90),Z1726,Z1726⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5809,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3501,Z7061,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3780,(R (R (R Z7529 u28 28) u52 52) u116 116),(R u65 Z62 65)⟩,⟨Z926,Z5001,Z926,Z926⟩,⟨Z1977,(R Z5454 u102 102),Z1977,Z1977⟩,⟨(R u126 Z2803 126),Z6146,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4146 u84 84) u102 102),(R (R Z7810 u52 52) u116 116),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),(R Z5148 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2125 121),(R Z5634 u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2949 121),(R (R Z6622 u52 52) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z519,Z4340,Z519,Z519⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5260 u102 102),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2336,(R Z5733 u102 102),Z2336,Z2336⟩,⟨Z3319,(R (R Z6915 u52 52) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z707 7),Z4587,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1762,(R (R (R Z5371 u26 26) u90 90) u102 102),Z1762,Z1762⟩,⟨(R u57 Z2516 57),Z5830,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3547,Z7164,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3825,(R (R Z7616 u52 52) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,Z5041,Z973,Z973⟩,⟨(R u71 Z2018 71),Z5484,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2838,(R Z6254 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4262 u26 26) u90 90) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1200,(R Z5176 u84 84),Z1200,Z1200⟩,⟨Z2204,(R Z5661 u102 102),Z2204,Z2204⟩,⟨(R u57 Z3020 57),Z6726,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z4432 u96 96),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u93 Z1591 93),Z5302,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2403,Z5758,Z2403,Z2403⟩,⟨Z3375,Z6964,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z746 71),Z4647,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1802,(R (R Z5387 u26 26) u90 90),Z1802,Z1802⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5856,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3641,(R (R Z7285 u52 52) u116 116),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R (R Z7381 u52 52) u116 116),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R (R Z4921 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 Z1855 108),(R (R Z5407 u26 26) u90 90),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2659,(R Z5990 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3868,(R (R Z7732 u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u30 Z1081 30),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2055,(R Z5597 u96 96),Z2055,Z2055⟩,⟨Z2868,Z6374,Z2868,Z2868⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4288 u26 26) u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1341,(R (R Z5200 u26 26) u90 90),Z1341,Z1341⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5692,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3071,Z6811,Z3071,Z3071⟩⟩,⟨⟨(R u93 Z637 93),Z4490,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u65 Z1700 65),(R (R (R Z5343 u26 26) u90 90) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2441,Z5792,Z2441,Z2441⟩,⟨Z3441,Z7022,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R (R Z7472 u52 52) u116 116),(R u65 Z34 65)⟩,⟨Z887,Z4957,Z887,Z887⟩,⟨(R Z1921 u102 102),(R Z5436 u96 96),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2749,(R Z6062 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4060 u26 26) u90 90),(R (R (R Z7757 u28 28) u52 52) u116 116),(R Z297 u102 102)⟩,⟨(R Z1127 u94 94),(R Z5128 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2089 57),(R Z5614 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2920,(R Z6534 u28 28),Z2920,Z2920⟩⟩,⟨⟨Z473,(R (R Z4311 u26 26) u90 90),Z473,Z473⟩,⟨Z1389,(R Z5240 u96 96),Z1389,Z1389⟩,⟨Z2310,(R Z5715 u102 102),Z2310,Z2310⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6867 u52 52) u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z683,(R Z4544 u102 102),Z683,Z683⟩,⟨Z1734,(R (R Z5359 u26 26) u90 90),Z1734,Z1734⟩,⟨(R u108 Z2481 108),Z5813,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3508,(R (R Z7080 u52 52) u116 116),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3786,(R (R Z7550 u52 52) u116 116),(R u65 Z66 65)⟩,⟨Z940,(R Z5011 u102 102),Z940,Z940⟩,⟨(R u7 Z1987 7),(R Z5459 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2816 126),Z6182,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4166 u84 84),(R (R Z7821 u52 52) u116 116),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),(R Z5157 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,(R Z5638 u96 96),Z2136,Z2136⟩,⟨(R u121 Z2955 121),Z6654,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z525 76),Z4355,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5267 u102 102),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2345 u125 125),(R Z5738 u102 102),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3326,Z6924,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z716 7),Z4602,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1767,(R (R Z5375 u26 26) u90 90),Z1767,Z1767⟩,⟨(R u121 Z2541 121),Z5837,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,(R Z7178 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3829,(R (R Z7632 u52 52) u116 116),Z141⟩,⟨(R (R Z995 u28 28) u52 52),(R (R (R Z5057 u26 26) u84 84) u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u71 Z2023 71),Z5491,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2849,Z6294,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4267 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1224,(R Z5183 u84 84),Z1224,Z1224⟩,⟨(R Z2212 u44 44),Z5670,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u57 Z3030 57),(R Z6738 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4440 u96 96),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1597,(R (R (R Z5314 u26 26) u90 90) u96 96),Z1597,Z1597⟩,⟨Z2408,Z5775,Z2408,Z2408⟩,⟨Z3384,Z6976,Z3384,Z3384⟩⟩,⟨⟨Z758,Z4662,Z758,Z758⟩,⟨Z1815,(R (R Z5391 u26 26) u90 90),Z1815,Z1815⟩,⟨(R Z2608 u116 116),Z5864,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3649,Z7295,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R (R Z7409 u52 52) u116 116),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R (R Z4940 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1867 u116 116),(R (R Z5411 u26 26) u90 90),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2663 u116 116),Z6006,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3882,(R Z7738 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u30 Z1093 30),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2073,(R (R Z5601 u96 96) u102 102),Z2073,Z2073⟩,⟨Z2874,(R (R Z6394 u52 52) u116 116),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4295 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1362 u28 28),(R (R Z5204 u26 26) u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 Z2279 108),Z5697,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z6837 u52 52) u116 116),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z652,Z4510,Z652,Z652⟩,⟨Z1706,(R (R (R Z5347 u26 26) u90 90) u96 96),Z1706,Z1706⟩,⟨Z2448,Z5796,Z2448,Z2448⟩,⟨Z3447,Z7028,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R Z7491 u28 28),(R u1 Z38 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4986 u96 96),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1928,(R Z5443 u102 102),Z1928,Z1928⟩,⟨Z2761,Z6090,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z309 7),Z4107,(R (R (R Z7768 u28 28) u52 52) u116 116),(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),(R (R Z5139 u84 84) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2099 57),(R Z5619 u96 96),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z6550 u28 28),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z484,Z4322,Z484,Z484⟩,⟨(R u76 Z1430 76),(R Z5247 u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5721 u102 102),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3257,(R (R Z6881 u52 52) u116 116),Z3257,Z3257⟩⟩,⟨⟨Z693,Z4562,Z693,Z693⟩,⟨Z1746,(R (R (R Z5363 u26 26) u90 90) u102 102),Z1746,Z1746⟩,⟨(R u108 Z2491 108),Z5818,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3515,(R (R Z7105 u52 52) u116 116),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3803,Z7580,(R u65 Z70 65)⟩,⟨Z958,Z5021,Z958,Z958⟩,⟨(R u7 Z1995 7),Z5471,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2827,Z6202,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4191 u26 26) u90 90),(R (R Z7840 u52 52) u116 116),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),(R Z5164 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5643 u96 96),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),Z6678,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z535,(R Z4421 u96 96),Z535,Z535⟩,⟨Z1560,Z5279,Z1560,Z1560⟩,⟨(R u126 Z2380 126),(R Z5744 u102 102),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3351,Z6929,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z723 7),Z4618,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1787,(R (R Z5379 u26 26) u90 90),Z1787,Z1787⟩,⟨(R u121 Z2548 121),Z5845,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3613,(R (R Z7225 u52 52) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3835,(R (R Z7676 u52 52) u116 116),(R Z163 u12 12)⟩,⟨Z1046,(R Z5068 u84 84),Z1046,Z1046⟩,⟨Z2035,Z5501,Z2035,Z2035⟩,⟨Z2854,Z6314,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4272 u26 26) u90 90) u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1232 u96 96),(R Z5187 u84 84),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u108 Z2220 108),Z5675,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u57 Z3034 57),(R Z6754 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z4448 u96 96),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u30 Z1609 30),(R (R Z5318 u26 26) u90 90),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2417,Z5779,Z2417,Z2417⟩,⟨Z3390,(R (R Z6990 u52 52) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R Z779 u12 12),Z4683,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1819,(R (R Z5395 u26 26) u90 90),Z1819,Z1819⟩,⟨Z2613,Z5869,Z2613,Z2613⟩,⟨Z3656,Z7321,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3668,Z7347,(R u1 Z6 1)⟩,⟨(R u76 Z797 76),Z4722,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5400 u26 26) u90 90),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2637 u52 52),Z5962,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u76 Z182 76),Z3859,(R Z7694 u28 28),(R u76 Z182 76)⟩,⟨(R u93 Z1058 93),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2045,(R Z5589 u96 96),Z2045,Z2045⟩,⟨Z2859,Z6338,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4279 u26 26) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1251 57),(R Z5192 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2241,Z5683,Z2241,Z2241⟩,⟨(R u121 Z3055 121),Z6772,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z621,(R Z4466 u96 96),Z621,Z621⟩,⟨(R u1 Z1666 1),(R (R Z5323 u26 26) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2431,Z5784,Z2431,Z2431⟩,⟨Z3418,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3718,(R Z7448 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R (R Z4945 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,(R (R Z5416 u26 26) u90 90),Z1897,Z1897⟩,⟨(R (R Z2740 u54 54) u61 61),Z6030,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z270,(R (R Z3911 u26 26) u90 90),(R Z7745 u28 28),Z270⟩,⟨Z1112,(R (R Z5118 u84 84) u96 96),Z1112,Z1112⟩,⟨(R Z2078 u102 102),(R (R Z5606 u96 96) u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z2888,Z6430,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4303 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1373,(R Z5211 u102 102),Z1373,Z1373⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5706,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u126 Z3207 126),(R Z6845 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u30 Z660 30),(R Z4527 u102 102),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1720,(R (R (R Z5352 u26 26) u90 90) u102 102),Z1720,Z1720⟩,⟨Z2453,Z5803,Z2453,Z2453⟩,⟨Z3491,(R (R Z7051 u52 52) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3775,(R (R Z7520 u52 52) u116 116),(R u1 Z43 1)⟩,⟨Z919,Z4995,Z919,Z919⟩,⟨(R (R Z1948 u46 46) u54 54),Z5451,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2770 u125 125),Z6122,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4138 u84 84) u96 96),(R (R Z7794 u52 52) u116 116),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R (R Z5145 u84 84) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),(R Z5630 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2945 57),(R (R Z6594 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4331,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u93 Z1490 93),Z5257,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2330,(R Z5729 u102 102),Z2330,Z2330⟩,⟨(R Z3263 u125 125),(R (R Z6899 u52 52) u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z703 u94 94),Z4576,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1759 u102 102),(R (R (R Z5368 u26 26) u90 90) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z2509 57),Z5824,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3530,(R (R Z7143 u52 52) u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3818,(R (R Z7603 u52 52) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z968 u84 84),Z5037,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2012 71),Z5480,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2834,Z6234,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z337 7),Z4252,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1193,(R Z5173 u84 84),Z1193,Z1193⟩,⟨(R u108 Z2177 108),(R Z5657 u102 102),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6713,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R (R Z4426 u96 96) u102 102),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R Z1577 u29 29),Z5295,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R Z2396 u102 102),(R Z5752 u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3359,(R (R Z6944 u52 52) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z740 71),Z4638,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1794,(R (R Z5384 u26 26) u90 90),Z1794,Z1794⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5852,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3633,Z7275,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,(R Z7359 u28 28),(R u1 Z15 1)⟩,⟨Z811,(R Z4914 u84 84),Z811,Z811⟩,⟨(R u108 Z1849 108),(R (R Z5404 u26 26) u90 90),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2656,Z5978,Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3863,Z7715,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R (R (R Z5080 u26 26) u84 84) u90 90),Z1076,Z1076⟩,⟨Z2050,(R Z5594 u96 96),Z2050,Z2050⟩,⟨Z2864,(R Z6362 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4284 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R (R (R Z5197 u26 26) u90 90) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5687,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u121 Z3059 121),(R Z6796 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u93 Z631 93),Z4478,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1694 65),(R (R (R Z5340 u26 26) u90 90) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2438,Z5789,Z2438,Z2438⟩,⟨Z3427,(R (R Z7014 u52 52) u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,Z7463,(R u65 Z31 65)⟩,⟨Z864,(R (R Z4949 u26 26) u90 90),Z864,Z864⟩,⟨Z1914,(R Z5433 u96 96),Z1914,Z1914⟩,⟨(R Z2745 u61 61),Z6046,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z290,(R (R Z4057 u26 26) u90 90),(R Z7751 u28 28),Z290⟩,⟨(R Z1123 u94 94),(R (R Z5123 u84 84) u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2082 u102 102),(R Z5610 u96 96),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6502,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4307 u26 26) u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1378,(R (R Z5236 u96 96) u102 102),Z1378,Z1378⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z5712 u102 102),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6861 u52 52) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u30 Z669 30),(R Z4539 u102 102),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1729,(R (R Z5356 u26 26) u90 90),Z1729,Z1729⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5810,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3503,Z7068,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3782,(R Z7530 u28 28),(R u65 Z63 65)⟩,⟨Z932,(R Z5005 u102 102),Z932,Z932⟩,⟨(R u7 Z1981 7),(R Z5455 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2807 126),Z6150,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4150 u84 84),(R (R Z7815 u52 52) u116 116),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R Z5151 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),(R Z5635 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2951 121),Z6626,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z520 76),Z4342,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5261 u102 102),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2339,(R Z5735 u102 102),Z2339,Z2339⟩,⟨Z3321,Z6918,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z710 7),Z4590,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1763 u102 102),(R (R (R Z5372 u26 26) u90 90) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z2518 57),Z5831,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,(R (R Z7165 u52 52) u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3826,Z7624,(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,Z5052,Z976,Z976⟩,⟨(R u71 Z2019 71),Z5486,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2842,Z6262,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4263 u26 26) u90 90) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1203,(R Z5178 u84 84),Z1203,Z1203⟩,⟨Z2207,(R Z5662 u102 102),Z2207,Z2207⟩,⟨(R u57 Z3021 57),(R (R Z6729 u52 52) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4434 u96 96),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u93 Z1592 93),Z5303,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2404,Z5759,Z2404,Z2404⟩,⟨Z3376,Z6966,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z748 71),Z4650,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1805,(R (R Z5388 u26 26) u90 90),Z1805,Z1805⟩,⟨Z2596,Z5857,Z2596,Z2596⟩,⟨Z3642,(R (R Z7290 u52 52) u116 116),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,Z7383,(R u65 Z19 65)⟩,⟨(R u1 Z825 1),Z4935,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1857,(R (R Z5408 u26 26) u90 90),Z1857,Z1857⟩,⟨(R Z2660 u116 116),Z5994,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3875,(R Z7733 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R (R (R Z5084 u26 26) u84 84) u90 90),Z1082,Z1082⟩,⟨Z2061,(R (R Z5598 u96 96) u102 102),Z2061,Z2061⟩,⟨Z2869,Z6378,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4291 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1353,(R (R Z5201 u26 26) u90 90),Z1353,Z1353⟩,⟨(R u108 Z2276 108),Z5693,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6815,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z641 93),Z4494,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1701 65),(R (R (R Z5344 u26 26) u90 90) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2443,Z5793,Z2443,Z2443⟩,⟨Z3443,Z7024,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z35,Z3754,(R (R Z7481 u52 52) u116 116),Z35⟩,⟨Z897,Z4958,Z897,Z897⟩,⟨(R Z1922 u102 102),(R Z5437 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2755,Z6070,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z302 7),Z4082,(R Z7760 u28 28),(R u7 Z302 7)⟩,⟨(R Z1128 u94 94),(R Z5132 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2093 57),(R Z5615 u96 96),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z6538 u28 28),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4317 u96 96),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1390,(R Z5242 u96 96),Z1390,Z1390⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5716 u102 102),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3254,Z6868,Z3254,Z3254⟩⟩,⟨⟨Z685,(R Z4548 u102 102),Z685,Z685⟩,⟨Z1735,(R (R Z5360 u26 26) u90 90),Z1735,Z1735⟩,⟨Z2482,Z5815,Z2482,Z2482⟩,⟨Z3509,Z7092,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3787,(R (R Z7559 u52 52) u116 116),(R u65 Z67 65)⟩,⟨Z942,Z5012,Z942,Z942⟩,⟨(R u7 Z1990 7),(R Z5461 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2821 u102 102),Z6186,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4170 u84 84),(R (R Z7825 u52 52) u116 116),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),(R Z5160 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2145,(R Z5639 u96 96),Z2145,Z2145⟩,⟨(R u121 Z2956 121),Z6662,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z526 76),Z4359,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5268,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2346 u125 125),(R Z5740 u102 102),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3335,Z6925,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z719 7),Z4606,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1768,(R (R Z5376 u26 26) u90 90),Z1768,Z1768⟩,⟨(R u121 Z2542 121),Z5838,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3577,Z7189,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z157,Z3830,(R (R Z7641 u52 52) u116 116),Z157⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5060 u84 84) u96 96),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2024,Z5492,Z2024,Z2024⟩,⟨Z2850,Z6298,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4268 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5184 u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2213 u44 44),Z5671,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u57 Z3031 57),Z6741,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z4442 u96 96),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1598,(R (R Z5315 u26 26) u90 90),Z1598,Z1598⟩,⟨Z2409,Z5776,Z2409,Z2409⟩,⟨Z3385,(R (R Z6980 u52 52) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z768,Z4663,Z768,Z768⟩,⟨Z1816,(R (R Z5392 u26 26) u90 90),Z1816,Z1816⟩,⟨(R Z2610 u116 116),Z5865,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3651,Z7300,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R (R Z7421 u52 52) u116 116),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R (R (R Z4941 u26 26) u90 90) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,(R (R Z5412 u26 26) u90 90),Z1871,Z1871⟩,⟨(R Z2664 u116 116),Z6010,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z247,Z3883,(R (R (R Z7739 u28 28) u52 52) u116 116),Z247⟩,⟨(R Z1099 u54 54),(R Z5093 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2074,(R (R Z5602 u96 96) u102 102),Z2074,Z2074⟩,⟨Z2875,Z6398,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4297 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),(R (R Z5205 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2280 108),Z5701,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u108 Z3107 108),(R Z6840 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z653,(R Z4514 u102 102),Z653,Z653⟩,⟨Z1712,(R (R (R Z5348 u26 26) u90 90) u96 96),Z1712,Z1712⟩,⟨Z2449,Z5797,Z2449,Z2449⟩,⟨Z3469,(R (R Z7029 u52 52) u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R (R Z7499 u52 52) u116 116),(R u1 Z39 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4989 u96 96),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1931,Z5446,Z1931,Z1931⟩,⟨Z2764,(R (R Z6094 u52 52) u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z314 7),Z4114,(R (R Z7774 u52 52) u116 116),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),(R (R Z5141 u84 84) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2102 57),(R Z5622 u96 96),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z6558 u28 28),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4325 u102 102),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5248,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R Z2321 u61 61),(R Z5722 u102 102),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z6883 u52 52) u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z696,Z4566,Z696,Z696⟩,⟨Z1752,(R (R (R Z5364 u26 26) u90 90) u102 102),Z1752,Z1752⟩,⟨(R u108 Z2493 108),Z5819,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3517,(R (R Z7126 u52 52) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3805,Z7581,(R u65 Z71 65)⟩,⟨Z961,Z5027,Z961,Z961⟩,⟨(R u7 Z1996 7),Z5473,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2828,Z6214,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z333 71),Z4215,(R (R Z7846 u52 52) u116 116),(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),(R Z5166 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5647 u96 96),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z2963 121),(R (R Z6682 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z545,(R Z4422 u96 96),Z545,Z545⟩,⟨Z1563,Z5283,Z1563,Z1563⟩,⟨(R u126 Z2384 126),(R Z5746 u102 102),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3352,Z6932,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z725 7),Z4619,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1788,(R (R Z5380 u26 26) u90 90),Z1788,Z1788⟩,⟨(R u121 Z2550 121),Z5846,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3615,(R (R Z7246 u52 52) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z164,Z3837,Z7679,Z164⟩,⟨(R Z1049 u29 29),(R Z5070 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2036,Z5506,Z2036,Z2036⟩,⟨Z2855,Z6318,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4274 u26 26) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5188 u84 84),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u108 Z2221 108),Z5676,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u121 Z3045 121),Z6757,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z4450 u96 96),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1614,(R (R Z5319 u26 26) u90 90),Z1614,Z1614⟩,⟨Z2423,Z5780,Z2423,Z2423⟩,⟨Z3412,(R Z6993 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R Z780 u12 12),Z4698,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1822,(R (R Z5396 u26 26) u90 90),Z1822,Z1822⟩,⟨Z2625,Z5871,Z2625,Z2625⟩,⟨Z3658,Z7326,Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3671,(R Z7354 u28 28),(R u1 Z7 1)⟩,⟨Z799,Z4727,Z799,Z799⟩,⟨Z1845,(R (R Z5401 u26 26) u90 90),Z1845,Z1845⟩,⟨Z2639,Z5966,Z2639,Z2639⟩⟩,⟨⟨(R u76 Z185 76),Z3860,(R (R (R Z7695 u28 28) u52 52) u116 116),(R u76 Z185 76)⟩,⟨(R u93 Z1064 93),(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2046,(R Z5590 u96 96),Z2046,Z2046⟩,⟨Z2860,(R (R Z6342 u52 52) u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4280 u26 26) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1256 u26 26) u29 29),(R (R Z5193 u26 26) u90 90),(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨(R u108 Z2269 108),Z5684,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3056 121),(R (R Z6777 u52 52) u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z626,(R Z4467 u96 96),Z626,Z626⟩,⟨(R u1 Z1672 1),(R (R Z5324 u26 26) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2433,Z5785,Z2433,Z2433⟩,⟨Z3422,Z7003,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,(R Z7450 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R (R Z4946 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1908,(R (R Z5417 u26 26) u90 90),Z1908,Z1908⟩,⟨(R (R Z2741 u54 54) u61 61),Z6034,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z284,(R Z3923 u96 96),(R (R (R Z7746 u28 28) u52 52) u116 116),Z284⟩,⟨Z1114,(R (R Z5119 u84 84) u96 96),Z1114,Z1114⟩,⟨(R Z2079 u102 102),(R (R Z5607 u96 96) u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z6442 u52 52) u116 116),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z436,(R (R Z4304 u26 26) u90 90),Z436,Z436⟩,⟨Z1374,Z5212,Z1374,Z1374⟩,⟨(R u108 Z2285 108),Z5707,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R (R Z6846 u28 28) u52 52) u116 116),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z663,(R Z4530 u102 102),Z663,Z663⟩,⟨Z1723,(R (R Z5353 u26 26) u90 90),Z1723,Z1723⟩,⟨Z2454,Z5806,Z2454,Z2454⟩,⟨Z3495,Z7054,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3776,(R Z7524 u28 28),(R u1 Z44 1)⟩,⟨Z922,Z4996,Z922,Z922⟩,⟨(R (R Z1949 u46 46) u54 54),Z5452,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2771 u125 125),(R Z6130 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4142 u84 84),(R (R Z7796 u52 52) u116 116),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R (R Z5146 u84 84) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2121 121),(R Z5632 u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2946 57),Z6610,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z517 u12 12),Z4334,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5258 u102 102),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2332,(R Z5730 u102 102),Z2332,Z2332⟩,⟨Z3317,Z6901,Z3317,Z3317⟩⟩,⟨⟨(R Z704 u94 94),Z4578,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1760 u102 102),(R (R (R Z5369 u26 26) u90 90) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z2512 57),Z5825,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3534,(R (R Z7150 u52 52) u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,(R (R Z7610 u52 52) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,Z5039,Z969,Z969⟩,⟨(R u71 Z2013 71),Z5482,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2836,Z6238,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4256 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1195,(R Z5174 u84 84),Z1195,Z1195⟩,⟨Z2187,(R Z5658 u102 102),Z2187,Z2187⟩,⟨Z3018,Z6715,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4427 u96 96) u102 102),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1579 u29 29),Z5296,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2401,Z5755,Z2401,Z2401⟩,⟨Z3372,Z6954,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z742 71),Z4639,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1797,(R (R Z5385 u26 26) u90 90),Z1797,Z1797⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5854,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3635,(R (R Z7276 u52 52) u116 116),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3677,(R (R (R Z7360 u28 28) u52 52) u116 116),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R Z4917 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1851,(R (R Z5405 u26 26) u90 90),Z1851,Z1851⟩,⟨Z2657,Z5982,Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3864,(R (R Z7716 u52 52) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R (R (R Z5081 u26 26) u84 84) u90 90),Z1077,Z1077⟩,⟨Z2052,(R Z5595 u96 96),Z2052,Z2052⟩,⟨Z2865,Z6366,Z2865,Z2865⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4286 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5198 u26 26) u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u108 Z2273 108),Z5688,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3060 121),(R (R Z6804 u52 52) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z632,Z4482,Z632,Z632⟩,⟨(R u65 Z1695 65),(R (R (R (R Z5341 u26 26) u90 90) u96 96) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2439,Z5790,Z2439,Z2439⟩,⟨Z3428,Z7019,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,(R (R Z7466 u52 52) u116 116),(R u65 Z32 65)⟩,⟨Z868,(R (R Z4950 u26 26) u90 90),Z868,Z868⟩,⟨(R Z1919 u102 102),(R Z5434 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2746,Z6050,Z2746,Z2746⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4058 u26 26) u90 90),(R (R (R Z7752 u28 28) u52 52) u116 116),(R Z295 u102 102)⟩,⟨(R Z1124 u94 94),(R (R Z5125 u84 84) u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2083,(R Z5611 u96 96),Z2083,Z2083⟩,⟨Z2908,Z6514,Z2908,Z2908⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4308 u26 26) u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1379,(R Z5237 u96 96),Z1379,Z1379⟩,⟨(R u108 Z2289 108),(R Z5713 u102 102),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6863,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z680,(R Z4542 u102 102),Z680,Z680⟩,⟨Z1731,(R (R Z5357 u26 26) u90 90),Z1731,Z1731⟩,⟨(R (R Z2478 u46 46) u64 64),Z5811,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3505,Z7069,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3783,(R (R Z7537 u52 52) u116 116),(R u65 Z64 65)⟩,⟨Z935,(R Z5009 u102 102),Z935,Z935⟩,⟨(R u7 Z1984 7),(R Z5456 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2809 126),(R (R Z6162 u52 52) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4154 u84 84),Z7818,(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R Z5152 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),(R Z5636 u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2952 121),Z6634,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4343,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5264 u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2342 u125 125),(R Z5736 u102 102),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3323,Z6919,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z713 7),Z4594,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1764 u102 102),(R (R Z5373 u26 26) u90 90),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u121 Z2535 121),Z5834,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3560,(R (R Z7170 u52 52) u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3827,(R (R Z7625 u52 52) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,Z5053,Z982,Z982⟩,⟨(R u71 Z2021 71),Z5487,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2843,Z6274,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4264 u26 26) u90 90) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1206,(R Z5180 u84 84),Z1206,Z1206⟩,⟨Z2209,Z5665,Z2209,Z2209⟩,⟨(R u57 Z3022 57),Z6732,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z4437 u96 96),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u93 Z1594 93),Z5307,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2406,Z5764,Z2406,Z2406⟩,⟨Z3378,(R (R Z6969 u52 52) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z749 71),Z4654,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1813,(R (R Z5389 u26 26) u90 90),Z1813,Z1813⟩,⟨Z2605,Z5858,Z2605,Z2605⟩,⟨Z3644,Z7293,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,Z7389,(R u65 Z20 65)⟩,⟨(R u1 Z827 1),(R (R Z4937 u26 26) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u108 Z1859 108),(R (R Z5409 u26 26) u90 90),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2661 u116 116),Z5998,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3880,(R Z7734 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u30 Z1084 30),(R (R (R Z5085 u26 26) u84 84) u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2062,(R (R Z5599 u96 96) u102 102),Z2062,Z2062⟩,⟨Z2872,Z6382,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4292 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1355,(R (R Z5202 u26 26) u90 90),Z1355,Z1355⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5695,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z6816 u52 52) u116 116),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z644 93),Z4499,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1703 65),(R (R (R Z5345 u26 26) u90 90) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2444,Z5794,Z2444,Z2444⟩,⟨Z3445,(R (R Z7025 u52 52) u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R (R Z7486 u52 52) u116 116),(R u1 Z36 1)⟩,⟨Z909,Z4959,Z909,Z909⟩,⟨Z1923,(R Z5439 u96 96),Z1923,Z1923⟩,⟨Z2757,Z6078,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z304 7),Z4083,(R (R (R Z7761 u28 28) u52 52) u116 116),(R u7 Z304 7)⟩,⟨Z1129,(R Z5136 u84 84),Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R Z5617 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6542 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4318 u96 96),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1391,(R Z5243 u96 96),Z1391,Z1391⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5717 u102 102),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3255,(R (R Z6872 u52 52) u116 116),Z3255,Z3255⟩⟩,⟨⟨Z687,(R Z4551 u102 102),Z687,Z687⟩,⟨Z1740,(R (R Z5361 u26 26) u90 90),Z1740,Z1740⟩,⟨(R u108 Z2485 108),Z5816,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3510,(R (R Z7093 u52 52) u116 116),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3789,(R (R Z7564 u52 52) u116 116),(R u65 Z68 65)⟩,⟨Z943,Z5013,Z943,Z943⟩,⟨(R u7 Z1992 7),(R Z5462 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2825,(R Z6194 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z330 71),(R Z4184 u84 84),(R (R Z7830 u52 52) u116 116),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),(R Z5161 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5640 u96 96),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z2957 121),(R (R Z6666 u52 52) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z529 76),Z4364,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1553,Z5269,Z1553,Z1553⟩,⟨(R Z2347 u125 125),(R Z5741 u102 102),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3337,Z6926,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z720 7),Z4607,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1770,(R (R Z5377 u26 26) u90 90),Z1770,Z1770⟩,⟨(R u121 Z2544 121),Z5842,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3606,(R (R Z7200 u52 52) u116 116),Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z160,Z3831,(R (R (R Z7650 u28 28) u52 52) u116 116),Z160⟩,⟨Z1023,(R Z5066 u84 84),Z1023,Z1023⟩,⟨Z2030,Z5496,Z2030,Z2030⟩,⟨Z2852,Z6302,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4269 u26 26) u90 90) u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5185 u84 84),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u108 Z2216 108),Z5672,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u57 Z3032 57),Z6745,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4443 u96 96),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1604 u96 96),(R (R (R Z5316 u26 26) u90 90) u102 102),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2411,Z5777,Z2411,Z2411⟩,⟨Z3386,Z6986,Z3386,Z3386⟩⟩,⟨⟨Z774,Z4671,Z774,Z774⟩,⟨Z1817,(R (R Z5393 u26 26) u90 90),Z1817,Z1817⟩,⟨Z2611,Z5866,Z2611,Z2611⟩,⟨Z3653,Z7301,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3712,(R Z7434 u28 28),(R u65 Z24 65)⟩,⟨(R u65 Z847 65),(R (R Z4942 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,(R (R Z5413 u26 26) u90 90),Z1879,Z1879⟩,⟨Z2665,Z6018,Z2665,Z2665⟩⟩,⟨⟨Z267,Z3884,(R Z7741 u28 28),Z267⟩,⟨Z1103,(R Z5095 u84 84),Z1103,Z1103⟩,⟨Z2075,(R (R Z5603 u96 96) u102 102),Z2075,Z2075⟩,⟨Z2876,(R Z6410 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4298 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1366 u28 28),(R (R Z5206 u26 26) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5703,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6841 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z654,(R Z4518 u102 102),Z654,Z654⟩,⟨Z1714,(R (R (R Z5349 u26 26) u90 90) u96 96),Z1714,Z1714⟩,⟨Z2450,Z5798,Z2450,Z2450⟩,⟨Z3470,Z7030,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,Z7501,(R u1 Z40 1)⟩,⟨(R Z915 u90 90),(R Z4990 u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1937,Z5447,Z1937,Z1937⟩,⟨(R Z2766 u125 125),Z6098,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4126 u26 26) u84 84) u90 90),(R (R Z7780 u52 52) u116 116),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R (R Z5142 u84 84) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2112 121),(R Z5625 u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2939 57),(R (R (R Z6562 u28 28) u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z493,(R Z4326 u102 102),Z493,Z493⟩,⟨(R u93 Z1484 93),Z5249,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2323,(R Z5723 u102 102),Z2323,Z2323⟩,⟨(R (R Z3259 u125 125) u128 128),Z6887,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z699 u94 94),Z4570,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1753,(R (R (R Z5365 u26 26) u90 90) u102 102),Z1753,Z1753⟩,⟨(R u108 Z2498 108),Z5820,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3519,(R Z7130 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z87,Z3806,(R (R Z7586 u52 52) u116 116),Z87⟩,⟨(R Z964 u84 84),Z5028,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1997 7),Z5476,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2829,Z6222,Z2829,Z2829⟩⟩,⟨⟨Z334,Z4236,Z7847,Z334⟩,⟨(R u71 Z1175 71),(R Z5167 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2164 108),(R Z5650 u96 96),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6686,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4423 u96 96),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1571,Z5286,Z1571,Z1571⟩,⟨(R u126 Z2386 126),(R Z5748 u102 102),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3353,Z6933,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z733 71),Z4623,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1789,(R (R Z5381 u26 26) u90 90),Z1789,Z1789⟩,⟨(R u121 Z2551 121),Z5848,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3618,(R Z7252 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3840,(R (R Z7685 u52 52) u116 116),(R Z165 u12 12)⟩,⟨(R u93 Z1051 93),(R Z5071 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2041,Z5508,Z2041,Z2041⟩,⟨Z2856,Z6322,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4275 u26 26) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5189 u84 84),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u108 Z2222 108),Z5678,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u121 Z3046 121),(R (R Z6762 u52 52) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4455 u96 96),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u30 Z1620 30),(R (R Z5320 u26 26) u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2428,Z5781,Z2428,Z2428⟩,⟨Z3413,(R Z6995 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z785 76),Z4706,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1825,(R (R Z5397 u26 26) u90 90),Z1825,Z1825⟩,⟨Z2632,Z5872,Z2632,Z2632⟩,⟨Z3661,Z7337,Z3661,Z3661⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37057 ok37057)
