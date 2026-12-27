import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s18541 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8265060165114212745244) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 139653009899604) (lf 55528894341157) (lf 55528894341157)) (lf 16040730831) (lf 702645113813434392)) (node (node (lf 95117487743109) (lf 94566053740588) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449468967) (lf 13557497930) (lf 7449468967) (lf 7449468967)) (lf 140202699612367) (lf 98965107179572)) (node (node (lf 99516339626131) (lf 139653681676340) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107974297) (lf 7674566191972782178324) (lf 101717107974297) (lf 101717107974297)) (lf 140204310388927) (lf 9060614244)) (node (node (lf 86322065875085) (lf 918839883811356736) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 972878686393663536) (lf 15235342531) (lf 15235342531)) (lf 3522869) (lf 1144026465739309080))) (node (node (node (lf 1597603) (lf 1008892085149630492) (lf 1597603) (lf 1597603)) (node (lf 11879637157) (lf 14630649956) (lf 11879637157) (lf 11879637157)) (lf 15101206673) (lf 139648178380824)) (node (node (lf 1433745) (lf 139649520435244) (lf 1433745) (lf 1433745)) (node (lf 62126769446929) (lf 828744803935240200) (lf 62126769446929) (lf 62126769446929)) (lf 1013431976446263456) (lf 15704997895)) (node (node (lf 12282175639) (lf 1053965470321606710) (lf 12282175639) (lf 12282175639)) (node (lf 35738356211759) (lf 6051252714582900473878) (lf 35738356211759) (lf 35738356211759)) (lf 3449251) (lf 1053928084912439320)) (node (node (lf 10805829787) (lf 119859653247040) (lf 10805829787) (lf 10805829787)) (lf 12027736546106338197510) (lf 3293511) (lf 1008889886260592664))) (node (node (node (lf 11074183301) (lf 810742496564248620) (lf 11074183301) (lf 11074183301)) (node (lf 10994466657705893576714) (lf 17047568484) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 1108004269683425430) (lf 85771236081692)) (node (node (lf 3288473609) (lf 918833285667848244) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 936849886690279432) (lf 12282388643) (lf 12282388643)) (lf 130857656139946) (lf 128656551764044)) (node (node (lf 88520954929301) (lf 139651668459596) (lf 88520954929301) (lf 88520954929301)) (node (lf 140200551866543) (lf 972878684648833046) (lf 140200551866543) (lf 140200551866543)) (lf 3227927) (lf 7527082313574408159256)) (node (node (lf 53330676293649) (lf 112158239785036) (lf 53330676293649) (lf 53330676293649)) (lf 113813212455107) (lf 3408225) (lf 774704904525938716))) (node (node (node (lf 1187977) (lf 981890283426283564) (lf 1187977) (lf 1187977)) (node (lf 26941055131685) (lf 96766418878476) (lf 26941055131685) (lf 26941055131685)) (lf 999919527894007962) (lf 102266662117428)) (node (node (lf 10403094675) (lf 119858847842356) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 7674566187574735667212) (lf 1499191) (lf 1499191)) (lf 1657386792661942320) (lf 9060679764)) (node (node (lf 102815008792731) (lf 123157785477216) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691323553) (lf 828753601639006240) (lf 106115691323553) (lf 106115691323553)) (lf 3227941) (lf 128655343943704)) (node (node (lf 8264866511433774596240) (lf 128656551575628) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 44535388872717) (lf 3539313) (lf 819740901605031964)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918820093944234012) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348927598900822020) (lf 17046470740) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 16040845519) (lf 819738704125280280)) (node (node (lf 112711552835717) (lf 119858310987820) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040468655) (lf 118761215164496) (lf 16040468655) (lf 16040468655)) (lf 1843297) (lf 100064618643510)) (node (node (lf 6641530511650192507012) (lf 102266795884598) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526453) (lf 7305649324896429572116) (lf 12953526453) (lf 12953526453)) (lf 140204243140798) (lf 15704580216)) (node (node (lf 10805813389) (lf 1144026468423663680) (lf 10805813389) (lf 10805813389)) (node (lf 1613893) (lf 936853188446388286) (lf 1613893) (lf 1613893)) (lf 3244351) (lf 83569729503256))) (node (node (node (lf 2483101701) (lf 1144037461124186140) (lf 2483101701) (lf 2483101701)) (node (lf 11879637129) (lf 15705260152) (lf 11879637129) (lf 11879637129)) (lf 1728659) (lf 102265051471900)) (node (node (lf 1695883) (lf 119859251150900) (lf 1695883) (lf 1695883)) (node (lf 106114751783085) (lf 7231844327605877866504) (lf 106114751783085) (lf 106114751783085)) (lf 23891583044) (lf 17047175175)) (node (node (lf 18143619768341) (lf 119859653853248) (lf 18143619768341) (lf 18143619768341)) (node (lf 1432179319744348190) (lf 7231844335302459260950) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 3178761) (lf 6641602569237720039448)) (node (node (lf 10671579287) (lf 1008911877164236864) (lf 10671579287) (lf 10671579287)) (lf 1712327) (lf 3244363) (lf 128653061816344))) (node (node (node (lf 188423) (lf 810742498980167724) (lf 188423) (lf 188423)) (node (lf 129204361732267) (lf 17047568496) (lf 129204361732267) (lf 129204361732267)) (lf 66526963769429) (lf 918828891043889196)) (node (node (lf 5436219409) (lf 1053954475070947380) (lf 5436219409) (lf 5436219409)) (node (lf 1482805) (lf 7969885227341442498568) (lf 1482805) (lf 1482805)) (lf 1957999) (lf 112158239719435)) (node (node (lf 101715631349897) (lf 15704997972) (lf 101715631349897) (lf 101715631349897)) (node (lf 9371810785588751548574) (lf 7674728322658879438870) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 3162395) (lf 810731502521712664)) (node (node (lf 106113677910169) (lf 128657491853388) (lf 106113677910169) (lf 106113677910169)) (lf 129207314784459) (lf 3391845) (lf 7527082315773431414812))) (node (node (node (lf 352267) (lf 918828887621337132) (lf 352267) (lf 352267)) (node (lf 1351104630041640972) (lf 12349243412) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1843405) (lf 98961684070407)) (node (node (lf 12013723795) (lf 139652607934516) (lf 12013723795) (lf 12013723795)) (node (lf 170428463505430) (lf 909828289194442764) (lf 170428463505430) (lf 170428463505430)) (lf 2023603) (lf 123159933149280)) (node (node (lf 120409073868947) (lf 12483166308) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115624272032) (lf 882806692772347936) (lf 106115624272032) (lf 106115624272032)) (lf 3162411) (lf 981890282084106264)) (node (node (lf 8265006124671490523280) (lf 139651667918924) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 936861435992506508) (lf 3424633) (lf 1008908581582143516)))) (node (node (node (node (lf 1335429) (lf 85768618541084) (lf 1335429) (lf 1335429)) (node (lf 11611185285) (lf 8053981268) (lf 11611185285) (lf 11611185285)) (lf 62127843418129) (lf 918817895927611416)) (node (node (lf 7527046286980976582794) (lf 1008900881242652716) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819226791) (lf 6051198663690790535176) (lf 12819226791) (lf 12819226791)) (lf 1585320401457250336) (lf 12483354708)) (node (node (lf 810733704834072708) (lf 864791189650931766) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 864792845495992472) (lf 891813891221798932) (lf 864792845495992472) (lf 864792845495992472)) (lf 3187075) (lf 17046757496)) (node (node (lf 4228128799) (lf 105559962058816) (lf 4228128799) (lf 4228128799)) (node (lf 55530505150469) (lf 936859785516154954) (lf 55530505150469) (lf 55530505150469)) (lf 3440961) (lf 139648177963032))) (node (node (node (lf 2483200005) (lf 85769960849436) (lf 2483200005) (lf 2483200005)) (node (lf 11879620745) (lf 123152819322976) (lf 11879620745) (lf 11879620745)) (lf 186922882998292) (lf 119857236639755)) (node (node (lf 1433759) (lf 102266661961780) (lf 1433759) (lf 1433759)) (node (lf 106114751766673) (lf 8781370829800298774536) (lf 106114751766673) (lf 106114751766673)) (lf 61029808136231) (lf 119859653435456)) (node (node (lf 48930482233367) (lf 105565599498304) (lf 48930482233367) (lf 48930482233367)) (node (lf 140200686117051) (lf 828752501456273430) (lf 140200686117051) (lf 140200686117051)) (lf 3195149) (lf 774702704428941336)) (node (node (lf 14966579351) (lf 105561170149440) (lf 14966579351) (lf 14966579351)) (lf 1613961) (lf 3211601) (lf 139653681446936))) (node (node (node (lf 1237127) (lf 102266124795948) (lf 1237127) (lf 1237127)) (node (lf 129205167055019) (lf 84671522357256) (lf 129205167055019) (lf 129205167055019)) (lf 1843417) (lf 94563637493771)) (node (node (lf 14026940557) (lf 119858847711284) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740181) (lf 5903633720499123699724) (lf 101716973740181) (lf 101716973740181)) (lf 140203773485231) (lf 14630420491)) (node (node (lf 7969822190145161576596) (lf 123159933567072) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1581121) (lf 8191291199919214952470) (lf 1581121) (lf 1581121)) (lf 3440925) (lf 1144013271599579160)) (node (node (lf 123705863938201) (lf 1008918473428697164) (lf 123705863938201) (lf 123705863938201)) (lf 129207314768067) (lf 3539301) (lf 810733701544968220))) (node (node (node (lf 1400971) (lf 918828889500385324) (lf 1400971) (lf 1400971)) (node (lf 96768634470540) (lf 12349341728) (lf 96768634470540) (lf 96768634470540)) (lf 1826911) (lf 119858848129076)) (node (node (lf 46731190509587) (lf 1008905280631341108) (lf 46731190509587) (lf 46731190509587)) (node (lf 7010591510958326464662) (lf 6051207677487115059220) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 135255098540210) (lf 15705260043)) (node (node (lf 1286173) (lf 15704998008) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 7674737335355692335136) (lf 4765294659) (lf 4765294659)) (lf 3457325) (lf 1053947876122034200)) (node (node (lf 11476983971) (lf 14630649940) (lf 11476983971) (lf 11476983971)) (lf 7449747535) (lf 3539321) (lf 864776895999770652)))) (node (node (node (node (lf 1597575) (lf 139648446398492) (lf 1597575) (lf 1597575)) (node (lf 10847144912193109417990) (lf 128657894621280) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 14027448525) (lf 83571944243224)) (node (node (lf 81605370723245044590002182) (lf 139649520271404) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62125695688749) (lf 7969660047360073564168) (lf 62125695688749) (lf 62125695688749)) (lf 123710025113761) (lf 14631256203)) (node (node (lf 10256524826167014998022) (lf 100062403919926) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 104466155454618) (lf 7010456384819777716246) (lf 104466155454618) (lf 104466155454618)) (lf 3260675) (lf 7084252369413516525592)) (node (node (lf 6375596059) (lf 139650862317632) (lf 6375596059) (lf 6375596059)) (lf 112163408068740) (lf 3162439) (lf 119856968892440))) (node (node (node (lf 10000343173) (lf 139653681479708) (lf 10000343173) (lf 10000343173)) (node (lf 1515697) (lf 123153356292192) (lf 1515697) (lf 1515697)) (lf 14966907031) (lf 128653329661963)) (node (node (lf 1140957193) (lf 8265006135112823734324) (lf 1140957193) (lf 1140957193)) (node (lf 12550840499) (lf 7969786148149640167432) (lf 12550840499) (lf 12550840499)) (lf 131407411962059) (lf 119860458258443)) (node (node (lf 48930482233353) (lf 112162669101132) (lf 48930482233353) (lf 48930482233353)) (node (lf 140200686117023) (lf 7969786155846221561878) (lf 140200686117023) (lf 140200686117023)) (lf 3244303) (lf 774702706307989528)) (node (node (lf 35736342732825) (lf 119860458324044) (lf 35736342732825) (lf 35736342732825)) (lf 1663051) (lf 3473749) (lf 7527046286976412385308))) (node (node (node (lf 1188959098322862084) (lf 128655344107564) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8633913991695816810634) (lf 111059801817096) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 14967070875) (lf 94567060504620)) (node (node (lf 7674638256168252833928) (lf 98963563380788) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101167217918100) (lf 7305586270103599759372) (lf 101167217918100) (lf 101167217918100)) (lf 139654017433774) (lf 15704580180)) (node (node (lf 1269787) (lf 14631256184) (lf 1269787) (lf 1269787)) (node (lf 1441187619047604256) (lf 828752502127362080) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 3244321) (lf 102264782618648)) (node (node (lf 123705863905425) (lf 128656551477324) (lf 123705863905425) (lf 123705863905425)) (lf 1679437) (lf 3408241) (lf 1144013271868014620))) (node (node (node (lf 42334217805837) (lf 1008900880974118956) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228259887) (lf 12349423658) (lf 4228259887) (lf 4228259887)) (lf 17114603743) (lf 128654940471303)) (node (node (lf 46732801155093) (lf 98964100382772) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651826838) (lf 7969669061156398088212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 25233924184) (lf 14630871160)) (node (node (lf 1279038238836817932) (lf 17047175288) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161584323) (lf 882806693175001126) (lf 14161584323) (lf 14161584323)) (lf 3391797) (lf 981896879153971224)) (node (node (lf 1351717) (lf 123152148201556) (lf 1351717) (lf 1351717)) (lf 6375989319) (lf 3383707) (lf 864776897878818844))))) (node (node (node (node (node (lf 286725) (lf 918820092602056732) (lf 286725) (lf 286725)) (node (lf 55528357404677) (lf 15704293460) (lf 55528357404677) (lf 55528357404677)) (lf 14966972619) (lf 774702707851493400)) (node (node (lf 95118293082253) (lf 139649520140332) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449600047) (lf 13960151120) (lf 7449600047) (lf 7449600047)) (lf 17114587343) (lf 98964099989515)) (node (node (lf 99516339658901) (lf 98964100481076) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526455) (lf 7969714097152671875092) (lf 12953526455) (lf 12953526455)) (lf 140203773386943) (lf 9060679780)) (node (node (lf 10537361557) (lf 1053954475876253760) (lf 10537361557) (lf 10537361557)) (node (lf 14161633475) (lf 7969885249331675054128) (lf 14161633475) (lf 14161633475)) (lf 3359031) (lf 119856968663064))) (node (node (node (lf 7158066364012550996100) (lf 1053965468576776220) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11208532105) (lf 14630715492) (lf 11208532105) (lf 11208532105)) (lf 1008921229322190992) (lf 774704906874748956)) (node (node (lf 1695889) (lf 819754093865517108) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681342992) (lf 7969669054559328321544) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 15772442819) (lf 12483354736)) (node (node (lf 12282159251) (lf 128655075082294) (lf 12282159251) (lf 12282159251)) (node (lf 35738356211743) (lf 6125039690877872898070) (lf 35738356211743) (lf 35738356211743)) (lf 3482023) (lf 702645112269930520)) (node (node (lf 10805829783) (lf 119859653312576) (lf 10805829783) (lf 10805829783)) (lf 13893165251) (lf 3342663) (lf 1053965468308340760))) (node (node (node (lf 13221666949) (lf 981883686356418604) (lf 13221666949) (lf 13221666949)) (node (lf 1342096881098178570) (lf 8053981284) (lf 1342096881098178570) (lf 1342096881098178570)) (lf 1108007568620961942) (lf 139648446816284)) (node (node (lf 5435957257) (lf 981896881033019444) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 972878683709308936) (lf 12282388627) (lf 12282388627)) (lf 130857655943338) (lf 128656551280651)) (node (node (lf 101715094462613) (lf 14631256148) (lf 101715094462613) (lf 101715094462613)) (node (lf 140200551866527) (lf 1071957876451164182) (lf 140200551866527) (lf 140200551866527)) (lf 3277079) (lf 810731501447970840)) (node (node (lf 87045020344130017658339344) (lf 139651667624012) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 129206509478091) (lf 3440993) (lf 1053936881274028060))) (node (node (node (lf 1253513) (lf 1053947877464211500) (lf 1253513) (lf 1253513)) (node (lf 24741897609229) (lf 12349177868) (lf 24741897609229) (lf 24741897609229)) (lf 1843419) (lf 918833289090400308)) (node (node (lf 12013707411) (lf 128657491656756) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 828755799320117260) (lf 34638307581975) (lf 34638307581975)) (lf 202317723467824) (lf 8053751819)) (node (node (lf 102814874558611) (lf 123157785542752) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115288670369) (lf 7231871362397781671968) (lf 106115288670369) (lf 106115288670369)) (lf 3162407) (lf 102264782913560)) (node (node (lf 8265006124671624773784) (lf 128656551641164) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1495239061920104460) (lf 3252619) (lf 918836589034569756)))) (node (node (node (node (lf 1106053) (lf 1144026466007744540) (lf 1106053) (lf 1106053)) (node (lf 11611185315) (lf 15704391764) (lf 11611185315) (lf 11611185315)) (lf 1712209) (lf 102264783036440)) (node (node (lf 112711552966797) (lf 128657491591212) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745452199) (lf 7969624018563054534664) (lf 11745452199) (lf 11745452199)) (lf 53332689952801) (lf 100064618807350)) (node (node (lf 702645114753925252) (lf 1008908583326974006) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 106115288703129) (lf 7969732111551181389844) (lf 106115288703129) (lf 106115288703129)) (lf 140203706269886) (lf 17047568519)) (node (node (lf 10537312397) (lf 119859653017664) (lf 10537312397) (lf 10537312397)) (node (lf 55530505150531) (lf 972881985465417790) (lf 55530505150531) (lf 55530505150531)) (lf 3309887) (lf 128653061685272))) (node (node (node (lf 4630585349) (lf 85768752889884) (lf 4630585349) (lf 4630585349)) (node (lf 1450151) (lf 14630715504) (lf 1450151) (lf 1450151)) (lf 14698569923) (lf 102265051504668)) (node (node (lf 1302663) (lf 1008908583192756276) (lf 1302663) (lf 1302663)) (node (lf 12953460911) (lf 7305631303900850290696) (lf 12953460911) (lf 12953460911)) (lf 23891583012) (lf 17047175303)) (node (node (lf 13745439023113) (lf 1008911882130292800) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691405495) (lf 7305631311597431685142) (lf 106115691405495) (lf 106115691405495)) (lf 3211529) (lf 837764098891808792)) (node (node (lf 12819095707) (lf 1144037463540105280) (lf 12819095707) (lf 12819095707)) (lf 1777863) (lf 3391821) (lf 83570937593880))) (node (node (node (lf 319495) (lf 819749695819005996) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 17047568504) (lf 102815948431523) (lf 102815948431523)) (lf 53332287332377) (lf 918828891312324652)) (node (node (lf 9731940489) (lf 918833287546896436) (lf 9731940489) (lf 9731940489)) (node (lf 20669964324) (lf 7969903241739952013320) (lf 20669964324) (lf 20669964324)) (lf 62129856897103) (lf 112159515148364)) (node (node (lf 119309428072601) (lf 12483166292) (lf 119309428072601) (lf 119309428072601)) (node (lf 9371810785588751483038) (lf 7674737329858134196246) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 3244315) (lf 1053941279052169240)) (node (node (lf 123705863954585) (lf 119860458553420) (lf 123705863954585) (lf 123705863954585)) (lf 120410416439491) (lf 3424613) (lf 810733700471226396))) (node (node (node (lf 614411) (lf 981896880496148524) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 12349259798) (lf 97318390292621) (lf 97318390292621)) (lf 1843357) (lf 98965106884660)) (node (node (lf 12013756563) (lf 1008905279289163828) (lf 12013756563) (lf 12013756563)) (node (lf 170427993604118) (lf 936849886958714892) (lf 170427993604118) (lf 170427993604118)) (lf 1859795) (lf 14630551559)) (node (node (lf 6862900449933387776138) (lf 12483231844) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115624206496) (lf 891813892027105312) (lf 106115624206496) (lf 106115624206496)) (lf 3244331) (lf 8265006119719660945432)) (node (node (lf 2617548835) (lf 123159932829780) (lf 2617548835) (lf 2617548835)) (lf 5436465227) (lf 3449251) (lf 128655343976476)))) (node (node (node (node (lf 1597573) (lf 128653330120732) (lf 1597573) (lf 1597573)) (node (lf 12148056197) (lf 17046569044) (lf 12148056197) (lf 12148056197)) (lf 62128917192721) (lf 83571944095768)) (node (node (lf 7527046286980775231620) (lf 1008900882584829996) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452263) (lf 6124985639985762959368) (lf 16040452263) (lf 16040452263)) (lf 1585320401054597152) (lf 12482936843)) (node (node (lf 810733705035423876) (lf 981896881167237174) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 105015911276699) (lf 936849887495585812) (lf 105015911276699) (lf 105015911276699)) (lf 3195139) (lf 6346382606463792283672)) (node (node (lf 6375612447) (lf 128655746039872) (lf 6375612447) (lf 6375612447)) (node (lf 55531042021381) (lf 972888582535184458) (lf 55531042021381) (lf 55531042021381)) (lf 3522881) (lf 1008926173499752472))) (node (node (node (lf 4630683653) (lf 139648446529564) (lf 4630683653) (lf 4630683653)) (node (lf 1450149) (lf 123153356193888) (lf 1450149) (lf 1450149)) (lf 186922681532436) (lf 85768618082311)) (node (node (lf 1695903) (lf 7527136372163099492404) (lf 1695903) (lf 1695903)) (node (lf 12953460881) (lf 828752500516749320) (lf 12953460881) (lf 12953460881)) (lf 196819964190790) (lf 105562176946240)) (node (node (lf 48929945346057) (lf 112162668970060) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691372719) (lf 828753600967917590) (lf 106115691372719) (lf 106115691372719)) (lf 3244301) (lf 981879286967664664)) (node (node (lf 14966841503) (lf 139650862448704) (lf 14966841503) (lf 14966841503)) (lf 1777873) (lf 3244369) (lf 139648178257944))) (node (node (node (lf 1368199) (lf 119859251085356) (lf 1368199) (lf 1368199)) (node (lf 129205167022243) (lf 87970057289736) (lf 129205167022243) (lf 129205167022243)) (lf 15101272217) (lf 119858310512647)) (node (node (lf 11879587985) (lf 1008905279020630068) (lf 11879587985) (lf 11879587985)) (node (lf 99517816152213) (lf 6272568601973985820684) (lf 99517816152213) (lf 99517816152213)) (lf 139654017663182) (lf 123151745449995)) (node (node (lf 7969822186296669536392) (lf 14631256164) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35738356162593) (lf 7674566195271317061658) (lf 35738356162593) (lf 35738356162593)) (lf 3473693) (lf 7084369463003828371480)) (node (node (lf 106113677893777) (lf 1053965471798001740) (lf 106113677893777) (lf 106113677893777)) (lf 8043708269824413548682) (lf 3359079) (lf 1053941279320604700))) (node (node (node (lf 1663115) (lf 918828890037256236) (lf 1663115) (lf 1663115)) (node (lf 95119165653132) (lf 108862389141536) (lf 95119165653132) (lf 95119165653132)) (lf 192420910841886) (lf 119858847449099)) (node (node (lf 46732801122323) (lf 1144037462734798900) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653869361651925158) (lf 6124994653782087483412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 2089207) (lf 14630871152)) (node (node (lf 18143888187405) (lf 17047568570) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 828753601907441700) (lf 5033730115) (lf 5033730115)) (lf 3178801) (lf 864774698855563288)) (node (node (lf 12013887651) (lf 14630715476) (lf 12013887651) (lf 12013887651)) (lf 5302214727) (lf 3187075) (lf 981890282352541724)))) (node (node (node (node (lf 1204363) (lf 119857237229596) (lf 1204363) (lf 1204363)) (node (lf 12282290339) (lf 123159932960864) (lf 12282290339) (lf 12282290339)) (lf 15101206735) (lf 128653062103064)) (node (node (lf 1187979) (lf 139649520287788) (lf 1187979) (lf 1187979)) (node (lf 62126769446959) (lf 5903633718300100444168) (lf 62126769446959) (lf 62126769446959)) (lf 15101272225) (lf 123157785698400)) (node (node (lf 10256632915856606773254) (lf 128655074951222) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 104466155389082) (lf 7305604289999667413014) (lf 104466155389082) (lf 104466155389082)) (lf 3293443) (lf 702645110390882328)) (node (node (lf 4228112407) (lf 1008926176184107072) (lf 4228112407) (lf 4228112407)) (lf 1630279) (lf 3211591) (lf 119856968957976))) (node (node (node (lf 10000375941) (lf 85769960947740) (lf 10000375941) (lf 10000375941)) (node (lf 1515657) (lf 139653010096224) (lf 1515657) (lf 1515657)) (lf 1108007568621060294) (lf 128653330571292)) (node (node (lf 2214731789) (lf 864790091213045812) (lf 2214731789) (lf 2214731789)) (node (lf 12148170915) (lf 855785093397463048) (lf 12148170915) (lf 12148170915)) (lf 131407411962027) (lf 112159246549068)) (node (node (lf 10330573015638421454868) (lf 128656552181836) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105015911309487) (lf 882806692101259286) (lf 105015911309487) (lf 105015911309487)) (lf 3260687) (lf 774702706844860440)) (node (node (lf 53328528777241) (lf 1008918473160163404) (lf 53328528777241) (lf 53328528777241)) (lf 12175202411205714526218) (lf 3490133) (lf 774704903452196892))) (node (node (node (lf 1188963496369373188) (lf 102266125025324) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8633913990596238000266) (lf 118756383326216) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 14698504347) (lf 94567060602924)) (node (node (lf 1543675923) (lf 98964100251700) (lf 1543675923) (lf 1543675923)) (node (lf 828761849185206420) (lf 7453160222693544607756) (lf 828761849185206420) (lf 828761849185206420)) (lf 62129856716849) (lf 15704162315)) (node (node (lf 10404098780955983101962) (lf 17047437498) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1441187619047604256) (lf 7231862355198526914592) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 3277089) (lf 119859250921496)) (node (node (lf 123708011454617) (lf 112158239916108) (lf 123708011454617) (lf 123708011454617)) (lf 44535388921925) (lf 3441009) (lf 819740899725983772))) (node (node (node (lf 80999653353768227677749252) (lf 94564711563308) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 114361021104176) (lf 7449485359) (lf 7449485359)) (lf 15101321375) (lf 128654940471307)) (node (node (lf 46732801187861) (lf 139650057142324) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 828750302298767380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 3080313) (lf 123153356161035)) (node (node (lf 1279039888305586188) (lf 918839882737614912) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15235326147) (lf 891813892429758502) (lf 15235326147) (lf 15235326147)) (lf 3424565) (lf 8265060162915189489688)) (node (node (lf 29140078338083) (lf 128657893621844) (lf 29140078338083) (lf 29140078338083)) (lf 7449731143) (lf 83571943604235) (lf 864776898415689756))))) (node (node (node (node (node (lf 548869) (lf 1053954473460334620) (lf 548869) (lf 548869)) (node (lf 55528894275589) (lf 7517012052) (lf 55528894275589) (lf 55528894275589)) (lf 16040714443) (lf 810731504870522904)) (node (node (lf 112711552868493) (lf 1008926174841929772) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702699) (lf 14497022040) (lf 11879702699) (lf 11879702699)) (lf 17114587295) (lf 139650057429044)) (node (node (lf 99516071190661) (lf 139650057306164) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288719513) (lf 6125057704176870785044) (lf 106115288719513) (lf 106115288719513)) (lf 140204243271902) (lf 9060679782)) (node (node (lf 10537361549) (lf 918839884616663104) (lf 10537361549) (lf 10537361549)) (node (lf 15235375299) (lf 882809992917844030) (lf 15235375299) (lf 15235375299)) (lf 3522871) (lf 1008889885857841176))) (node (node (node (lf 872488965) (lf 1008892085954936860) (lf 872488965) (lf 872488965)) (node (lf 1368229) (lf 17047437412) (lf 1368229) (lf 1368229)) (lf 1794259) (lf 774704900767711243)) (node (node (lf 1302667) (lf 918836590645182516) (lf 1302667) (lf 1302667)) (node (lf 11216124826914795126800) (lf 6125039683181291503624) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 15772442787) (lf 12483354744)) (node (node (lf 6715326495144419672198) (lf 918839889582719040) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11732417495893667069982) (lf 6493974572352735019030) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 3514795) (lf 702645112806801432)) (node (node (lf 12819112095) (lf 1008911876358930496) (lf 12819112095) (lf 12819112095)) (lf 1630403) (lf 3162443) (lf 1008889886931681304))) (node (node (node (lf 1105927) (lf 8264952087519248678956) (lf 1105927) (lf 1105927)) (node (lf 1342097980609806346) (lf 17046569060) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 1108007568218308758) (lf 810742499986800684)) (node (node (lf 3288604689) (lf 8265060178308352278580) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 999900281473581064) (lf 12550824099) (lf 12550824099)) (lf 129207784521898) (lf 112159246647372)) (node (node (lf 119307280507029) (lf 123157785346132) (lf 119307280507029) (lf 119307280507029)) (node (lf 7084410014100092207262) (lf 8191210135125922136086) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 3490073) (lf 981883685014241304)) (node (node (lf 87046200935750735069642768) (lf 1008926176989413452) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 120410282221763) (lf 3490145) (lf 774704905868115996))) (node (node (node (lf 106507) (lf 864785693971841068) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 114358605185036) (lf 26941055082509) (lf 26941055082509)) (lf 1794253) (lf 918833285130780683)) (node (node (lf 14161191059) (lf 119858847940660) (lf 14161191059) (lf 14161191059)) (node (lf 1396149973036613654) (lf 7674638245168773726220) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 2023651) (lf 17046757460)) (node (node (lf 120409073885339) (lf 139653010636896) (lf 120409073885339) (lf 120409073885339)) (node (lf 869299194036617376) (lf 7305658338692754096160) (lf 869299194036617376) (lf 869299194036617376)) (lf 3227943) (lf 7527136356769936703512)) (node (node (lf 8265006124671624773776) (lf 139653681872972) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1495237412451287052) (lf 3375481) (lf 102265051054108)))) (node (node (node (node (lf 1138821) (lf 119857237098524) (lf 1138821) (lf 1138821)) (node (lf 12148056227) (lf 15704457300) (lf 12148056227) (lf 12148056227)) (lf 62128917192783) (lf 102264783069208)) (node (node (lf 6346382602072256233604) (lf 119858311069740) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 5534689829625983565832) (lf 12819226795) (lf 12819226795)) (lf 1585320401457315920) (lf 139650190983175)) (node (node (lf 810733705035423890) (lf 102266796015670) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12416622745) (lf 7969741118750436147220) (lf 12416622745) (lf 12416622745)) (lf 1148553160883421374) (lf 9060679792)) (node (node (lf 720662262378037388) (lf 1008911876090396736) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042021443) (lf 909834889216999492) (lf 55531042021443) (lf 55531042021443)) (lf 3350935) (lf 83570400591896))) (node (node (node (lf 1409392645) (lf 128653330251804) (lf 1409392645) (lf 1409392645)) (node (lf 1515687) (lf 17047437432) (lf 1515687) (lf 1515687)) (lf 14698569875) (lf 918820090991050763)) (node (node (lf 1433735) (lf 102266661797940) (lf 1433735) (lf 1433735)) (node (lf 12953460909) (lf 7674566185375712411656) (lf 12953460909) (lf 12953460909)) (lf 195719848296484) (lf 17047175307)) (node (node (lf 48929945346069) (lf 105565599334464) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691405487) (lf 7674566193072293806102) (lf 106115691405487) (lf 106115691405487)) (lf 3227913) (lf 7084324427007554584600)) (node (node (lf 14966579355) (lf 128655746170944) (lf 14966579355) (lf 14966579355)) (lf 1712325) (lf 3440973) (lf 139648178094104))) (node (node (node (lf 581639) (lf 1144014372453400620) (lf 581639) (lf 581639)) (node (lf 129204227498147) (lf 17046634608) (lf 129204227498147) (lf 129204227498147)) (lf 66526426865689) (lf 94563637493767)) (node (node (lf 10805715085) (lf 918833288083767348) (lf 10805715085) (lf 10805715085)) (node (lf 20669964308) (lf 7969930263337716285448) (lf 20669964308) (lf 20669964308)) (lf 62129856897071) (lf 139651668041804)) (node (node (lf 6789122479188201341064) (lf 12483231828) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9371810785588483047582) (lf 8191246163922941165590) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 3277083) (lf 810731503327019032)) (node (node (lf 123708011454623) (lf 119860458618956) (lf 123708011454623) (lf 123708011454623)) (lf 129206509461699) (lf 3457381) (lf 981883685282676764))) (node (node (node (lf 1155211) (lf 8265060173910305767468) (lf 1155211) (lf 1155211)) (node (lf 97318390243469) (lf 91270202834976) (lf 97318390243469) (lf 97318390243469)) (lf 1679517) (lf 98961684070411)) (node (node (lf 1220629) (lf 1053965470187388980) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 972878683977744396) (lf 105015777091735) (lf 105015777091735)) (lf 1859763) (lf 14630551563)) (node (node (lf 8043492070650799079562) (lf 17047175268) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115221553312) (lf 972878685319921696) (lf 106115221553312) (lf 106115221553312)) (lf 3309867) (lf 864774698050256920)) (node (node (lf 2886000675) (lf 14630551636) (lf 2886000675) (lf 2886000675)) (lf 5436465223) (lf 3473785) (lf 102265051349020)))) (node (node (node (node (lf 1204359) (lf 85769423847452) (lf 1204359) (lf 1204359)) (node (lf 10846928735012479320070) (lf 17046634580) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 12396644407632502292496) (lf 119856969080856)) (node (node (lf 647185) (lf 1144037462197927980) (lf 647185) (lf 647185)) (node (lf 16040583343) (lf 828743704423596040) (lf 16040583343) (lf 16040583343)) (lf 15101321425) (lf 12483387476)) (node (node (lf 1237015) (lf 1053954475205165110) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 972878684514615316) (lf 105015911211163) (lf 105015911211163)) (lf 3227907) (lf 6641530511643681980440)) (node (node (lf 2080595991) (lf 105560633147456) (lf 2080595991) (lf 2080595991)) (node (lf 11953868503918561476612) (lf 972891881070067792) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 3547567) (lf 119856968794136))) (node (node (node (lf 4630814725) (lf 128653330350108) (lf 4630814725) (lf 4630814725)) (node (lf 1515685) (lf 139653009932384) (lf 1515685) (lf 1515685)) (lf 1531272257522401300) (lf 85770967482396)) (node (node (lf 1695919) (lf 864790090139303988) (lf 1695919) (lf 1695919)) (node (lf 864788446912544912) (lf 828753600028393480) (lf 864788446912544912) (lf 864788446912544912)) (lf 196819964190758) (lf 139650862735424)) (node (node (lf 18143619751945) (lf 119860459159628) (lf 18143619751945) (lf 18143619751945)) (node (lf 140200686117047) (lf 828755799991205910) (lf 140200686117047) (lf 140200686117047)) (lf 3162383) (lf 8264916047727113371672)) (node (node (lf 1318945) (lf 105561170247744) (lf 1318945) (lf 1318945)) (lf 1777801) (lf 3342673) (lf 6641602571436743295004))) (node (node (node (lf 1630343) (lf 1008908582655885356) (lf 1630343) (lf 1630343)) (node (lf 6862972516324592599178) (lf 93467615510536) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1777817) (lf 119858311258156)) (node (node (lf 14027071633) (lf 98962758074420) (lf 14027071633) (lf 14027071633)) (node (lf 101716973625493) (lf 828744804203675660) (lf 101716973625493) (lf 101716973625493)) (lf 139654017663150) (lf 9060515924)) (node (node (lf 7969822190145161576584) (lf 15705260218) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 175926223028272) (lf 828752501724708890) (lf 175926223028272) (lf 175926223028272)) (lf 3490077) (lf 1053942378563813400)) (node (node (lf 123708011454621) (lf 1008918474770874444) (lf 123708011454621) (lf 123708011454621)) (lf 8634004080183119200394) (lf 3457383) (lf 810733702350274588))) (node (node (node (lf 1155085) (lf 1144026467081486380) (lf 1155085) (lf 1155085)) (node (lf 96768634421388) (lf 118757993938976) (lf 96768634421388) (lf 96768634421388)) (lf 15101321435) (lf 98965107015732)) (node (node (lf 29139004497941) (lf 128654940864564) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 828744804740546580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 17114783927) (lf 14630838392)) (node (node (lf 1279039888305635348) (lf 12483231856) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5033746499) (lf 828755800930730020) (lf 5033746499) (lf 5033746499)) (lf 3211569) (lf 1144019868669444120)) (node (node (lf 15235113123) (lf 17047437396) (lf 15235113123) (lf 15235113123)) (lf 6375989323) (lf 3219847) (lf 864776897073512476)))) (node (node (node (node (lf 1335443) (lf 128657491460124) (lf 1335443) (lf 1335443)) (node (lf 12282355879) (lf 139653010899040) (lf 12282355879) (lf 12282355879)) (lf 15101206733) (lf 83571944325144)) (node (node (lf 1187975) (lf 139653681610796) (lf 1187975) (lf 1187975)) (node (lf 62126769446957) (lf 6124994647185017716744) (lf 62126769446957) (lf 62126769446957)) (lf 15101206689) (lf 12483354724)) (node (node (lf 100615582834835) (lf 119858982060086) (lf 100615582834835) (lf 100615582834835)) (node (lf 102816283967642) (lf 7453178242589612261398) (lf 102816283967642) (lf 102816283967642)) (lf 3318163) (lf 8264843990133075312664)) (node (node (lf 6375596055) (lf 119859653148736) (lf 6375596055) (lf 6375596055)) (lf 1468216364241534982) (lf 3227975) (lf 139652607705112))) (node (node (node (lf 11074117765) (lf 139648446693404) (lf 11074117765) (lf 11074117765)) (node (lf 828759099600830600) (lf 15704391780) (lf 828759099600830600) (lf 828759099600830600)) (lf 999917878626533526) (lf 85770967646236)) (node (node (lf 3288473613) (lf 1053947878001082420) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 882806691161735176) (lf 12148170899) (lf 12148170899)) (lf 131407411765419) (lf 112156897542155)) (node (node (lf 10330573015638421454856) (lf 112162669199436) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 105015911309471) (lf 891813891356016662) (lf 105015911309471) (lf 105015911309471)) (lf 3293455) (lf 1144008873553002520)) (node (node (lf 53330676293661) (lf 112156897607756) (lf 53330676293661) (lf 53330676293661)) (lf 1486230763086635018) (lf 3277151) (lf 981879287236100124))) (node (node (node (lf 1188963496839159814) (lf 102266125090860) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 8633913991695749628042) (lf 81373255860236) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 122610245001371) (lf 94567060668460)) (node (node (lf 1812127763) (lf 139650057011252) (lf 1812127763) (lf 1812127763)) (node (lf 99517749035156) (lf 7674521151578461880332) (lf 99517749035156) (lf 99517749035156)) (lf 202317723713616) (lf 15704612948)) (node (node (lf 1270030489893355530) (lf 123157785378912) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 175926222913568) (lf 7305649331493499338784) (lf 175926222913568) (lf 175926222913568)) (lf 3178789) (lf 1008908581313708056)) (node (node (lf 123708011454609) (lf 139651667755084) (lf 123708011454609) (lf 123708011454609)) (lf 44535388921869) (lf 3457393) (lf 819740900799725596))) (node (node (node (lf 81000833945388945089052676) (lf 128654403862572) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 13154844740) (lf 3154468903) (lf 3154468903)) (lf 140202833862863) (lf 128654941184052)) (node (node (lf 83418980840616371454885892) (lf 128654940880948) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106115288719541) (lf 7231844334202947633172) (lf 106115288719541) (lf 106115288719541)) (lf 25233924184) (lf 139653010219104)) (node (node (lf 88521223397525) (lf 981896881838325824) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624729795) (lf 936849888703545382) (lf 13624729795) (lf 13624729795)) (lf 3473717) (lf 1053954473191899160)) (node (node (lf 55528357404707) (lf 123152819290196) (lf 55528357404707) (lf 55528357404707)) (lf 7449862223) (lf 85770966892555) (lf 1144019868937879580))))) (node (node (node (node (node (lf 548899) (lf 918820093407363100) (lf 548899) (lf 548899)) (node (lf 10773132750418740527108) (lf 8053882964) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 16040714439) (lf 810731505138958360)) (node (node (lf 95118293049477) (lf 119858310971436) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819243183) (lf 14899675230) (lf 12819243183) (lf 12819243183)) (lf 9371954918371161129118) (lf 100064618512438)) (node (node (lf 99516339626117) (lf 918836590779400246) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639129) (lf 6493992585651732906004) (lf 12416639129) (lf 12416639129)) (lf 140204243271870) (lf 17046757478)) (node (node (lf 88521223348365) (lf 918839885153534016) (lf 88521223348365) (lf 88521223348365)) (node (lf 8338874188302428700867) (lf 891817192172601406) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 3162431) (lf 83569595285528))) (node (node (node (lf 1409359877) (lf 1008892086491807772) (lf 1409359877) (lf 1409359877)) (node (lf 12416589991) (lf 15705260144) (lf 12416589991) (lf 12416589991)) (lf 1728707) (lf 810733703893778460)) (node (node (lf 1433739) (lf 102266661666868) (lf 1433739) (lf 1433739)) (node (lf 11879702701) (lf 828750301493461000) (lf 11879702701) (lf 11879702701)) (lf 128658095751330) (lf 12483387512)) (node (node (lf 1253401) (lf 105565599203392) (lf 1253401) (lf 1253401)) (node (lf 1432179870104141854) (lf 828750302432985110) (lf 1432179870104141854) (lf 1432179870104141854)) (lf 3547567) (lf 1144000077459849240)) (node (node (lf 14966595743) (lf 1053965470992695360) (lf 14966595743) (lf 14966595743)) (lf 1695943) (lf 3195211) (lf 1144037460855750680))) (node (node (node (lf 73735) (lf 810742497637990444) (lf 73735) (lf 73735)) (node (lf 102816082665643) (lf 17046634596) (lf 102816082665643) (lf 102816082665643)) (lf 1777753) (lf 810742494416699403)) (node (node (lf 5436088337) (lf 918833286741590068) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 1071957875511640072) (lf 12550824083) (lf 12550824083)) (lf 1071985919098699946) (lf 112159246712908)) (node (node (lf 119309428007061) (lf 12483067988) (lf 119309428007061) (lf 119309428007061)) (node (lf 9371810785588751548590) (lf 7453367393773962166294) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 3522841) (lf 8264952076524132401176)) (node (node (lf 106113677910173) (lf 119860458455116) (lf 106113677910173) (lf 106113677910173)) (lf 129206375243971) (lf 3514795) (lf 1144008873821437980))) (node (node (node (lf 221195) (lf 1144019870011621420) (lf 221195) (lf 221195)) (node (lf 1351106279510458380) (lf 87970862596116) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 1794205) (lf 918833289358835764)) (node (node (lf 10403111059) (lf 119858848006196) (lf 10403111059) (lf 10403111059)) (node (lf 170428463505446) (lf 882806691430170636) (lf 170428463505446) (lf 170428463505446)) (lf 2023635) (lf 17046339595)) (node (node (lf 120409073901723) (lf 15704997988) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115624272048) (lf 7674593220167616217120) (lf 106115624272048) (lf 106115624272048)) (lf 3309863) (lf 864774696976515096)) (node (node (lf 8265006124671624741008) (lf 112158240014412) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 14027432077) (lf 3408249) (lf 119859250954268)))) (node (node (node (node (lf 1204357) (lf 1008892084881096732) (lf 1204357) (lf 1204357)) (node (lf 12148121765) (lf 17047568468) (lf 12148121765) (lf 12148121765)) (lf 62128917192781) (lf 864774700399067160)) (node (node (lf 7526974222789667537028) (lf 119858311135276) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 5903624711100845686792) (lf 16040452267) (lf 16040452267)) (lf 1585320401457315872) (lf 112162669387852)) (node (node (lf 810731505810817156) (lf 128655344189494) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953526425) (lf 882806691967041556) (lf 12953526425) (lf 12953526425)) (lf 3162371) (lf 8053981195)) (node (node (lf 2214846487) (lf 105559827841088) (lf 2214846487) (lf 2214846487)) (node (lf 55531042086981) (lf 936856486981271620) (lf 55531042086981) (lf 55531042086981)) (lf 3408193) (lf 83570937462808))) (node (node (node (lf 2483134469) (lf 85769423978524) (lf 2483134469) (lf 2483134469)) (node (lf 12416589989) (lf 128657893654624) (lf 12416589989) (lf 12416589989)) (lf 186922882998340) (lf 85770967351324)) (node (node (lf 1695879) (lf 128655344173108) (lf 1695879) (lf 1695879)) (node (lf 11879686289) (lf 7969714090555602108424) (lf 11879686289) (lf 11879686289)) (lf 195719848296484) (lf 105562176651328)) (node (node (lf 18143619768329) (lf 128655746875456) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691405471) (lf 7969714098252183502870) (lf 106115691405471) (lf 106115691405471)) (lf 3326217) (lf 7527046284777389129752)) (node (node (lf 12819095703) (lf 105560633278528) (lf 12819095703) (lf 12819095703)) (lf 1777861) (lf 3457357) (lf 128653061914648))) (node (node (node (lf 1122439) (lf 918836590108311596) (lf 1122439) (lf 1122439)) (node (lf 129205167038635) (lf 76974940848136) (lf 129205167038635) (lf 129205167038635)) (lf 66526963769369) (lf 94567060373548)) (node (node (lf 11879456909) (lf 1144026467618357300) (lf 11879456909) (lf 11879456909)) (node (lf 169328347742228) (lf 8781623031379431981064) (lf 169328347742228) (lf 169328347742228)) (lf 140203773485263) (lf 14630838356)) (node (node (lf 7969714099905612644488) (lf 17047175252) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9371806279240076607646) (lf 7674755344256643710998) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 3391773) (lf 810731503863889944)) (node (node (lf 106113677893785) (lf 139652608131148) (lf 106113677893785) (lf 106113677893785)) (lf 129207314800843) (lf 3506533) (lf 8264952078723155656732))) (node (node (node (lf 1269899) (lf 1053954474534076460) (lf 1269899) (lf 1269899)) (node (lf 96768634470564) (lf 96767761055776) (lf 96768634470564) (lf 96768634470564)) (lf 123159933714588) (lf 119858847449095)) (node (node (lf 29139004465171) (lf 1008905280094470196) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802505339063) (lf 5903633724897170210836) (lf 135802505339063) (lf 135802505339063)) (lf 1728691) (lf 14630838374)) (node (node (lf 8043618172539877081226) (lf 15704998000) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1597507) (lf 1071957877122252832) (lf 1597507) (lf 1597507)) (lf 3391789) (lf 864774698184474648)) (node (node (lf 11476967587) (lf 15705260116) (lf 11476967587) (lf 11476967587)) (lf 6376005711) (lf 3506553) (lf 7527136358968959959068)))) (node (node (node (node (lf 1335431) (lf 85769960718364) (lf 1335431) (lf 1335431)) (node (lf 10847144907794593103878) (lf 123159932862560) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12396716473473078771728) (lf 83571944226840)) (node (node (lf 647215) (lf 94566053871660) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 7305577260705321746440) (lf 1450033) (lf 1450033)) (lf 123710025179297) (lf 14631256075)) (node (node (lf 30238650343447) (lf 1008906378532257846) (lf 30238650343447) (lf 30238650343447)) (node (lf 104466155454634) (lf 7969885233938512265236) (lf 104466155454634) (lf 104466155454634)) (lf 3252619) (lf 837755302798655512)) (node (node (lf 4228112411) (lf 105561170018368) (lf 4228112411) (lf 4228112411)) (node (lf 13758931139) (lf 7969930297422576746566) (lf 13758931139) (lf 13758931139)) (lf 3178821) (lf 128657491427352))) (node (node (node (lf 9463472261) (lf 128653330415644) (lf 9463472261) (lf 9463472261)) (node (lf 1351817) (lf 139653682036832) (lf 1351817) (lf 1351817)) (lf 16577716441) (lf 128653330538524)) (node (node (lf 7600842271574581133446) (lf 981890283963154484) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282405043) (lf 7969741112153366380552) (lf 12282405043) (lf 12282405043)) (lf 196819494158374) (lf 112155823800331)) (node (node (lf 48929945329673) (lf 1008918479200059468) (lf 48929945329673) (lf 48929945329673)) (node (lf 140200686117039) (lf 7674638250666331865110) (lf 140200686117039) (lf 140200686117039)) (lf 3211535) (lf 1053936881005592600)) (node (node (lf 53330676293663) (lf 139650862612544) (lf 53330676293663) (lf 53330676293663)) (lf 972891882010476680) (lf 3391829) (lf 837764099160244252))) (node (node (node (lf 9739988966106397196292) (lf 102266124927020) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8633859947400709554314) (lf 12349145096) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 15101272217) (lf 119858310512651)) (node (node (lf 14027202705) (lf 128654940733492) (lf 14027202705) (lf 14027202705)) (node (lf 101167217918116) (lf 7231799293808627335180) (lf 101167217918116) (lf 101167217918116)) (lf 131407344681134) (lf 9060532308)) (node (node (lf 7969822190145161560200) (lf 14631256176) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 175926223028256) (lf 8191210137324945391642) (lf 175926223028256) (lf 175926223028256)) (lf 3178785) (lf 918836588766134296)) (node (node (lf 106113677861009) (lf 1144037464345411660) (lf 106113677861009) (lf 106113677861009)) (lf 8634058124478159274122) (lf 3285391) (lf 810733702887145500))) (node (node (node (lf 42333143965709) (lf 119858310840364) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719399) (lf 114360215797796) (lf 3288719399) (lf 3288719399)) (lf 140202833862875) (lf 98962757812235)) (node (node (lf 46731190542357) (lf 98963563511860) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076626847213796245654) (lf 7305586274501646270484) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 2023607) (lf 14630715403)) (node (node (lf 1279039888305635340) (lf 17047175280) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13624713411) (lf 855785095276511268) (lf 13624713411) (lf 13624713411)) (lf 3309873) (lf 918817892505059352)) (node (node (lf 8338730055520019054755) (lf 123152013983828) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 7449731147) (lf 3416479) (lf 1053947876390469660)))) (node (node (node (node (lf 1597587) (lf 139652607737884) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 15705260132) (lf 819750800901554310) (lf 819750800901554310)) (lf 14027432081) (lf 83571944390680)) (node (node (lf 1302673) (lf 94566053969964) (lf 1302673) (lf 1302673)) (node (lf 62125695672337) (lf 6493929528659879837704) (lf 62125695672337) (lf 62125695672337)) (lf 123709622460577) (lf 12483354726)) (node (node (lf 10671562903) (lf 128657491673142) (lf 10671562903) (lf 10671562903)) (node (lf 1564735) (lf 8191048005539336503318) (lf 1564735) (lf 1564735)) (lf 3326211) (lf 702645111464624152)) (node (node (lf 6375858207) (lf 128657491755072) (lf 6375858207) (lf 6375858207)) (lf 12027736546106338197510) (lf 3260743) (lf 1008889886126374936))) (node (node (node (lf 13221601413) (lf 7527082324569524437036) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 15704457316) (lf 1400875) (lf 1400875)) (lf 1108007568621060246) (lf 85769960259595)) (node (node (lf 2214731785) (lf 864790092555223092) (lf 2214731785) (lf 2214731785)) (node (lf 12550856883) (lf 891813890416492552) (lf 12550856883) (lf 12550856883)) (lf 130857656139978) (lf 128656551280647)) (node (node (lf 10330573015638421438472) (lf 112162669264972) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 140200551866551) (lf 936849887629803542) (lf 140200551866551) (lf 140200551866551)) (lf 3195157) (lf 837768496938385432)) (node (node (lf 53330676293657) (lf 128656551346252) (lf 53330676293657) (lf 53330676293657)) (lf 1486229663507824650) (lf 3318163) (lf 8264916049926136627228))) (node (node (node (lf 1122437) (lf 864785692092792876) (lf 1122437) (lf 1122437)) (node (lf 1417261) (lf 87970325725196) (lf 1417261) (lf 1417261)) (lf 120410684874907) (lf 139649520558124)) (node (node (lf 10134659219) (lf 1008926175378800692) (lf 10134659219) (lf 10134659219)) (node (lf 101167217803412) (lf 8781325796003048243212) (lf 101167217803412) (lf 101167217803412)) (lf 202317723713584) (lf 9060614228)) (node (node (lf 1270031589404983306) (lf 128657894359136) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 106115691389089) (lf 7674584212968361459744) (lf 106115691389089) (lf 106115691389089)) (lf 3195173) (lf 102264782749720)) (node (node (lf 7084274890716363292816) (lf 128656551493708) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 42336231399437) (lf 3482023) (lf 1053942378832248860))) (node (node (node (lf 81000834017453136196747268) (lf 94565516869676) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4228243495) (lf 13289062470) (lf 4228243495) (lf 4228243495)) (lf 17114587355) (lf 98965107114036)) (node (node (lf 99516071190675) (lf 128654941028404) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416639157) (lf 7305631310497920057364) (lf 12416639157) (lf 12416639157)) (lf 25233924184) (lf 15704293387)) (node (node (lf 88521223397517) (lf 8265060184905422045248) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161600707) (lf 972878685722574886) (lf 14161600707) (lf 14161600707)) (lf 3506485) (lf 918817894920978456)) (node (node (lf 55528894275619) (lf 123153356161108) (lf 55528894275619) (lf 55528894275619)) (lf 14966989007) (lf 9060384779) (lf 981896879422406684))))))
set_option maxRecDepth 524288 in
private def p18541 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17b262ac0550879314e020810e98a3077c5e0c46b03cd056e0ca80dd02b5145e038828d016d0906024851683db07b4120459197821642627c287069d31362e484aa9897040c16c4c49841e0b5a089c0e102d50436089800f0219311e146834c988b16041654c4385720c72620c5c909510f961c783e4987f0ae416e4c3d86160b7a61dc4f705e930e60318156986f0adc16d4c3589ee048417a4c33849e0c72618c49317772eec27e4c2f8b7617bc27e4c2d8bce13f2615c5c10b6e10c2614c1bf0925309e1c484a8984b13f4611cbf706ad308614e8266983f0a5426b4c1d81f605e260dc24f0981306623f8508982f093c18b4c1583de095a609c06b00ca2d5a58fc2ad06cd154658f855096af103c1f14b4580ce01940bbc1bd02ed2c7e2f484fc963313cc286419980da033405b4197832e06540cc4197832e2c640ce8b56832f066c0cb819f163d06660cc819716892b9606180b901822b925ffc3a117fe0162608c46308d205b4007808e981f00dc0474c0d8352039c0b54c0b89e6141a604c4570941301e07582b902d5301629480588b7f12942df437f87020dfc27845a38b460e72601c2b705ad2fee02881af016d2fe624c81e697e313cc23c850897b706c40924bd5857e0c725d5c32f016d17d60d985f48bf3042c08980e305ad17de1b8839c8be710242f945f5852a2eaa2f9c5030bbd17ae16585790b1e0d522f1c5430a31177e14a84d8868f04041068022868b0d1c1a245d78a5a01621a3c2950a090bb617683468bab13cc28245d3835e162e06f812486f30dec1bc84f08aeb06642d2434797d203a418e8345068e0a5405ec4f308f21412017c0bd005e09942ba41878076061c2c542f989ee0bca178c2f109d20be22bac0650ae90e7e026839e8b97030c20a4059808e016202dc04700b5015e0238056842b012c10a407f80ca01fa121c0690485056e033815a82bf019c0af407b80ca01ea1cec04d07390e8602683a08433012c10c411b8092046a08cc04902310eee03583ba877b01ac1de43bf80d60efa03ec06500f90916034824482bb019c0ae45c78bd6172a2d5c5f70b5515be2fb856e8a9f17dc2a745158bc614522b0c5e30ac116962f98bfa8a1f17cc28745958be616922c9c5950b2516062ca85808a8f16542a345c58b8e17122ddc5c70b7515562e385548b9b177c2ea45af8bbe16ba2dec5df0b9916d62fc85d28b1b16342da455f8bae16f22adc5d70ab5144e2fa85128a3f17d42af40098a3e002228dc51b0011146628c80088a2b145400445138a260022287c50f00112ef60388bbc851701c4145459780e2165a1e9c07307a5024e036809287ab01cc1ea421f80a6087a12ec07104b90956038825484af01c412b425980e2096212dc07104b504960288124811f01b4047408d80da0232048c06d012105b6037816c82d701bc0b54b9982862fe20d1c053173105060d1805102822f6a2dfc4a3004515c62ef85708b170334036808f08d207822c4c42508c115962df858a864b09fc0258197064a2f542b285e30b1115262f985488acf00245f885668a77007c1cc42178096085a04cc53b0131300624b844097ff166429445e18bc216542c9835c8b4f166c2cec5f50b4d14e60388285016d14d604c85350a7217cc2f185290b3a2ffc1ce43d780e60f5a5ffc00500b12ff604c85350be614a402c4bfb8a6a026202ec04700b907160b881c48bbb002404c85dd0a2515b62df856c97f3037c5f445a38b1a168a29bc5370131158e5fb835c848301a4120426d80da033c136856297ef17a42c84bf597e61d2c46b80f70fa52fce5f980f501f2204a5f9c78b01f61c825f8c5bf0a35149629285ba97df2eec24745e98bd617a229ec53d013116de2fb85b697db0884179458586da03342c24beb8812121a5f4c051035e0bb409245698be615a25f3c5e30ac914b62f1852c97cb035424f81e697c702cc1a74be185962f465e684fa8a6317d429842a597a20a922b1c03d011914760ea836c8a2302f413282a4873f158c2b385110a3a14a42d0839e97bf14e404c439f873e01622bac07b054614c42fa85748a83178c2a045778a3a15da1cfc005073d161603681870b0915362eb854c97bb17cc2b145998be616622eec5f50a6d155e06281c3013217742ab4517813214e428b854102312f6e06f81248a7f17d429f4bd9818a2f4a5ebc51d0acd2f560f6821497a70a8c5e8c0990ae617762f985348b0b00ec046452381420d3a1a4c5230bb905be037816e868f0d2405883468a4f149c2c245258a4a17ba5e7c12105ed2f362f385798bee15e2290c5e90a4216441aa4bcb852e0d525e4c2b705b12f1e0df83568b0717e42c14bc5837a0d5a2bdc57b06ae14842c845458a4a15125e1c551178317ac2bd4bbf803a007c2534bbd83ea0a3c12b4597851a0952145c28b04ad0e561ca80090b2e17cc2874bbb8bd217ac2e14bb986320c7403881ef051a095a5dbc33106312ed618482d69767027c051848709e611022c3c5f30b0d2ec605180b303c1150e2eb8542975f0ae416b4bad815202bc0114bab881202da5d4c4e509d610fa5d3c0df021507a604e80ab03c9078e0f4809f03c52e9605881e488870a2426c443d8886139c21e4ba3889e13f25d0c4fb173f12ac2f385c98bee17225cec41b084202da5cdc29d09c52e660f8828b043d) (ReplayFast.packedGroup 6 0xc3c0ab4d6b837e0d726b4c4711acf13cc6a94d4f8656353a6b2c29d0a41358e6ae83169ac30c6418d80711ab9357e03780710635357616282c700452ede5db8d529ab70cc41b44d598d6619726abc29d06a9355614785069aa70cc42844d5183a60daa6a7c4f719a1353618f850a9a970afc19f83189a9303ec1664d47978605ea2c8c0fb0b210f8e207807907c516460de829d0b2117ae14e82010bd535160fc8be09a87111c2c04d4182fa05b269fc1bd091d34f60dd81749a7706fc65441f183e20c5a69cc31d06320a3412b4cf1837a33c269bc4ed062d262607a8bc302f1219e4c4807910cd34d615f833b062d148629084fa98830d3418b4751871e31022e7c0f70ea116ee2dd85ce8b6b16d42f24d3384022e82644c20119112f2e18f8bca88bf117c2784d318402328a697c20115e5322e645857c9a5b119c3e94d2b807a024a694c2010595349e6748a349a4b03b45cf4d23807a023a690c449173d16ee2dd84349a3f0e3c68f4bb789d22eda68fc0fb19fb0b3467e857e9a3b0e3c65e4cd799ae142268dc1a1034a0c6a68cc2bf067a0c5a68bc317035605b2378c4650de1345627984f09a2706f40dc879e979b2f3427e4ce199c21fd2688c0b306991c860de87209a1f03b466f4d0d823e10f20b7c01d02dd342e22484fe883f107c05b4d09884e008a683c56309f10f5e21985bb0b9d0976202828f04ba00841eb44eb89d6139421d4d0585ea06a4073816c9947328c27f457b8af60b32681c5e709f5340607d8cff837a05ea67ec5bb086533ee07d80f90e4d33d607d8cf499f3008c1638cf7885213c267ac1bd0b2133ce07d8591859a16441ae4cf186ba2fde5fb84fa99df112421a4ced856209d2675c2ad04e933a6224869499cf20ec07d8a1099cb068405b471d81f203ec38e4ce3888e3152670c1bb0ed9337e0de817499bb0abc13a441581861052657c44f192d0d1e109834698c700a46314c1188d63042145c3eb051511760d6845c80fb06b4657402d805a01f266dc2b9062d2ef625d8bbc842f12c410b4bc397860b3266cc40f0919335e274831699ab08041344cd38bd213ea668c2bf05e5333e22384f8999b0cd464c4ccb88aa10f2664c0c1042d331e27782f6998b0ae418c40d181a202425ffc405051e12f426b421797fe085a661c4f3084a11fc21d4cc180820442607c4af1902137a1ddc1eb04fe0852065c0cb181d0dce22486ac85170dcc1ed83ba83e307c4145445d8806117424345dd81ce2fa226ac4a3078e12fa269c4d3016a13520cac24f04dd037603380dd032a177265fc0af013a0154027801900160e6421183b6997b324427d417f82fe023a308c4690c21329e65385ee8a4b149427e4caf88ba05b2653c5c509252f9e2de8cae893f127c13e456187e6329a017c26503d609dc0178cbd06a214cc2b08be718c6085416482e1062132f6132807a89330a741ae427d893231520f6c05514e502ee13e81ec80fb05cc05d807c997713cc3104cb989de13a422245258a4a10ba65bc47118a9090606082770b4a0904294800100ad1abe357829d0dbd1ace386829d0d652f465e882cc8baf05942eb4cb1996213fa65ac579059932ce23c86209963179c2db8434995f17b427c4b6989d61394220414b815602740a54b3b967604bc5b44cad992213fa655c2e306ad052e0a581e699532fbc27f4ca786ea0eea652c65d0d0208043814ca38bce15e41654ca18156027409381e719252ffe003800317fd324e028804f19253116294859907392bce62284aa959f01540278acf09622b2254ec0af015601540288ca1090d2a4e0298051009e2a4c54e813715e52a4e029804f026604b45494ca1884a110264fcac302622a82649cafb19262a54028804f193b04a45504c9380a22bec0278aa695f72bec097813515e92bee57d812b164d2cf62338614957f0cc41b546278c4e324a1cfc05500a2013c59e8abf025e2daa10bc39f042d326e27584ef03ed175e15f83188b6707ac1408216882b10542eb85b2993313d42834c97837e30921c2c40509720e141ea4c95992a325c38f80f91021325e07a80fb0f0d32563a487d101ee2352649c6010c2603ec30246279926189c07c862e992703dc07a866a992331042f34c8f89ee13c2646c4f5066a1422644cc89191716f42554bcd979a0b3a644c57d059d145e0d28516990f13dc21d4c85811609c229dc00f0a75320e0fc84aa9903171c2ed4c45988a174263fc20f05bd31f6238849098f70c7c2834add81da10c256bcc7b15ba0f6c56b4c7b87ba0f7c5a44c7983b60db263bc4710992142a63ac38f095131ce1c7842e98e3115421f46a7889a1a6e07c85808d2b03ec2c0c2cd0b0219862f884fc8c5730ac247460d81ea0b320c6c6a7061e0c243068661031a18ac07a82cd0afe16ec34a844d08610636330860d031a075434d8ba30bce15e416680f90d290636036801b001a01bc087818c98db01c40368c6c98df01cc037842508fe1182636c2ad04e131ae0a1814182820da2634c20f04e5149e17484fd0a4e17c25cfcc2f08611ab65cf84f88d3301cc0378699084a118423f86ac83e707cc0fa84f098cf035c2114c65809607ac2874c6383d6081a630c10505bd317e0d280b698bb034c0d380b683df07bc12a4c5b874a008a62ac05118a9316628b80b700de0c7262bc4df0692)) (q (ReplayFast.packedGroup 6 0x210236ec7310e2603ec394467d96762af231dc63b0dba03ec33e4df78086044267dc1671989173e18e81ab062d072e0e584a082d733ec2e787d881d703ac0b54df580f2351a6f9c40f092531a6036807118d137c6036807104e537be05380a5069e37920c6c35f031937b619a8bf09bd7310c34c4de989b2130a5eac07100de2f526f3c07300e213126f2cd5f0d310636038806f06360632621c07100de310a143c26b050e0c740d580b69bc7093c0ca8de184e6033c0474ddf841e09ba6eec47f0ba9376e07782cc9873115461c4dd986621a626e5c1eb059533461548cd09b772fdc5e249f9904e03ec4ff478993f2113c3c447a1889211343d04da7902e03e43eb4d71889211343d24d3b860e372a66dc05100aa11025dbc1a703422eda664c335163d32ee198836698f70d542648c7a97cf2f9c2574ca18076024a64fc1f917410b06160802298bb102462e4c8189e612142844b03835a2c0a601c0c1018a03245564bfd88c611ac0b6445f88be0c7203ec24f06360c5c27680eb00fa13125c3c2ff1805085e1fd8216817302e402c4b7b89a6135c2048508967337342844ab98bb6138a54fcc9f027204bc5a047fd8ffa04e40978b388ffb2a7c0988ab883e707cc12a477596f60b8c5c347278e4e26ac3ba81bb0ff91c9e393882903721e9a393c1bf037a1c9a2f1c3fd07e21232175c04900960baa08cc2eb023201242f14539865a336c29c836681af076c23c80d709412fbe090815485cf36f401180ff05b1046617382eb033604625e6cbcd0e6a1124398473b9102224c225873a979b113c22688789717137464084a896ff0ab40ca4b1585fa2f22307c2fd1805156613b8cc8848f09441238d2487e7011c5fe437587e60dd41ce411b833a046a2a0c1b506c235c4247414b96fe0b8c5c540bf81820162000c4f31b7602fc00080150016052c2a0860f09ee0c440878ca08a8315042ac414b8296156458a86150a8311c42a04b1589ee1ba458a84fd0be2164c0008053009e049c0df835d052e0c4465080ed1b4e2f320a5c6e90ab211c402a8051029606fc6658cba8297156458a80010295150602a80511995052e37484fd0be2164c1ab835d04f2067c2f3854f0a8217bc2e2804f008a124c1f780c90b4a14a46518581006201645298a570296296a2a0cb450a812c562798684958706d40a746fd81920d722acc00109e61ad4374855909e613f42f785c51a7e02bc055805500a2190c66585fd88ce121a2acc4f30dd2000435a8d3b0c41150623385fc8a5b113c6e8418f8712102c1db400189e61a1437e86e9017e063c62a847106a201440278015001614b42ac8155021e184c2a08449162a2b0c5a080fb00011566279830f0c4114b662a847100a2013c00a800b036a15040e781110a5a054a2a0c1c30c2514b60da847103860c3c30941c3889232a20c7c6e9017e1bf462a847100a2013c00a800b024e113c08784fd17de2a6205fc4f30e21015e1878154800302fc0c781c30ab214b42a080570002046237ec4f30e2213cc34284f30dca13cc22384fd0bce15e416680f908aa1882374c6fd0dd2375e279805500a2109423f844499a7014c0288c6589da139417b4c05805231946024567811e09d225ecc1b049e34da1ddc1eb0ace0eea12ec4bd04b900be05c802e85db06bc17642b18056015a154c2b1055202da06bcbf1017a0ce419b8401016e035c1b645db99a6176a6eac507051e355418d80eb02d9374e0ee8dcc9847308c27d4dd181ea16026e7c463123d31761448c5c9b9b0ce419b80b69b97018c0908dc988aa054a6e3cb15158604ac5a04ced810633b267bc11d05ed0b061608cf69b8b047c0aa4dc38046058c6b04d77884e0e1a6bac4f71ae932760d28c46991f113c4dd4afb95f62a9c64e8a94965f01bc038831c82df05bc12a445d890e1174581c1b306312be62128c8e850b0a1414484c0955f0ae416c41a98352039c0924aa3857235da54cc12916062a640978af8826b11243ac412982522a8c09a8b2e825304a40958aae87070e0c1e942f9856e0be26e0c2b7191d33de27b8cf69b7f04040114dbd85760af401142c185820b0c0114241809609026ddc6e50e22112437e4db989ee10a416184f0979f13dc5e74db782420bc26dac10305bd2e065c58b8106a62db26d9c0e301ca13c25d5c0e908810cb61968baa9b63058418d4daf80160064027805507320eda6d6c44117b610ea6d5c46b1a4936a6050809f0699369e0fc823c981f0a746074da5850e0d326d1cd9305ad36861c48cbc9b3f0cfc5f84d9d899202f26cdc33117e12b7611282f68b6316dc56e459d8b3a16c26ccc34302c20c626aac3411aaa0c5a5f7c1b517dd05960b283189b2f11c42854d95867e13d40f84d93841a084c0114d259b02119c50c8467111636346c784491a4a119c69888e29a4b363c1b981f908920ae469282dc9b23120c2824d8f88ce28a26c6c46713dd0a9606484db04f60a92668cd51016d07c615f81f119a1362e07c82cc9b130a746b54d878b1e12626c2cc4d0bb1360e14e85e18bc2138a20fc483074e10f220cc419083d36062338a1e9853103c6144c6798ce035c05a82b49aff0a3c6054d7d884e34526bdc427074a0e1a6bcc30d189535de1858c4a9aeb109c2784c47863a311c18c4d73853a137a6b8c4710a1135be27485069adb) (ReplayFast.packedGroup 6 0x308a0cec61518a2067412081b50c4201440298cd309ce17ea120c19d19a6014402984e70c2a314412085fb9b8218120cec6f5033a0906224805500a211546658b4f08e203b4315419d8dea112424486b118a202ac04e805500a6014402785fb03ce18245938b6b16c22a9c27e82e3038617c41fc819d0b2609041ad46f58892185462881b50c42181427e85e70b6e10c40768aaf0c151886028804f08aa055230acc5100a2013c37a80ed1b9218846eb8614996732cc62a4b4180a2013c6ba46f598a22d041648051009e31546bf861f02aa2d0c0e887211bae1bd26bfcc5500a20b240278d210dd211e43108d759aea05525a0c44708aa2e7c30f414b82962d02600c4ef09d23002628cc510dca375c3674c519b4e314464980ed00a2013c6bf8a9e9b4f1bd46eb871098a302ac04e812718a135fe2238b9e9aeb07445a1467d80a2013c33e46b5817a1ba2358c6b51bae1ac2672c25306392e5e1988d5f1c1d2e0e6e68c5c96d30c3c7064b4f809e01440a941f3897e131414781f2868f007c00a8cc7068e2e1a0e5c453039501be0378ce4869714141a740a5814a310c1a54b4789ee11045b484ef0581136e5cb84db17050b066ba82c095b713c4216c42d0856008a56bcad7168e2b6c1f08b4e9a5b380c2028c1a9a4f06ec3f64575849e09c2189c0670ae903ae0d5831301d5332619883168b4f128c1e884c68ac31e8439180fb0e99112e50a844b14750dd62b085a706e9331e17f8bc88b770e3c2dd8c74995b103c2714c8f80c611545f74c3b82420c1c61d4bf986e231125edc1a519012af622a814e951b237c22488d0905320a422488188e2f229c69d871691b704c4546416b82d62af446d8818973306e409c8a8e9687002c00a804f0222054a58cc20b0422008a53aca750e2e1cfa53ac0f501ee229a46dc0f511b91c963928da701ee03d446d47258f1e1c9407d874e91ff113464748fd907228dc6748a0e91eb275c4058ce9138523b647587d1037a22ea3f4c1bf03721fa238bc8ed0fca03e438b48ed81f603d43ac48d791ae0ac2471c1bd01f615ea46bc7eb119303ec4a445a58b4a269c41181b90f4522f63d28773037a1c8a457c4e908811f4e41788f7140a1a54521474b9412349c419472180022a7233dc0df1731085613f82148cf337646f24421834e2fe20ecc42103b117761f685f68b970c0c66440b9804a02e20d0c17d034116761a08dd488bb100c22e42a587e20a9206ec04901b90bb62ee82ec88b30cdc6bf417f819a05fa1facbdb16310a2e1fa83db09160a2c2ce85ca835b06b4070818308b1139e2738cc68b4b16940dd81bf0fed1696390877086b30e3c2248cac856323fc5a188ed11ae11241ac831f056222bc70e4359920213cc1ac850885632d0c47688d711ea0ac445788bd037a1f4c47f8cad071e11b4464435988fe238a158cb4311da23fc22488d6829323fc5a188ed11ae11244718b9f09f217bc2e28d2d1be6232423687d301ee1d2c0a4845514e9052645788bd168623b447f88d7089213e447e8b9f0bde17144718d2d1be623242f385b7085e124c23687d301ee1d2c209848f0cf219ec22a814885030a6c26684de8293102c1c484f90be2164c2f685cd02920edc52d839b056212dc25985290502136c2d28358829305245424d2d915e22f45a188ed037a34b263ec30318b922be48084f311c631f44574e2388e232a2710c1bf0896123a682c4f51a960afc19f8d0498af315c27d4e1f81ee2e7a70ecc251179386e18f8c2498bf13242ed4b6f97e2317c05e4b4388c6238a563cb6f168604bc5634e19898a12fc14784d89c2f110406f8dac83ef094c0fb4b3396c22ccc0978ab49c2b08f4148c291043d384e0d5834c8fab0cd43ea4c5d98ba1422708c1031871383e1988c5d1aa538360eb8c5a98fb11fc6a9450d8992136c63e850c87d7080462643bd87d60f741de4c8796e62ddc1718b308bb7176c26e4c5b85660db23dac7b5190e048c62d4c5d86d20d9c62e8506968f2b5c5a34db7802200740854c5385aa314a1a2c3450a112e660a18b9919020492622cdff07da311204dc09b014a0792684c0e51a110876183821d066636da705c0e102d9068607081a102d9023e01d808e9c130c346da4e07849e09ca702c40f09b9371e6de82dc86030adc180810505b530d615b830118692fb60dc8c24967f13fc09d85450bdd2bd615b8301179d2bbe1078b868fab0adc30782fd85fa2fb41b341d983b230223d0c7a101ee03e43ea47a1902a03d446c47898f421e22550cb3f162604ac56041379b8e2bbc57a813715412bbe099812d15291dde3bb877b08921dfa54fca9f15dd380e12784c49a830f24262416f834205bc55780e11a8116961f7819f0b49317e14a8c5e9c03134c26c84050989157e0158dfe88b311640b64047808e14d210ac2e3042911ce04c855f08e512ee28084bb09e12f5e28284e5097d16ce1f8828317bd168606183f287430e8425885a117ae16ca6ffc0c300b10e86258837107f60e82600cc01088937f616b8bc90082042a6fdc44d089e27da6fcc9a50892263a5b6c4fb0b6a12da577cb6d154e04cc59349ab933226ac22489b6827304cc09b813915dd1fee4cb87fb01f622fa59dc883112a1124450473b979a1cea55ec16b0f211ed627b843e8dbb1b7455e87bb01f21ed255ec0f501ee))) (q (q (ReplayFast.packedGroup 6 0x1ac401a818b0312025404b80bf00f6369c0948035088e040c0ce81970bde151409d802700b214a45ee821905c20c4434f852705720c7c0b286ee832f369c6678034831302fc03d8da7020602ac04e805500a204f410386e903ce2cac2ac8ba30ac61ac209ec6b1031600d205fc6b1006a062c01a810301560274028804f153602ee22881e680f700d4358818b1b4e00d422386b109fa17c42c985ef0a8a17b41a4812902e2040c055809d00aa0144022800b027604f401380bb1656079c5f2849709122d2c5a680c307de37fc20a85290a5614bc1ec85310b1a105c24c807b05022b64189817f163502ee01a80ab020602740ce8da7088e13f42f78545027a04ec013827903ce125c5f28051075e02ec5a88b4907f208e459b80bf0a5216642fb40bb8156040c04e8da7006a111c35884fd0bde151409e813b004e12c413c81e70912125c5f285f10b2617b41a4812902e2014400580c307da37fc20a85290a5614bc1ec85690a62163420b849900f60a0405d8ad702fe065c0c485a0832f01ac0338b1c8313369c01a84470d62014470d8196817702ec028827d03122b7a13ec05117fe06245694279806a01441d983af165a2fe4594420788a200d20c5c1bf08a21ba2094c03502061ac4055809d00aa013c00a800b03be114408586e9031606f4094861f0dc203dc5478aff07660ebc3818b0115fa0e341c98c44825300d422886e903161ac40de80ab013a040c0ef84471a0e13f42f385ef0be2153c2e28593168a34fc249835707de032413c819f0251062e01a8447020618bc31e818b0c4e2e7a0c5c103002a002c085819d0c52053e11a8c3e825301540278a73008e294a01ac0350e0a053c08186190d620274028804f18aa11c4210870708f21b5c3748789037e123c0948c2a829f00d402a804f076e0e243838c5502061864055809d00a2013c23c86d703ce1e240948cb0806b00d4081819d0d620154028804f0c3e1c0c11c870d031619746ac814e83171ac401a81030c3e062c0df81b90dd211ac31e418b806a067411a82390e06040c055809d040e09f45e0820704fa1b1c081861f00a2013c0c581290b761b820c5c1710206187c0ce805300a2013c09682fb164a2c8c54d8b21005200bc0c58ad085f702bc056805500a6013c0998aab154a12c455884d918aa11e423a412d80a2013c09c8a9b025a2a3a13ec09d0016159a103c1030c3e1ac4055809d002a002c0e881df0c7a042c028804f15321b8407b8b98829f081c3fe85e10b1e102c2e48c27076d00d601a81030c2e00d4380819d09f617c42c98239040e053c32c42078d620144027829d0ffa12620a7c19d046a040c055809d0daa11340a7820703be074413e8dae840f1b54226810300a2013c00a800b153211ac085414f820602ac04e8051009e005400581e708ea042c54c4035833a00d411a84fb0bce053c2e486a3187e040c00a800b0dbe042c63a846d0d89053e27d85e70b92053c63a86de829f13ec2f885931b42040c0ce831100aa013c1db8239046a19fc3628d33083a0bea01ac6b1033a13ec2f385c90206015402784ab095207e401a838907ce0c44164814f052e0a8414e83b70816176c26484cb092a081c21986030c3606543054207899217ec02c85290a56166428f820718c6001c1ce8b6c8bf7014c0278acf156d125632f870b032a1aaa219c44f0d690f9e358819d09f6179c2e484a9071212ac0fc85f10b260154027814f076e0a5c14e840b05fe176c264843305f702bc04e805500a6014437480010846110427782fb063e12541f38274892b040c3588bc70c0510ce02a804f076e172420e84330dca31d4366443389ea12542824103833a08d430485fb020610cc33584fb0d62014402785e70be215e42c982cd06ba03b40da8abc8bf7040c2fd86af0c9d182608186e08bf70a5c08185b18db2065434844e78d8206543474475997e07460458274831f000402a805108aa2a7466541039b4e11540818474829f01540278cbd031e2ae2081c05500a2013c66584e70b6207440a780ed020613ec2f38579059a1a122d8c47100a2013c37487210386040c56144e788e2014402784790dd211240e184fd036a179c2d8814e88eb0674186847508aa002c00a81110d6202ac04e8051009e053c0da81e50bf613ec61185e7063e15e416684e68bf71ac42fd8c23063e2fc432145fb8d6203ec611831f09cf2fc43424475833a1ac431e847509ce06d41868cf30d01139e23a86b10c7a0674273830d0d01139e028804f002a002c1648cf502221ba422b814e88eb18f40ce8051009e005400582970d66197418681110d0203ec166857f0af215542c78711157a1ac431e80af015a06d40bd817506ae01d40ac831f0d4a15d418c84d71add10ce186819c83d311246178cee833b31440ce861303d2369c0ce80ab013a11543108b4f03ca03b40818bd10cd507a623a8da6833b31443588051009e18540ce86810c3e139c0f48457169e055407681b506ae0154027858f0b6e10cc1c483b7083a1b1c1c7870283d3067430a868118a2187c028804f03d2040c6e441e9833a314430f81e90c41139e055831f0e221a945578cc50206375c705419d98a2067427386e908a232ca273c19d0dd211d622b8b4f1682013c028815500aa139c665831f17e211d40d08cc50d55139e3588241836a) (ReplayFast.packedGroup 6 0x2e40288ac68173000c2f98368815f11ac013409d800600040fc8bb509de13a466d401580aa014400a407b975e015c3054015888e1102000c00500060ab402b807b088e000430186170c0a080404e400180f60ecc0028233088e002c02b8015021e009c00182ad00a2013c6498aa103aa1ba400080af194a13e42f385ef0af2171405c85410d0902e60028003055a015c07c82010cb6103c08d8648815f01440298003000a002c02b8015021e324c1b082f1190e040c345409d80ae187c651860480f7002c02b8015021e001400182ad052e0154028804f076e04dc205861d0c06185c30284e304023612013c0050466015c001802706120054005810b05bd009e057800b002a015c084809d000a000c156808d004e187c31e868101ea297403c86c700f60d8c23486e90376299a03dc0ab013a01440278137192611440f04027804e015c0028003055a1804057800b002a042404e808d0c26189c6908a5d0dd201e43084027804e1a146eb8670804f0014001800b002a015c0848051009e189c6a1813700f60d8c01340af8016005402b8109000a000c156865d0c8a180c31180f5015e01ec22886e91a42193a057c44d0c9d01ee0018051009e04dc1b18a9880af000c028804f00f6076c229805680f7000c1878005015e08cc03d8baf0d2102be37480af00aa01442248621199606d471140af88aa0014001823300aa014405780b9176902be02880050472014c001804f00ae0d84178868b04660ab46528c8680530c2c0ed8368800b00141d98029000a11ac057809d08da108a014c0bb000a102c02a8051009e005400580c10c7a1a0405f81090c3e03d4014860d0e0a1c342be834909ba12c454b8b1702662bda05fc003061e02fa060c0bb000a102c02a80150016030408880db0c4e13ec2f385c917a219d433586050cfe113401484a90bb60e8458b40db800601441878b42818302ec005801502220014205800300aa014c028804f01b60c3c11a862715222c1c5828b0916162bc406082770266085c2ed861c81b7002c00a811100a2013c5a181370c4e18146bf86128177001400183090176127c1b640bb800a036c374804f00060c24029823d03f2102c1d980bb01fa32dc24640fd8dd2000c028804f089e1124671861308e2015c0da8490817717042e185c90bd213e422484ab0da9001607e800500060154028830906da02ec60082d881fb001407e800300aa014c0278129076e0e24184823d03f21ba465f812b025a184c36a844f17cd04b622485248257000c18486e900a2013c0a9805701da06d40f486d50d5a338c23886e91952112423286ce8253013c223800501fa000c0298129061208f464f86d4825303f400286e909f2179c2db800302560db40da8ca908e20114094843082570c24001412981da0b62002c0fd000a13ec2f385b70252111c335842f0cea0e3c33184650ce104a602a804f076e0e2465e867482072e84344400581fa0014081846d1b5d03e609486d4800b03f427d85e7088e15e42e480050daa34a4255864f03f216c2002c4fb0bce040c2bc85c9000a11b407c41299b16185a08dcd2908ca195207cc6bb095634a40fc84e70c9100162bc80030ea2046c0fc8235059e147400280f91976063c30b411b8006014c027823d061e1a6c30b410389f6179c2bc810309f6179c2bc86351a52188c5d081f90c6e06543144103859618346a481f90006014c0278613061e08f207ec0db0e0603f40fc8ca50d4a065438440fd81b62bcc34040bf817e000a06dc003061202fe3888cbb0d4902ee00180150016147463c810a817313bc4574095839e0db203dc00300a2115431081cf168501665538ac509162b02022c05500a232e201ac117033e149a019c44d005703dc2dd402980a62a4c58640278272236c096400785723322002cba10d39000e0818003167a04a2001c03508a21ac46d38035088e1ba40df805900561ac437481bf0156040c04e81e7006a013c00183af1551000e35886e9037e02ac081809d03ce009c09481710256001c001855d0a3e16642a4852b017200145808ae10302056c5a940058206067402a80151bfe0014014803315fe314c5ae403387da0e72003c027025600d435886e9037e02ac081809d03ce01ec6d3844700aa013c022801500160b24087857b1a0e348457f8b01033609fc60185ff07da14d2001c02702561ac437481bf0156040c04e81e700f6067400a81ed0066001c00181eb188a2c046298b5e80671ba40558103013a079c35881bf005600d4013812b033a0054019809518a60ebc57e4095806a0ebc5ad40338056369c0148cbd041100ae35886e9037e02ac081809d03ce01ec0138da7006a111c0ce8055009e005427f85f10b2600ac5558b710256157c57f852917ba314c5ae81eb042a0d5a015c035088e1ac46d3804f09fe17c42c985ef0b8a15142f385790dd206fc0558103013a079c03d8027025205c41b8802b155a04fc06d80330bba166c2cf8543012a3884655811a812b14fc02285ff01fa372c289402b80560dc401a84470d62369c27f85ef0b8a1ba40df8c45092501ee08186b10156027402a8053009e081c37481e7037e2d94552807b16ce02545b1809780562fe204ac3af006901ee3748da7006a111c02cc40b1861009e0298051004e00d408180ab013a04f405d8b22804f)) (q (ReplayFast.packedGroup 6 0x83c2e181df0bf5170e2d285c309f217c42c98c3f06ba0d5c14b831f04ea331401d83a0896f015427c85e70af20ac45f982cc85031ebc306883480ab122c140805486231e2c43e8a0b1b1227ea02ac4f90be2164c18884f90bda0d246d5896f10b201544b943119a4a25bc42c87611b12257a140c311091611ac107825f09f217c42c9828103a20a5c25b87611ad6257a25bc20f03a208e45d7428189f217bc2e284b705021ea451e8a2f18522762140c4f90be2164c2f785c50a8a17b41a485cd00ae1df435f89e113be1b0c4e98281008e03b430a44b78f16282c4df8c2913f50c4627c85e70af20ac416682cb00620c4425b456188a22a1225bca85096e0ed41d583b314ae29fc5fc8a82896f13e42f385c909523602245c77109161fdc70f8992891726b44c9805708da260a1adc60510590a96245810a827f119c50c8a1f06b2272208bc5610f421e32061c4e90a5d011e0df813b027e124c247811701860fbc02384b709660b8c152835a8c3313a429783a5025d0a1e24282868c2f068c11e4615987e24ea23bc4c908ee3532309c7f9037e2092305c60b1a2633844d240278572009a048c2190121072e23d81ca8777012c1dd402f804a00ba308c2b71bf9063e036818e827b310c09e459d8162167206bc45301ad06066af81808c171fd438f81bf1041182602185f88c0b201402b88128c07021466e46018b9e31022ffc4830615029605380a48bbb17744cc45fb941e20e41b187b08bef267c6ab888a8beb13ec2f4c5f10b2617b41a4829d18f635ca2eec81905ce220a2edc3430682042209cc30d025e04e22e1c7eb12920d8c3b045bf9816120c0b245b1836a2afa2cfc4990f8104e609c801d00310c2e279830a8b1b06cc62741df88a211e42c6859f03bd009e1868027155d168610981051879167e20d858c8b37076c6b64393855a0e4a1ffc3ff08020d2a2c6cbf1183e02f20abc15701be05522bdc1af0a1115a6475844911a9159e0d1826e883b059c20e4563941e24046a488388417004410585668abf047c5818cca8abb13cc05b8bfb090a10fa2acc449128d15265018a2f19d220b22a1ca09089a1eb22a0c991089a1dba29fca0f089228da210cdfb084103ae07581ab0227044c16c45398a4e084c10685248a6b0c34708452f89de0af46d6452785ae0b7c083812e8a4b000c09782d88a470ae45d785231c262ee2291c2b9175e305418b42638576098a24ac49504dd147e0868a5c83bf077c25043d3899e0f4a28bcdb30215139e23f8954896335c44fe844f0f19127e05080b50845125e0018cc6890f06cc24344959a4609c2246c0a301660792245cbbf1b6511d65df8db88867331455781591a1d10b625181ea88431e7c2248786883b081c23044199066226403c89dc882f119c6068588882b0f14011440b91ea233a1fcc33b067a02da161c2c319ed062e204818a87db0a7468343e783c629c2178c4f5067e0bc4682430184260c021efc1dd18b50f6e15c8bb50612084c5dc8aaf07430384085439f837637ca1ccc1f916fd0e4e1878c7886c7113470f4335834a148c0f0400b83b6002a196c0fb17a10c962798c1886270c3c58f416f96f6141a048c16f01210c2e5b4820885f70a5c0ca42f1802e07c2173c1b909310b0615382af016d0aa60508ba483bf028c05981de82fb05840be4287890602da13fc40107d109f613e827f07ba0f6c573427f971a0f84574427d95d62e441ef8b8e84f306bc22242639b6e0b7210cc3311abe0c2c279819c842f13cc18781ec81230cc418480911976356c67d82b303c105be23180918662331400382b9061232ec6ad8c49055605ba037c0cf01210006000806e842b00045a3420980022e0a103c001085907b60008b9683d7000416041e980022c620cfc00116dd06760008c5c833700046e34199800234220cbc0010f69063e0008286831700046684189800233e20c3c001167106060008d6282fb00041544165800237320adc0011ba5035e00080d6827b000429c413980020b9a09bc0011b8504ce000832c825f00046de412d80021062095c0011b2504a60008d5c823700046b0410f8002145a084c00118b1040e000819881fb00042fa40b7800202da07cc0011739008e000802280a307e402840db837a1262060c4a31af902fe15c830d189102ee0228c1a813b13d404e40b988fe3232057c1f9015b03b461b40ab889a015a04ec001066a31f204bc4f50fa901ee0fc8e0880af1d4461640559b3a35ca029c24f1a6e380a028c30d175d013e5cf81f901da30fa022c0010b7d009e07f80198002368a00bc001041a364c2518ada802b0d04268850680170c3c1b2400588fe10fa001c001020e36fa000c02700020064005846d073100060028239000a000400a80450466000c0138005055a0d44056805300a2013c00b82df175e2cc45b98ab304aa04bc5ba8b5906c205f45bb8c87064a2d52022c001000a08cc03d40158002000c0fc82df0156005c0568005055a2ebc12a80570172061c1b081b5176a0274057804508e21ba4029804f076613bc274807b002a03b43078055017603043ba80bf05c62ad45be809716f103060028003055a014459a8b3f15aa098c32e40bf95762e1404b8b8881771a2c0e186868173000c00081f9176a0114029804f00f6014433e80b916660e841cf40b9809e) (q (ReplayFast.packedGroup 6 0x13bc5c3830907be114470b83a7016e144c23d81cd094109562288618836713a427781b304f10186184821f041a083c1098061162a0b645578deb025e0af412a83a512e613b40d080b1016a0494239425589da09542cb824b0bbe14ba12ac97303420aac20a41a184aa0f2a030c061043e0c241ba82fd0656175c0d0822105f10bf617e8972866708dc1db42fd843e0bf4106821300c20dd40808333041e165c16984338866112e6f381ea85fb018427b821f05a60bf2219c4a3077e2eb426c4403878e13121bac061043e0b4c184836589ee0dd2147c4030985098625184c6827b128c09e406184c2119c130828f043e083c6f5853305a608340018d25094604042568125074a03b40fc83090342018421e8beb08ba12fa06cccbd0841018669284a3074a111c1d78d7707720f1c1e68563026601840e983b308320364211807513d22d5c2d685c706c90a3e2198260827b12fc262828f0279108e4ff89d50b7628ca1b2c4ab144509a61d78d76825b04b421183e8834306841b24261843e0b4c107821304c2042c070831d047e09a42b5844b0f6515ae2b5858588ca28b22b5c83d0f66291c50a802b13d109a60fc854b03f209a4232856389f2179c2e484ab144910664f38a430b762842134c1f909f2179c2e4856f095610641348898852313e42f385ab0b92158c25582908ac713e42f38c4d14410986299830904c1155e4bc854b97421082299c233043d12b60b0832f865e3312241c4f90bce17242db834f895a10d45044293872e0f041c3421f86120b5c3078deb043e017c1da8618852320cc44c89dd07c628d210fc30905ae13a43078deb05760b7c5d78483047a0a440d1834f043e06740838293057a14be1df897289070c2430782ab05be0b5c6f58baf05760ab412a82b309d213b4277852f033a174c241452f879625ca295c43f07561112241c209074e120c222451389d20ecc1d4852e88e713a427785fd088910ce233895a885f118c4ad43dd8eb206ec3f2437580822b720a2c445028a10ea1a7c291082a087a12dca8b159a2b2c56483dd06e907be3078baf069d06860d08cc4827b07bc26240a184ae096c05080b1016a04f2211c26d0b0910560f0836487df01cc1e3813880bb2b9402e43cb9c0213021dfc4c1098601cc022435b8796118219ac2d705760a22173c5f905bd078605080b103c10a2670a836684c30db419a836684b313b41c3424b816a2f8a121c0d50845010616b82d900822e9a0aec28909ad051e23289e28287182416f413f8b6a13ea08dc899148a0b9c3d6405592fe0e3c4c640518b4a113c226898c806304fc018892100aa248c08d891b089213fc2f38051121d046e018811b0fbe24841588ce9123504fe0188dce823700c4233891e80ff2424485890d06b2241a027c7c301f621f2018c031009e01ee2318a1e809f015403f8031027e13ec2f385c908d2046a018c07f009e13ec2f885930bce153c018805500f6050c4168a2f037a0d5c18f8967061a10ca0a1c13f09f617c42c985e7189a21643f5895f037a0d74186826114e229e41548258827f13ec2f3805180a2313203dc0311a4a259c02a807f09f6179c03d8c4c8237051c49d407f89f6179c2bc80310562046c03f84fb0bce15e469987c31a9221f208dc467143e34cc445407f905a3524501404f935a046c23489ad00fe269c4c9844909f2179c027892e8237155c4c140c9993e30fa03fc03110c634cc1584031828611a409f807f00621fac4af84fb0be2164c2f785c50bce153c0de8b4506ba308c191832112921a842248493038603241f7847280ff24bc018c5fb0061013e224804f189900c609f814300aa11a4158835b09f617942c182eb0be2164c2f3854f17c22f4401881f900fe03bc07d86db140627ec0ff8bc519e20c7c1918297129209d403a808902ee056408d836f0a2a152c0af407f8fd613ec158882d1026208c5e880f317c207fc31d85e50b060bac01884490c7213ec2f385b707b2097c093842f103a0e34289851500c614ac299854b0ad616a402d807f02ba090c1df8a55149e294452c824b011205a420a435b85621fdc1968992828713ec2f3835b00aa158c4ec893b13ca272462681f9187e050c5d7456389f6179c1ad80550b9202fc0a3c94918ea259a0a1c1470286001621284f300090d6e1ad85e309f6179c2bc85630561178e09f835b08c620722b1cd4908c627ba1adc13f0bc613ec2f38579056217c42c9856309e60d6c6a489fb13de2f1423f8605863e14221adc35b1046112440945e3930626b42abcd1d132504fe236846b0aae04fc4df455789f6179c2e48557145e31d44fd45579b1a0d646c044e3881e38146f98cd909c6178c13d81930aad044e60381128bf702fc02a45f7863a173c705405580aa17dc3c584490f46118c3cb45f780aa113422785f71326204c4fd81b918460c7c5f88a0e8bef01542268d8c8b8711243ae45a58ece11243b544b78e8611243a3448b8372184a188c9bd081e27da0efc933081e251207bc8d300ae231202ac0550eaa03dc02a89231236015c236891481ef1f7c70f891a80ab13e42f88593091601540ef84b701ee2fc418f84630bee289a07bc4f90be2164c2f385b70b4a0c4421880f709321cdc1b187c281ef1ebc07b8834896f13e42f885931492227441c82e70f61077e02a848b096e) (ReplayFast.packedGroup 6 0x11b400f804100ba312c27784ed1b6a07e434c8539070e0e244b68979129e0dcc0d3404180ba007c269804100be0ec411b82d709de13b415d83871bce1492020c0eb00820e2406181f90aae07e404b40c381860b5a020c3b708020102075c01f0d3214e402e84d30143128c134409792da2f9c4bc405d803e01cc29c802112e5010624f84d880430f444ad401f812e0ae462180eb004e017400f80bf000e008426a85230162052a010c05d08ca001c07580971886009c01082b9003e101c02080b109b1008600380eb012e310c013805d003e0ae4010814b16063432010c127012e310c0758027000e059402e80a109ca35dc1c4801f0572111c21b8021029711940204021812e310c07580270042049c55780ed175e07e40b2841d090628b2093c05d012e310c0758027003e02fc15c8165000e0fbc1e2852301620102050cc43155e00840cc82b9028a2c0c0d68c4680bb017404b82b9188603ac013801f175e001c11b8453024e072c050412788c612746e2804080bb025c62180eb004e02fc003805d093e148c25183ad0752052c0ce409387a20e1a02ec00701d6025c05f8c43004e2ebc11b823302ca024c55780ed03f20dbc0938455074a0ccc1c4837706f601740b684c90342073425f8a4a8343068450a416d82da073452689ab1676303c52341cd8892069e65e8a3482db06840b68a10834332f4504405d8906096c20c805d0a5216640d084db07f60e720d0c419084605b421a85b90b7a0d2425781a082db281c0b68b8a833b007c15c8041074a157a0b6c9ff1422103c4e04097885e025a097cde104dd025e04b80b388ca256a04bc0070166025a089c0cb0c2d02ce0758165025e31a409c8c4909da13bc23783d1097e3864059840902261182097c96d12e604bc0fc8ba112f104be075816505ae13b40974165842631820a5c3d108560e1a097c4ef09d2256c0f9807307a204e2075c007025e052c15c8baf155e084c1d080eb06322c0c0d28aaf057200a422884a1075210f20a5c42f025d04f62a587b2825f001c0f1872714e104b63568b9f141103ae15c8aaf0742311a050c4630081027e0188a4a812f00c44bc40919702052c3a9408d8162027c15a404182da311a014c1a90ba60c62003c029012e00a41848deb000e11ac06b8029061237ac00383df012202341098041025604bc16c84f3033a082428b8337067211f409e8bbe811b00a41848deb000e0b7c5da84e9033a0cdc0e64041861237ac003801f0026042c12a82d8800f001c02081cf0a6901060038029043216846f5813916d20104184821d041e02340758397034e13a416c80a1016a04b2050c16506ce0aac05041a7833a082419b833907fe0f041f440eb805208645b485a102720084184846f040e13cc0ce820901d6069a10ec02906122ed427784e909da067410480eb0746069c149846e834f12041ad4007805213cc003412d81660f0409640a182ca02dc0ae8369034e142a003c0291bd6087c020820d0426001c011812f08522efc68a400780520c246f5819d0672087c1078041041a0284003801f074a109c09284e7088901066f5802906120874020424b89e6133c6c8421d89e6067419c833703da17fc185813d899e0d2a020c309005237ac279819d03da087c1068213027a03ac020895903df11fc6ee82070b120f4425c812f1a29010610f813d008105062768403025d04f61078309005213cc0f68deb033a08342cb8213067214e400f83a5084e04942228503077d01061848deb043e00a4106821303f213cc0f6813d05b201040cc852b08fe152c030413d843e084c18480291bd613cc0f6819d03f20ce427782bd025e186409283a5088e111423f80618d5a254a014c061061204f463c80290556115c03181db02aa06bc11981ee827b04f40a08a4a834338144ed414182820c2409e853f175e07e427c85e7189a29020a0c973027b068409e8c4300c2009c251802106122abc2d08063033208741e8824b02820c5423085f3097d087610e8a2d143a11244fa412d872e04b210ec1a1061204f45d78c4300c2009c2518aa3017e16840318127074a08741e88d77072e024c11983ad04b60174294859515da2e541de8b9284970c245d7823306cd087609e80610572310c01383a50abe007c1848aaf175e2a8c05f85a102da0c7418c828d043a0e5c1f7812c843b28b4030813d154602fc6218027074a128c1848aaf01da2ebc0fc829109f20ee42f38d770b9216dc1c4834e8343115403041418946100c26283cb06fa0ddc24f83b6827b0184184813d179203fc5c3820d056e2bbc2d08c35043a165c219413d827a0c2416c84e909de0b7c63f80610b4237ac09c802118720e9422a843b03ae08cc1b38597049603f42d38486827b050403085a11bd604e41d28455041e01842d08deb0272128c0108063027a0fbc1bb81a1076d08f62b3823c82832ed403085a11bd604e4031830905f213a427783a508aa0514220858d0281068624f81a080c30c240308279162a0b7c16c8deb0426095213cc2790612018417e82330a390bf603082791bd6083c17e83db0426042c070830907be0b4c18c813308d214ec18e8251065e03e4119836d09360e9c19942fd885e018213cc061176a13a4276846b0a2e017c13c82f9970e0c2419a427980c20c245d78b871bde0aac0e6cbb509d2))))) (q (q (q (ReplayFast.packedGroup 6 0x13fc2f88593000e25bc42c892f0fd6036c4af405580520c0415b80c118de04e2014c041000e00bc01880c318860ae402a80c3057200bc0208baf000e00c4014821308c62abc2fb80dd0742042c18c80e5097602f206ec007018600bc08d8030818700a406e846909f6179c2e484a908c6250c1c789348053001c0188029018611b423381308187001c0188029018611945fb895710a624a43f380db12a1030e0038031005200bc061813192a6250c49a835912a1045623f84f3000a15ec1a240c3884a11fc27984fb00fe17942958583022a181417440518862250a020c2ff000e00c4020802f0186014206ec46312a5030e5f88463063e255c4298d65125102c602b87e306c61d5a028c00700a20bfc186802f0062010423680dc80a3001c17f803100820c34058805109622f3414e8ab903be11342e140b1800e0bfc0188041061a19842c980b10ebe24b44b4895d1b12215a058c00705fe00c402084fd0bce16dc058893d18e6252a058c4fd0bde17143308593000e3244061892b124e0d6405840c3861a04c4061838f1be606fc3ac4131909e24dc6c4875681bb0374098805109622f3427985f4826319842c98131125a182c4b4849910ad04c609381311256249c1ac8924826304c402b875910a21fa424c4131909e1f8c49b875703761262093c93d12c20d644a540dd88ca03264a187e706c61d6a020c02908d600bc014830d0572310c0038041187e07e4106821308c6032422384f308f202f45f880c103122ea45de82ec81932e844f687951c3e206a020c02908c603240178029061a19ec07682b9000e17dc128804101ba111c0178c4308f22fc418f834301f2090425040dd888e150423c80bd087a13241cd813f09650106234804117e20c7c5cf880d17da1e0a020c0410fe625f4015898a819300a423182b90bee0944186802f0052310c003847917e20c7c1a180c9088e03e425081b51846263c226876c8193267461287950372206a02ac0c10a7100a6621802f00520154064853880ab00bc0938c3f042608340fc8007057200a46bc8c4308ce04c45d084670842015418f80dc82630144356899c824f0ae401780c100520ae462181070202011416a8023045a07da06ec0c1026d01563ca8c97142d00a601782b918860154014831f06322abc070801901930ae40604055857200a418f8319061a001c01780550192053c15c831f063206a40f1831702b203b406e848b096219842a8854702ea04ec3f082e3034629b206ec7230f4a337c2a88447000a1e62064c2b900520c7c18c8055061a00bc06e80c905720c7c18c81a902b203b40938131088e113c226800513d504c62a88661173e164c098880f037205d2098ccdf037e12643dd4127824e111c002879308921e0a093c661173e164c398871b01b61e1206ec055061a001c305814f01da056421085510cc205d42c9859e80ab001c186815900aa0144356855109fe07e42f38c3f0b6e03b42188767131a34f43f840558eda049c232899c8053001c02a802901ba00bc08dc2b9188604c206ec3e701ba046c245402980aa001c15c8c43005e00a4098c0c1004d00a65d78aaf057200a40fc813d03c629ac53881310d5a182a09ecba10ed90156003830d00aa037408d848b0962309206ec0dd117a308a08dccaf184635940dc87be81bb359439a8dbb0e250156003830d03c6046c06e812700aa1fe443289a9130a06ec22780790aa205ec52f80ed1a5630fa02ac4fb174232442f781f90b8a30fc076805500a22e7c4bd839f0fe1049e4d7860b134a26042278ba3081e329a06ec7730ed61cb438c876d0ea61d9427d840f00f22e842f385ed0bca324455c81f9040607f42a785ab0692160c1c5829f053230fc1f18e0505d203b41fb80dd02f1046e003830d08ca1da408d81f91336267422786ac8237119461f80ed1336113c5cf898a81d706fc0dc882681870e3c4a240b1800e249204fc5f703ea025e69c8e0b0162095c2e7402f800e027c0178979005e13ec048c5e70b92256c4a7896d18ea11944a0402f812200bc2338097145902d61c783d718e9025e04b8c3f03f22e845124097812200bc00d830d01da289427d85e70b9211b404b89f481431e043c883590f4d024615c8007041e093c0ca82a70c0100be00d830d000e08e411a822d047630fc076802f08d23284048883d114229344db89e9053a01e4530409189f6179c2f885c90b26024404b87910bba284a04bcb9f18ea11343c0402f83c61c9c01788a1149a26dc023c29d14dd00be39381e301da13ec2f385ed0bde17c42e685450b8a164c048809708ca32846268a5f14da29bc5298065005e012c13b826510ce226c39d873d109a011c44a409793ea207c1b1879c812320cc08d89b2803f0224011401b803e11ac00d40418eda1d9c2dd8764804302d4688401b80362ebc62182b9003e312c5578539189234940108237044a08cc003802903f20e942138467008209840508247087a2c0c5d981e7069a2a7c09e809080830ae423383a5005203b422e843d088e04b451640218036007c55782b9000e00840c183188043177c14a8d108037007c010853900e2003400d80410a5d017e2778258804325cc02084a3004212fa020c01f00821a6429c405d83f203b409640418082007c269838100ba101c70c405d80e60df429c4041803e) (ReplayFast.packedGroup 6 0x2be39e88750156220a056cbf317a1027e15f8c3a81370c1463c409783b6114c0908150812711244eb409188fe359a041c27b018a064c5e9406186620dac5d88bb70205017e279816e80bb0c3c6cd869901ad015615888050c1a1df2028c0e91a29011e21484f317563452021c4631449010626884cf016d00be2278134805727ec20789be8053381463b8cd8804f11343ae401b9266252c4a283dd1be500660da835f1b2e123a00bc4fb0bce254c2e4894318ea24d2003c9ff071e2752001c0030032310c15c800715de0bfc5c3820d042607ac00b83470a72011402e8a4a802f0064003801b002e000c2c2401b970e084c17f8aef057213d419f8d4b015e039c17a4007802e11b401784f300320ae46218017000e083c05f8603187e006c1528089008609d413982a7050e05bc282834302122ffc13f401b88ca093c2fb4007805e006415c8c43002e001c186802705b203046be8465013d001e0018007002e11944d18003000e005c234846503c6006c515888f0f3608cc023401b8006005c00c8469000e078c2328baf1456223c3cd8239008d006600b800308ca256200bc017003200a45d78213041a0ae46218539000600ac00d81eb0946292a015c017003200a45578101175e084c10682b91af2312462185391b32017409284f3033203041bf8d2508f21112014c01708ce00a200bc003002e292c0158019002e006c0208bae802f00640158baf0426310c1068055040e2abc15c8d1509e611fc00b82a500a2129a00bc4f30426083415c8c43002e05a40f74055803200ac55782b918922ebc106809700aa010400d4055803200ac5d7820d18862abc1098199057231242fb8d15177a02f4237402b8056000c4bc402b8056000c4b8402b80aa0064003802b056e030402f8061020a03fc5e78c8f0436026c01140618056000c02f80191b6e25646378b870c22084c07081ee80bf00645e4402b800e000c0158455022a2562015c007000600ac4ac40558006118c4ac402b822a111c3b1893f129a25ac01587ec808f03ac023401980aa017c00c82ff005e0c34212847f0122037c295405f846a0bfc01782dd057a13a42778055061a024202ac235005230fc00180ed139a288c05a89f28053000c4ac401985fe13cc01740038032001c577803118d2083c001802905ae31fc02a810502720fbc0a0806104d60e5c02f83a907d1018602a802900c6018202ac01900aa0a9c001846d041e00a416b82bd09d213bc63f8baf15de00bc3018c6905ce050c232808904e6024c1438083087d024e1d983ab050e0fa4222825d0ba60fd202ac00308da0064107802918fe09d404485f880530c3400c800715de00c40178003041e180c634823903a209d46ef8089049a092427980290216066406f82870a5500a616e819b09da0f1c1cb8d7a80070064577800700620154235820f00060b5c2768c690a4e31fc0838db505762ebc1d28619075e00a4098406180322bbc10786171bbd01560308019041e000c16b84ed09d213bc63f800715de00c4634802f00aa041409c80930582121408f8c7080ab001c00c8aef041e00bc0188c69000631fc03082a7055e015416b84e909de2ebc098847f0a56020e2c585d31901015616b84ef00a90186001801915de083c13a81131bbd000e0308019000e2bbc0188c69005e083c04182d1020e04040608045000634541268c9b044e377a041c0610472006410782dd09da2bbc0178007006231a413a8ddf0106021c124819b012602dc1d281b31901024e1e684cf097d018600c800715de00c41078061012602966f1803b1c0d024e1868019041e098c0308aef18d200bc279823904ea00ec085819901be14ac23f80c880c3006410782dd057a13a42778c3f061a2bbc01780610262024623f852b024a2fa4640406188c60322009c12f098a130400983d280ab2fc4228824b0ab901461c0814480830894109820d056e001c27b844b05ee0bcc2518123014a04aa014c20701250066028844700520adc020809100aa13dc0308c43175e2abc5dc81f108ea006410982a502c20cec1bc837f015a3492030c061012225ca02ac029060201840288447056e010400384f7186a2bd40908055014a086c10a837f0045018604880290082365403040ad81f20cca02ac2b701fe015416d409180520adc020809118862ebc10682130896128c29c802900820adc0488baf06ca010401482b70122310c5d7820d042610b40134091812201844ad409180a202b404881f908c6152a056c06100520adc00383010122083405680ff186a112c0528044815b00a40208bc880c30244003802900a208341098061088e11fc2128c6f032d02465c3802880c313d406184fa80ab0474161822302a5014601482b70082014416b820d03f2331c07680551886125c096805d8182365202ac05500520adc02082d703f2018202ac46700a301440208055175e0174557405581220146020802900aa01446828d4b02d21842028c029008202b40288c2c815b015401482b7008202b457c8c6f094a2e1c5e48213074207ba02ac029060201540208baf155e03fc02e80af975e310c15b82f080a317242db8953095602bc02840ad8052010461685c912ce12ac4a481f9015a2e7a02ac0550123024427f40558052001c27a805509fe030e4ab89290bd2214a02ac05508c6)) (q (ReplayFast.packedGroup 6 0x245e880ed0e2d006e69d816a802b030465e401381da34ec36e4011837a103c2f0400d81d232f2004c009001a000c008800b1a6600c40098bd1002a006c6748cf1052e21a40ca89328037201c3f187b9032a0a5c62b80d70a41005640080fb1375004e00587ef12fe33a44bd4011801600c445988c511961f240de84fb114a17c42c9835d09320a5c0ca883e8013002c0068003006232f45d08391071e0e2c00484fb0bda17941a4858305d6004469981ff0026005400d84fb0be2164c2f785c50bda0d242f385790a9e376c67881bd168a2f1428d85190a2a0c8c19085770a9a057c0bb80770a220f845ef8e0507fa124200dc7bb0fca03fc40a40159a6613ec2f38579128a27f440786d310f2376c0ca8515052e315c55c852108220c8c2d94013931a265449380ff10bd004600584fb0be2164c01888b50072234c3e581bd06ba0a5c0ca80c90932040a004c00b001a32f45d0838b071e0e44488801117a224640ff84fb0bce17b42f8854f0b9a164c48b87db01de2d145e283bb16da12d402683fb0b460022008c00311450036006801317a2004407d84630ffd004e00184631185004623189b8801b000c005803109f632f42f8838f0b2600340088015049e065414b82a706aa0c7c02984bd070a38042318012802b118c4a1401188c6262a006c00b001a34cc2318876801b17b41a488b511ba236442088d11aca11dc6b9400b802a0174008830f001613d40f6801a80170054005801100ba003402a830f0066112410b894680ab0174008800d002a002c18784f90bda17bc1a485c5006601541988d5f1976356c5b48297055606d40e480b7091e11c428584c9099e137c51e405592d202fc49c403390422744448895d00f232ec0378a62803702e44a94011801600542108003002100365b4830f00190056005805d0036005415685cb020a017c02a803280bf0cc40ca836b03c2017a02ac02f17a21c744a2403380ba00542e5801b020a0ab4001800b09e600cc227873f066206541b581e102dd005600a805d042e0154084801b089234cc4284109802a017400d8055061e047400180618892229a02ac00b00ba0054030830f0016047402a406180060c3c08e88aa80ab34cc42a40158016017400d800300aa113c00a80611a661cba030c44f00c20cc469987391816103c62f40619a661caa00ac00300aa113c3a687150e82181c39484f3081e01e4158824b0e7e0cc46b3801519020a1c08a833106d6018406a8a6480ab00cc699873a8037045c08882ad00ba172c0018109020a13fc2f38579003601540ca87e30a5a1d5a00dc11706b2017408885cb020a0424156800b0af213e42f785c500360cc40ca836b050206d40574109822e044402e85cb0006002c0828108822f0444156805d0b96002c08b810502361dec6e88800820b018c082411b80ae16044a281950f4603d441141118236044402e800b023e0c3c35682010256192c427886b024621ba095c3590d5a080427c812b0bda32ec1a48297195a21fa095c0bf10b5047e001830f023e13e2091ccbb1ab62da415581c9016e0104090c481079e2f5a08fc039023b13cc0f6411b822e002c08d8d3110d9046e08b800b0d5a080402b8878822f002c00180f68223044408b811d02361ab435382010e5d04761ac811b8d5a08043dd8dd10e61045e088800b0d5a08043df8dd10e690446001800b0066042606481090222230470f874082230d6405781bb0e8504263e583590f9100ce46287cf11a600cc3a340bf881e02fa082c2ad061e08f207cc27b17b102fe54183b3150902c669987b8815f2eec6f9405d801601743a580ad800623ea02ec00b015e017405688290162024e04989c281630ab468f80b080bb017405640af815a002c05782ad015e23d402b80b1941e06544a740af8d5a080405f40ad8006002c04dc8f311ba0d64467409791fe113c06e4039820a229a005c00b015a076c181860f09ee114c04b8bef013600e411482c3022102b60058ded00160c0c307810d02d629a202ecd33008f2f4444180fb0f8d010e64a8bd111aa1d242268b9e801b0ab4675820b01960a22005c00d00160e4c0018043015a0522021c00b055a06542318016801b003400583930006045c5e888d9089a1d32006c00b0726000c0068011992a16045cf88d4801b000c00582ad072613fc2f38579001a00442c08bf3032a042405887e4802305240ca80b1114d003608b82cd11b2015c465400b80160034223805d08f22fc46cd833706721a6407c84a102b60e9c20f84eb008e0492006c0af0ac1002e05780030086076c08d844700c6166c0ab8155022237dc008800d023a06c421c83b701f20aac70a800a823b076c03181550b3630240ec841b18d631e41558bfa8237010c0578457150902be05784631b36005a08ac2b3055619e405b40af861e010e0018463008602bc69988e88227128c201410b861e0c2a084c17114e9041e067818e820b22941ac88c5071e3242064c0c9119503ae0758a3080fb093c03e8cd68207211441f8359108104060ca8e0719da01b404380e5026634b4276804502c630ca07fc2fb195903ae4178ce9140903a61c788dc81cb093c029831b097a10140be40df849e0f2a06ec8d301561d1a06bc31f099212f2064c8ef06b22362061cd33017d03061c788a6817f225443a83591105) (q (ReplayFast.packedGroup 6 0x70437e8492812b13ec47b809511de23642f385c918ea11a4465409591ee23641ac88cb08ca2392049c00311a627dc4fd894513d628046978879005627fc233800c810711a4235800880ff16fc2ea407b85a63302005c3d9001501de50889b5120620ec67a8a3880bf03d40dd8d4680bb1264423404b84fa1b2a024c30306560d9c1158d4e8063005c01840198662006403e4047993a0c6201ac449015d00ce44080fb0f8900be15f8c1680570afc19f8c16805311b40064017800600342368016804f0cc46cc8d551aa6062c283401981ca15d200bc0470032005c00682ad00be11ac01388ff0eed009e00682ad00be11ac014802f004d00a600682ad00be11ac27d85ed069212c41988de51902302c6a884c900c2036426e838f0055009e0138944802f00a40068047003234cc235873b09e60c3c0f68467002d00a6006801908d600a44628449118100a600c800d00520ab402f846b012e12da014c019008e13ec2f68349001a11ac0648033066234946f28c0b00361324702805c803300340238049055a00640148331157e37942338d51038e01844e44029801a119c49a4019808e13fc2f385ed069200640248751009a0ab42f785c5001a00d41988abf08ce06d4025802913d5018602084bc809727f46b4848e806b13fc2f385ed069217942c18751009a0fac2f785c506a200340b8807f05d6049c4a286930069012602384ff0bce00641f585ef0b8a0034024887100960fac436864b00c2213a025cd9b109d0126023801909fe179c3a883eb0bde17142f6834906a200340b8887f109619343288049006a21e2024c75107d6366c4284019808e13fc2f785c50bda0d242f3800d06a2012412f82ad08d6032407b804b0cce01dc00c82b080ef003427f85e70bda0d24024846b01ee03241a885ef0b8a097c452804b8b561d4466c8c13195a38146f9866907fa020a024c04709fe17bc2e285ed0692179c0068049019203dc0258667114a01861988d2500320a5c62b84c9181500661988d51157e32ec0e380410031012e3a88cad1be6229c14b85b08093011c0248d9b1149012602384ff0bce1d446cd88a6808f013402380490126003403080a1089e02ac5004049808e003427f85e70b9201244a0807713c9012602684ff0bde17142f285830bda0d242f385ab008e097c1a8807b012a026c66c8df3195a304c70283fd032609ec06282a317a615cc024804b0d1a161c19382e48137003427f85e70b9201dc51b4095808e01ec27f85ef0b8a17b41a485e70b56097c1a8809519b237cc6568c131c0a0ff40c9827b018a1aa45e94095809a259203dc4ff0bce17240068977149201de6418100806b33646f98cad1c0a138c1fe803501f10186156805f861e0252023c04d008d017606e88c4809b11ac00640478186026a019c06111550036001800d006600c4023804d00ba017c5f081f9009e11945e880fb1a6621da02fcd3317c207e402784650f79017602e804d001a11945e880fb1285017600684650fcd01360198047001a00c4026805508ca239427d85f10b262e840fc804f116e210c6b28499063e06f45f888de80b70b1c0f44055801a11943e6404f849e381c0448085022601b409481810b9e176c02083c30985011e0198031001a017c02a8d3317c207e40238021849e0654703811300da022409481810042041a01cc2971a8a0652019c003009e017401c805b006623f41988bd106262fca02dc04f00ba00e446b8bd0806700cc5e8403980ee016c01c800d08ca1f9c4a18ce912a101de02f839917c1017e059800c80bb013c158805d009a016e198807c809f003401c805b1a66011c02f804f0662357c699807700361cea03bc4650f7a1a5443b405f80be016a027c04f17a1017e6998bd10f6e03ec428405b801a016c232884280b700e4006805b08ca2a3202dc00d09fe179c2db8ba1197a080c0fe84650ce61f34468866f1c3e0e34218874501e20c3c031850f14ae14a402d405d801a015623288e8809b003423288a8808734cc429403988d20032019c39317e5006e125810a801b327c004c00300160024463880317a203ec4de400b800600340058009002b1524158400d8016002403d400b802a006c0058009001a00cc5e880eb01f60c4455c8297053a251c0ca887a806723ac4768569015e23da00ac01b001200543e8882110221124419881b09e6109423f845501d610ec20783a91511006e004801b08c613ec2f3857911c235244f6401b88c6206a00ac00900850036001800b001222ec3fa832d131d0026001800d003600241588805137e33a44e9400980360034004800b0816005415f833f182e013402e88b31182231441f88cb089206f41f64015803600343f180151182231401c8d0a8037006c0068009056200cc02a8bd101f6367c4e140559b3e202a019c00d00360ac440288c917a1006e006800900360afc019804d00aa01766998bd101f621a202acd9f119d013605887c88067378c6198c17001e06ac5fe401b8fc6229400acbd101f624ca009cc1717960652006c003001900462078ab8801b00440048d33002a003419f82bf17a2004c60b80328027004c5e84011802a0024006800b197a0e3c45a82b10f96236400d80111b3e234a00dc297053a0654420400d801200345e880ed003500ce0768d3b17e5005600a8cbd071e) (ReplayFast.packedGroup 6 0x3402008c0110026005c51040138de60272008c9570026004400188e5144200a4015808a80230044009c00311ca22346998a20802300445108a1b13960d644f840119b3e28844d08bf70061002e051800b0026009c0248011014600e45d081f9010500e64ce8953143e2f845fb81f9009e021c00440118092010c50b895300aa271c50f8039002101564a98a1f1a8a013a021c04900aa010c02b802b12860d64674893508da1f9a02bc95500aa022c19f80570892113c04f878280af272402b89ee8117000c2368d0517a20c1c5fa4043816200ac50c4027804e254c2e58016804f366c1988d5f0032009c021808b055a2afc1898bb0811713a466484590662135c6054043804e0cc46af80190b3a05ba013c4f31aa60cc4283840908e2357c01380170032057455f81b5142e070c4f640138016028c021801280c717042ec8491036a138414b8abe804f13d415f8026808728a437c801912b1004e051800b009228a44d1804303f22564511824f032a0a5c03185d10b92164c2ec801309be13b40604063809e273463a89f280870b2c6458a228017028c005888f009234bc511400b8146010c0508049001634cc03184c9133a0a7462b4063805a0cfc64c402d9a66267448e8065053a34cc3758be10a422f4427d8c57157207ec14183230bce17c41f8856f0b261264063853d0a6e15b42988245184205cc016881b002211ac50b400b910e028c024804310c202845d081f90116002c041805480172e840fc808300ca0cfc27a84fb0bde17142f6834905360a840248ba103fe08140fc8885111232f40058099099614341a981b7037e0fcc3998063060e2aea04cce0508da21aa005c065110a13ec2f785c50bda17342f385790ca601243de800b037a376c674850d072a0dc4259408b97ee0d741aa80650322194c62b8ab905060fc4063853d013215942ad832905c2022c35388768143256402488531a66254a021c0a30092028c0218a23014602840548795061e07b44a940a98d4e27b2050c4f30145010e02180171a5e223a021c30309ea07b402189588093000c47380490152210c47080171bda0282054c0030b9602a2024c00311ce22dc024829d108623840268003015e0ac2024c0030562000c4738ab918ae13244708049108602ac4618029015f00ac45440ab881e02aa024c4c9017a0122055c003017a02ca054c01711c1028e0518a24809b013402a40a393ea000c51680a3197a0e3c23689ce814727d440f88e901f62f445164097994622b2045c055001a12240e2406b82e2026c138807910b901a63cd87ab000602ac232877f0f1e0e3c67e84670e49019e46687d700f22122032c09700ca340a010c04f0041019603580650d6e1194368806580d6028c2a780af00ce019403480a908ca000c3398697183a093c318808b190a08e457140a980ce153c03286b90006199460e84670c59028e2b7806500d202fc05180bf0ade019403480a919aa000c05c8664815302a403386570a9e019460e84670c4902fe35e84650dd901ae03583d9018607e405f40c3812e002423386ec817f15e400182cb0ced01ae2d5809700d6030c05f80548147194466a80a2818716ac03580af012e028c3738d330d2600ac32840bf88c61b42057c6ff0de21b0c05785e70b561b6c035c06b00ca0f9200cc3310032093c05f807c8173119433940af89f6025a054c0030c8d028e001866c812f1bdc387806b00ca025c2a985af08ca118c3648b570df5025e051863f00ce01943718c1d012d028e23386f6812f000c34140318062003464f8087849e065470380131be20a5c0678087058e1484057831f1b610156014800d00aa024c65e838f08ce271202ac055012e0d64018800d174207e4051846713e1028e0088297032a119c4a1409780520034001809708ce230a04bc029001a025c2338912812f005c014800d012e119c4be4097805213ec2f885930bde17142f285830bce15e40068be1059a32f423389b90d7207fc10286a7089203cc04b838d0ef20464602845500c6296a02ac055009200a4006846710d5015602a8049001a0d64233887680ab00a4024886d197a0e3c049404980aa012469980030fb2119c47440559a66028c27f80a10006015445b80a9118600a427a85e9012902a6001805711a10156233800300920152053c1f908ca0022051c0a30006012422487cb0006028c224846711a1028627d8003002e333426480a31a6602542f683490142381445484651149028e0018d33016501260b8800d1a662e840fc8009000602cc5fb84651152012404a80db116d01c60388073014e02a46f4407f9012261c0de89d480a3028c279818700fe1344143400589e6109405c847f000a37746618d530a1206bc1d283a7082e119409283d50972014202fc07900bd030626484c08147028c05484cf00fd01ee071807a812b025448140bf830a0c6a05dc3f9005d02ce47988eb016602c447884fb1742179c0fc85c90176231463a80928177013c15840b391e223cc05d88eb001a13d442288ef016613ec2f488b88177119c46f40b391e202840584077800601da058c96312ba02c404980291a3a24da058c9630162000c45580ed01261a9c69d875c8163000c5e888aa815f010405d40ab8e921d1405584650e8102ae3a78cbd071e1d0a050c049002d026e392851e812f)))) (q (q (ReplayFast.packedGroup 6 0x174019802b010d00ce03180990b22020a00ec02700ba007402f8038803b00ac279801d015200cc04f82cd037a15e42c78357063e019a00ec4f3003a142418f85eb0049017603b802700de0b2402e802480ef009c16480cd061e0474014405b818203ec056402980b6020a013c003004e00a4037c01d1acd009e01380a680cf0074284400780aa024c004800719f900e605d80250006015406480b500710136001804c80bb0174014406180e601e403a405d9912027202dc02901f6018a02bc297055a01da013c02b01660d44026805d012a0a7402f80bd00ce103c0138a7b01a22982026c0350145002e1e4800a80930f3c005404382d2002a020c361008500d604a8149012a002c2328034804f0234001805700ce029c0de806f004e319c5704035849e00d40ca8e071be2033c024804d00c201041a08121016d01361a1804c809300d47038df108ce032c0ca80cf011e093c0248d2d050a02dc0b38d1b06362fec11c8010809301f414b8025049e13b460b8107079e130c26484df0bb21d44041403580fe01240488de71c0600d41e8805a8123093c27684a3165e024203fc07f00e2093c27684a301230c740b481e880ff01c470183d108b6016c619407d802e02b400180bd0182118c05780c700fe02fc04b807d00320c7c47180ba80ff02b40608003017a03ec2318091017a02ec03f82cd0af2361c05c40918122025a004c00913f1009600480248063002401840478012011a033c00900cd0046004801080d30024034407f801201fa03bc00900ed00ce004803281a7002467340078012001a066c0090e49032600487fa818f002436540c5801224c2061c0091369030600489c0817f002443940bd8012233205dc009130d02e600489e6815f00244ea40ad80122022055c009107502a600487c4814f002445f40a3801222c2050c009113d027e0048892813b0024450409b801228e204cc009136d025e00489e8811700244bc4087801228ea041c009142901d6004893e80e7002442e406d801225d2035c0091299019600487ec80c7002441e405d8012212202bc0090fad01460048816809f002450840178012292c004804f002e0092027c0091b1d00a60048904803b11fc005401587a2002a004c01500522824004846700390026028804f0052015c07680fb1a7600243ee405797a2013a028c029002a150c0148003192a2e7a027c015005202b2026c1670635012e2788d2d1c060e0c01ace03049e117a012ca47005628cc012800311f226c4503803500aa20c407d8bc319fe25ac03a8a3f0aea0a5c67a4035806a000c47c80fb00be276c0158a33004a26c444b8bc3002500964b5805f004a0c3c025402580d225ac4ed800311f20cc4012836b052e0ab444b80350c1a01e42be89890ae20564133823f06620c6a01ac055106100c669380b0805b2f54017824f017603f4147402b88c6002a00ec01501450036252801d04a60b1402b8d411a2d002600a82e1001a00ac00481f917c202b2015c4650145009e06981e4802f005c00a8a0c802f000c1588015106e347c0a38a28802b000c0138017002a0cb4158401580aa005c00a802709f6179c2e4881d18ea11944024017804e01544098017009a009c27d85f10b2600e404981bd06ae0c7c19289ee802b009c02a804d00060052013c027005301545d080a70015009e01484fb0be2164c2f6834900a200ac170801700aa01340018031005a20ac41087f50c6620bc3e080351ae6355c24c8413081a13340c880268063017404a402d805a33a401c8a0501b621ea016c32d012500a602a804d0006018c00b804d00aa00340288003005200b42248df9140a204446a8cf117c20a740fc804f10f500b602a800d0052000c00b804d00a213f42f38579005a013c108824f03f2044c0c0831f059623b461188ba805b005c0268055001a000c27e85f10b2600a43e9806500621f04232802c80cb003402ec8ed00ba22ea018c06519d200c424c887a80cb33a40de8030806b1fd45cd87c08053000c00b8055009a003401488d5012a231c476803480c700340598093065a2082028c0550006017c00481f900a1017e232800a80a32e840284057858a339202ac467001501465f088ac809b11ac234846300520134006800311c101366cf800308c600240fc8be11151012627284e90091012e0128d5a8093305c2808c1a804b005c1988005064a28a2002c005002e0c3c034835f031a06d400184f300a2302c1928bf10a12074c06680d5099211c44ac8019009200944e68017009a012c41d805f113d01364138df51125012e2078cb500c5009604a80250165012600b80030e4900964668067081e2992002c049002e000c279824b17b607b4002846303aa07745f8819f139a190408a810f00da01aa002c4f303da092c0248017048600940028958804b005c1da83af07560094028806d00e6012a012c0170006074c066810d0e4a026c54a8b11161e2c4c0128bf88093075c00b84f300a207b46378958808f25ac10088b0802f002c23f84670122119400481f908c6323400b8003012e15640584043834a3692000c2a9091a00040f28047067a0c6201cc98f1332000c45a8031132e34cc42f89930056249a018c997009a263a014cd450011009e194856500ca14f2008cafb029a01a2005c0a300160044515401380f2) (ReplayFast.packedGroup 4 0x9457981f9032a029414b8057001208e453440098012032402d8cad081e17642f085c9037a31d4028400b98da0062003c00116fe005a000c017000215d4703822f002e00042ba824f001634d4703800701be08846324007802e0004703800b057e30cc07382110029000600b800b057e30cc1278d19005e01c40128055001a00745e480350022003c01b8089007e02041fc802d0092130c2008bfd000e000402c8a8714fa29c4541828b1501004602a80170016007400682bf1866093c69a8d19002a039c1e58c65003e0214010801118220002010c2290446065200fc0cb02fe004200ac24f1a6a01c400a401d857e30cc1278d3500e2038401d8015808a0f2a006c01700160afc61980710086093c02a8015001a044c00f401580aa0afc127802f05de012c022808104721252005c015001636a402a8017049e01c400e8195092a00f400681130252008c0218c32803b005402a8017004a000c13680350042018c0418d1f012d00560058055002e093c7038575008236942e781af046208bc03d80108017015400b8053097a101400e8071002a093c25e8053080a110c0058494802b093c18b805301020054094401d888615d2009c055003a009c069804f014202ac02e80c3059a15fc2aa802b0136004c02f80b8803b007404e801d004e)) (q (ReplayFast.packedGroup 2 0xe02f800900560034036807500e602c42078003018a360c02a81bd00c9000e02a800d00da01d401580b1081e00240398003000a0344695804714ed0016006800900ca018400b800500561a6452f8031003601a2006c0130013005c012800900ea01ac00180a31a3e0154032400980560154001800b006a) (q (ReplayFast.packedGroup 1 0xc04e4001802e01541648001001600a400381f9059e15f42de84ab0049002612f800580060012000c003000a000c00040058026022a000c0010115) (ReplayFast.packedGroup 0 0x5009a000c04580090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18541 : (runProg 6 (evenMask 217) (s18541,get4 s18541 0) p18541).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h84 h94 h100 h106 h107 h110 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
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
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s18541 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5005,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z882,(R (R Z5773 u63 63) u106 106),Z882,Z882⟩,(R u71 Z2013 71),Z3974⟩,⟨⟨Z285,(R (R Z5275 u106 106) u124 124),Z285,Z285⟩,⟨(R u7 Z1148 7),(R u61 (R Z6547 u28 28) 61),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2441,(R Z4306 u124 124)⟩,⟨⟨Z472,(R (R Z5414 u53 53) u63 63),Z472,Z472⟩,⟨Z1423,Z7077,Z1423,Z1423⟩,Z3255,(R (R Z4682 u114 114) u120 120)⟩,⟨⟨Z683,(R Z5602 u114 114),Z683,Z683⟩,⟨(R u65 Z1701 65),(R Z7693 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3570,(R Z4858 u63 63)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5036 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z997 84),(R (R (R Z5825 u45 45) u114 114) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u100 Z2074 100),(R Z4046 u63 63)⟩,⟨⟨(R u71 Z321 71),(R (R Z5312 u63 63) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1202,(R Z6754 u28 28),Z1202,Z1202⟩,(R Z2505 u128 128),(R (R Z4405 u29 29) u53 53)⟩,⟨⟨(R u107 Z529 107),(R Z5490 u53 53),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1558,Z7188,Z1558,Z1558⟩,Z3333,(R Z4747 u53 53)⟩,⟨⟨(R u71 Z733 71),(R (R Z5629 u45 45) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1791 u43 43),Z3649,(R Z4884 u115 115)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5198 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1044 u29 29),(R (R (R Z5859 u53 53) u63 63) u114 114),(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R u107 Z2239 107),(R Z4116 u124 124)⟩,⟨⟨(R u7 Z340 7),(R Z5363 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R Z6843 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2767 u118 118) u125 125),(R Z4538 u53 53)⟩,⟨⟨Z573,(R (R Z5541 u29 29) u63 63),Z573,Z573⟩,⟨Z1594,(R Z7253 u28 28),Z1594,Z1594⟩,Z3425,Z4788⟩,⟨⟨Z778,(R (R Z5715 u106 106) u124 124),Z778,Z778⟩,Z1898,Z3759,(R Z4931 u114 114)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z5239 u45 45),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1077,(R u61 Z6059 61),Z1077,Z1077⟩,(R Z2347 u125 125),(R Z4260 u29 29)⟩,⟨⟨(R u65 Z418 65),(R (R Z5391 u45 45) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,Z6941,Z1341,Z1341⟩,(R (R Z2902 u54 54) u64 64),(R (R Z4582 u106 106) u124 124)⟩,⟨⟨Z628,(R (R Z5569 u29 29) u120 120),Z628,Z628⟩,⟨Z1640,(R Z7413 u28 28),Z1640,Z1640⟩,Z3491,(R (R Z4822 u29 29) u53 53)⟩,⟨⟨Z806,(R (R Z5747 u53 53) u120 120),Z806,Z806⟩,Z1937,Z3832,(R Z4963 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5010 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z888 u20 20),(R (R (R Z5778 u63 63) u106 106) u114 114),(R Z888 u20 20),(R Z888 u20 20)⟩,(R u71 Z2023 71),Z3990⟩,⟨⟨Z292,(R (R Z5287 u45 45) u115 115),Z292,Z292⟩,⟨(R u71 Z1165 71),(R u61 Z6675 61),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2454,(R Z4346 u114 114)⟩,⟨⟨Z487,(R (R Z5421 u29 29) u106 106),Z487,Z487⟩,⟨(R u84 Z1431 84),Z7088,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R Z3260 u125 125) u128 128),(R (R Z4714 u53 53) u124 124)⟩,⟨⟨(R u110 Z693 110),(R Z5607 u63 63),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1712,(R Z7736 u28 28),Z1712,Z1712⟩,Z3609,(R (R Z4863 u106 106) u115 115)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5041 u63 63),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1002 84),(R (R (R Z5833 u45 45) u53 53) u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u121 (R u107 Z2125 107) 121),(R Z4066 u29 29)⟩,⟨⟨(R u71 Z326 71),(R (R Z5332 u29 29) u45 45),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1210,Z6785,Z1210,Z1210⟩,(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R Z4417 u29 29) u63 63)⟩,⟨⟨Z547,(R (R Z5513 u29 29) u45 45),Z547,Z547⟩,⟨(R (R Z1579 u29 29) u63 63),Z7194,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,Z3351,Z4768⟩,⟨⟨(R u71 Z742 71),(R Z5635 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u116 (R u100 Z1850 100) 116),Z3665,(R (R Z4890 u53 53) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5206 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1053,(R (R (R Z5870 u53 53) u63 63) u120 120),Z1053,Z1053⟩,Z2254,Z4210⟩,⟨⟨(R u7 Z344 7),(R Z5369 u53 53),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1288,Z6865,Z1288,Z1288⟩,Z2825,(R Z4547 u124 124)⟩,⟨⟨Z589,(R (R (R Z5547 u29 29) u53 53) u106 106),Z589,Z589⟩,⟨Z1602,Z7267,Z1602,Z1602⟩,Z3441,(R Z4793 u114 114)⟩,⟨⟨Z790,(R (R Z5728 u45 45) u53 53),Z790,Z790⟩,Z1905,Z3776,Z4941⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5258 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R u61 (R Z6131 u28 28) 61),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u126 (R u110 Z2388 110) 126),(R Z4273 u106 106)⟩,⟨⟨(R u65 Z427 65),(R (R Z5396 u45 45) u63 63),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z6995 u28 28),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,(R u121 Z2957 121),(R Z4622 u45 45)⟩,⟨⟨Z644,(R (R (R Z5574 u29 29) u114 114) u120 120),Z644,Z644⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z7445 u28 28),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z3517,(R Z4830 u45 45)⟩,⟨⟨Z810,(R (R Z5752 u63 63) u124 124),Z810,Z810⟩,(R Z1973 u118 118),Z3860,(R Z4972 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5015 u106 106) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z902 84),(R (R (R Z5786 u106 106) u120 120) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,Z2046,Z4006⟩,⟨⟨Z297,(R Z5292 u114 114),Z297,Z297⟩,⟨(R u71 Z1172 71),Z6734,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2478 u46 46) u64 64),(R (R Z4382 u29 29) u106 106)⟩,⟨⟨(R Z491 u106 106),(R Z5433 u106 106),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R Z1443 u124 124),(R Z7130 u28 28),(R Z1443 u124 124),(R Z1443 u124 124)⟩,Z3318,(R (R Z4730 u63 63) u124 124)⟩,⟨⟨(R u7 Z713 7),(R (R Z5612 u106 106) u115 115),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1731,(R Z7754 u28 28),Z1731,Z1731⟩,Z3616,(R (R Z4867 u63 63) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5045 u114 114) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1008 84),(R (R Z5840 u114 114) u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R (R (R Z2159 u41 41) u46 46) u58 58),(R Z4091 u45 45)⟩,⟨⟨(R u71 Z330 71),(R (R Z5338 u29 29) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1222,Z6792,Z1222,Z1222⟩,Z2632,(R Z4438 u45 45)⟩,⟨⟨Z553,(R (R Z5519 u29 29) u124 124),Z553,Z553⟩,⟨Z1583,(R Z7205 u28 28),Z1583,Z1583⟩,Z3373,(R Z4774 u106 106)⟩,⟨⟨(R u71 Z749 71),(R (R Z5641 u114 114) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u116 (R u100 Z1860 100) 116),Z3690,(R (R Z4900 u53 53) u63 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5225 u29 29) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1064,(R u61 Z5967 61),Z1064,Z1064⟩,(R u107 (R u100 Z2273 100) 107),(R Z4215 u106 106)⟩,⟨⟨(R u71 Z364 71),(R (R Z5374 u45 45) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1317,Z6902,Z1317,Z1317⟩,Z2866,(R (R Z4559 u45 45) u106 106)⟩,⟨⟨Z595,(R (R Z5559 u29 29) u45 45),Z595,Z595⟩,⟨Z1606,Z7284,Z1606,Z1606⟩,Z3454,(R Z4798 u63 63)⟩,⟨⟨Z797,(R Z5732 u114 114),Z797,Z797⟩,Z1914,Z3783,(R Z4946 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5265 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R u61 (R Z6311 u28 28) 61),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2401,(R Z4282 u45 45)⟩,⟨⟨Z447,(R Z5401 u124 124),Z447,Z447⟩,⟨Z1388,Z7039,Z1388,Z1388⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4635 u45 45) u53 53)⟩,⟨⟨Z652,(R (R (R Z5582 u29 29) u53 53) u124 124),Z652,Z652⟩,⟨(R u1 Z1663 1),Z7469,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z3531,(R Z4834 u53 53)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5765 u45 45) u106 106) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1987 7),Z3864,(R Z4981 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5020 u63 63) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z942 u20 20),(R (R Z5819 u45 45) u53 53),(R Z942 u20 20),(R Z942 u20 20)⟩,(R u100 Z2057 100),(R Z4030 u115 115)⟩,⟨⟨(R u7 Z317 7),(R (R Z5302 u63 63) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1186,Z6744,Z1186,Z1186⟩,Z2489,(R (R Z4392 u29 29) u45 45)⟩,⟨⟨(R Z515 u43 43),(R (R Z5468 u106 106) u115 115),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7179,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z3323,Z4738⟩,⟨⟨(R u7 Z720 7),(R (R Z5616 u63 63) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1763 u106 106) u114 114),Z3642,(R (R Z4880 u45 45) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5053 u53 53) u63 63),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5850 u120 120) u124 124),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R u107 Z2233 107),(R Z4107 u53 53)⟩,⟨⟨(R u7 Z335 7),Z5345,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1268 121),Z6835,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2757,(R Z4523 u45 45)⟩,⟨⟨Z564,(R (R Z5536 u29 29) u114 114),Z564,Z564⟩,⟨Z1589,Z7244,Z1589,Z1589⟩,Z3385,(R Z4781 u120 120)⟩,⟨⟨Z770,(R (R Z5709 u45 45) u106 106),Z770,Z770⟩,Z1871,Z3712,Z4926⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z5231 u29 29) u53 53),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1073,(R u61 Z6007 61),Z1073,Z1073⟩,(R u110 Z2325 110),(R Z4230 u114 114)⟩,⟨⟨Z386,(R (R Z5379 u106 106) u120 120),Z386,Z386⟩,⟨(R (R Z1337 u94 94) u122 122),Z6910,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,(R (R Z2876 u115 115) u120 120),(R (R Z4574 u53 53) u106 106)⟩,⟨⟨Z599,(R (R (R Z5564 u29 29) u45 45) u124 124),Z599,Z599⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z7401 u28 28),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z3471,(R (R Z4816 u29 29) u106 106)⟩,⟨⟨Z802,(R (R Z5739 u53 53) u114 114),Z802,Z802⟩,Z1924,Z3827,(R Z4951 u63 63)⟩⟩,⟨⟨⟨Z267,(R Z5270 u106 106),Z267,Z267⟩,⟨(R u7 Z1137 7),(R u61 (R Z6455 u28 28) 61),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u107 Z2433 107),(R Z4297 u53 53)⟩,⟨⟨Z456,(R (R Z5406 u114 114) u124 124),Z456,Z456⟩,⟨Z1392,Z7049,Z1392,Z1392⟩,(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R Z4644 u45 45) u124 124)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5586 u29 29) u63 63) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R Z7589 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3564,(R Z4851 u45 45)⟩,⟨⟨Z864,(R (R Z5769 u106 106) u115 115),Z864,Z864⟩,(R u7 Z1995 7),Z3881,(R Z4988 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5006 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z883,(R (R (R Z5775 u53 53) u106 106) u114 114),Z883,Z883⟩,(R u71 Z2018 71),Z3982⟩,⟨⟨Z287,(R (R Z5276 u63 63) u106 106),Z287,Z287⟩,⟨(R u7 Z1149 7),(R u61 (R Z6551 u28 28) 61),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u107 Z2444 107),(R Z4307 u124 124)⟩,⟨⟨Z478,(R (R Z5415 u120 120) u124 124),Z478,Z478⟩,⟨(R u84 Z1425 84),Z7078,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z3257,(R (R Z4686 u114 114) u124 124)⟩,⟨⟨(R u110 Z685 110),(R Z5604 u53 53),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R u65 Z1703 65),Z7714,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3572,(R (R Z4860 u45 45) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5038 u53 53),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z999 84),(R (R (R Z5826 u45 45) u114 114) u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,(R Z2080 u120 120),Z4054⟩,⟨⟨(R u71 Z322 71),(R Z5317 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1203 u20 20),Z6760,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u121 Z2550 121),(R (R Z4410 u29 29) u120 120)⟩,⟨⟨(R u107 Z535 107),(R (R Z5495 u53 53) u114 114),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1559,Z7189,Z1559,Z1559⟩,Z3335,(R Z4748 u120 120)⟩,⟨⟨(R u71 Z736 71),(R (R Z5630 u45 45) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u100 Z1792 100),Z3651,(R Z4885 u53 53)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5200 u45 45),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1048 u29 29) u53 53),(R (R (R Z5860 u114 114) u120 120) u124 124),(R (R Z1048 u29 29) u53 53),(R (R Z1048 u29 29) u53 53)⟩,(R u107 Z2240 107),(R Z4118 u63 63)⟩,⟨⟨(R u7 Z341 7),(R Z5365 u45 45),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R Z6844 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2769 u118 118) u125 125),(R Z4539 u53 53)⟩,⟨⟨Z575,(R (R (R Z5543 u29 29) u45 45) u106 106),Z575,Z575⟩,⟨Z1595,(R Z7256 u28 28),Z1595,Z1595⟩,Z3427,(R Z4789 u106 106)⟩,⟨⟨Z779,(R (R Z5716 u63 63) u106 106),Z779,Z779⟩,Z1900,Z3760,(R Z4933 u53 53)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z5243 u53 53),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1082,(R u61 (R Z6063 u28 28) 61),Z1082,Z1082⟩,(R u126 (R u110 Z2377 110) 126),Z4270⟩,⟨⟨(R u65 Z421 65),(R (R Z5393 u45 45) u53 53),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R Z6972 u28 28),Z1358,Z1358⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4583 u106 106) u124 124)⟩,⟨⟨Z631,(R (R Z5570 u29 29) u124 124),Z631,Z631⟩,⟨Z1649,Z7415,Z1649,Z1649⟩,Z3498,(R (R Z4824 u29 29) u124 124)⟩,⟨⟨Z807,(R (R Z5748 u53 53) u124 124),Z807,Z807⟩,(R (R Z1948 u46 46) u54 54),Z3854,(R Z4968 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5011 u63 63),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z891 84),(R (R (R Z5783 u53 53) u106 106) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,Z2030,(R Z3994 u29 29)⟩,⟨⟨Z293,(R (R Z5288 u45 45) u53 53),Z293,Z293⟩,⟨(R u71 Z1167 71),Z6727,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2463,(R Z4362 u124 124)⟩,⟨⟨(R Z488 u106 106),(R Z5424 u29 29),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1432,Z7091,Z1432,Z1432⟩,(R (R Z3261 u125 125) u128 128),(R (R Z4718 u53 53) u63 63)⟩,⟨⟨(R u110 Z696 110),(R (R Z5609 u45 45) u106 106),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1718,(R Z7737 u28 28),Z1718,Z1718⟩,Z3611,(R (R Z4864 u53 53) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5042 u114 114) u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R (R Z5835 u45 45) u120 120) u124 124),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R u121 Z2126 121),(R Z4068 u29 29)⟩,⟨⟨(R u71 Z327 71),(R Z5333 u29 29),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1213 84),Z6786,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R Z4418 u29 29) u63 63)⟩,⟨⟨Z548,(R Z5514 u29 29),Z548,Z548⟩,⟨Z1580,Z7195,Z1580,Z1580⟩,Z3352,(R Z4770 u29 29)⟩,⟨⟨(R u71 Z745 71),(R Z5637 u63 63),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u116 (R u100 Z1852 100) 116),Z3672,(R (R Z4892 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5212 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,(R (R (R Z5871 u53 53) u63 63) u124 124),Z1054,Z1054⟩,Z2255,Z4212⟩,⟨⟨(R u71 Z361 71),(R Z5370 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z6870,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,Z2831,(R Z4548 u124 124)⟩,⟨⟨Z591,(R (R (R Z5548 u29 29) u106 106) u120 120),Z591,Z591⟩,⟨Z1603,Z7273,Z1603,Z1603⟩,Z3445,(R Z4795 u53 53)⟩,⟨⟨Z791,(R (R Z5729 u45 45) u120 120),Z791,Z791⟩,Z1908,Z3778,(R Z4942 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5260 u45 45),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R u61 (R Z6195 u28 28) 61),Z1105,Z1105⟩,(R u126 (R u110 Z2390 110) 126),(R Z4274 u106 106)⟩,⟨⟨(R u65 Z430 65),(R Z5397 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z6996 u28 28),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,(R u121 Z2961 121),(R (R Z4625 u45 45) u114 114)⟩,⟨⟨Z646,(R (R (R Z5575 u29 29) u114 114) u124 124),Z646,Z646⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z7446 u28 28),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z3521,Z4831⟩,⟨⟨(R u1 Z814 1),(R (R Z5761 u45 45) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1981 7),Z3861,(R (R Z4975 u29 29) u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5017 u53 53) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z904 84),(R (R (R Z5787 u63 63) u106 106) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,Z2050,(R Z4010 u106 106)⟩,⟨⟨Z298,(R Z5296 u124 124),Z298,Z298⟩,⟨(R u71 Z1174 71),Z6735,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2480 u46 46) u64 64),(R (R Z4383 u29 29) u106 106)⟩,⟨⟨(R Z492 u106 106),(R Z5456 u45 45),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1485,(R Z7132 u28 28),Z1485,Z1485⟩,Z3319,Z4734⟩,⟨⟨(R u7 Z714 7),(R (R Z5613 u53 53) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1732,(R Z7755 u28 28),Z1732,Z1732⟩,Z3619,(R Z4876 u45 45)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5046 u63 63) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5841 u114 114) u124 124),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R (R (R Z2161 u41 41) u46 46) u58 58),(R Z4097 u114 114)⟩,⟨⟨(R u71 Z331 71),Z5341,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1225 84),(R Z6796 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R (R Z2634 u49 49) u52 52) u59 59),(R Z4462 u124 124)⟩,⟨⟨Z555,(R (R Z5532 u29 29) u106 106),Z555,Z555⟩,⟨Z1584,(R Z7217 u28 28),Z1584,Z1584⟩,Z3375,(R Z4776 u45 45)⟩,⟨⟨(R u71 Z751 71),(R (R Z5642 u63 63) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u116 (R u100 Z1861 100) 116),Z3691,(R (R Z4903 u63 63) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5227 u29 29) u45 45),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1067,(R u61 Z5971 61),Z1067,Z1067⟩,(R u107 Z2275 107),(R Z4221 u45 45)⟩,⟨⟨(R u71 Z368 71),(R Z5375 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1322,Z6905,Z1322,Z1322⟩,(R (R Z2872 u115 115) u120 120),(R Z4563 u106 106)⟩,⟨⟨Z596,(R (R (R Z5560 u29 29) u45 45) u114 114),Z596,Z596⟩,⟨Z1614,Z7302,Z1614,Z1614⟩,Z3455,Z4800⟩,⟨⟨Z798,(R Z5734 u53 53),Z798,Z798⟩,Z1919,Z3784,(R Z4948 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5266 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R u61 Z6323 61),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R (R (R Z2427 u43 43) u45 45) u63 63),(R Z4283 u45 45)⟩,⟨⟨Z450,(R Z5402 u63 63),Z450,Z450⟩,⟨Z1389,Z7040,Z1389,Z1389⟩,(R u121 (R u107 Z3056 107) 121),(R (R Z4640 u45 45) u120 120)⟩,⟨⟨Z663,(R (R (R Z5583 u29 29) u53 53) u63 63),Z663,Z663⟩,⟨(R u1 Z1666 1),(R Z7491 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z3545,(R Z4835 u120 120)⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5766 u45 45) u106 106) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1990 7),Z3866,(R Z4983 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5030 u45 45) u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z945 84),(R (R Z5820 u45 45) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u100 Z2061 100),(R Z4034 u53 53)⟩,⟨⟨(R u71 Z318 71),(R (R Z5306 u63 63) u115 115),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1191,Z6749,Z1191,Z1191⟩,(R u110 Z2493 110),(R Z4396 u29 29)⟩,⟨⟨(R Z519 u43 43),(R (R Z5469 u53 53) u106 106),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7181,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z3325,(R Z4741 u106 106)⟩,⟨⟨(R u7 Z722 7),(R Z5625 u45 45),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1765,Z3644,(R (R Z4881 u45 45) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5054 u120 120) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5852 u63 63) u124 124),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R u107 Z2236 107),(R Z4108 u53 53)⟩,⟨⟨(R u7 Z336 7),(R Z5346 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1270 121),(R Z6839 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2758,(R Z4530 u114 114)⟩,⟨⟨(R Z569 u28 28),(R (R Z5538 u29 29) u53 53),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1590,(R Z7249 u28 28),Z1590,Z1590⟩,Z3386,(R Z4782 u124 124)⟩,⟨⟨Z771,(R Z5710 u106 106),Z771,Z771⟩,(R Z1893 u45 45),Z3713,(R Z4927 u106 106)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z5232 u29 29) u120 120),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1074,(R u61 Z6015 61),Z1074,Z1074⟩,(R u110 Z2330 110),(R Z4242 u120 120)⟩,⟨⟨(R u1 Z389 1),(R (R Z5380 u106 106) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1338 u122 122),Z6911,(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2888,(R (R Z4575 u53 53) u106 106)⟩,⟨⟨(R Z621 u45 45),(R (R (R Z5565 u29 29) u45 45) u63 63),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R Z1631 u28 28) u64 64),Z7403,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,Z3472,(R (R Z4818 u29 29) u45 45)⟩,⟨⟨Z803,(R (R Z5741 u114 114) u124 124),Z803,Z803⟩,Z1925,Z3828,(R Z4956 u106 106)⟩⟩,⟨⟨⟨Z268,(R (R Z5271 u106 106) u114 114),Z268,Z268⟩,⟨(R u7 Z1139 7),(R u61 Z6515 61),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u107 Z2434 107),(R Z4299 u53 53)⟩,⟨⟨Z459,(R (R Z5407 u63 63) u114 114),Z459,Z459⟩,⟨Z1393,(R Z7072 u28 28),Z1393,Z1393⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z4667 u124 124)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5598 u106 106),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R Z7590 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3566,Z4852⟩,⟨⟨Z869,(R (R Z5770 u53 53) u106 106),Z869,Z869⟩,(R u7 Z1996 7),Z3895,(R Z4989 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5008 u53 53),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z884,(R (R (R Z5776 u106 106) u114 114) u120 120),Z884,Z884⟩,(R u71 Z2019 71),Z3986⟩,⟨⟨Z289,(R Z5285 u45 45),Z289,Z289⟩,⟨(R u71 Z1158 71),(R u61 (R Z6555 u28 28) 61),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u107 Z2446 107),(R Z4310 u63 63)⟩,⟨⟨Z480,(R (R Z5417 u63 63) u124 124),Z480,Z480⟩,⟨Z1426,Z7082,Z1426,Z1426⟩,(R (R Z3258 u125 125) u128 128),(R (R Z4702 u115 115) u124 124)⟩,⟨⟨(R u110 Z687 110),(R Z5605 u120 120),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R u65 Z1704 65),(R Z7733 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3579,(R Z4861 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5039 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R (R Z5827 u45 45) u63 63) u114 114),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R u121 (R u107 Z2121 107) 121),Z4055⟩,⟨⟨(R u71 Z324 71),(R Z5329 u29 29),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1205 u20 20),Z6780,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u121 Z2551 121),(R (R Z4414 u29 29) u124 124)⟩,⟨⟨Z540,(R Z5510 u29 29),Z540,Z540⟩,⟨(R Z1574 u29 29),Z7191,(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z3337,(R Z4749 u124 124)⟩,⟨⟨(R u71 Z739 71),(R Z5632 u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u107 (R u100 Z1793 100) 107),Z3661,(R Z4886 u120 120)⟩⟩,⟨⟨⟨Z88,Z5201,Z88,Z88⟩,⟨(R (R Z1049 u29 29) u53 53),(R (R (R Z5861 u63 63) u114 114) u120 120),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,(R u107 Z2241 107),Z4190⟩,⟨⟨(R u7 Z342 7),Z5366,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),(R Z6845 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2770 u118 118) u125 125),(R Z4542 u120 120)⟩,⟨⟨Z576,(R (R Z5544 u29 29) u106 106),Z576,Z576⟩,⟨Z1600,Z7262,Z1600,Z1600⟩,Z3437,(R Z4791 u45 45)⟩,⟨⟨Z780,(R Z5725 u45 45),Z780,Z780⟩,Z1902,Z3762,(R Z4935 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5244 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R u61 Z6083 61),Z1088,Z1088⟩,(R u126 (R u110 Z2382 110) 126),Z4271⟩,⟨⟨(R u65 Z422 65),(R (R Z5394 u45 45) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1362 u25 25) u28 28),Z6987,(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,(R u121 Z2955 121),(R (R Z4586 u63 63) u106 106)⟩,⟨⟨Z635,(R (R Z5571 u29 29) u63 63),Z635,Z635⟩,⟨(R Z1653 u94 94),Z7416,(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z3501,Z4827⟩,⟨⟨Z808,(R (R Z5749 u53 53) u63 63),Z808,Z808⟩,(R (R Z1949 u46 46) u54 54),Z3858,(R (R Z4969 u29 29) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5013 u45 45) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z892 84),(R (R (R Z5784 u53 53) u106 106) u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,Z2038,(R Z3996 u29 29)⟩,⟨⟨Z294,(R (R Z5289 u45 45) u120 120),Z294,Z294⟩,⟨(R u71 Z1169 71),Z6731,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2475 u46 46) u64 64),(R Z4365 u63 63)⟩,⟨⟨(R Z489 u106 106),(R (R Z5425 u29 29) u114 114),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R u84 Z1434 84),Z7103,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R Z3263 u125 125),(R (R Z4722 u120 120) u124 124)⟩,⟨⟨(R Z699 u94 94),(R Z5610 u106 106),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1720,(R Z7742 u28 28),Z1720,Z1720⟩,Z3613,(R (R Z4865 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5043 u53 53) u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R (R Z5837 u45 45) u63 63) u124 124),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,(R u121 Z2128 121),Z4079⟩,⟨⟨(R u71 Z328 71),(R (R Z5334 u29 29) u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1219 84),Z6788,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R (R Z2584 u49 49) u52 52) u58 58),(R (R Z4420 u29 29) u63 63)⟩,⟨⟨Z550,(R (R Z5515 u29 29) u114 114),Z550,Z550⟩,⟨Z1581,Z7197,Z1581,Z1581⟩,Z3353,Z4771⟩,⟨⟨(R u71 Z746 71),(R (R Z5639 u53 53) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u116 (R u100 Z1856 100) 116),Z3674,(R (R Z4893 u63 63) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5221 u63 63),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1056,(R (R (R Z5872 u63 63) u120 120) u124 124),Z1056,Z1056⟩,Z2258,(R Z4213 u106 106)⟩,⟨⟨(R u71 Z362 71),(R Z5371 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z6874,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,Z2832,(R Z4550 u63 63)⟩,⟨⟨Z593,(R (R (R Z5549 u29 29) u106 106) u124 124),Z593,Z593⟩,⟨Z1604,Z7275,Z1604,Z1604⟩,Z3446,(R Z4796 u120 120)⟩,⟨⟨Z794,(R (R Z5730 u45 45) u124 124),Z794,Z794⟩,Z1909,Z3780,(R Z4944 u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5261,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,(R u61 Z6299 61),Z1114,Z1114⟩,(R u126 (R u110 Z2394 110) 126),(R Z4275 u106 106)⟩,⟨⟨Z440,(R Z5399 u53 53),Z440,Z440⟩,⟨Z1373,(R Z6997 u28 28),Z1373,Z1373⟩,(R u121 Z2962 121),(R (R Z4627 u45 45) u114 114)⟩,⟨⟨Z647,(R (R (R Z5576 u29 29) u63 63) u114 114),Z647,Z647⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z7449 u28 28),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z3524,(R Z4832 u114 114)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5762 u45 45) u106 106) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1984 7),Z3862,(R (R Z4977 u29 29) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5018 u106 106) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5788 u63 63) u106 106) u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,(R Z2052 u36 36),(R Z4018 u45 45)⟩,⟨⟨(R u7 Z306 7),(R Z5297 u63 63),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),(R Z6738 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u110 Z2482 110),(R (R Z4384 u29 29) u106 106)⟩,⟨⟨Z493,(R Z5460 u53 53),Z493,Z493⟩,⟨Z1487,(R Z7133 u28 28),Z1487,Z1487⟩,Z3321,Z4735⟩,⟨⟨(R u7 Z716 7),(R (R Z5614 u106 106) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1734 u36 36),(R Z7759 u28 28),(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z3620,(R (R Z4877 u45 45) u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5051 u53 53) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5842 u63 63) u114 114),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,(R (R Z2162 u46 46) u58 58),(R Z4098 u114 114)⟩,⟨⟨(R u71 Z332 71),(R Z5342 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1232 u120 120),(R Z6808 u28 28),(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R (R (R Z2635 u49 49) u52 52) u59 59),(R Z4466 u63 63)⟩,⟨⟨Z557,(R (R Z5534 u29 29) u45 45),Z557,Z557⟩,⟨Z1586,(R Z7228 u28 28),Z1586,Z1586⟩,Z3382,Z4777⟩,⟨⟨Z758,(R (R Z5650 u120 120) u124 124),Z758,Z758⟩,(R u116 (R u100 Z1864 100) 116),Z3696,Z4921⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5228 u29 29),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1070,(R u61 Z5983 61),Z1070,Z1070⟩,(R u107 (R u100 Z2277 100) 107),(R Z4222 u45 45)⟩,⟨⟨(R u71 Z369 71),(R (R Z5376 u106 106) u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1328,(R Z6907 u28 28),Z1328,Z1328⟩,(R (R Z2873 u115 115) u120 120),(R (R Z4566 u106 106) u114 114)⟩,⟨⟨Z597,(R (R (R Z5562 u29 29) u45 45) u53 53),Z597,Z597⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7310 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z3456,(R Z4809 u53 53)⟩,⟨⟨Z800,(R Z5736 u124 124),Z800,Z800⟩,Z1920,Z3789,(R Z4949 u120 120)⟩⟩,⟨⟨⟨Z247,(R Z5267 u63 63),Z247,Z247⟩,⟨(R (R Z1128 u94 94) u118 118),(R u61 Z6335 61),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R u107 Z2428 107),(R Z4290 u114 114)⟩,⟨⟨Z452,(R (R Z5404 u53 53) u114 114),Z452,Z452⟩,⟨Z1390,(R Z7043 u28 28),Z1390,Z1390⟩,(R u121 Z3057 121),(R (R Z4642 u45 45) u124 124)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5584 u29 29) u120 120) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R Z7502 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3546,(R Z4837 u63 63)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5767 u45 45) u63 63) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1992 7),Z3868,(R Z4985 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5032 u45 45) u53 53),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z948 84),(R (R Z5822 u45 45) u63 63),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u100 Z2067 100),(R Z4038 u120 120)⟩,⟨⟨(R u71 Z319 71),(R (R Z5309 u53 53) u63 63),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1197,Z6751,Z1197,Z1197⟩,(R u110 Z2495 110),(R (R Z4398 u29 29) u114 114)⟩,⟨⟨Z522,(R (R Z5482 u45 45) u114 114),Z522,Z522⟩,⟨(R (R Z1498 u94 94) u125 125),Z7182,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z3326,Z4744⟩,⟨⟨(R u7 Z723 7),(R (R Z5626 u45 45) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1787 u36 36) u43 43),Z3645,(R (R Z4882 u45 45) u63 63)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5056 u63 63) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1017 84),(R (R (R Z5857 u53 53) u114 114) u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u107 Z2237 107),(R Z4114 u124 124)⟩,⟨⟨(R u7 Z337 7),(R Z5348 u53 53),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1271 121),(R Z6840 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2761,(R Z4531 u114 114)⟩,⟨⟨(R Z571 u28 28),(R (R Z5539 u29 29) u120 120),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1591,(R Z7250 u28 28),Z1591,Z1591⟩,Z3388,(R Z4783 u63 63)⟩,⟨⟨Z774,(R (R Z5711 u106 106) u114 114),Z774,Z774⟩,(R (R Z1895 u45 45) u53 53),Z3754,(R Z4929 u45 45)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z5233 u29 29) u124 124),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1075,(R u61 Z6031 61),Z1075,Z1075⟩,Z2336,(R Z4246 u124 124)⟩,⟨⟨(R u1 Z398 1),(R (R Z5381 u63 63) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6912,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4576 u53 53) u106 106)⟩,⟨⟨(R (R Z624 u29 29) u45 45),(R (R Z5566 u29 29) u114 114),(R (R Z624 u29 29) u45 45),(R (R Z624 u29 29) u45 45)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7404,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z3488,(R Z4819 u29 29)⟩,⟨⟨Z804,(R (R Z5742 u63 63) u114 114),Z804,Z804⟩,Z1928,Z3829,(R Z4960 u114 114)⟩⟩,⟨⟨⟨Z269,(R (R Z5273 u53 53) u106 106),Z269,Z269⟩,⟨(R u7 Z1141 7),(R u61 (R Z6539 u28 28) 61),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2435,(R Z4300 u53 53)⟩,⟨⟨Z465,(R (R Z5408 u53 53) u115 115),Z465,Z465⟩,⟨Z1421,Z7074,Z1421,Z1421⟩,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z4670 u63 63)⟩,⟨⟨Z679,(R Z5600 u45 45),Z679,Z679⟩,⟨(R u65 Z1698 65),(R Z7592 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3568,(R Z4855 u53 53)⟩,⟨⟨Z871,(R (R Z5771 u106 106) u120 120),Z871,Z871⟩,(R u7 Z1997 7),Z3899,(R Z4990 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z5009 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z885 u20 20),(R (R (R Z5777 u106 106) u114 114) u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,(R u71 Z2022 71),Z3988⟩,⟨⟨Z290,(R (R Z5286 u45 45) u114 114),Z290,Z290⟩,⟨(R u71 Z1163 71),(R u61 (R Z6559 u28 28) 61),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2451,(R Z4330 u106 106)⟩,⟨⟨Z483,(R Z5420 u29 29),Z483,Z483⟩,⟨(R u84 Z1428 84),Z7084,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R (R Z3259 u125 125) u128 128),(R (R Z4706 u63 63) u115 115)⟩,⟨⟨Z689,(R Z5606 u124 124),Z689,Z689⟩,⟨Z1706,(R Z7734 u28 28),Z1706,Z1706⟩,Z3606,(R (R Z4862 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5040 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1001 84),(R (R (R Z5832 u45 45) u53 53) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u121 (R u107 Z2123 107) 121),Z4058⟩,⟨⟨(R u71 Z325 71),(R (R Z5330 u29 29) u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1209 84),(R Z6783 u28 28),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R Z2556 u114 114) u115 115),(R (R Z4416 u29 29) u124 124)⟩,⟨⟨Z546,(R (R Z5511 u29 29) u106 106),Z546,Z546⟩,⟨(R (R Z1577 u29 29) u63 63),(R Z7192 u28 28),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,Z3339,(R Z4750 u63 63)⟩,⟨⟨(R u71 Z740 71),(R Z5634 u53 53),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u107 (R u100 Z1796 100) 107),Z3663,(R Z4888 u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5202 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1051,(R (R (R Z5862 u63 63) u114 114) u124 124),Z1051,Z1051⟩,Z2242,Z4191⟩,⟨⟨(R u7 Z343 7),(R Z5367 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),(R Z6847 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2771 u125 125),(R Z4546 u124 124)⟩,⟨⟨Z588,(R (R (R Z5545 u29 29) u106 106) u114 114),Z588,Z588⟩,⟨Z1601,Z7266,Z1601,Z1601⟩,Z3439,Z4792⟩,⟨⟨Z787,(R (R Z5726 u45 45) u114 114),Z787,Z787⟩,Z1903,Z3763,(R Z4936 u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5246 u63 63),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R u61 Z6111 61),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u126 (R u110 Z2384 110) 126),Z4272⟩,⟨⟨(R u65 Z424 65),(R (R Z5395 u45 45) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z6993 u28 28),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,(R u121 Z2956 121),(R (R Z4587 u63 63) u106 106)⟩,⟨⟨Z641,(R (R (R Z5573 u29 29) u53 53) u114 114),Z641,Z641⟩,⟨(R (R Z1654 u94 94) u128 128),Z7418,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z3505,(R Z4828 u106 106)⟩,⟨⟨Z809,(R (R Z5750 u120 120) u124 124),Z809,Z809⟩,(R u110 Z1965 110),Z3859,(R (R Z4971 u29 29) u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5014 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z901 84),(R (R (R Z5785 u53 53) u63 63) u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,Z2044,Z3998⟩,⟨⟨Z295,(R (R Z5290 u45 45) u124 124),Z295,Z295⟩,⟨(R u71 Z1171 71),Z6733,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2477 u46 46) u64 64),(R Z4378 u29 29)⟩,⟨⟨(R Z490 u106 106),(R (R Z5427 u29 29) u53 53),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u84 Z1437 84),(R Z7129 u28 28),(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z3317,(R (R Z4723 u120 120) u124 124)⟩,⟨⟨(R u7 Z710 7),(R (R Z5611 u106 106) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1729,(R Z7743 u28 28),Z1729,Z1729⟩,Z3615,(R (R Z4866 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5044 u114 114) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1007 84),(R (R Z5839 u53 53) u114 114),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R (R (R Z2157 u41 41) u46 46) u58 58),(R Z4082 u106 106)⟩,⟨⟨(R u71 Z329 71),(R (R Z5336 u29 29) u53 53),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1220 84),Z6789,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4430 u106 106)⟩,⟨⟨Z551,(R (R Z5517 u29 29) u53 53),Z551,Z551⟩,⟨Z1582,Z7198,Z1582,Z1582⟩,Z3359,Z4773⟩,⟨⟨(R u71 Z748 71),(R (R Z5640 u114 114) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u116 (R u100 Z1858 100) 116),Z3675,(R (R Z4898 u53 53) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5224 u29 29),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1058,(R u61 Z5955 61),Z1058,Z1058⟩,Z2261,(R Z4214 u106 106)⟩,⟨⟨(R u71 Z363 71),(R Z5372 u63 63),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z6880,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,Z2865,(R (R Z4558 u45 45) u106 106)⟩,⟨⟨Z594,(R (R (R Z5550 u29 29) u63 63) u106 106),Z594,Z594⟩,⟨Z1605,Z7278,Z1605,Z1605⟩,Z3452,(R Z4797 u124 124)⟩,⟨⟨Z796,(R (R Z5731 u45 45) u63 63),Z796,Z796⟩,Z1911,Z3782,Z4945⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5264 u53 53),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R u61 Z6307 61),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R u110 (R Z2396 u106 106) 110),(R Z4281 u45 45)⟩,⟨⟨Z446,(R Z5400 u120 120),Z446,Z446⟩,⟨Z1374,Z7038,Z1374,Z1374⟩,(R u121 Z2963 121),(R (R Z4630 u45 45) u115 115)⟩,⟨⟨Z651,(R (R (R Z5581 u29 29) u53 53) u120 120),Z651,Z651⟩,⟨Z1659,(R Z7452 u28 28),Z1659,Z1659⟩,Z3528,(R Z4833 u115 115)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5764 u45 45) u53 53) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1986 7),Z3863,Z4980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5019 u106 106) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z940 u20 20),(R (R Z5817 u45 45) u114 114),(R Z940 u20 20),(R Z940 u20 20)⟩,(R Z2055 u36 36),(R Z4026 u114 114)⟩,⟨⟨(R u7 Z316 7),(R (R Z5301 u114 114) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,Z6741,Z1182,Z1182⟩,Z2487,(R (R Z4391 u29 29) u45 45)⟩,⟨⟨Z499,(R Z5466 u106 106),Z499,Z499⟩,⟨(R (R Z1495 u94 94) u125 125),Z7154,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z3322,(R Z4737 u29 29)⟩,⟨⟨(R u7 Z719 7),(R (R Z5615 u106 106) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1739 100),Z7823,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z3632,(R (R Z4879 u45 45) u53 53)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5052 u53 53) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5849 u53 53) u63 63),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R u107 Z2221 107),(R Z4106 u53 53)⟩,⟨⟨(R u71 Z333 71),(R Z5344 u45 45),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1265 121),Z6814,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R (R Z2637 u49 49) u52 52) u59 59),(R Z4515 u106 106)⟩,⟨⟨Z561,(R Z5535 u29 29),Z561,Z561⟩,⟨Z1588,Z7243,Z1588,Z1588⟩,Z3384,(R Z4780 u53 53)⟩,⟨⟨Z768,(R (R Z5652 u63 63) u124 124),Z768,Z768⟩,(R u100 Z1866 100),Z3708,(R Z4923 u29 29)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5229 u29 29) u114 114),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1072,(R u61 (R Z5991 u28 28) 61),Z1072,Z1072⟩,(R u100 Z2286 100),(R Z4223 u45 45)⟩,⟨⟨(R u71 Z370 71),(R (R Z5378 u53 53) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1336 u94 94) u122 122),Z6909,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R (R Z2874 u115 115) u120 120),(R (R Z4570 u106 106) u115 115)⟩,⟨⟨Z598,(R (R (R Z5563 u29 29) u45 45) u120 120),Z598,Z598⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7367,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z3469,(R Z4815 u29 29)⟩,⟨⟨Z801,(R Z5737 u63 63),Z801,Z801⟩,Z1923,Z3823,(R Z4950 u124 124)⟩⟩,⟨⟨⟨Z262,(R (R Z5269 u45 45) u106 106),Z262,Z262⟩,⟨(R u7 Z1135 7),(R u61 Z6383 61),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2430,(R Z4291 u114 114)⟩,⟨⟨Z453,(R (R Z5405 u114 114) u120 120),Z453,Z453⟩,⟨Z1391,Z7046,Z1391,Z1391⟩,(R u121 (R u107 Z3060 107) 121),(R (R Z4643 u45 45) u124 124)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5585 u29 29) u63 63) u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R Z7522 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3550,(R Z4849 u106 106)⟩,⟨⟨Z859,(R (R Z5768 u106 106) u114 114),Z859,Z859⟩,(R u7 Z1993 7),Z3875,(R Z4987 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5035 u45 45) u63 63),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z969 u115 115),(R (R (R Z5824 u45 45) u53 53) u114 114),(R Z969 u115 115),(R Z969 u115 115)⟩,(R u100 Z2069 100),(R Z4042 u124 124)⟩,⟨⟨(R u71 Z320 71),(R (R Z5310 u120 120) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1198,Z6753,Z1198,Z1198⟩,Z2498,(R (R Z4402 u29 29) u115 115)⟩,⟨⟨(R u107 Z526 107),(R (R Z5484 u45 45) u53 53),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1553,Z7185,Z1553,Z1553⟩,Z3327,(R Z4745 u114 114)⟩,⟨⟨(R u7 Z725 7),(R (R Z5628 u45 45) u53 53),(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1788 u36 36),Z3647,(R Z4883 u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5197,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R (R (R Z5858 u53 53) u114 114) u124 124),Z1023,Z1023⟩,(R u107 Z2238 107),(R Z4115 u124 124)⟩,⟨⟨(R u7 Z339 7),(R Z5350 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1274 121),(R Z6841 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2766 u118 118) u125 125),(R Z4537 u53 53)⟩,⟨⟨(R Z572 u28 28),(R (R Z5540 u29 29) u124 124),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1592,(R Z7252 u28 28),Z1592,Z1592⟩,Z3413,(R Z4785 u29 29)⟩,⟨⟨Z777,(R (R Z5713 u53 53) u106 106),Z777,Z777⟩,(R (R Z1896 u45 45) u53 53),Z3756,Z4930⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z5237 u106 106),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1076,(R u61 Z6043 61),Z1076,Z1076⟩,Z2339,(R Z4250 u63 63)⟩,⟨⟨(R u65 Z415 65),(R Z5390 u45 45),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1340 u94 94) u122 122),Z6916,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4578 u106 106) u120 120)⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z5568 u29 29) u53 53),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1638,Z7406,Z1638,Z1638⟩,Z3489,(R (R Z4820 u29 29) u114 114)⟩,⟨⟨Z805,(R (R Z5743 u53 53) u115 115),Z805,Z805⟩,Z1931,Z3830,(R Z4962 u53 53)⟩⟩,⟨⟨⟨Z272,(R (R Z5274 u106 106) u120 120),Z272,Z272⟩,⟨(R u7 Z1146 7),(R u61 (R Z6543 u28 28) 61),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u107 Z2439 107),(R Z4302 u120 120)⟩,⟨⟨Z469,(R (R Z5413 u53 53) u124 124),Z469,Z469⟩,⟨(R u84 Z1422 84),Z7075,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z4679 u53 53) u114 114)⟩,⟨⟨Z680,Z5601,Z680,Z680⟩,⟨(R u65 Z1700 65),(R Z7593 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z3569,(R Z4857 u124 124)⟩,⟨⟨Z873,(R (R Z5772 u106 106) u124 124),Z873,Z873⟩,(R u71 Z2012 71),(R Z3935 u106 106),(R Z5004 u45 45)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18541 ok18541)
