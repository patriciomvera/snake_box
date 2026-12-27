import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s20937 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 5637570604) (lf 90117) (lf 90117)) (node (lf 12416508041) (lf 7674584207470803320854) (lf 12416508041) (lf 12416508041)) (lf 16644833494) (lf 3391789)) (node (node (lf 684626317392527492) (lf 1080989262411497556) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1466531) (lf 882806693443436586) (lf 1466531) (lf 1466531)) (lf 1603336999258325028) (lf 3457387)) (node (node (lf 5570224147) (lf 7231871349203642138632) (lf 5570224147) (lf 5570224147)) (lf 14161633475) (lf 140203907735783) (lf 9060319276)) (node (node (lf 18143888187405) (lf 828759097855049740) (lf 18143888187405) (lf 18143888187405)) (lf 14966989007) (lf 140203773386943) (lf 83568521445400))) (node (node (node (lf 1204359) (lf 125351037075508) (lf 1204359) (lf 1204359)) (node (lf 10994736874783047434250) (lf 7674737329858134196246) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 794715) (lf 3309887)) (node (node (lf 9664831626) (lf 7231754255613330292744) (lf 9664831626) (lf 9664831626)) (node (lf 105015777091735) (lf 909835988728627270) (lf 105015777091735) (lf 105015777091735)) (lf 16577847527) (lf 3375481)) (node (node (lf 46732801122309) (lf 909828288926007304) (lf 46732801122309) (lf 46732801122309)) (lf 47834058006599) (lf 16175194289) (lf 125353386082380)) (node (node (lf 12819095703) (lf 7674539170375017906196) (lf 12819095703) (lf 12819095703)) (lf 101553901350691461298487312) (lf 3178761) (lf 4832198684))) (node (node (node (lf 4630618117) (lf 5100863552) (lf 4630618117) (lf 4630618117)) (node (lf 3154468903) (lf 107764488110112) (lf 3154468903) (lf 3154468903)) (lf 105784551419033653416149022) (lf 3457353)) (node (node (lf 1695883) (lf 8191020976244990836744) (lf 1695883) (lf 1695883)) (lf 104465551409306) (lf 1892581) (lf 83571943604235)) (node (node (lf 118207768879251) (lf 8781650052977196253192) (lf 118207768879251) (lf 118207768879251)) (lf 44535120437257) (lf 8121147495) (lf 1117015861950873696)) (node (node (lf 11476967587) (lf 7231916391796985692180) (lf 11476967587) (lf 11476967587)) (lf 981902380672499858) (lf 3195157) (lf 100061195714588))) (node (node (node (lf 73735) (lf 131948912214092) (lf 73735) (lf 73735)) (node (lf 1450033) (lf 7674728330355460833316) (lf 1450033) (lf 1450033)) (lf 9371950412022486253726) (lf 3277151)) (node (node (lf 3288604689) (lf 747672307484590088) (lf 3288604689) (lf 3288604689)) (lf 175926223028256) (lf 130857656139978) (lf 1035911486239457304)) (node (node (lf 12416393367) (lf 675616912067182604) (lf 12416393367) (lf 12416393367)) (lf 5167996941) (lf 16577781943) (lf 83567984345112)) (node (node (lf 1368103) (lf 7674755343157132083220) (lf 1368103) (lf 1368103)) (lf 14430134423) (lf 3178785) (lf 139646433067036)))) (node (node (node (node (lf 155659) (lf 119852807847980) (lf 155659) (lf 155659)) (node (lf 1450149) (lf 7305703369191469744150) (lf 1450149) (lf 1450149)) (lf 16644833432) (lf 3211569)) (node (node (lf 614411) (lf 1144040757645852756) (lf 614411) (lf 614411)) (node (lf 169328347742228) (lf 7305766433879904206896) (lf 169328347742228) (lf 169328347742228)) (lf 125909249589412) (lf 3309935)) (node (node (lf 10403111059) (lf 828755799051681800) (lf 10403111059) (lf 10403111059)) (lf 46734412161093) (lf 140203773485231) (lf 5637505035)) (node (node (lf 2214846487) (lf 891813890684928012) (lf 2214846487) (lf 2214846487)) (lf 16040714443) (lf 140203706269886) (lf 981868287690899480))) (node (node (node (lf 1335435) (lf 125351037141044) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 828753601236353050) (lf 24741897609229) (lf 24741897609229)) (lf 794709) (lf 3440961)) (node (node (lf 647185) (lf 5534689829625983565832) (lf 647185) (lf 647185)) (node (lf 9076653869361651925158) (lf 936859785516154954) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16577781927) (lf 3473785)) (node (node (lf 83572884127876) (lf 7231979435594699227144) (lf 83572884127876) (lf 83572884127876)) (lf 98531217821732469624815622) (lf 974899) (lf 136347495530507)) (node (node (lf 53328528777233) (lf 936830091722489876) (lf 53328528777233) (lf 53328528777233)) (lf 123159329751184) (lf 3293449) (lf 128649974349852))) (node (node (node (lf 9463472261) (lf 125351037075520) (lf 9463472261) (lf 9463472261)) (node (lf 7449468967) (lf 891820483057057824) (lf 7449468967) (lf 7449468967)) (lf 123710025195735) (lf 3260747)) (node (node (lf 1433759) (lf 6124994647185017716744) (lf 1433759) (lf 1433759)) (lf 69823350956087) (lf 2040037) (lf 117656804573195)) (node (node (lf 7896026202252887867526) (lf 6051198665889813790732) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1663051) (lf 8523800663) (lf 83565836730392)) (node (node (lf 12013854883) (lf 882806691967041556) (lf 12013854883) (lf 12013854883)) (lf 1531270608053633044) (lf 3211543) (lf 5637668892))) (node (node (node (lf 1122439) (lf 1008926169741606988) (lf 1122439) (lf 1122439)) (node (lf 62126769446929) (lf 855785095410728998) (lf 62126769446929) (lf 62126769446929)) (lf 15101321425) (lf 3375461)) (node (node (lf 11879456909) (lf 882780298318970888) (lf 11879456909) (lf 11879456909)) (lf 5033730115) (lf 62129856929895) (lf 3489890315)) (node (node (lf 828746454143238280) (lf 828747003226963980) (lf 828746454143238280) (lf 828746454143238280)) (lf 5436465227) (lf 25233924214) (lf 83567984410648)) (node (node (lf 10847144907794593103878) (lf 7305604289999667413014) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 16577650887) (lf 3195173) (lf 125351037141020)))) (node (node (node (node (lf 548883) (lf 128649974677548) (lf 548883) (lf 548883)) (node (lf 12416589961) (lf 891813891356016662) (lf 12416589961) (lf 12416589961)) (lf 52232909840411) (lf 3375413)) (node (node (lf 1663115) (lf 9371981935014948159574) (lf 1663115) (lf 1663115)) (node (lf 65424633159703) (lf 882809992917844030) (lf 65424633159703) (lf 65424633159703)) (lf 61029808136231) (lf 3441009)) (node (node (lf 14161240211) (lf 7231916385199915925512) (lf 14161240211) (lf 14161240211)) (lf 15302435010) (lf 9372026984762097385646) (lf 5637570571)) (node (node (lf 4228112411) (lf 7674737324360576057356) (lf 4228112411) (lf 4228112411)) (lf 1712209) (lf 3227907) (lf 1026904284635758616))) (node (node (node (lf 1597603) (lf 139646433132596) (lf 1597603) (lf 1597603)) (node (lf 1351106279510458380) (lf 891802890870751264) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 696349) (lf 3457347)) (node (node (lf 647215) (lf 6124985639985762959368) (lf 647215) (lf 647215)) (lf 16711622809) (lf 127008828350631) (lf 3219847)) (node (node (lf 30238650343447) (lf 7305793433487435923464) (lf 30238650343447) (lf 30238650343447)) (lf 963883583311200390) (lf 2023651) (lf 126450682986507)) (node (node (lf 87046201075363972919820304) (lf 828753600833699860) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 5839167571) (lf 3244301) (lf 4832264220))) (node (node (node (lf 10000375941) (lf 5637767240) (lf 10000375941) (lf 10000375941)) (node (lf 12819243183) (lf 999907975236206624) (lf 12819243183) (lf 12819243183)) (lf 140202833862815) (lf 3342673)) (node (node (lf 1187857) (lf 7305586267904576503816) (lf 1187857) (lf 1187857)) (lf 96114251527134608588390430) (lf 61030076604459) (lf 83571943997464)) (node (node (lf 18143619768341) (lf 828743704692031500) (lf 18143619768341) (lf 18143619768341)) (lf 99740291233317385788735498) (lf 7986667575) (lf 83567984214040)) (node (node (lf 1351717) (lf 1071957876316946452) (lf 1351717) (lf 1351717)) (lf 52232641372183) (lf 3326231) (lf 5637767196))) (node (node (node (lf 1122313) (lf 1144050653250650188) (lf 1122313) (lf 1122313)) (node (lf 131953275027600) (lf 936849888703545382) (lf 131953275027600) (lf 131953275027600)) (lf 7181492323) (lf 3539301)) (node (node (lf 14027202705) (lf 1071931485487104008) (lf 14027202705) (lf 14027202705)) (lf 6644359235) (lf 69826572574823) (lf 9060319260)) (node (node (lf 10404368998033136959498) (lf 891789696731185164) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 5302214727) (lf 2089087) (lf 1035911484024455192)) (node (node (lf 12282290339) (lf 792716001010778134) (lf 12282290339) (lf 12282290339)) (lf 118211661586583) (lf 3260711) (lf 136347495596060)))) (node (node (node (node (lf 1138821) (lf 5637668916) (lf 1138821) (lf 1138821)) (node (lf 828759099600830600) (lf 8191210135125922136086) (lf 828759099600830600) (lf 828759099600830600)) (lf 122060489244874) (lf 3522869)) (node (node (lf 81000834017446539126980612) (lf 5682227753418909384712) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437512780695877238806) (lf 909834889216999492) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 13208400238163494748198) (lf 3391859)) (node (node (lf 29139004497941) (lf 8781442887394336833544) (lf 29139004497941) (lf 29139004497941)) (lf 15302434948) (lf 202317723713616) (lf 9060319304)) (node (node (lf 6375858207) (lf 7674521155976508391444) (lf 6375858207) (lf 6375858207)) (lf 62128917192777) (lf 3449251) (lf 9371909843336049639448))) (node (node (node (lf 2483101701) (lf 100061195894838) (lf 2483101701) (lf 2483101701)) (node (lf 3288719403) (lf 891806189405683744) (lf 3288719403) (lf 3288719403)) (lf 53332690034775) (lf 3260743)) (node (node (lf 1302673) (lf 7231790284410349322248) (lf 1302673) (lf 1302673)) (lf 1400987) (lf 135805189808295) (lf 3441023)) (node (node (lf 84023517438318590189256710) (lf 8781532959386884407304) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8486466157489704943750) (lf 1859763) (lf 1117010364392734806)) (node (node (lf 6644080675) (lf 8781397857995132813332) (lf 6644080675) (lf 6644080675)) (lf 14698602707) (lf 3244303) (lf 126450682724380))) (node (node (node (lf 13221666949) (lf 123151745450060) (lf 13221666949) (lf 13221666949)) (node (lf 16040452267) (lf 828759099465662500) (lf 16040452267) (lf 16040452267)) (lf 140202699612319) (lf 3424599)) (node (node (lf 5435957261) (lf 828747002958528520) (lf 5435957261) (lf 5435957261)) (lf 140200551833759) (lf 131407411962059) (lf 83568521052171)) (node (node (lf 1261025489527685128) (lf 7453151215494289850380) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 8634058124478159274122) (lf 17114783975) (lf 1035911484024258584)) (node (node (lf 10773348923200854310916) (lf 7674728321559367811092) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 12618104419007622332438) (lf 3195163) (lf 126450682920988))) (node (node (node (lf 79791760533807327459983364) (lf 1008926169741606996) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3557187603) (lf 8191237165519779430438) (lf 3557187603) (lf 3557187603)) (lf 15772475619) (lf 3457383)) (node (node (lf 1812111379) (lf 7674584199774221926408) (lf 1812111379) (lf 1812111379)) (lf 14161584323) (lf 110621361578709332567638062) (lf 125351036682251)) (node (node (lf 18143888236565) (lf 7305658327697637818380) (lf 18143888236565) (lf 18143888236565)) (lf 7449731143) (lf 1720444884563509310) (lf 819738700702728216)) (node (node (lf 11208532105) (lf 891795194289324054) (lf 11208532105) (lf 11208532105)) (lf 9076798001593970114710) (lf 3195179) (lf 1053968763756265500))))) (node (node (node (node (node (lf 155653) (lf 5637668908) (lf 155653) (lf 155653)) (node (lf 1515687) (lf 828753600967917590) (lf 1515687) (lf 1515687)) (lf 15034138776) (lf 3440941)) (node (node (lf 106507) (lf 1144039658134208596) (lf 106507) (lf 106507)) (node (lf 1466515) (lf 891813892698193962) (lf 1466515) (lf 1466515)) (lf 1603336999258325028) (lf 3162479)) (node (node (lf 10134659219) (lf 7305658325498614562824) (lf 10134659219) (lf 10134659219)) (lf 15235375299) (lf 140203907735759) (lf 5100634123)) (node (node (lf 2214830101) (lf 7231916387398939181068) (lf 2214830101) (lf 2214830101)) (lf 16040730831) (lf 140204243271902) (lf 1026904284635660312))) (node (node (node (lf 1335431) (lf 128649974612020) (lf 1335431) (lf 1335431)) (node (lf 1053937981793255562) (lf 8191246163922941165590) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 745557) (lf 3350935)) (node (node (lf 9463480452) (lf 7305541231908302716936) (lf 9463480452) (lf 9463480452)) (node (lf 101717107859607) (lf 936857586492899398) (lf 101717107859607) (lf 101717107859607)) (lf 16040911047) (lf 3408249)) (node (node (lf 83418980732527781374738436) (lf 936849886690279432) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 56630687899719) (lf 132507191877809) (lf 125351037075467)) (node (node (lf 14966579351) (lf 101165002129428) (lf 14966579351) (lf 14966579351)) (lf 101553901350691461298454544) (lf 3211529) (lf 5100634140))) (node (node (node (lf 2483200005) (lf 5637767232) (lf 2483200005) (lf 2483200005)) (node (lf 4228243499) (lf 108863999754272) (lf 4228243499) (lf 4228243499)) (lf 105785658228184424664121374) (lf 3162443)) (node (node (lf 1302663) (lf 8781316786604770230280) (lf 1302663) (lf 1302663)) (lf 1564735) (lf 1974503) (lf 100064618266635)) (node (node (lf 118209782145171) (lf 5534689831825006821388) (lf 118209782145171) (lf 118209782145171)) (lf 1477224663142154308) (lf 8121147479) (lf 1080989262411497483)) (node (node (lf 12013838499) (lf 7305703368091958116372) (lf 12013838499) (lf 12013838499)) (lf 5704933445) (lf 3227925) (lf 1053942375476805660))) (node (node (node (lf 188423) (lf 136347495596108) (lf 188423) (lf 188423)) (node (lf 35737416622125) (lf 828755801064947750) (lf 35737416622125) (lf 35737416622125)) (lf 1843297) (lf 3318163)) (node (node (lf 5436088337) (lf 792708304429383688) (lf 5436088337) (lf 5436088337)) (lf 175926222913568) (lf 130857656139946) (lf 1116976279532273688)) (node (node (lf 10268876937) (lf 7231799293808627335180) (lf 10268876937) (lf 10268876937)) (lf 44535388872717) (lf 16577650871) (lf 83568521216024)) (node (node (lf 56628540137507) (lf 8191291198819703324692) (lf 56628540137507) (lf 56628540137507)) (lf 14967038151) (lf 3211553) (lf 117653516222492)))) (node (node (node (node (lf 286731) (lf 117653516222508) (lf 286731) (lf 286731)) (node (lf 12416491657) (lf 7674638250666331865110) (lf 12416491657) (lf 12416491657)) (lf 1794139) (lf 3244337)) (node (node (lf 1155211) (lf 1080992560946430036) (lf 1155211) (lf 1155211)) (node (lf 1499191) (lf 7674728336952530599984) (lf 1499191) (lf 1499191)) (lf 1892455) (lf 3342703)) (node (node (lf 12013723795) (lf 7231889363602151653384) (lf 12013723795) (lf 12013723795)) (lf 55530505183301) (lf 140203773452495) (lf 117656804573228)) (node (node (lf 4228128799) (lf 909828289194442764) (lf 4228128799) (lf 4228128799)) (lf 14966972615) (lf 3162371) (lf 1026904284635693080))) (node (node (node (lf 1597579) (lf 126450682986548) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 891813891624452122) (lf 26941055082509) (lf 26941055082509)) (lf 794701) (lf 3473729)) (node (node (lf 385035) (lf 5682263782215928414216) (lf 385035) (lf 385035)) (node (lf 9076626847213796245654) (lf 999913478834339920) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15503777959) (lf 3506553)) (node (node (lf 10000416900) (lf 7305766411889671651336) (lf 10000416900) (lf 10000416900)) (lf 98531217821735768226848774) (lf 811059) (lf 123154362794068)) (node (node (lf 35736342700049) (lf 828752501322055700) (lf 35736342700049) (lf 35736342700049)) (lf 131955422773392) (lf 3326217) (lf 139646432804892))) (node (node (node (lf 10000343173) (lf 117653516222528) (lf 10000343173) (lf 10000343173)) (node (lf 7449600047) (lf 936856480001851424) (lf 7449600047) (lf 7449600047)) (lf 140202833862875) (lf 3342667)) (node (node (lf 1695903) (lf 6493929528659879837704) (lf 1695903) (lf 1695903)) (lf 69823350956079) (lf 2040049) (lf 123154362793995)) (node (node (lf 7896026205551489900678) (lf 6124985642184786214924) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 58829174300739) (lf 8523800631) (lf 819738698689249304)) (node (node (lf 15235080355) (lf 891813891221798932) (lf 15235080355) (lf 15235080355)) (lf 1761367) (lf 3227927) (lf 139646432968732))) (node (node (node (lf 1237127) (lf 1026940568519524428) (lf 1237127) (lf 1237127)) (node (lf 11215908654132681342992) (lf 882806693175001126) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 15101313232) (lf 3391845)) (node (node (lf 14026940557) (lf 891787497707929608) (lf 14026940557) (lf 14026940557)) (lf 5570601027) (lf 69826572574827) (lf 100059182235659)) (node (node (lf 1269787) (lf 7305604284502109274124) (lf 1269787) (lf 1269787)) (lf 5436465223) (lf 25233924214) (lf 83568521281560)) (node (node (lf 10847144912192639614982) (lf 8191048005539336503318) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 14430036119) (lf 3162407) (lf 126450682986524)))) (node (node (node (node (lf 548899) (lf 131948912214060) (lf 548899) (lf 548899)) (node (lf 1515697) (lf 936849887629803542) (lf 1515697) (lf 1515697)) (lf 122610245066955) (lf 3391797)) (node (node (lf 1155085) (lf 9372063008604333998182) (lf 1155085) (lf 1155085)) (node (lf 11437260579116744491030) (lf 891817192172601406) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 65427854647335) (lf 3457393)) (node (node (lf 7748434236364146507923) (lf 7305703361494888349704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 13222035588) (lf 9372022478413690945710) (lf 5100797963)) (node (node (lf 6375596059) (lf 828744804740546580) (lf 6375596059) (lf 6375596059)) (lf 53331750412361) (lf 3260675) (lf 1035911484024717336))) (node (node (node (lf 7158066364012550996100) (lf 1080990361923141684) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351104630041640972) (lf 101166210138144) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 630813) (lf 3162439)) (node (node (lf 81605370723245044590002182) (lf 6493920521460625080328) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 136351858475160) (lf 135805726941383) (lf 3416479)) (node (node (lf 47830836387863) (lf 7453367386077380771848) (lf 47830836387863) (lf 47830836387863)) (lf 1035941177349128326) (lf 2023635) (lf 131948912214027)) (node (node (lf 87046201075363972919787536) (lf 7231871355800711905300) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 5839151171) (lf 3326221) (lf 5100699676))) (node (node (node (lf 11074117765) (lf 131948912214088) (lf 11074117765) (lf 11074117765)) (node (lf 16040468655) (lf 828753601907441700) (lf 16040468655) (lf 16040468655)) (lf 122610245099727) (lf 3277139)) (node (node (lf 1140957193) (lf 7674521149379438624776) (lf 1140957193) (lf 1140957193)) (lf 11732696719070564040734) (lf 1630363545429098570) (lf 83567715745803)) (node (node (lf 13745439023113) (lf 7010429357724455305228) (lf 13745439023113) (lf 13745439023113)) (lf 129207314768067) (lf 17114800375) (lf 83568521084952)) (node (node (lf 55528894275619) (lf 7305766418486741418004) (lf 55528894275619) (lf 55528894275619)) (lf 65426780905495) (lf 3424537) (lf 119852807847964))) (node (node (node (lf 40133852209157) (lf 1035945568885194836) (lf 40133852209157) (lf 40133852209157)) (node (lf 1466419) (lf 999900283486847014) (lf 1466419) (lf 1466419)) (lf 7181459523) (lf 3359079)) (node (node (lf 936845489248239752) (lf 6493992579054663139336) (lf 936845489248239752) (lf 936845489248239752)) (lf 97322144410151951708749891) (lf 62129856897071) (lf 5100503051)) (node (node (lf 14698143899) (lf 828752500785184780) (lf 14698143899) (lf 14698143899)) (lf 6375989323) (lf 69826438225983) (lf 1080947480969248792)) (node (node (lf 15503646887) (lf 101165136347158) (lf 15503646887) (lf 15503646887)) (lf 122609976533143) (lf 3309863) (lf 139646433132572)))) (node (node (node (node (lf 1204357) (lf 5100863540) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 7305793441184017317910) (lf 1400875) (lf 1400875)) (lf 122060489244826) (lf 3359031)) (node (node (lf 79174300680324) (lf 630578716770140168) (lf 79174300680324) (lf 79174300680324)) (node (lf 11437512784544503480342) (lf 936856486981271620) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 16040911075) (lf 3424627)) (node (node (lf 46731190542357) (lf 855785093397463048) (lf 46731190542357) (lf 46731190542357)) (lf 1630279) (lf 202317723713584) (lf 9060384840)) (node (node (lf 10671579287) (lf 8191029990041315360788) (lf 10671579287) (lf 10671579287)) (lf 53331750363153) (lf 3482023) (lf 8855473066865280729112))) (node (node (node (lf 4630585349) (lf 1116992771199696950) (lf 4630585349) (lf 4630585349)) (node (lf 3288719399) (lf 101166881308704) (lf 3288719399) (lf 3288719399)) (lf 69825364451415) (lf 3293511)) (node (node (lf 1433745) (lf 7305577260705321746440) (lf 1433745) (lf 1433745)) (lf 12819259563) (lf 9076870067985174806694) (lf 3473791)) (node (node (lf 84023517546408279848181766) (lf 7674737322161552801800) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 44535120453701) (lf 1728691) (lf 1144031962157006934)) (node (node (lf 2886000675) (lf 7305676346494193844244) (lf 2886000675) (lf 2886000675)) (lf 14430134419) (lf 3260687) (lf 131948911951900))) (node (node (node (lf 13221798021) (lf 125351037141068) (lf 13221798021) (lf 13221798021)) (node (lf 12819226791) (lf 882806693040783396) (lf 12819226791) (lf 12819226791)) (lf 8265145767599913156766) (lf 3490135)) (node (node (lf 2214731785) (lf 7231817306008113594376) (lf 2214731785) (lf 2214731785)) (lf 1144019320927797406) (lf 131407411962027) (lf 963853892201398296)) (node (node (lf 1261025489527668744) (lf 7674512144379207122956) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 44535388921925) (lf 17114783959) (lf 1080947480969052184)) (node (node (lf 15369281699) (lf 8191237155624174780436) (lf 15369281699) (lf 15369281699)) (lf 12618104422856248573974) (lf 3244315) (lf 128649974611996))) (node (node (node (lf 9740205138888510980100) (lf 1026940568519524436) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3691405347) (lf 7674737338654227218470) (lf 3691405347) (lf 3691405347)) (lf 1876069) (lf 3539303)) (node (node (lf 5570207763) (lf 6494001586253917896712) (lf 5570207763) (lf 5570207763)) (lf 15235326147) (lf 110621361578709332299202606) (lf 126453166161948)) (node (node (lf 18143888236557) (lf 7453232280287582666764) (lf 18143888236557) (lf 18143888236557)) (lf 7449862223) (lf 140204310388959) (lf 7896026202248525037592)) (node (node (lf 12416589991) (lf 936831191234117654) (lf 12416589991) (lf 12416589991)) (lf 16711950551) (lf 3244331) (lf 1144040757645852700))))) (node (node (node (node (node (lf 286725) (lf 5637734444) (lf 286725) (lf 286725)) (node (lf 1368201) (lf 7231871356900223533078) (lf 1368201) (lf 1368201)) (lf 16644751512) (lf 3457325)) (node (node (lf 221195) (lf 1053968763756265556) (lf 221195) (lf 221195)) (node (lf 169328347856932) (lf 882806693846089776) (lf 169328347856932) (lf 169328347856932)) (lf 15369789637) (lf 3260783)) (node (node (lf 10403094675) (lf 7674593206973476683784) (lf 10403094675) (lf 10403094675)) (lf 1613893) (lf 140203907735727) (lf 5637505031)) (node (node (lf 1302559) (lf 7305703363693911605260) (lf 1302559) (lf 1302559)) (lf 13893198023) (lf 140204243271870) (lf 1143997876692123672))) (node (node (node (lf 1597575) (lf 117653516222516) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 101165404782618) (lf 26941055131685) (lf 26941055131685)) (lf 745549) (lf 3375425)) (node (node (lf 253969) (lf 7674476113383164837896) (lf 253969) (lf 253969)) (node (lf 105015642841239) (lf 999907981276201030) (lf 105015642841239) (lf 105015642841239)) (lf 16040911015) (lf 3424633)) (node (node (lf 83572884127876) (lf 999900281473581064) (lf 83572884127876) (lf 83572884127876)) (lf 98530627489893313900199942) (lf 16174948529) (lf 126450682920971)) (node (node (lf 14966841503) (lf 882786895388737556) (lf 14966841503) (lf 14966841503)) (lf 132506252353681) (lf 3227913) (lf 5637505052))) (node (node (node (lf 4630683653) (lf 117653516156992) (lf 4630683653) (lf 4630683653)) (node (lf 7449468971) (lf 114361557975072) (lf 7449468971) (lf 7449468971)) (lf 105785658228184424395685918) (lf 3195211)) (node (node (lf 1433735) (lf 675614713043927048) (lf 1433735) (lf 1433735)) (lf 35738356211759) (lf 2040039) (lf 9060286475)) (node (node (lf 6715326495144419672198) (lf 5682263784414951669772) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1477224663142154248) (lf 8121147447) (lf 1117018060974129252)) (node (node (lf 15235063971) (lf 7674638249566820237332) (lf 15235063971) (lf 15235063971)) (lf 5704933397) (lf 3277077) (lf 4832362524))) (node (node (node (lf 319495) (lf 139646433132620) (lf 319495) (lf 319495)) (node (lf 62126769446959) (lf 828759099599880230) (lf 62126769446959) (lf 62126769446959)) (lf 53332689952801) (lf 3342687)) (node (node (lf 5436219409) (lf 101164196823048) (lf 5436219409) (lf 5436219409)) (lf 1597507) (lf 129207784521898) (lf 2953019403)) (node (node (lf 12416393365) (lf 7305586270103599759372) (lf 12416393365) (lf 12416393365)) (lf 5436448781) (lf 2039929) (lf 819738698689445912)) (node (node (lf 56628540203047) (lf 8781587009179482718228) (lf 56628540203047) (lf 56628540203047)) (lf 16577716439) (lf 3244321) (lf 119852807913500)))) (node (node (node (node (lf 548875) (lf 125351037141036) (lf 548875) (lf 548875)) (node (lf 1515685) (lf 855785094336987158) (lf 1515685) (lf 1515685)) (lf 6107586635) (lf 3260721)) (node (node (lf 1269899) (lf 1144042956669141076) (lf 1269899) (lf 1269899)) (node (lf 30239992635415) (lf 8191237171017337569328) (lf 30239992635415) (lf 30239992635415)) (lf 61029808365607) (lf 3375473)) (node (node (lf 14161207443) (lf 828759097586614280) (lf 14161207443) (lf 14161207443)) (lf 55531042054213) (lf 8855513644349823500462) (lf 125353386082348)) (node (node (lf 6375612447) (lf 936849886958714892) (lf 6375612447) (lf 6375612447)) (lf 16040714439) (lf 3187075) (lf 963853888913047576))) (node (node (node (lf 1335443) (lf 128649974677556) (lf 1335443) (lf 1335443)) (node (lf 11068262641749675245580) (lf 936849887898239002) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 794653) (lf 3522881)) (node (node (lf 385055) (lf 666607513789169672) (lf 385055) (lf 385055)) (node (lf 9076653868811560468630) (lf 7674737355146901635140) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 131407143526599) (lf 3539321)) (node (node (lf 10201768068) (lf 8191210127429340741640) (lf 10201768068) (lf 10201768068)) (lf 98531217821735768159698950) (lf 679987) (lf 125351037141003)) (node (node (lf 87045020344130017658339344) (lf 7305649324896429572116) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1080987069898670224) (lf 3178765) (lf 100059182432284))) (node (node (node (lf 11074084997) (lf 125351037141056) (lf 11074084997) (lf 11074084997)) (node (lf 11879702699) (lf 999906875724562464) (lf 11879702699) (lf 11879702699)) (lf 140202833862871) (lf 3178833)) (node (node (lf 1695919) (lf 828744803935240200) (lf 1695919) (lf 1695919)) (lf 69823350956063) (lf 136355549855972) (lf 136348502523915)) (node (node (lf 7896026205551422750854) (lf 6272559594774731063308) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 99739700883462732043010058) (lf 7986798679) (lf 83567178907672)) (node (node (lf 12013887651) (lf 936849887495585812) (lf 12013887651) (lf 12013887651)) (lf 52232641470487) (lf 3277079) (lf 5100863516))) (node (node (node (lf 1368199) (lf 1144039658134208588) (lf 1368199) (lf 1368199)) (node (lf 11216124826914795126800) (lf 891813892429758502) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 6913040483) (lf 3424613)) (node (node (lf 11879456905) (lf 936823494652723208) (lf 11879456905) (lf 11879456905)) (lf 5033746499) (lf 62129856929871) (lf 4295196683)) (node (node (lf 10404098780955983101962) (lf 101164465258508) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 6376005711) (lf 3080313) (lf 963853888912785432)) (node (node (lf 10847144912193109417990) (lf 738672804677025814) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 16577650839) (lf 3211559) (lf 128649974677532)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646433132588) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450121) (lf 1071957876451164182) (lf 1450121) (lf 1450121)) (lf 122610245066907) (lf 3424565)) (node (node (lf 80999653353768227677749252) (lf 5460866824533992112136) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11437512784544503578662) (lf 936853188446388286) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 13208400242012121219142) (lf 3482023)) (node (node (lf 1220629) (lf 7674638242969750470664) (lf 1220629) (lf 1220629)) (lf 125357547602052) (lf 1974385) (lf 5637668875)) (node (node (lf 4228112407) (lf 7231799298206673846292) (lf 4228112407) (lf 4228112407)) (lf 53331750395977) (lf 3293443) (lf 1080947480969510936))) (node (node (node (lf 872488965) (lf 1144046255204073524) (lf 872488965) (lf 872488965)) (node (lf 1351106279510409228) (lf 882796790993436704) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 12839366270349736509468) (lf 3211591)) (node (node (lf 1187979) (lf 828743704423596040) (lf 1187979) (lf 1187979)) (lf 1564843) (lf 135805726941351) (lf 3359103)) (node (node (lf 47832447000599) (lf 7674728314962298044424) (lf 47832447000599) (lf 47832447000599)) (lf 1035945575395639430) (lf 2023603) (lf 136347495596043)) (node (node (lf 2617548835) (lf 7305658332095684329492) (lf 2617548835) (lf 2617548835)) (lf 5839151123) (lf 3162383) (lf 5637570588))) (node (node (node (lf 13221601413) (lf 117653516222540) (lf 13221601413) (lf 13221601413)) (node (lf 11745452199) (lf 7305658340891777351716) (lf 11745452199) (lf 11745452199)) (lf 140202699612375) (lf 3490133)) (node (node (lf 2214731789) (lf 8191029983444245594120) (lf 2214731789) (lf 2214731789)) (lf 17114325175) (lf 1630363545429098538) (lf 83571944030232)) (node (node (lf 18143619768329) (lf 7231790286609372577804) (lf 18143619768329) (lf 18143619768329)) (lf 981897982089117834) (lf 16712130775) (lf 963853888912588824)) (node (node (lf 55528894341157) (lf 7674701299961603538964) (lf 55528894341157) (lf 55528894341157)) (lf 12618104422856248672326) (lf 3490073) (lf 123151745384476))) (node (node (node (lf 40133852274697) (lf 1080981565829988436) (lf 40133852274697) (lf 40133852274697)) (node (lf 3691421747) (lf 1071957877524906022) (lf 3691421747) (lf 3691421747)) (lf 15504023779) (lf 3408231)) (node (node (lf 1204243) (lf 828752500516749320) (lf 1204243) (lf 1204243)) (lf 13356277955) (lf 69826438324327) (lf 9060384796)) (node (node (lf 14698111123) (lf 828753600296828940) (lf 14698111123) (lf 14698111123)) (lf 7449731147) (lf 1720444884563640414) (lf 1143997876691959832)) (node (node (lf 8486322024707295297670) (lf 855766396733489174) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 135804653068439) (lf 3326247) (lf 1035951066443415580)))) (node (node (node (node (lf 1335429) (lf 5637734452) (lf 1335429) (lf 1335429)) (node (lf 10994466657705893576714) (lf 7674728322658879438870) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 122060489179290) (lf 3424567)) (node (node (lf 79174300680324) (lf 6272523563778688778248) (lf 79174300680324) (lf 79174300680324)) (node (lf 101717107957911) (lf 999906881764573252) (lf 101717107957911) (lf 101717107957911)) (lf 15504007367) (lf 3473779)) (node (node (lf 46732801155093) (lf 882806691161735176) (lf 46732801155093) (lf 46732801155093)) (lf 47833655337027) (lf 202317723467824) (lf 123154362794056)) (node (node (lf 12819095707) (lf 828747003763834900) (lf 12819095707) (lf 12819095707)) (lf 101553310987325458780586000) (lf 3514795) (lf 9371981900930087698456))) (node (node (node (lf 1409392645) (lf 8486466144289054965814) (lf 1409392645) (lf 1409392645)) (node (lf 4228259887) (lf 882802288551657504) (lf 4228259887) (lf 4228259887)) (lf 69825364418639) (lf 3342663)) (node (node (lf 1695889) (lf 7453151213295266594824) (lf 1695889) (lf 1695889)) (lf 12819259547) (lf 16175128805) (lf 3506559)) (node (node (lf 84023517546408279781031942) (lf 8191246156226359771144) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 40136939708425) (lf 135255098540210) (lf 1026943869403299936)) (node (node (lf 3422871587) (lf 7674611227969055965204) (lf 3422871587) (lf 3422871587)) (lf 14698569923) (lf 3293455) (lf 139646432870428))) (node (node (node (lf 7231862348606289805445) (lf 126450682986572) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040452263) (lf 891813892295540772) (lf 16040452263) (lf 16040452263)) (lf 9371954918371161129118) (lf 3195229)) (node (node (lf 3288473609) (lf 7305604282303086018568) (lf 3288473609) (lf 3288473609)) (lf 35738356162593) (lf 131407411765419) (lf 981868290710913048)) (node (node (lf 10268893333) (lf 8191020978444014092300) (lf 10268893333) (lf 10268893333)) (lf 44535388921869) (lf 17114783927) (lf 1143997876691763224)) (node (node (lf 15369281669) (lf 7674737328758622568468) (lf 15369281669) (lf 15369281669)) (lf 14967038163) (lf 3277083) (lf 131948912148508))) (node (node (node (lf 9740205143287027277830) (lf 1035951066443415636) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1499315) (lf 828759099868315690) (lf 1499315) (lf 1499315)) (lf 195719848542276) (lf 3391851)) (node (node (lf 1812127763) (lf 828753600028393480) (lf 1812127763) (lf 1812127763)) (lf 13624729795) (lf 110621361574202983892762670) (lf 131948911755275)) (node (node (lf 2214830107) (lf 828755799320117260) (lf 2214830107) (lf 2214830107)) (lf 14027448523) (lf 140204310388927) (lf 83568521379864)) (node (node (lf 11879637129) (lf 999881586956828694) (lf 11879637129) (lf 11879637129)) (lf 15101255833) (lf 3260715) (lf 1144046255204073500))))) (node (node (node (node (node (lf 548869) (lf 5637767212) (lf 548869) (lf 548869)) (node (lf 12416589989) (lf 7305658333195195957270) (lf 12416589989) (lf 12416589989)) (lf 136354475983000) (lf 3178801)) (node (node (lf 352267) (lf 1080990361923141716) (lf 352267) (lf 352267)) (node (lf 169328347856916) (lf 891813893100847152) (lf 169328347856916) (lf 169328347856916)) (lf 15369543845) (lf 3285391)) (node (node (lf 14161191059) (lf 8191102041038283653128) (lf 14161191059) (lf 14161191059)) (lf 46734143692867) (lf 140203773485287) (lf 9060384812)) (node (node (lf 2214846491) (lf 882806691430170636) (lf 2214846491) (lf 2214846491)) (lf 14966972619) (lf 140204243140798) (lf 83568521478168))) (node (node (node (lf 1204363) (lf 123151745450036) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 891797393312579610) (lf 26941055131661) (lf 26941055131661)) (lf 745501) (lf 3408193)) (node (node (lf 385041) (lf 8190984947447971807240) (lf 385041) (lf 385041)) (node (lf 135802505322647) (lf 1071965575314260038) (lf 135802505322647) (lf 135802505322647)) (lf 16577781959) (lf 3449251)) (node (node (lf 10201768082) (lf 1071957875511640072) (lf 10201768082) (lf 10201768082)) (lf 98531217785703672605851654) (lf 132507124760752) (lf 131950455947340)) (node (node (lf 35736342732825) (lf 891794094777696276) (lf 35736342732825) (lf 35736342732825)) (lf 131956429430990) (lf 3260681) (lf 119852807585820))) (node (node (node (lf 4630814725) (lf 119852807848000) (lf 4630814725) (lf 4630814725)) (node (lf 4228243495) (lf 891817184522125344) (lf 4228243495) (lf 4228243495)) (lf 105785658223678075989245982) (lf 3244363)) (node (node (lf 1695879) (lf 6051207670890045292552) (lf 1695879) (lf 1695879)) (lf 35738356211743) (lf 1974501) (lf 9060319243)) (node (node (lf 7895918115861830975622) (lf 666609712812425228) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1477224663142137864) (lf 8523800679) (lf 1117019160485757030)) (node (node (lf 11476983971) (lf 855785094202769428) (lf 11476983971) (lf 11476983971)) (lf 5704818709) (lf 3162391) (lf 5100797980))) (node (node (node (lf 581639) (lf 1035945568885194828) (lf 581639) (lf 581639)) (node (lf 62126769446957) (lf 7305703377987562766374) (lf 62126769446957) (lf 62126769446957)) (lf 6510223393) (lf 3514795)) (node (node (lf 9731940489) (lf 855758700152094728) (lf 9731940489) (lf 9731940489)) (lf 4765294659) (lf 1957999) (lf 9328492572)) (node (node (lf 12416393353) (lf 7674521151578461880332) (lf 12416393353) (lf 12416393353)) (lf 1695823) (lf 25233924214) (lf 83567715975192)) (node (node (lf 10846928735012479320070) (lf 693636808134836246) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 14967038103) (lf 3277089) (lf 123151745450012)))) (node (node (node (node (lf 286739) (lf 126450682986540) (lf 286739) (lf 286739)) (node (lf 1351817) (lf 882806692101259286) (lf 1351817) (lf 1351817)) (lf 6107521051) (lf 3309873)) (node (node (lf 1400971) (lf 1144046255204073556) (lf 1400971) (lf 1400971)) (node (lf 34638307581975) (lf 7674737344151785357360) (lf 34638307581975) (lf 34638307581975)) (lf 56631493189671) (lf 3408241)) (node (node (lf 12013756563) (lf 7010555456314998652936) (lf 12013756563) (lf 12013756563)) (lf 55531042086981) (lf 9372026984762365821102) (lf 5100699659)) (node (node (lf 2080595991) (lf 7305766414088694906892) (lf 2080595991) (lf 2080595991)) (lf 16040845519) (lf 3195139) (lf 981868287690965016))) (node (node (node (lf 1597587) (lf 131948912214068) (lf 1597587) (lf 1597587)) (node (lf 1351106279510458404) (lf 882795691481792544) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 696397) (lf 3547567)) (node (node (lf 647199) (lf 6051198663690790535176) (lf 647199) (lf 647199)) (lf 16711622839) (lf 131407143526567) (lf 3187075)) (node (node (lf 30238247673875) (lf 8781505937789120135176) (lf 30238247673875) (lf 30238247673875)) (lf 127008023044291) (lf 1666396739890462770) (lf 126452897726548)) (node (node (lf 87046200935750735069642768) (lf 7674584206371291693076) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 131956429430928) (lf 3195149) (lf 4295393308))) (node (node (node (lf 13221568645) (lf 139646433132608) (lf 13221568645) (lf 13221568645)) (node (lf 11879702695) (lf 1071964470836232224) (lf 11879702695) (lf 11879702695)) (lf 140202833862863) (lf 3244369)) (node (node (lf 7600842271574581133446) (lf 7231799291609604079624) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 11732417495893667069982) (lf 1925227) (lf 83571943768088)) (node (node (lf 1253401) (lf 6493920523659648335884) (lf 1253401) (lf 1253401)) (lf 99740291179273090748661770) (lf 7986798647) (lf 83567715778584)) (node (node (lf 15235113123) (lf 999900282278887444) (lf 15235113123) (lf 15235113123)) (lf 47834326425623) (lf 3293463) (lf 5637734428))) (node (node (node (lf 1630343) (lf 1117021358502264908) (lf 1630343) (lf 1630343)) (node (lf 11216124835161333678096) (lf 909828290939273254) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 7181475939) (lf 3457381)) (node (node (lf 14026940553) (lf 999873890375434248) (lf 14026940553) (lf 14026940553)) (lf 5570617411) (lf 62129856929839) (lf 9328656412)) (node (node (lf 85232590831888008332066826) (lf 882782497342226444) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 7449747535) (lf 2039993) (lf 1026904284635496472)) (node (node (lf 88859811120685952352403462) (lf 747680004065984534) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 122609976631495) (lf 3227943) (lf 131948912214044)))) (node (node (node (node (lf 1106053) (lf 100061195714612) (lf 1106053) (lf 1106053)) (node (lf 1515657) (lf 7305766419586253045782) (lf 1515657) (lf 1515657)) (lf 122610245001371) (lf 3473717)) (node (node (lf 81000833945388945089052676) (lf 5534653800828964536328) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11437512784544503578646) (lf 891820490707484740) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 13208400242012121219110) (lf 3359091)) (node (node (lf 29139004465171) (lf 8191147077034557440008) (lf 29139004465171) (lf 29139004465171)) (lf 125357547602052) (lf 62129856716849) (lf 123154362794048)) (node (node (lf 6375596055) (lf 7305586274501646270484) (lf 6375596055) (lf 6375596055)) (lf 62127843418185) (lf 3318163) (lf 1143997876692221976))) (node (node (node (lf 1409359877) (lf 100060658925622) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 891803990382395424) (lf 1433647) (lf 1433647)) (lf 1826911) (lf 3227975)) (node (node (lf 1187975) (lf 7010429355525432049672) (lf 1187975) (lf 1187975)) (lf 1564827) (lf 131407143297191) (lf 3383707)) (node (node (lf 84022336846697872777953286) (lf 8191237149027105013768) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1035945575865442438) (lf 1859795) (lf 1035945571099918422)) (node (node (lf 2885984291) (lf 7674593213570546450452) (lf 2885984291) (lf 2885984291)) (lf 102157552558725185994768402) (lf 3211535) (lf 125351036878876))) (node (node (node (lf 11074183301) (lf 119852807913548) (lf 11074183301) (lf 11074183301)) (node (lf 12819226795) (lf 828755800930730020) (lf 12819226795) (lf 12819226795)) (lf 122610245099679) (lf 3408215)) (node (node (lf 3288473613) (lf 693629111553441800) (lf 3288473613) (lf 3288473613)) (lf 17114325151) (lf 1630361895557480490) (lf 83571944095768)) (node (node (lf 18143619751945) (lf 7305577262904345001996) (lf 18143619751945) (lf 18143619751945)) (lf 1053955576127045770) (lf 16712130743) (lf 1026904284635299864)) (node (node (lf 10773132750418740527108) (lf 7305793440084505690132) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 12618104422856248672278) (lf 3162395) (lf 125351037075484))) (node (node (node (lf 9739988966106397196292) (lf 1144031961552699476) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3557187619) (lf 7674728331454972461094) (lf 3557187619) (lf 3557187619)) (lf 15772459235) (lf 3424615)) (node (node (lf 1543675923) (lf 7010501413119470108680) (lf 1543675923) (lf 1543675923)) (lf 13624713411) (lf 110620845065368920025317422) (lf 123154362794012)) (node (node (lf 981871590588432522) (lf 7231871351402665394188) (lf 981871590588432522) (lf 981871590588432522)) (lf 6375989319) (lf 1720444884563640382) (lf 819738700165857304)) (node (node (lf 12416508069) (lf 882787994900365334) (lf 12416508069) (lf 12416508069)) (lf 135804116066455) (lf 3162411) (lf 1053967664244621340)))) (node (node (node (node (lf 1597573) (lf 5637767220) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 8781532967083465801750) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 120410617757850) (lf 3244351)) (node (node (lf 79174300680324) (lf 828739306377019400) (lf 79174300680324) (lf 79174300680324)) (node (lf 105015777091751) (lf 1071964475802632260) (lf 105015777091751) (lf 105015777091751)) (lf 15504007335) (lf 3252619)) (node (node (lf 46732801187861) (lf 891813890416492552) (lf 46732801187861) (lf 46732801187861)) (lf 56629748359235) (lf 16175194321) (lf 125353386082376)) (node (node (lf 14966579355) (lf 7305604288900155785236) (lf 14966579355) (lf 14966579355)) (lf 101553901283135817486237712) (lf 3383707) (lf 3490021404))) (node (node (node (lf 2483134469) (lf 9371981917422762115126) (lf 2483134469) (lf 2483134469)) (node (lf 7449485359) (lf 891809487940616224) (lf 7449485359) (lf 7449485359)) (lf 69825364418591) (lf 3408201)) (node (node (lf 1302667) (lf 7674512142180183867400) (lf 1302667) (lf 1302667)) (lf 12819194011) (lf 16711999717) (lf 3539327)) (node (node (lf 100615582834835) (lf 8781541966586139164680) (lf 100615582834835) (lf 100615582834835)) (lf 44535120453641) (lf 8523817079) (lf 1035951068658057312)) (node (node (lf 6644097059) (lf 828759098391920660) (lf 6644097059) (lf 6644097059)) (lf 14698569875) (lf 3326223) (lf 100060658843676))) (node (node (node (lf 1105927) (lf 128649974677580) (lf 1105927) (lf 1105927)) (node (lf 16040583343) (lf 936849888569327652) (lf 16040583343) (lf 16040583343)) (lf 9371954918370892693662) (lf 3162463)) (node (node (lf 5435957257) (lf 738665108095631368) (lf 5435957257) (lf 5435957257)) (lf 175926223028272) (lf 129207851638955) (lf 1008889888475185176)) (node (node (lf 10268893321) (lf 8781316788803793485836) (lf 10268893321) (lf 10268893321)) (lf 42336231399437) (lf 16577781975) (lf 83566373732376)) (node (node (lf 125355399856260) (lf 8191246162823429537812) (lf 125355399856260) (lf 125355399856260)) (lf 14430134471) (lf 3326235) (lf 136347495530524))) (node (node (node (lf 10268778629) (lf 1035953265466703956) (lf 10268778629) (lf 10268778629)) (node (lf 12282388643) (lf 7305703380186586021930) (lf 12282388643) (lf 12282388643)) (lf 195719848542244) (lf 3441003)) (node (node (lf 3422740499) (lf 7010510420318724866056) (lf 3422740499) (lf 3422740499)) (lf 15235342531) (lf 140203907735787) (lf 131950724382748)) (node (node (lf 15944730714125) (lf 7305676342096147333132) (lf 15944730714125) (lf 15944730714125)) (lf 14027448519) (lf 140204310257855) (lf 83567984574488)) (node (node (lf 1450151) (lf 7305649325995941199894) (lf 1450151) (lf 1450151)) (lf 16711950489) (lf 3309867) (lf 5100699692))))))
set_option maxRecDepth 524288 in
private def p20937 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19c192432d80ce0cb2195c067065507ae03281ea83df01940f741ed80ca07b209ec063027904e603181388277018c09d413780c604da1a6c0890699025e04180968443021c110435181120d4233bc6a70d3519ce35386768cb31a9c32c461d8d4e18722e9c6a70ba519b6353866c8c031acc30045918d3e16422e1c69f0b85199e3578b468b171abc2c546438d5e1a0a317c6af0c8518b6317862c8c3318bc30c465b8cce196a179c69505e519be34a86808ccb1a5433c46418d2a1902331c6950cdd165635b85948cc31adc33946238c461a2a32ec6230cc9194631186508ca7198c34443b78d0e0eda318c6870cc1179e34385e6886b1ac421a458f8d62163a2f4c6b10bd114be34e852e8b2b1a5c29744358cba10d21dbc653076d0bce31882f2802b165400a45938b2600522c8c5910029163e2c780148b17162c00a4ae780ca2b9a57dc0fd00c62bea0b6c18702d92d461bf8b5084d3023c134435581220d52051c08b01450d5e048835683eb01b40fa4223811e088a199c06f066505160358144829701ac0a5414d80d60532050c08b014105260358148828f01ac0a34177811a05da19ac06f06690cde0378336866301bc1984acf85fa2b3a0e3c06d038d2e1e12f8b2a82db021407c817902d92e161198b838c2e181634a86049633014404e460981ba2c622fcc6090bf12e062438314867301bc19c4b7f88ba117c1dc841e8c4313fc2c445ef8cc61882169c2d30bde1a7c30f464b8c46192a2ebc6af0bad2ba657481ee8cab020c06b822b007e02522f9c0150caa17ca5bec0f702a204da5bdc08d033e2dda040c06901012c8e5918220957b013c55e45bb84b2144a0f4c06503d102ce2dd80b296f303c41bf80ce96ef03c45bac381019d2dce2cb80988b8b1a1c2e24b718a2e0e7a5b7c08716352db631985a096d7130c1d54b698bb218d25a8c06d16a12d9e28a83aa96970bb45a54b03960602ca573c24115cd2d9631a86458d6219122dac061016616d435785a100f600145a24b058ae6111a31bc0b3160a04e22dcc0b30b6a16e4357869f0b4218dc03c800706492d7e05985b50b721abc34f85a10c6e2d7c192435981220d625b1c06d049e033a5b0c34107392d6e0c8808516b52d7e003807a96bb0a3c5794b5b81fa2d661478b1a96af00d404c4b5386d201841768b5296ab01845a9c33f064d2d4625583368b7f16fc0594b4f816616d435785a100f52d36030815502712d2e2688350966711945994b498b4a193a5a3c5b501652d1657481e88d331acc34c852e96870bd41894b3f80c22cfa305c5a50c152d0623183a880fb018403e4b3f807201da59ec15501b608ec5794b3b80c21a4a59cc2dd04dd2c3623283a295e7018458686630be6079c007800515e52c3603085a90b9e2c32581cb0303d92cde2e585da95ef00540598af70b1d17fe33185fe966b01ac0d183e7028d18f6311863c8b2f165c05945b78b6e02ca562c0b3158a0e72599c0b307462b1656285b4966316942d8421d810e0872597c6510c4616ca596c6a50c51195633185948b3b167432a46a58d4e1a922dec5bd01651af632d86670d792b96572828496570e0c0674b29871e1172593c0e701352c9603581a105420512591c0b315ee17e22fbc6af0bed2c860dd849103dd2c7e34f85ee963b17942d2c69f0b492c660328b189637018c0598b0502792c6601b80768b5f1ac42d74ab5956a09b204fc08b013d2c4635885f896072c0c2f7409f81d6027a57fc065162117ae0c3817b0166025c2cbc5b50d5e16b204dc08b0092026a2c6c5eb0be616342cb85a10c762bfa58bc5b901652bfe57f807a962b1a7c31b4b138be6198c31d4b11837607a2587c2ed07a20cb2586c077000604da585c09504d616bc304c6b10c112c26048837d019d2c1e58280b296032c0405945cb8d3e172a582c5cb16071a7c2dc4b018b762b4c09b460f8b2e183a57fc007064d171e35785c695fb018c01c80db02aa1a4e03b80b30d2616822eec6870bb90276045809c95df2bbc2f54afb831e04da57cc6af0bd5176635885d88c671abc3194af78d6216da57ac5e1035d17362e686870be12bce09b807715e3171c577c6af0b412bb62f185c18d621702566c09115992bae2cb85f28cfb1acc33e4ae98be602cc2cb85bc95cf06ec0f34ab58166181c349c6af0b69166e2cd86928d6b14fc55a41cb8a0216120e4c1c9039614f22cec59d0d55167e2cf86b495cb1a8c309c6b30c25166635285990c520b7a2cfc59f0d4215aa571c53f0ad52b862a585788c371adc30d46158c2a0b842cc862895bf09d4143469b8d3614ba2eac59d0ba92b762cc861d052d0ebe353861484d3073c12c8222835709a40d582e2874f0e9c05e83ae852b152c164829495b7006c017831287df0fcc1f7811295870bf45614ad981220e1417e835895af17ac357860695ab18e4569c6870b992b46199849d094e14f20e2c0c1018e00ca0e1c1c3038a14f2567c06f070a0cc2566c38706b12b2e1c780ce95930da41d0465f8d5e197a563c38107592b16357864c958702441c283549577024417b8aba95830dfc55fc06f05ea0cca55ec06901de020255dc37d06a92ae62b4847f156f1a8c335c6b30cd52ad62b485770d422ace35b86b4956315142b54aaf8ad614a4142451d84ce14720e3c1c704aa07d2117c267045d) (ReplayFast.packedGroup 6 0x131c18b4c89818a030c16d4c6d88da11f246bcc6d113605fc46b4c6d830205e444c4b97812e2e5c091471f849208ec493852112191c7638f856f0e3a01bc0348025002e322448f8c6d190932260348025002e0cfc19d8c889917321448f4327802600141934c8998da2472643c06f190e0cfc1a089d6990f01bc03488bb067622e263ec06b00d231f2097c131025e2bda642c33f06822a5a641cb3f0b4207943334bdb85ce2f6a640c61917e931f64f98c7d116a01ac0348c7f82a2233263ec06b13e631ee03488e498f3008400b812493e727cc0aa8157132527ce4d1815313e531de0f785cd027931d60638c73816e0ea2638c06b00d22354477815111811c7e2b7871e8dc305540ab89988da31b8436883230db51c7638d84290e3931be21486d68e3f031c05b8025002e132c1d6871f18db132418b471f80d2248c0378aa315360cf438d84c90e3d30ce06380b7186531ae2d38639067e0c94003807898d308ec57e458d8b1a07a2633c19b18cb0fac0af814698c706d4630c24903d12d565aa864e98bf01240738080838b07141994c5d871a0cca62dc0bd017616042894c5985ee0d5262bc23f01ae2c5a62ac41102e1314e0c780fd0279314620b8ac2989f09040f74b61832a04f256ec18f01fa05e40a88b608f6f2b7427b47318e6215b23b7c38909b20c0c1ab47578ede1edc3ab811d0fd11ede08c811f0f211dbe3b787b7023620a2280c501189b15642c14c4b8ac614f2624c30d188f11bc23e4c458772106418c83f8988713a423884d298830b2417040a380aa028a553ca9f124e0cf45534c3f91fa29ac19e8a6c987b298c53784d114e930ee33686908ce311bc23f86198c3219c2577caef00f5072e2ac81ca98730b0c2c2497d845625f261bc3970a3130d6048808d083930ce28f83ac98632acc2bb4c2f88fe198c30b4c2d84ea04641434c2b86ea30a627d8add8ca616f2512c091011a112c20e449b893614f24cec46f08fd1ae656e86b892d3022c0468a2512d206044ce46778cee1ae20e6c1cd039e14f2613c087047216f25b2c37105da0cb45b283508b1701940da858a984b0dd417684910659308e248832a984303f431b4c1f825a0d6260ec08906e6199a60dc0d701c2226a60cc0e90139305e2678222982b151c2bb4aaf871a0cda352c6a5155d01360268080956f11bc55c4721956e15a238fc71f0e320c34390471f861e0c2438f4c1386ba0d6c4aa4c118a362f662cd86a88a531cc4558429b97b20c92149c2930a520a6a4dcc23b047e26e2607c2250439303601a835d012d302e208834c98132d142d84c07811e095c0674c0581ee03f44a24c038b1e168a600c03700ed18de031863697ff089c0dd821c97fb158429e45f9847209ac2fc821c843f08e40db8225043d2fee0cd810902992fe61f18bf787160cda18cc3850631266e4cd83e3132d2c1e0c48b0702752fd6236847e97e71984334412d8772106a093c12d0036049a18cc2fd06650c46188801f06312fc602a8bef85ee0c4a30cc61905092fb6041808704612fae2998418965b0e9423545058a0a033a398cb2d05c108c613382308e4b1cc43924be984be1432398c42f0e612f9e044808709ad19fe352867e89af11bc26b463b80ca18ec58a8aeb17cb2c5c00581e897c70bd41984be181d612ca31ac5af0c690c9e1938b6d00f52f7e0c0809497bb11e427042cf847a0b742de85ef059d2f6e01d833d064e2f665b6807897af0ee420c4bd5832a0a3c09b4bd3848206ec30485a10bee08825e8c3b9089210625e7c3e702992f3606c804106c60262259c055013912b625684b30a792c8e31e83248487021c1218b2295df2bbc0f44bcb851e03dc57385cd026d2f262818582978f10e40d74bc582c22cd25e1c1b5167e2bbc0f34bc187160ce25dfc17b03592ef61b68666977701ac0d080ce9773156c2268586976f00d41a0836300f22ed659880969767016c5c04bb18a2a13da5d7c01701392bd62e38af4975b2bac5734bab81a600d403b4ba9881605c25d3c56f08112e9612881a516ed2e8e0d28aca97430b9c1924b87834201ac5c34b9f828e00bc1984b9d835e025c2d785e297370be418b452f854e0a9429e42f385e614ba565c25f15952e6623b84e4972f170c2d84b1d963a06ba59ec48716792e5621581ae97270d8c04b4b4380b22d0a5c8c37f06612e3e1bf83a8971b107c2304b8b87c60cc25c4c03106292df62b7840496f3199c57a4b7384be14425b0c139166e05ba5adc3e70295171609185c50b252d5e17a833896ab169403d4b4d871a2afa5a5c10302892d1e2c0825f05b52d162d28076967b0bd418b4b3995e201da17dc62d05c10be617d82f90a792c860c98666961f156c2268582960b035c01f822b16092c361f5833695f7055457d4b0b87d60cc2582c08316152c0e0418b7295fb01945a24ad180ca2c0a2f5c0d50bd51ade0378ad08b1b019c2c646b383122bf2358c0df16c11abe1b68b0c8d4f08f459c469f81122d2a34ec37b16091a6e1238b5a8d2f019c590469586e62c3a345c18916f91a260378b788d0f06245a6468383122cf2340c36b16a919e60418b5680f7018403d407780c201da03cc06100f1079e03281e68133020c04c421f810e087a0b7c08502dd05c604281708653019c194432780ce0c9a04ac08301290d3e044834e864b)) (q (ReplayFast.packedGroup 6 0x27c4a082b3114e0de424883d38516020c56842ef8186076417783d318f2059419d806907cb040448e43d381860764034827312450f261e5840485df0764061806900de09cc48f41d982b6030c177833d06820c1403781d908d209cc55241d980de008400b81d913590bbe0ad80c300de0bbc23483c902ca04046428a9a879331e4061439b80de009400b8313072b292419f8a4a85e3084c54642ef82022a74139c16518f107660b28124837b2a6c2348a9c82b70e5439584310ded030e061806f02b627740808c8682b701bc06189df08d20e540618391018e02dc1d684c709861cf439f871d0e8215042b386a90c820d0c186872a8187030c19f815b18ea278c19f89cd13ca084c4ea89c482b7030c19e833f072a02dc036806b004a005c0ad8469133226dc4ec89a901b60624370839b062e26bc23d8039036a2cfc2d185a70bd2179c0ec81af013a256c0bd822913420ae44de415b93b604060128017062503fe5788686818703fc06183fb0e39030e1ca8069118203fc06183fd0d96053c1e5806d116201ac45488b500be009400b82f1020222fc643836b062e0f741f288ad090a14f40c480e315ba308445b82bd115504060a783cb00d218e445640c3879601a403688b100d622a445a83dd07ca030c226844908d222b445f818901c60dac1788c8f1156021407e869b163622dc1458c88818701a403688b100d622a445a80c300be1b2c36f874118ea22fc1b582f1037a09cc38085bd11862bac08084930ace1aac2ea815b042622cc10688af036a1c5c0f382dd05162d1c45b41018d96040439f427380d2038c45641bd80d601a445481891159040603488b505e201b4458806b1152017c38082ef118609cc24d40ff80d223041e4840700d201b4458806b115222d406388ad031211a445f8c8706d60cec071856f01fe0c8c1e783d302020bc40de8089010a22f44558481882e3162178c06900da22c411d82131165040603488b50ade01b445881b5037e040445786690d42121c24085670e8906f60c48afc820306fc0de859481ff01a403688b100d622a402f86c90e721c041788247051e2c5c58d8b15002203fc080832d0926123c36142f180d2167446142ef962e2c54196801105e20bbc58d82910d851c062488249162e2c54196801105e20bbc58d8291051a1b0e2b385950d410f2603488ad00d201b445888c100d622a4037805f004a005c0c485d708d20ffc45f8c8706d60cec07183170736121445781b50e02230c2488249079212ec2ac8561191222dc14786c315d11c06034806b08d222fc6438025002e0c5c071833b06d60ffc0a788a90e020c8c26083c88e03139c034806d116201ac454805f0d921ce456e859d916e1ad42c0873a87931d1c3978737079e0f4c1e4859d0acd0e5606380b700d2118c1c983950e020ea445f463980d601a44548189018e02dc1d6806d116201bc45d805f0a4a30cc45988c3137203841bc84910c720cb400680110c6d18e631c8b1515a62c5c00481388e03118c38048f9841a23e2380c0c7016e0e541d4806907261c04491412f8476017c2db85bd18d2163c5758493091e03fc08081e70b2a04bc35085670dc517ae04285ea93ff19142f64939848e2d72380c71d12710e5638e839512720e4c06380b700de1c041d489dc8e030e541c98025002e0cf463a89d90e020c524f2c20d135d275603689b7047603740da806b1332030c4d486e103121a0c59f8b5d051616844ea8af9168e07a424889e48e03121c4d780b7002e02744ad87010456084c4e2470188561c024f4c9470312250a1cac71d072a053c20449bb82aa29021cac3950bad26b6551899b867a2a6a1cac39300da01ac012801707960e5419e8c75155629c45098a4515360f941ee80db03120c5c1cd848514be14f459f85a10b8e1a1c09d80fd051e28b415e8a948737009400b8b80872b031c05b806f07522a8a1c9c71d00de01b40358069004a005c1cd83950726247c5368a11154a32142048401062e053c1e583e507ba290c2428487031214f452e8b3f0b42171c343813b01fa0a3c51582bd152525ae05b8bae926706045cb43938726175e38e840082ff175c513817f12e1175e0c0817912d5101e38e840687270e4c0a7871d08110e66037806b13f2054c4d34393879624cc1a0839507260e6c1cc806f00d6009400b8b070bae0c5c4cd45d78bae0f2c1a0806f00d6266e6438a1b006e03dc4cd8a488baf0f2c037806d00d6175c5038a37136a00dc07b899b96721a1a2ebc487090a01bc03589ad133627e451189ff07ca0f7459f853d0b4216a42eb860f1376285c15e816d13d126ee037806b0d4e084c50449ad8796294403789bb0b422cfc60089ac937701bc02f85c7027204ec00480f701fa0a3c333899f13a6090415f89ba94a301bc0ca818f0312291c5138a5107ca0f7415e853c960f05946374add851e091c583493380de0e54034846711d51c9e0da8c68872b0e6449983950e4d24e60b2840892670cec19f8393072a0e6c38e8069191a247449b8069067601ac19f88cf081210040a78165079623a4643818901ee04e42e486451272102c56e88db082e24cc649c2ed069924e6034806b119e06240368901018e030c010845d127205dc46d4939810a1a6c61089290492160449c4c91831e3082647c0c3004205da646c025002e) (q (ReplayFast.packedGroup 6 0x40450d428d818601cc0ab80db006e01bc036806b05e62a8c53d8a21151e03dc146860885e7030c039815701b600dc15886de852306fc06180db00e600dc037806b05220ac410985d714210ac62318344852306fc1c980c300e601bc551806b00de28840c480f702ae036c01b8077051b1c042d084630b8e1a1c1e58403056210020dfc39300e602dc0378017030206fc04e8990837f01cc0c0806f016e01ac00b81bf013a25920dfc073030201bc05b806d002e06fc04e8978837f062403980f701860d0431f818102ae036c01b806f00be25ac4c48213130a196c304868316ba16842d18291051a263c2e382bf0d0e25fc0438bd3037e199c1d9834b08e60bca32dc06f0476091c1208a89057e29fa31fc06f016e005c04e817e8baf062438043d5868a1bda1d8c18901b61c021c9c393031201ac037818d144611a463a4393818e02dc1d480c300e6055c06d803707262d142f2439388c6030c039815701b601bc036806b035e06044b5897902fe259415b82b9131e2f2c4bf40c380de01a40398017018623ac1c983b112760f5406a809f11450f56231806900de01ac46881510e0d0ec6231806900de01ac468818901ee054409c85cb0bca02dc00b80e30bad0e4e034806f00d6234403980c311d6062407b81510272172c2f28c751276038c1a2863f035d0d16232839282cb06040b241bf810e06ec2c7416581aa025a061c06900de01cc03588d10186054447540c3818601a403783cb16fa247a061c0c307fe01cc034806f018623ac1a280b7002e11ac21b810112620594039804500d201bc1a2893b01c601ac46881890186118c07b806d1206017c0d785e50b86172c091868b07620c1c146829107aa195c32d86990d5606fc2b686cd0b211c1e034806f00d623440c480f700da240c38381af0bca178c2e585d917aa24ac15b816d11b91c1e03780690c7f06044b588a2891b06045ce4345818e02dc1a283aa879b00f406a8932868b01cc034806f00d6234406188eb0722118c0368903123e149428f8913127e1c1c145828d051e0a4449584690ade0d1449e863f0c820f3464486990d52140424685670e8d1c1e034806f00d6234405b805f002e05440c480e10d16172c2f285d7835e05960c0809d1145030e1e585d680e7031c05b80c3075201cc080806f00d2059448f891d0676248a0b2c10100e61c1c0618165174d1756037806911d223b419d88ea88130cec48243f9914a0cec450427392220cec48a40c380e60404061806f00d209cc20488eb00d223a403483f90426238a1fcc06900d623141e88437041a25ac2ea83f88d9f020c11d80d70b7d1026139807318f509ce204846300e60404061806f00d20634139891f123a0ddc19d82e712461a6c367896b113d1b3e06380b700d2017c04180d50b7e1c7c1d5469b80d201bc48f806b119a0f441bb80c7018a18f432e832d088a122c24885710d9e249a139c07300de01a434d827311751a6e061810100e61a6a385c06b00d2233c19d88d28e0f01a464388be8d9f147c288469b80d601a434d827311511a6e10683d1086e11ac00b809f0d36084c034827311651a6e03485d507f209cc45c43f98e160fe42448707061a1c322eac0690e5622bc1158894881301cc036806911fa09cc458407380de01b40358073081229b44da8a07146e05540b2806d00de08344b582130d9e29544bc822b14cd102634d803b00e6030c03784090e3a06342ea89cb0e57008400b812a8bab118c139806f016e005c04e895700d6265c0aa85d501b61c045ae817b13a60adc4cf471d80de269c1398a428813031c639869b068201cc061843700de2a8c4ee81650ade11ac2044717851e1a0a380c1550dbf2c7403b46d18b4201da365c22b01311a6e0398101018601bc54b89d70d361b2c21b846a8d9701bc556816500d6286c1ca846502aa1b7a34dc10100e601bc0358a1b149205541c88a9713ae05941a1856f0c821b8c247c6a90ad90f4e1098a8a83c7110432e85d080e70cfc19e81010186031c05b806b0d36078c03986db0da20f445b58a1c80e7030c080833d067e078c247856f06ee031c05b806d00d601d40398a1d140a0eac28f815b143e27dc4b18249092206341e982b28d930a2c568407380ea1a6c247856f067e0cf40618377020201b40cb83d102aa1b2439c820d04261b2c53b8a61151606d403946cb818e02dc036805f0756147c51a8701149d123e19e810100d6283c4dd848e83c7030c080833d067e078c0a78165091d078e035899507a2078a247c69b067e0cf408080c3018e02dc037806d00d626b45078a6b0756123c2928a848d370cfc19e81010186031c05b806f0796078c63c816507fa0ea44d641e386ee031c05b806d00d6017c4ec899513660eac0cb852502b626944e0895502aa020c242407380e60c7c634412f80d601a40c68197118901ce11d80dd00be121458b814f00e62c54097832d001e078c58d4639836a079a2eac06d00de26d411d821313851676278849487f301bc03585370a620fe2249c4f105923052247c37700be065c1e886c9090b037411d86670c6e1684001807685df06ec57e41d984822bfa0adc017013d030e0ad80c300d207641778469124a23bc03484850426245a242c06b00d223540c480e100d201b4483823b0ade0594037893d018e02dc00b83ab0a3e) (ReplayFast.packedGroup 6 0x30c03980c7016e025446281010752234a080c069004a01ac080896b112d0406039818107a902560358115006e0cfc63a820d140227ec37080db167e168c2d7829100d6017c4b5896680bf060404a4017804a008c0618073037a04bc234806b002e017c0c3818b031a27ac15b8a1880bf01ac4fe81930332279c15b89f4802f00dc234806b00da017c00b89ef13fa056c109837712c227c404180d3047616dc33385af0bd2168403b820d13da06d411580950232075a00bc33d04e601ac00b809f0202258a139c15701b600dc23181810dbd04be0de806b00d200940ad8273112e01ac0348025037a030c011846911aa04bc1bb88c500e600f406a818100d201ac03688c900be084c465823b0b6e16bc04a820d118d06f60618025020206f2148c213141506f6035870b067a0cfc50e4025818601bc08081bd067a00941ca8023018606f419e833f020200940368a7700e6054c02f829107a500960128023174e009403981bd02a61b04061833d0202008c036805f08c611a41a3818901b60d2c53c829102b60bc21a5c46300e606f40a980c3004a03dc1bb83d1018a174436b865d06950d1e036805f149a28d40cb837707a2084c2428a3c837b009403980f70046030c08a8069002e06f40a88ba70732084c471809f00d20d1a1ccc073020206f40a885d4868f226c60d8398837b00940118ba7004a008c0de856f0dc506f60128565080a0094080807301ee030c36b81bd06760dac21183cb08c601a436e8449126e065c0f180c4837b00942b686a90c821b5c0de8346873301a403688e10476020c02f846308d231c40cb837707a21b3c58d865d05160a3c22288e70ae232221c9c41b06b10d2e2118440868b167c2ba4321807a1232158c183035d0a36234840b08b500960808024815b105c0bb4025804a008c03980c3018e02dc14680ad0752053c1398345064203dc234834b002e027c158434b831201b40348901122224dc11d80e107a20ddc31b434581ee01b4034801711c2238c11d8c7508d223bc0cb837707a218dc04f8c1a864303dc034805f07260b9c1a280b1015e02a41bc837706420e6c1f2834b11e20e6447743e580d224641cc8916873701a4497892d073311a4619434b818e02dc16e834a872703dc06380b700da01a402f890111d22444494823b0312038416e832106972d040d9434581ee01b4034805f008a0d1447088e717aa17242c781b5041a237a1a2c04501ee01b4034805f068a243c47d8bd50b92163c0da820d11e50d160c4804501ee01b4034805f01c20d1447f856f05ba08f418e8321079606cc2318400868b03840c480f700d2017c11d8b171602164414781b5041a23da18ec18901c218da158c2b700d2235c37a83090de109ce0428083010e01a40ad889905722272056c025018601a4056808312d60fe2056c0c3004a02b4034828d04e608ec01185d501c206240a7807301ee017c18e82b100d2017c49a82e7008a163c0da88f8863b172418e85b68563030c01280ad00d20a34139823b0baa03840c4814f00e603dc05b801706760ac41a582dd12520d140d78181013a0fe21a5c23b01c20624034805f0366179419085cb010e02145ea890b11b60afc4944345831203dc034805f0642021c042890b057e236a190c5e50bc2172c333831d864204e2146c213004502b6036806908122402012c28d02b60094061833d00da02b40808a34815b040401280c3067a01cc01b8023029e03dc02f896f01a602b41068a2e804b0a34061833d00e6053c01180c7016e017c18e82910752036c0a78025002e118c234815b06260bc60c480f705e2172c2f281af0302084c4c142f1818a0bc218ec0db051a030c19e814f18ea056c2348463031201cc07b80c300da04044bb8a7903022bd40624307810602244bd42f3847e199a146c0c300e6008c0a7828d05e60cfc19e806d020229da179c33d067e017c148810107a50a460c480db01ee182411d85a10b4a171c57c868706460c845f240ad810602b2146c33d073502b60da80ad167e0c7460140ad836a020c0698b3f0b42171c57c858b02720c7c05681e8837f0f0429e41bd86121b52011c073022a31f40348023037a248c061833b07c906f6034806b0046233403688fd018601cc08a8101123a0b9c0de85d115a605a447286c1031206fc23184690d3624920dfc06900d623340c480c300da23f406380b700de017c1d68c330e3e1494553890d06f2038405941bd80d2008c039806b119a03dc08a816911ca062409c83cb080e01a40358023119a030c039811502d21b6c1e884691249008e01180db01ba28ec06380b7037a14941d541bd80de030c19f81011359008e039803700ee040401140c5832e0f4409c40238b42171c061833f067a01cc0358a0f01ee008c0de8a4107a21a1a011c0c3067a01b4535833f153616843218af9018e031405b806f00d2008c1d68c330a2a14945538a8506f2124411f8aff09ee305c5404095845602520bfc26705c5030e03781bf1486030c1098a3e818701cc037806b037e27e407b806d146e290c08a80c30732182411d85a10bee171c5ea8a47051a25ac4b8817f057e2ffc51c428d80de01ac4fc80f7022a0e640368a370c1216842d185c1006e048c0808a4906120c1c1068a310d8e162a0dfc0c300de01ac1c981bf05220a340c48a210682)))) (q (q (ReplayFast.packedGroup 6 0x15d233bc6770af111f628c8c3b08f91aee33286ba86a70d4c20c46b980b6224222ac45517ad152e2a586b915c1235e0728b7091ab01845a748d3806e03e40bc80db02de227403c48d181de01a40d28b74919f0dc41768324919b03e40c3816e9197042405648c981de231e234886889c711dc27148c589fe138a461c0dd00f5230626e8356917f29b429cc3d114e50aae29c8531055522f647e8491123d17ce0da85f3025d017e01e805e8d170dac34548af82a222ba045c1a5011519fe06b867e8c7f035431f48bb80ca320a45cc06515b922de0448c2a9167018c58042cf83160b3a458c491184a2c4c0f648af8312222a456c341007601e2455c5f10b4e01dc00281e885370554345833f15a61a1c0088003053522a60428c90824b016456d8124914f154c2c1825f0d3522960258080914703bc1d5450580b20c4a281c5030a092286225846a817f023404880bf16fe30d244ec5d90b4512d625a853c90b70164094427384e6216a44dc9f311ca31fc45a489994fa25f452b48918122224244bc3b91895190e0cd8146808301043214893833604240a2489185ee00ca445c0f702710aa615582a90342051a442ca8112120cf454146bd81721af2289c25f0a2521ee1e88c9090f3043429e46ab8ac61aaa14ec29d0a7921ae05d80bd0a2521a61c083a8890b019424243f980ce0fe2431c56f1535090e0dd824290b715044484859877a0d5a41fc4eb10670b2435a482d817602e416d46d585ea0cd2269c46f09a5123e0ea86d50a56123a411c823085e20b23fccb2f07410bee17d85768d7b02f423043d78d7a0f5a247c48f08fd1fde30086268cc718bc2d6448f8cc6123a2b0c5450ac11fc61ba834c8d1b30c434647e784ea047414347df8c4e05fa3edc46f09a91b1e0ea86c7046519c613a81d50ce11f561c3845a8fa700c41e047c3817a117a3d4c59b0c551e3e08681488f13099c28d4775870e0d5a214c01d00620c4a210c429084111d623a8bfc8d8710dc361475d892231a2141c53f0a8a150441f428185020a0c019474f82462bb40d7474d85ee0d5a3a3c4f10a311d161c683308d8f1b1c30146158232069c30a4741884a1f422ccc5990ad11cfe43d842510b51cf63908c4688431cf4212842110b11cf642b842b10f11cee211842f10d51b0e27a85470ae9158613a86c283e707cc2b04429884610bc21488688e73046c3ba472f8866201a395c81f08661ed2380c42f0fbd1b8e21787da8c3310c43d1456b885e10c43d942d7864615aa0b9c17305ae106c29985868ad715ac35486650929153e08e874e8a031b8c55844838e5e140435f84c70906153c3d287ed0fd61f043f487b503aa11c4617871c8c2f154c2c1454f8e5e131c24186190e021afc1a4854f0cde10cc23788071072185c431454f8a0219bc2378433100e217441c81d50a9e2ae2337c43310b5186626384830866207a241c72f0d7e1404218866f0e561f6c3d487f90f861fdc18781d508da09d430c84828e570d2435f85010e561cdc217846f0f461efc3ef861783aa09d42a9861705091cae39b842f0e5615043ec4737885e1f5a337c42f0f65185e30b866f0b06139c269472f898e1cbc39c87a50f6a1fa40ea87f30e021cdc26587f08e73131c397843310ca207c40387010e72132c431473990b6075439bc46f0a7e2ae2397c42f08621ecc2638431085e1f843ed872f09961f7a397c431085e1f5c29f872b886210bc3d181d5156d1c7e0ea871d84ea0a1238dc47109ea134a2b0c561080d1c36386871b0fa210ac3f3471b885a10cc42c470d885e10a421887d48e171fc421988628e0f210c21987c88e03217c21987ec8def007c04e46158592185237ac3bf02ea106a378c37d06ad1afe16a855d0b0d0bee17d86be8dc709d457246e18a3e160a36fc55b0a791b7606582da8a530b2429446db805e007c09445778a960b242bb46d788e2150436144bb8ab212ea193c541064e310a36acae50ad9185630a8ade8d9f1a8c2b646cd8a8e13c42ba46cb911613c444246c7875e0a22360c4eb09ea221a357c11f023a1d72355c3bb0a791a9e08f811d0e991a7e27488888d3b005c38d469b8aa6161a34cc83309ea20d234bc2590a1d1a560d18bce8487064412140c38712030a02fc0e100bd0c8606a83208b3b151c2ce468b81be31aa0dec08318ad022e04581bc8cff00fc36546798326315232dc3791845190e06c8b928c7f00f45ef460981b22eda2f4c0e30d5d175e07086a68bab0dc434f45d183321a722e0c2450d2d16e60338694816f067c05b40ad833e02b20b2c03d02c9167e0848c668b1f06945a3458d80c61a2a2c5c0d30cf109a626d8268891b12441a5447384b2033a220c38b07c62f8a204c1d50465101e13e82a887f316e4000800d05350f96333800d06490c9e33f856a83d70c9c0f543d582aa24e21e9cbd90ad90e6e29d82aa87332bc403c40a181d602821cac38904b21374286434b864e16321a3c38f034a160422e43458376313a178c05702550a462118431085e1f4a139c54d0a86152444941d783ae108c217878883af1e3c2138752837b01a40738aca82b7057c62f412f836a091c0f341158a7e0d12080c2f51721031e2518c5c8187137460f40b7870e105c22e409582122c92039cb3702e1009602780808047124463040178046005c0358069004a) (ReplayFast.packedGroup 6 0x27840ce894701b612144ab89db128a0214495894b00ca06142d38b3f1292276405949db86f60dcc4af88a512b12766495894b04762792242c1b112a606744a28085128e036c0d2895d0342250c60289e11256252c0c2837707a203142428ad3129e169c59f89ea836306c43db48a585fa031a0d8c1b113ce250c4a380db0336251404281a312ba061406580b905ba27640d98463075a24ac4a5824700ca061428a851f0bae257c452860693b306c44f38943128e036c0cd8945010a068c4ae892b1296091c03281850bc2179c33388ab06ee122c4ed89568363279c4a1894701b6066c4a2808503462574495894b048e01940c280cb0172053c1e4895f12a2147c1d6856f08c627644ab83770166179c109894f05ba06c24f3c9e713db05544a349e79256252c1478247128e036c38b8bc313cd27ae104894893cf25244f2c209129d278e578807c93c306844efc94702aa250a4eec92b129606140d181a51286254c1eac3d5128d276e1b989d78632256206ec0dd1383128444a478d834206744a389c1128515fe2bf8952836305f40d843c9928e25441e4820312950f26065814f13aa05544a189510ade27644ab80db030a01840d089530496066c4a28085162e2c7c58a89d707921e3419649d987d610124ebc48b09222c344ab49d586f20dec1ba895712ba104c4ac49d382aa27164d68894935f03744d749c3847e26ba4e0cafb128926f659f8948937707ec4a849b9871a0ce24dbc03912f926d611e824b129e257c078838316c526ce1b482e9069d26be0ff894e935b08044a847b7929e13ee1098950865f257c28b836f01ca122c11b80cd07960cbc4a18063032a07bc4a58255129a309c32984f709f613442b9895912ba1edc56141ef832a018c14789a9162e2c6c58f800f03dd26a6004800b18ed269e28b80e5046e096c12b894b129a24f44a481d915ae09b2197c32f1615269604381bb18d11ede197899912be0f2c2458087046e02ec1f98449082e250c4a28063031e26844a788690eea256c267851701ca1eda4d0c237049e09444a5895303760a3c4cfc1ef0b9a314a4ccc95f06f20dec4ab899787c6257243cc10b10f126560a78155132305144a1498f8472303a4b2c3cb07a22592355c25b005a043c4c7853d0d56157c0fa498f805a096c257857f03e9260e1f9895c92ff0db4599497d92a207dc4a4420b841625224bdc00f03d107ae19f81eb0a43122c290851080d301a407680ce92f30cfc234895a92ef062c11e8666872b0e5447d851f01e525c61c1858108d2117a4b7c36b06d20dbc4ab895912be128c47242a392a20a8c4a1496b8346051a326c23b06d6019c07280bd071e0e244ae89590112251c0c684650cce2c5c3268b1512d60cec4aa8167004925ae1b5839d119e304c1e8802502be250a4b3c225129925960a6894291a30ddc468895c92c7037c03d4961929e08444a8426d844a09b24a0c2a312a1244e0af8abc86030e1c180457f853e25421a8c0650b7e2bf4325801306a10bbe04382ee882b2534152c2bf1289070e02d8185031a062c0c4818712ba254c4a18945070211a41f3806b011a042422f845b17f615fc20a82a50386244a49fc1ed15a22be400086d0927b24dc498493b8026008a0b3c16712a124de0728249067e1232468c37106d625644ad809111a124d611d8afd037624ce15a894c92632254105c20b12a124be000800b15dd24b648a89508747253c11f80e5067e12344a583a311af07dc4a843a3929e0cfc28b836b01ca252401c807b0b56194446b842b074524ae10189509253068448ccb5b122f05844a84915928e061c4a281611125244e17c80329223008c4ab44a1842e2542173c49105ce0de4196449b8942126a293c0cf0a062f241c0852690030fa41ef853c8f2f1abc3cb475f87ee14f23a4c7490ebe1e9408e879e8ebf046408d88008e931d8c3a4811f0ebd243e48789e106be256a487c36306b625621cfc0df16aa0e7a485c155027522961bd86668f7b0164095439f86b60e7a3dcc18f15a617742f38139178e05ba3acc01106491ce63ac87eb023a1ee2357c6af0e721ef205fc45d017e033a3d0c0ef11491c6640284310f411a7600b869d085e1c62060c4310866217205fc0c1017d1de60bd81ae8b7316e43b2cb690cf10a1e0478091173109e613c8117050d162e598858a8e971d943bc811f0e95242607b8197027114ae2958284920f2db4467490581d6240e1be83aa915b10cc3c3478d802607a23b6c0df11591d563b68755023e1e32209c3e3159d0c06180841306b107360e6822292030b7c2738c38803b00745c448ff871e0e1c5ee457985ba08f4582426b84d62cfa1ebc54907ae15e23a7c0f703121d3a390c7211891143e1c7850e91f714841ca47a7886619fa083c105020e106a246c379091919661bf83368c17187432c82970a5a0f62287c25f0a1d109621287a681fb03f409c4481870e1202135c60b04d523e601a807891ef02e406583aa8e9b0df43a648f386921062476c01b11d923c60d1814a91df17642f145f9836e08942fc48ed805e0c52475c15112a1190e08486428253012c09448e98296052405c88e780360202472c38505fa0ce2471c00d11c3004c57e48df86f613f214cc06300ca0a6246ec44b0835236e0818148873f0da41cf489180b6077a2bac54109ea)) (q (ReplayFast.packedGroup 6 0x43408581fb005a02ac121848b095a255c20f894d04460fd426784dd12ba25641bb841106a1107e0c881fb01ea00bc0dd82ef03b205c41b885ed08162564588840f86b2133c11043f58446136c26e853d083e0fd2121c027004202ac067826f0bba06a423c8109128a064425c894b021a042c07a802f090a157c207895904862ea4566440f821225140c8826f0bba03d4207817087eb15ec1fa84608abf06a423c8109128a12e44a5802f0216043401380210156033c242826f0bba03d44ae85b5128a0e4c121c065099e1374121894c890b157c4ae837706e6255c4ac89b9090a1d7a2afc0ab0abe255c1b5895b0ba20dc44ac45d18bfa0e943ba876f09fe14f41fa845e8abf0fcc4dc426f835211e40848945032212e44a58065010a043408581fb005e02cc2e8895d04de0dac1b4895712b20fcc25688e484df00bc085810d035204244a28191010a07ec25c894b00ca11e40598027004202ac1b385d112ba18342f8802d12b62ddc4a3894f05ba09bc28a855f12ae0dc44ac85fd091607644a684dd044517f6286851109b215ec29e45d186ee255c2afc4ad18b911e60108027015603444bf80cf0706256a0d4c109128a064425c894b03f603d40108027005a02ac4af847901a225fc067895b06fe0e041be895712ba25642488573082206a4342864911be17542678223129906a64bf895b070225741be8959082202a42ee863102de110c0d4894688f3257c0848945032212e44a58065010a07ec23c855f01662c5c3188b150bfa0f2c2e8895709221b26470832c8ba30f2c084894507e625742e8840b08222b0c4ac45fd8212251404281fb032212e44a580650abe16f4329802f0d9225742fe8491066a255a2fec57303f6237c26785fc8d93157c0178bc112ae2544364816111e11b2625c894b092204244a2808503f60644364455f821604241bd837906ea25744ab895907de239223cc95f0972252c0328109005e122c23c855f0ab217f43b2836f06f2256c5c889568ecb133c245895f128a064404281fb0b7a02cc32985dd09fa15cc4ae88ff032203d40558ba908c117f60848945032212e44a5806503f600b42fe44798916257c0848945032212e44a58065021a042c0fd802d0a7a11e42fec223129a06ec2fe822109a22564177802f06ce0d5a2fec08503f603d42fe8b110bba16dc0b8837906ea102c4ab8ad912b112e64a084b88aff08141d1889489730434085802d03ea15fc4ab84b1896212e429e457f821a042c01681f5095e257c084894503f61e344d68895135e15fc0c9895d0702256c1d1c1ff074515fe25789ad112a257c1bc8067010a15fc3b2478d938a009c01080ab019e0344086810b005a07d4257895f06f2019c0848945010a07ec2bf861f0ecb26dc349461f830e251a2bfc0ab029e052c2af849f0a7907ee11b861f12be00b40fd857f094a07d209bc13713a6251a2bfc1fb1376253c11e857e8c3f270c0fd45b58cf2256225ac33f138112be25784b4856b0f2c5f1895683f7252c120894d048e0ad44a940c38afa136c29e4095886e02ac04a82a1164a25140a580f502160eec1e583eb07da255c29e833f018625643b288ce81872c9401780ab0542052c04a80c3129e12144af824903f6252a242c38909b2307a061c23f0472257c061894c879309241e88491133d0a7e1b7837906ea256c4ab895901221a220fbc571128e062414580d1016a253c055807102aa03cc4a8829f12a626d416e82d10c3e16940fb89bc8363128c5fc417d84a62caa0b3caeb068902ae4e080ab0362256c4bf848512ae24ac4a580cb0682255455f8be30882122c25183cb07d625744af894313b20f2412481ef1152254c0ce8944815706c44ad80ab06d225641b6895d090a104c4ab40ab82fa22540b3817d112a06c44ad897f0f1a02ac495894b030a02e402689490e4e25821ccc01f010102ae0d8895b12fe12144ab892b1296032c0448085015625644a282fd033606744a1895303de0f2c198417d928e06c44ad897f1256252c0be8085000200244a2819b033a250c4a9815507322f520bec9470362256c4bf878d1256252c0c289dd0b6a25741238953034206744f08943128a301403e85a702fa1ee21cec651073925fe06f89c08f1b2704245848512ae0614065878d06660c6417a895912aa02244bf478d9256252c12381e512a627844f1878c92ff00ec46a44859256252c4ed89430342254c12381b112b6251c0718485112a0cfc1b5834b0922257c0d8895b13b6250c4a380e306d6066c4a28085030a24ac4a580650342254c12381a312ba11942428895067e25fc28a80b30c62032c064848b0a2215c4221840b0822256446a8c5900762552242c92b129601940d8895b13b6250c4a380e306d6066c4a28085030a06844a98247162e2c7c58a80b902be1214040828b009e23a44aa83cb13cf0cec5d049db8362256c1b5892b129601940c2894701c6276c1e8895d034a067c4a98945180a091c1478085162e22cc58f814f02aa2254242c92b129602e4026848493cb085c47549db8362256c4a3836b01c60a6c4e049d986ee276c4ab4485825e25220d8c9c11256252c03281850362254c0d0819d034a27844a38943128a30144ae80db010a12144ab89db13b22b4c34389510796084c080894f12aa08ec01d869293b306c44a981a512ba) (q (ReplayFast.packedGroup 6 0x24ac4a584910212250c0c780f501560934128894d12a606ec4d0828f07920f2c2e082cf12ba17b44bf85d912b60a340b8402382fa255c495894b092204244a180f50042009c055802301a225fc067895b07020df44ae85b912b1008e0be895706f224ac4a584910212250c0c7808500c607ec2de85bf15d618f41678339129e09bc01188950026001419681350d250ce608489431256252c4a8817d12ae0de40c781fb010a018c2de8aeb0922081c6318948859f05f44ab83790212250c0c781fb010a24ac4a5849115a106a60848943010a018c167894682fb06a40be84ab129505f60848943005e05f40cb895d07162e2a0bec0270212250c0be828f12a607ec0d4848b06720d440558393129e1a244ad897f05de24ca1c9c1fb01ba0ce40d4848b05de2534084894302fa0a3c4a98935010a0a921a8c25104ae253c4a680dd05dd0ce64e08109128627b405480af06ce06a42458109128607ec07a802f06620f2c09c8ad31156252c25b89d512bd0b064a98c0712990a9e08489430042009c0558ba501e2254c5b1828f129506a601783330212250c0fd80f5003602f41b3838b070a0dfc4ae895912b6065c044897f035218dc0a7808113da22520d4c02f07960cd20bec109128607ec07a802f02fa0d9c1c5838506fe25744ac895b032e02244bf8b1b07960cd40be838b12ba04244a18367032e0dfc4ad897f03f60e144ac808900c616f4575848b095607b44a5417d938205f44a7802f06620eec1e583330212250c07a83e312ba065c09e8ad313da03742458109128607ec455894b096212dc087895f128a0dec454417d854e256c01783310042009c05581a901e205f44cc42a7805e0cc44cb897f005e0ccc245833107760f2c084894303f603d40cb836d163602144d489451296043c258420b80f600140f341a98212250c07a802f0352093c128824d1296254c4a6833106660f2c2458b610b9a0d120d4c109128607ec07a802f0042009c05580cf00d2034444a894702aa06244598085128a043c08886b6832726ec4a5414187160e144ae841112b104fe2ed8b1f0376043614781e68213043409f895f04b2097c084810b058104fe086813f129e0934127894d129605042f68193091607620c9c1410bda043409f894f049e252c126894d0376244408680cd005e0cca0a0c109128a043409f894f049a2534127894b037606a406681fb01ea00bc58885d9044205c426784d108160d644ac413f827e252c086825b12a609544a6814105ba251a0a0c0dd0bf225f209fc0dd035204340668109128a0214017813f12ba0dec0a0889504de255c0c980dd041509be06e849104171c9c1054141835201940848945010a07ec58b8b150b7a2bac055814112ae12440118ad100260014145832d0d260f2c0a7814a8283043406680ab0282090e1f58b9e828300bc0a08330827f00bc121836f06f2256c09f8956848703740d48109128a02140fd810d019a00bc055824312ae1244568828b1231090e1f98330835304240c8c61f128904364a3819112ae06a44af802f021a0dec1b7895d12b604fe1f98b90821b04244a28187027e06444ab802f021a064e2458332821b12e44a580650212251404281fb004e0084055813f019e034405985dd0322255c0c98959021a042c07a802f05de25340b8840b06b2137c29e83f7094e0ce20c8c19312b206a44af8027004202ac09f80cf01a206444a984b9129601940848945010a04340fd80f5005e12441bc8947030e02cc2de83510c762bf42ee865312ba0e4c00984cf065a13f421d8170832706a44af8027004202ac09f80cf01a206444a984b9129601940848945010a07ec07a83750326255c2488947030e02cc1a885dd0cf225720c9c243027e0434085802f03260ce42ac849d0a79064e12185710352257c1ba8027004202ac09f80cf01a212e44a5806502122514042810b03f60f2c1f7895d032610440598631088d090e0d4895f06ea009c01080ab027e033c06884b9129601940848945010a042c0fd80f504de255c15383ef04862572153c1a912be0dd41a48027004202ac09f80cf01a212e44a58109128a04340fd80f5054e2e344ae426f8352257c25c894b09220fd20d4c0ab0322254c25c894b021a042c0fd826f083e133c0d4853d09b60b6c4a6828b03762b9c2f68b11044106a605581910352254a20fc26f027e06444a9810d021600bc289848b095a255c1fa835712b10fd60138021015604fc06780d10322254c25c894b021225140fd80f506e20a9c4ae861f06a30214568828b12510a9e03280850487064c121426f804e0084055813f019e03440c889530972252c0328109128a0214086810b03f603d4017857d0b0214f44ae8193044625641b982438166177433c422389b20e4a0d4c57d054e0b6a09fc13f0942225406d8946827f06444a9813f12a20a8448a413f86ce12e44a580650212251404281fb003602cc2de8b170bba2bac58a81a912be04fc1c2837d12ae256c248893b017a1a0444a815f010104fe0848945010a07ec1b384b91296019405985dd0352257c58b8b15017a06444a980f50036256433c895d07160e044ab895b09222d4c44a8929027e02020d4c0f504450646084894501ea06a413785dd0322088e1c783890b6a25720c8c26f0bba06a423c8109128a064425c894b010a) (ReplayFast.packedGroup 6 0x250c0fd80f504be09644a9894d032a0a3c5b74111825e043c4a5811312ba008c4a28109128607ec07a841712b20224088813712be097c4a9819516b104de0888023128a044c4ae841712b2102c097810f129605f44ab8109128607ec24881ef16ca254c268825712990446066812f02262574084894301ea02944bf80dd12b6253c1538253049a04f44af894d0b921914088412f821e252c089895d02fa255c05583cb025e25fc06e821112b6253c0668469054e094c126845b12be2534248834513fe0442097c10912860e4c087894b02fa255c0978953026e094412b825f129e25344af808703761d7209bc3cb026e04fc0ba895e826f04244a18137026a04bc4a9817d12ae018c0fd8b170b4a0804087894b004625140fd82ef057e2532100c32300fa270209bc12f12a604244a183cb022625740fd80f50042009c05581370402257c09f838f12e216045d188b3049e251c29088eb042e03ca097c17d12ae04244a183cb021e252c03181fb051e08044af813f162e169458f824f064604bc10589311291093e0fd810f15a2252a100c137021e252c0be895703f61244568817582fa255c087894b0922139c089895d004625140178021004e02ac04380890e4a25344ac8387082e0d6406786bd09be12ea09bc10f1296044c4ae8023128a05f44ab802f0156033409b8087011225344ac8259082e0d644af846109be124425d8724826f043c4a581091286018c0fd8b17163e04dc4af825915ce253209bc17d12ae07ec24881ec821f044c4ae810f04aa253412e895f010e07ec127894f01ba04244a1806304b6254c0ca85bf0c96044433385e10b7a17bc58b85cb019a03d4055894705ba04dc31b868711d6080444a4137832a0f2c22d846108c615c40d9813505a10446011894502fa255c20584170baa2562087c11312ba008c4a28111021e04244a181fb01ea0084013802d0156084409b826f12be12bc09f838f03ea033c1458b1b032a254c2c086ab02ea1af2137c26f040a22540be83a312ad04de137817d12ae04dc2bf895e826f04244a1828d026604d4089895d0422018c0fd80f5027e02cc5698136851b27140be89570212250c137811312ba08440fd80f5005a0d5414683938312251a1aac11312ba008c4a2802f011225641a8c3870673105c1aa428d80c622cc2df8b3b051618f400381f509161a02137c11312ba084401189450212250c0fd802f0042009c055895b0702251c067818901de22540aa826f079611a422d841712b2022459d803b007225545d9894884df044c4ae8023128a05f44ab8109128607ec07a863707f2022419e895912aa105c55d42118042009c05580d112fe033c1c0895a8227044c0d4c92b1295044e4a38113129e05f44ab821112be1244084894303f6254413780db035109be0cb83d100d1084609f8211128d04fe0118945005e04fa108c113129e094c23c81091286065c0be895707a207ec07a863702aa23ac0d4c2111129044e08989c082d71244034411381ba04244a1819702fa255c1e88023128a07ec01780690922257c089813f810e02244a68959071213740ba8358822704244a181fb032e05f44ab83d101ea27b431b40698c76238c196402382fa255c084894300c607ec042818f1256252c034894f04de0374245802312ba0f441bb85bf0c7a1b22011c1a912a601a44a7813f0156008c4af892b129604240be89571286160408988d1112a251c341828b05b5044e011895f0352254c2c0802700d2253c09f80210156037414680cf0212250c0c7808502d6018c0fd80f5005e006c2db85d9050205c4089840b07761af20d4c069129e24ac4a5810912860a3c0d440698046257c495894b0212250c0c7808502fa255c0fd80f50042009c055825308f20a34067806901e222544a3895b02aa0dac43d88b312ba0a2c14782cf8b1e254a146c02312be04244a1818f010a05f44ab806303f60d9c1c4838f070616fc4ac895d12b618f4167426f8046257c0848943031e02140be895700c607ec4a780dd051a16fc31e826f07120e3c1c1895912ba256c167c2ed07a212d4192426f929e03740848943031e07ec0428063051a16fc32e85b7162224ac4a5826f051e254c145813f0046257c055858f12ba0b3c4a682db1256252c0dd817d12ae04244a183d1031e07ec0178571088e102c208840f12b10b3e0be89570212250c055802312be253c09f826f051624ac4a5828f12a6163c4ae83d1004e008406780dd031e07ec0428063051a16fc32e85b70bb203d401782cf0ae2111c205841112b213741ac42cf90d613742da428d8212250c495894b04de0a3c4a9828b129e04fc011895f02fa255c055837712ba160416d426f929e04fc495894b02fa255c08489430352254c13788d1112a1a0c4a3426f929e06a44a980dd0046257c0848943031e02140be895703f603d4010802701562c6c1e583d112ba2e8c4b884a101e506a609f80dd1256252c0d4817d12ae04244a18021004e02ac1b3836b019e256c07788950e2e251a09fc0dd0046257c495894b0212250c0c7817d12ae07ec07a802f0156033412f825912a62534147813f035205c41bb837106d6102c4ae895912b60d6428484691651008e495894b0212250c0c7817d12ae07ec2488379004609bc4a780dd059e0a3c1a8895284df008c066817d12ae))))) (q (q (q (ReplayFast.packedGroup 6 0x18404381bb05de309c58b848b0bfe1694011895505ea0c6462e895912be1344110402380760d044b140098012001c4ab802309161964099813107e627a2011c02312b2257c003895706fe02ac0378133025e301c4a684d11256252c00b87b7047607642fa862316ce13da099c02312b20224003895706fe005c03787b71256252c11d80dd015604cc17780b7058104ce3db892b129608ec06e802312b20224250889500c2005c003895709162b0432c895500760fac4ef8692816f005c3db892b129608ec250889501ba018401080ab15fa2b44002828b051e1a4c05b8942825f254c0c589468047001c4ab8319091624ac00389570f6e008c4a98017129608ec06e8acf079607bc1f589428047001c4ab82fd06fe005c03787b71256252c06e80ab180e25345c88319091626941f584131286065c4ae4017802e250c003895700de1edc2508895015627544af812f12ba0db41b9895b12b22c240118946825f27544af80070362255a058c4a3155d005e0038957004202ac48b83eb028d001e01080ab000e02bc00b80b10796044e48b8146800f00840558113000e0a2c0978943029a0f9c098c0a912b904be1c9811282230a2c01080ab029e04c44c840078226001c4ad84a1112a1edc06e892b129608ec035800912be0d2c19e895503da17d4311812f022222c44ac837d0e9a0eac2678bb08223053c01080ab079604cc088412f9256252c003895b00d6128444a87b70476044c06e834b067a25545e189490386251a089c92b1296001c4ad806b0f6e08ec250889501ba0084055801701620f2c0a681470516053c49f406b892201aa058c11306ee02c44ae4113800e256c3db892b129608ec06e816b00d502c6003895b0702128444a80b112f20ea2058c00712b61edc495894b0476128444a80dd091a01aa00bc00712b6005c035c00912bd005e035848b094222543db892b1296250c003895b04760374055848d06f205ac00b82ef07960f444a6895d08d20e04563845f180e072a035c9430f6e24ac4a5823b0942225406e806100d6257c248837902d61c9457e8ad10cce001409a86d080d7001c004895a800f0c6c3db892b129608ec250889501ba02ac49b80b1067e0dac4af8007129a023c12c80cf00d6250c1c986c500c2199c58b88d516be168458f800500fa04d40f340079256252c25088950f6e24dc4af831b0162001c4a9825f022604bc4a18bbb011a0642097c18f056e2512089c92b129606ec043836b0942225419f87b70476037403080210156199c58b8b5f0b422c7c1e5807d03ce053c09a8110800f24ac4a581bb010e0dac2508895067e1edc11d80dd00c2008405580070cce2c5c5af85a1163e0f2c03e81e7029e0a3c088c1471285001e1b584a1112a0cfc3db892b129608ec06e8021015606544a1811103ce17d457c85a1118601f4003814f028e0f2c5914111832a250c145892c821f0cfc4b1410987220d04487839f05d2258c27485a10c5e0d3a07fc995128d02de0a781448163255c4a580b7129202c44af8937138102de11d806712fe0d9c01080ab127a257c1c4838f12b2257404482ed096a02a42de8667162e2bac2d08b15064a2594145820b126102c611d838912b20e3c4ae84b5011225fc1b3864d112a00e446a80a9831a251a052c155054501ee34a895c80e7034403d406d88ee1222004c4fb129e25440368203129608340778895129200e411d80bb128e037428f8383004202ac2b780730162255c0528009091601ec28684cd0b42133c23b85f70152087c4a1894d0d660e5404489588163128c55f80c7099a0bfc24440098ade08ec06e80210156029424583230a1a133423b80a9128605543598b3f001203fa054c161028e05141f083ed053902960da823b01ba008405581e915f2168459f814f02aa26544a182a1028e254c1e5818b00d101ce01089d912ba00645e2894280db147c1c183aa80530bd40634027831a307200cc947112a055405480af01620064036894b004e254c2c7828b15e5009e05480af00da24e44a54019803202ac013825316ed00660108029003200ac048895906e2255c25181c4804f251c44a894f00460d9c05580cf014a252c013810903ee11a41458947112a02bc1b380ab08be117405b83cb081630144a28073121504264a982dd112a055405480b111ae2524252826b038e259a05bc367015602dc22f4027928e22541b380ab0b0211a422f8027016f02dc4ac837107c6255a013c0ab180a009c4a240a58d061c5c14582ce804f1604057836708be0d1c1e5840b00e61a1a011c25d04be252c38b8952804300bc0be895700462514010836706ee0dc4088895c8043008c4a28109128607ec07a8021004e02ac089895d025e0294087895f027e0e3c067813712b62dec0778947129e22540aa831c826f0294089895d021e257c09f8211025e05f44ab8109128607ec07a894703120a6c31b89e51129044619c8958821f05f44ab810f12961244089895d014a08440978109128607ec1c98068814b04bc087894b02fa255c084894303f60444052813712be12440f7895304a2095c4a7894d134e07644ad85f50c7a3094173895915762552052c0cd025e043c4a5811312ba05f44ab8109128603d4052897f01ba256c4a782a704a6093409e895f129a173c2488166826f04bc087894b0212) (ReplayFast.packedGroup 6 0x63c07e406f80ca04fc03781e50d2504fe31e85ab00ed04f60ce8c06827714cc1cd4137833215cc614413399162a8a098c26509e6146a097cc110ad103fe278854701fd044e0ea8c80822317b42d787a70ca9043e23884f5092d042623686cd0d761672082c4e509c2096428840ff8d1a1462007c4f1001d03ce5198a0302aa23f206ec25b03e902de0ea866b0c2614ac23f40af87ce190a055c189035d02a60ab88d2814b1564227850b0b05024e04982271131025640d830f103901ee39c807b0236047c3b8407b8f260464415406f86ee0f44196406b86e6302a034c10502ed00e60d387308047113435f40218042046c08e87ba80431fbc08c882e8033067c3ea4017810608e41138ab4801f11b423e400d845a2e0c142400b89ce138a004c14f024e226a003c1810af10016129852304e1000e0718bbc800306a44a880010476084c4a74001800e128400b800501e600244ac8947001e255c0008943112a002c4a580030b42171c57c8acf06320f2c245897b0d0d0026000894309420dd41b9800c8007251c005894b0002250c250889502aa005c00280f30032001c007895701a201dc004800312aa2b04080848b079622ac5698686801725f40008943094222540aa8017129e00140688b3f0b4217dc010800b1299008600c8007001e255c25581c6802f006400380af0002250c00280d10176128444a80ab01e20a7c4ad894712be0db400b815512ba252c2c7893912a50066003828b0032252c010836d12ba003c4ab83e312dd00860008943000a128444a895b01e2251c341894e80330a2c0078957015e00044a1800501a2128444a88d71292005c4ad894702aa2cfc2d085c702760f2c5a84017801e255c1b6836f12ba257c25b8bf8801f00044a184a106d60de41bb895b001b257c00c895c800f001c0d4400b836e263a003c4a1112a003c4a481b5000a034400380170b422be40f380210bee002c4a7898f129a07a40008943001a0afc45d818f128900860078949036a005c2d08af903ce001c00280d1094222540308111001a199a00bc00f1292128444a80390002250c00280d113da01da007c20d12a1002e003800b001b021c0428414801700044a18005128e0624078895b01a202f4250889500c2199c34985a1000600ec03e863712aa0cfc15a40098942225401d800501a2128444a8021015603fc03b4007835200044a18953032a001406884a107aa2252000c00501a2128444a8061004202ac00383cb001203c44ad8947000218cc00b800b132a02944a8894b05420fac4a989570316091c19f83e48017005c0008af9000a0024078895b000e034405e80bb09422254006828b0ac6003c4a58ae7129a09f40058249048e257c4a9826905aa14f40f583f112ad002e007894b00022be4006828b15ce25340028009000e158c00b894701a2128444a80611786079c4a4800b040e199c20381870549005e002800901e2256c003836b06da260c4ab401388ca1112007c941001b00240c98007016e000431980050012251c078895b000e0f2c06884a1112a008419f836b0cb6233c195895f12b2122c47d894d04820fe40c6807a800300240c985a1000a00244a380f112b6001c1e580d1094222541f583e712ae257419f836b031a01f4000814f048e254404a89528013001c05b894f001a252c11d80070796003c2d0863315f2002400b806b03d2004c1944017894203cc0024009801e16844a7800d129608ec00383cb0942225419f895b00d60f9c004895c801f253c006894b000e0f2c00783e712b9003e11d83770152000600280d109422254030806900d6256c19f8000801b0084055891712820512000cb5f0002043a004c3770c66001406884a1112a0184196800d0152199a003c0210156044a002c00712ae003c002838b0261001600389570f6e24ac4a5800f000a250c0ca89530156063c4a2808d00de065c4ae8ba312be00244ad8517180e253411d80dd004616a4307826d12a208344a44005825e00244ad8017000e255c03787b71256252c11d84a1112a0084055814d0516008c2d08af915ce079c0f6894d000a122c04788e516ae033c4ac895504b204244af4023825e00244ad800712ae128444a802317c62552097c00f000e255c0978943032e265a097c007016f0fac4ab400f8012256c00b800712ae1edc495894b0476128444a80dd001e255401d834111aa24bc044848b13ad003e097894d011e00244ad8017000e255c03787b71256252c11d84a1112a037403080ab05ea003c58b808912b20e1460380cf12a6096405b832f159d02de0038957011225641c28abe801f04bc4a6808f0012256c003895700de1edc055800f0666301c067833112a60964197400f963e005c00389570f6e24ac4a580dd070a2564044800f066a122c05b893512a5003e250889500c21edc06e80171256252c11d800712ae0e144ac80890b6e1764066812f129a02ac0998953026e15c416d828b057e079c4a2800f028205c209bc7b71256252c11d80dd094222540308017000e255c1c28959011216fc311800912b60e344af8517019a04bc4a684f9099e0f7c1f481cc82671edc495894b04760374250889500c2001c4ab838512b20e2c4ae8c1d0c0e00244ad838d12be145c2eb8946825f00244ad8017000e255c3db892b129608ec250889501ba)) (q (ReplayFast.packedGroup 6 0xcbe06084f103ed0a0e14185690d422acc06081f7071a124c1c0432786322d342704201840221ba134c78104d21e0a17fc4c9062100e63df883b0eee00e441b42eb97ee196423540cd819a1b7216dc46d092a2fcc23f42d785ae1b043654271817602f4288425384a609c216bc88f0d3e2232163c01503990b1606683328583032405c8270856b1274400414188ee0502082cc5902090a8615088fc855b01b426642a194da0cfc538429b81a6036c4b64299950e2a1419e890c84bb00dc01a80008367036c0d94133826609744cd892284f32fdc557861684bb321419d891c843b1cbc3d24211842210cc21242118f46109c40441d385aa071200ac015070103ee12e8584802b0d2c386801507fa03ea0c1c8430846211a00ac2d1056a118c2a2838d01f6053c00a81f7072a074c218842f03061e8a0e9c2510352112c2b486a90b360b5c0608559189a0e6c2738c37100d060e2a285690d42186c13a82990d5a18b4354859b0d4618045f6817f0f12099c28e80e309de13b41088598808f1f8c3f583230f9d0056263838d01f60b440a7831b0a8a15a4351861315be140402186a10c3609d414c867d08de1cf45f380470ce2074c14d8561086609e42138183002a0ecc3988591058a17ec323821d0fb61fc426b40478a8a2adc39e80470ad21a8c33e8be708de1a8430d861304ea2b7c0e9856105360a6417583b3076a1712122c3d5058108461638b7881f70e0407d834a83870a8419340fb81f60b6c1d182ad098215142b386a115661aa42cd86a30c26070c1aa883f071e0bfc218839304221e7a0e1c1f7065e070c2108245064d078e0f180210f290e8e2a285670d46184c1d1877d103230b43e443a388621ebc3538ade872709d456f87e7078a1b5c3ce438f902a08444444355871e2b7c1aa87e7078a0f221aac88f06aa221a1c7c3930aee20d2197cb0f071e0e0c19742ad898e03ee07d82ad01f61514390825085372ac4350854504ea0e8a07dc54505b6159c3518613053603ec414875715bd03ee2a285670d42186c351867d0c2619ac1e58c47133a0bac3b587b5034e00e4216852901f50bae38f801485372134401871f103109161a4845481f70b0c4188bb9104d00560238be708de151413a8adf03a6158414c82eb01f600542c985ff076e103426984d7048a0872135c26b05361ec216bc471042213a440282d710150f5621784310ea10f263cd877304ea1b5a1e1c42f0ed10efe425842f1089004e1b68012844714dc11142bd8a6a0af2037c37700dd019603285f2802f035c00b42618aa2182a049c26101250c0e0708976800706340014013831a004a111c30304450af629d82bd11b90eee186830b0f0d0e561ca81f6874711bc39e83c30b290e7e2b983da87371ab431686a90b36099c4808788872b0e041a5838d107e06921c9c699104506a614881a90866109c42b434b86961b8c3f6434b886210cc42f41a9852206a20fbc34b03ed0e3e5dc8be9161d0d4e0d181a10b0d07be20881ee861f1cec39f40c1861e03020ecc54106a506960d2843103b10e363838431085e1f1a09bc37b026d0e061c0883908661f021c0c431085e1efa1aac4f510650d4e2a1854510790af622582bd0b0d07de0fb87ee869710c421787dc852b184430d8294868b0c244364339820625aa199c0bd04e10cbe226846a865b10bc433432983ba076c01942fd8e3610dc47941c383860bf217fc2ff11110b662ae82d908a2161a18dc2ad0cde1fa2187c431085e1f62060c0c10fd50bfe21887fa85fb1fd4218887c838710b40e142ef81721f0a0aaca1302aa248a173cb2d019d0b6e2b2840485a315ac39542cf909e10c43e542c1915a1d4a15ac56508010ab62188736854f190c15642a58d861062151c1510e9d0a861a48bd0853f1f142198840853b0a741ae835b130d0a7654c836313150a6e135854e83f71a740fd41418d3a050209ec69d02790a3634e8b08850b1a7435c42818d3a149a05fc69d017d09ce34e850284df1a74140426d8d3a2e8a067c69d019d00ce34e803284a309443e7843310a109ae08f811b0ecd09a6187877e84cb112c46e88590839096e27f86210b0614cc298841b057e2312128c43104a109665f5822c84af13fc225822d0482188429988c5057e237212ac02d0fa5094621787cc849f1a3c3c4424d8d3a07ec1a980328483112c29b853108321364116c44b0b05086e0bf87a90f11002e10d800a825b10142ad812d11263112112c507189908860818146842f21e40a3421189d21e22105c18d035d081e0af88e8840708944b9420189d621c20fdc3bf077a00ca0fbc43310c107be0b8889d00ed07b61c488c083d705f431a8bcc83d3021459041e78172032c1d641e5885e1e8a0e6c1cd0e15078e010875b023e1dca0ecc43310c90736218870080ef00dc06d815700ed072e0438239162d07162ae844b0b0d070e21587d883771abc3cb87f3023220c2095c02f003e04aa02dc05b167906de56d87bc83531d043f241a58fe610bc3f04199836a0444086413f830e04fa087c547021d02a60c380a8832706944b8410d848e04320c8c3711925063e1ad89b282fb0dac4f3400581e200120bac5810a1d05ce06988f882e305e4466416b8aca14fc139416788b205ca0b0c1e31115050627084e5071a11ca00cc417003104fe06a877881fb) (q (ReplayFast.packedGroup 6 0xb9453784cf06be0dcc1a740f591fa01840418c3f04a60c0c0e58a6914c60c1452980f50ca9028e234851f074d0066019809914ea28cc075897501a201cc05689b1003204e453780a3036229ca09cc0d101d625d4519809914ea00cc03980ad1362229400c40a39466026453a807301a203c453280eb12ea03bc47e80330b4e179c2d08061004e08f411c8a6914c6028c0d680f582f60afc51440a381e2299401980ef11fa03ac4ba826306c2028a056c5a70bce168c2d78181172a0592039c18d031606245398a6914060f9c0c9401994da169c2f385a10b8e00cc04c8a7501de23f40308a3301d625d40788a6501a202e4039837104a629bc00c83cb07ce280c07e8139145203d4056401988d2064c00c8a6914520b745df40738b4218cc2d280830606072c5348a6300e60f2c0c98a73050e280c0a1c15d044101ce19288cf05ca07b4537403381de23f403080eb12ea00d40418a3301e2299405c80b5029e03cc0ab83271362088408183cb07d60f9c536825314e606340a180730b421694319830303962e841928a6914c629ac1728213039e0164019414381de23f451980f30172053c0ab89b104420fac081885b187d026607788fd01d625d401a8a3301a2050c0de8a73048630fc04c8079029e03cc0ab83e7067226c204cc24314da0de40de8a7301e2299411f80ef11fa01840758975010628cc06885a10132199c0c38a28848706f4539814314d603c4532823f01de23f403080eb12ea00d451983e304862b3c537837506be17ac5148099175506f60a180f114ca08fc27380ef11fa01840758975006a020c51980d101720dec0c681bd162a169416a8c3f1676090e07780bd0172053c12180f285ab23f45198173029e03cc0ab89b104420f2c1f582e714d902662d185af0b42050c53580f114ca08fc07788fd00c203ac4ba8035010628cc06882d50606199c5348189140602641af88cb14dd026604c8227057e298a16ac37906ea29b46288a6e82870cbc536837901e2299411f80ef11fa01840758975006a020c51980d10172050c16a81bd0b4a2cec03b814f01e608844d842d5946606340c58187031229cc5348a29140611a45fd82d505dd050e5198143031a062453983e71405050e1978a6d06f203c4532823f01de23f403080eb12ea00d40418a3301a202e40de85a5167601dc0a780f3064e26c40a1885a865f03c4532823f01de23f40758975006a020c51980d1020211041f58a7301e60dec0c68b3a865723f453882a106822afc5354327946623f40798157169626c217ec2fd0ae909ae13587810f9e046440e431781b62de2182c4870621025e174835f00d6198c04b42e797420cac54f849114d5093e05b824e856712441bc8c688553019c0448371162d0a9e0d08220854b2484492841111b107060e081de8397035c0e5429f86d20d6c35842878b8e18cc1e883770eb20312141c337066a02f41cc427f9312227c19e89868477272c45a833d1391044611d811084e31e143ce83230f3100e601c8a5a84d30e0c30b4111822218e212ac02d0036077a129ca6d06ee29ca126c9cd13920cec4e5422383c606ec278807a843b226c12242118422185a109c3e10a5d07c6186881e80a7014c04f41e184e2094a02bc05703bd0766016827f03e20aa203ecb4900f907160278316838703545ce414d829a06fe168848f0281060e3c5879106121e0a0b5c3bb04d10536011831a828308742178618825b112c0964137850e050208bc389044501be0cb806e820b023417340fb849604da036c30b04a100e647a833d14b9008e260870d01f601b40118039069603040d4856d03a61a8c35486a1034a19f43328ab304fa13d4087871b0aea1ad40f08349086e0b0c12a841d0a660a9a07dc02301f61c341a581f70182070c0d440fb8e1a008c0d4844909062f42036c70d00da053401c406d8e1a131c03640238e1a00e401182d5098e05ac01184c700720b5413e8477112e15b4354859b071a07dc0d2832f01f501b61fe816a804700e4263806d15b611dc13e81050aba008c0c1410582d609f42b188970a7a041408b83830665060e0e281be82d705ac2b386a90b360e340fb8251034a03043a3832f072e1e243d18431043905360e981a8822f0f7423540a38b162eaa01cc4c1098e028c0fb80390a6a045c15e870c822f15b41c682910736087201cc03901470a0c0d2403980721c3203fc88710ea0c8c4294039802a01b418281d9071e0054036830508ee0c9c0518565022e07642b686a90b361a8c309842915b606dc143807f0dbe2c3c5dc83fd0772139c16181830f1200e440387ff0fce1d8203fc0150aca10140d4824d02ce01fc0a6816883b307dc0ec8b0f09ce0f4c14f41d983b2159c35486410549045e2b282b304260ff41a18117071f218421887dc822f15b4356862d0d52166c35186130aca0acc0a7811708620e340d487a30a3a0e4445041178fa2207c41c880710a2215442e884315be045c0bf832304ce0f344c243438ada1aa432081f7054b09441cb8343085e10cc023429f986e1c643c4829e84ab2b8c3508ab303520d2c15280c082c3065c0b041bf88ee06fa0e4c255039106fe0df84888423229c28640fb8f12084206ec1f501ba03ea17cc6e108d506fe17c81be86ab13c43c4424d88961bd41264345868a0942199c37d09c1) (ReplayFast.packedGroup 6 0x25d2063c40b157502f62318a3301060ddc0338035136200bc001818d01aa06045bc81af046e179414685cb0336280c1e8888a815f00d44d88463005e28cc09f85e30bb205b2056c3cb07a201543218a02814b000c047826d14e600d44d8802f070628cc09e80e1031a28a40bc8411035e23bc0b84007806a26c40018007096625d202ac3d1018d00ee01d82f500aa016e027831280ab29c401d82f5159e29bc02a88fd01be00d44d8803708c600bc02d8ac9168a193a02dc03b00b629c417a8acf14de01543a28a750daa0cc405280cb00060c4409b8023097e080202ac35d062601544ba40ab806a26c401781a3033e280c5198a2902f202aa01dc46314e200bc535803b015e02b447e40af830a29ac2318a71006a26c40178acf14de0d6c05e8a32807729ac01a89b1078e29c45198035136229ac231802f007629cc0c680af11fa2b3c537835b017b0c8405dcb2712e902be231802f015b01a45678a6e807729ac2318a71005e0e2c01d8a03012e23f403480ba812f057c5cf40698eda2d2414f403b871629c451980e3006a26c453580450006018c0c482a3030205e44ba8969019e08dc2098a6f00760d0402ccb2711f900ee044836906b62b1201ac03b006a2d0c53540358e1a02b447e80af12ea00d40698463005e01645388469146629cc0c680bd14de0dcc174835f012e28a407381b300d20344323406994de0d341a7840b00d2067453482dd14ca001415c8c3c81cf00bc2f280d18b4a2eaa04bc17b012d02f6386803b159e0ff40934059807602b447e805906da0da453980bb882629ba057c003163100ee05688fd14da00ec53882a106d6016453580df0e1a118c0178003096614144ba82f702e629bc2d5835d073900ee01d81b714d500ee3868a3308d229cc0c680ad11fa036c1298a6d00ce118c017833d007601e42d085a70b4a18cc14385e71742280c0d983cb0206057446d8147054e1b4c16c8a69162e0b2c3c240598e1a118c01780590eda2d2435840ad82c6049a00bc0d3005e05cc00b85a714e6179c10540a394ea08fc532407d82e6034c5da401781c600bc0b985a30b4e16bc2f38c0d027e005a039c0e3005e01f202cc00306c62c644ba404d84ea0a5456f402f805e28ca025c10310b500be0268a03029e05444d8802f11fa012c0018080809b00bc47e814f009a01645388003004a29ac32183cb0b3e083c10a8a6d18be294c5328975045607aa02cc04d011a00bc47e814f0006083c3d08c5f042a294c4d8897514ca020c06a81810af2195453485ad0b3e02bc5c38a6d14e6094c53a8067031a0bca026c02f11fa053c00180590099017e001804d91ce2cd453989b1000600945358045145205e40268c5f14a625d406a809714de085453285790caa29a42d681a1028a051c632821314da094c08b806703d208fc53a4059805e23f40a78033820604a2017c157136200a60a7812680330f2c0be401794521204537401388ca28ca001c2510066006453880bd002e00a405884a314d60f2c1f583e306560c645018a7301da039c537829d060e018c5328975146601cc2d6862f0cbe000c0c780130472133c2b885bb14c5005e019801914e2034405e8a75005e29cc02f8a6b157e0bd45f1848b056a0f2c1f58a0300c6065c051801714ca03a44ba8a3301e6119405a89b100b202b205ac18115ea22ba056c0b504dd005e05a801712ea01541374017803229c453a851714e6065c031836f01a2020c07d8a690576005c53140a3803229c41b780d101da039c5328975047e020c2cb80a280bf00bc539801914e20dbc068834111fa03b40738a6512ea28cc28b836300e611943fc402f803229c41b7803301a202f405c844108260f8c5358a6f06620d04044835b005e23f407680e718ca28cc5328975140601cc11f80630312165a019c01914e203441508a6d01da039c033836b067629944ba8a3314d6020c05185ad0b5e00cc53a823f0b6e000c0c3818914e600fe5148a0302be02ba019c0ed14ca019c00c8a7106d628cc07389750106028c2d6830314d216cc328862f0bee013c06880ad006629cc01f8a6f05da06441a7840b099e0d1c0ba84630a2a2b2201fc0ed14ca28cc073897501060c0c53482f70176298c01f805e818f057c501403381da29940738975009e00645388a33014616b42fb80ad0b6619441b580d108ca06341d08515006502ee26e82bb0602126c62d403f807e17dc041801914e202f411c821f0bd6000c2678a2914e6105c1ac40ad803229c405e835d14de0bdc0f68357062a298c2678487043e294a051c04f00e60d7404ccbef14dd01ce33f805f841e294a019c04f01ce25d40418a3301da299400c8a7106d6019c0198a6f05ee01cc0a7816302be26c450180f700be16c42d685cb060616340628a690516163c539405f862a017c2438a5280e7039c4ba8083146603b4532820f14a608ac03985ad0c7e04944d8407385ee0344333823903da298a019c04f01ce25d40418a3301da299400c8a7106d6019c06880bd01760d74176820f14a600fc33f822b0b5a2c0c317830304720d3c5348a63099e1a5c28682bb0afa13045cd401981d603bc4ba88fd00662eac019809914ea03bc51980eb12ea03c453280d1017a02ec2d085a30b4a18bc2d7801900e602b44d880a314e603d45a18a6b0a3e128c06383190a1a)))) (q (q (ReplayFast.packedGroup 6 0x205a00bc3c30ed5004e018801f03bd004645e8926800f112c116825f0b0d000e5198003002600644ba8007096629aa003c013003225d40038a7108ca0044537802f00d20162009c02b002e29ac003818d002229bc01a89b1005e015401d803f12ea03541af8165009e16c42d685af0872172c013805b115e01845368a0311fa0dfc009819b012d00fe02a802b002e001c0c6801114de00d44d8804514da0104154803f0b96010c61f40458056004453780351362001c1b9818d011200bc001804907960fac0098a0315a6018c07b80b3063a036c532807311f900fe01580351362005c5358045000e06340088a6f005e01041548b150b4a00fa01dc03b00560044537801714d60ba401a89b1008a001c1b9818d005e017c4ba806714da0104154805b162a1694322834d061200fe03c88cf007e23f2033c01114de0dcc01a89b1005e000c02483cb07d6280c0b08463171d017e174835f02ca198c1a6405b80560044537800706e606340448067008216da02ac03b002229bc00b8a6b05d2001c01a89b1145210440b885df0c9601ac1af830912ea02a402c404f86be0c82024c6f71721010e0ad80ad0141010606d80e100b500ee01d802b006a26c400b8a6b008a0044537800706e60634044802f11fa036c59d403b802e29ac0088a6f005e00ec4ba835f017a057c3c3403b8092027a015c03b11fa00ac00183cb007e29b45c8801f01020044537815f017a02ea01fc007006a02b41e8805500bd00ee03880170006094461f837f00760eaa015c0a7006a26c400b8a6b008a0044537802f007e280c02188fd005629b461f8040805708dc001837f07d62e4419b802b177629a4251824b14e9010e01f8a03009e000c11e8239047e29a45318a75011e2e1a01fc01114de00d44d888af007e23f4057897500e6299401d804280e7012460c4043802229bc001823d047208fc5348a6314ea02941c18463075900fe56985a7018d00ee292851f0145005e01d8a03000e00fc0088a6f015e005a01fc3cb07a200fa01dc91311fa010c514819b011a036c01a89b1006e00ec0088a6f000e0dcc0c68089005e000c03b8b3b0b4e08dc2f380cf01a20e0c53a83a7047e1494532404391fa00d44d8801114de07bc003403f820229b201dc0351362060400bcbe112e9001e539801114de022401a89b1005e005c536806706e20bb4128803f14e2006415080e3067625d401d8a6b18be0854107815f14ca294c501804301ee001c534808b14ea08fc28b88b3063a2bdc2a88323079e09ec0dc8677116d00fe01f8a72803300d44d88181003100fe00188c68077061c0c4803e802f000c00b83e300762fe426283e30801005e1c58469075a130c5fc40118022005c2098a72802300444ba8a33006a26c40c0809b0031005e519818d002225d401a89b1030200641be80d5005e000c56783cb07d6280c5a080b4802328cc0088a6b006a26c40178003013229c4071801701960d9c1c28387071229b4539807d14ea0cec0c68465035e05e4593809d145223f400d876d17b601cc0bb85a10bd2102c32f84f10885005e04c8a711466004453580351362031400b83cb07c60f9c5368a0306d60cec5d08ad5115d005e00b8059013229c45198467005e0264538801114d61db42d385e706d6019c0628a3301c6024401a89b1000602ac0678237010a28a437b8350810b02140c38179062d0316519809914e2038c01a89b1005e29cc0c68465056201f62f0807d002e178403e80c5005e004453585e50b4a1db447e8b1514e628cc01a817d015a0154143805f80be280a062c01114d60cec00b4099946600445358035136200bc001809b159e0c644828b8f097a0ff40b5875680fb0f2c0088a6b0c66171c0be8a6d07c6004c539405b91fa013e10a8a64802f2b3c5364011806a26c45f88975002200640c08a3280232fc44ba8011159e005a020c90700f1006653880d9006a26c401e802f008223f400c8a6f1812303200cc04111fa00645388035136200f40178011159e0a8402d4041803229c401a89b1005e000c02780251466057c501809903120d742338320803329c401a89b1007a00bc5358609008223f42d88b150b8600641e38122803300d44d880f701f2280c514815f0b3e190c00c8a6c80b70d9403e4013806a26c401783cb07d624245014011802600445388017813628ca008c01100b623f2008c0d901a629b41b58035136200f417b83cb005e01e42d08633064a00440628a0307ce29cc5198035136206042328016818b00bc3458ad301fa0314514835114e5016e17b805a81a70bdc1c8805b0541004e2098a7306322b3c0018ac30816004c5388903097a0c42009c3cb006a26c4017836d07d6280c0098160817b280c0578189006a26c401780d314d60d7c19084630179034e1e58a03020229b44648538817b000c5c78869117d02be01a89b1115e17242d7836102c902864578a02813729b41be8003015e028447e88c9075229cc05e809a814300d44d880db018e169c2f380d3030202844ba40d386fa000c1d480d1805e118c23481af031a29ca063c03500ee26c2057c035136200bc51480f902f2061c05788fd006e036c06885e50bc616942ec807902de031c61f40d1815e23f406d8035136228a40c3817906fa00bc0018b41035d02be514837d00060ea4057809b8136) (ReplayFast.packedGroup 6 0x264c04788b5139600c4030800508d22f844e7889b13460a6c1e88377002e09c41df877b00b20132047cc5f0002083c10a8205135626fc0cc800280e706ec00c82c90719016e47682f7050a071410c4025952e009448f4053811a1c32025c08500362122005c3ff0015010e2ab800a805f155400540298ade002a00fc04300150016005804300160bfc0058a9b000a13240114005948a0014491814f02ae05544e6801f01120fac0a180cb0db60cc2002c00500e600a44e64005801600bc005814f006627343218a2d01f2317c20188e9131a001414584cb007a06ec0f184c5040a083c141807b0006297c551806700b603fa01dc00b07fe024c047803b048a024c1c68615070100ee2a4838d102e005c1648135034e00ec620843d087e18a431285d30c3a09845598159052e0a4c027857700a609ec124804a81270b44005870d07fe049c1c682af048a02460d381191345023e219870d10aa02361fd800a80bb1b5432c89c900ba2732045c5470a92018a041c4c90015018645a8061139502061d3808880eb1b5432c8a9100ba2a52034c4c500150116265800a807301a41528061154a28ac2088aa0806301d44e440218062008401c8045017d01a60348aa88047008c0c14075916a02044e5403b8076152a039ca1302a22912034caab082228b2033c31f04a1018619f825080bb0d04128405380ea0942027c32304a1011622980828073115c04140318772020a013c0691105008e23d816a8017002c0e640218836020a00ac27d0a79002e386803105a200542188021004e008c00581e48063008426381f6804f00841688027004607442808380804f009c57186a115661a8c33e8613002a008426382d104fa05340e881db03ba0a2408f8423010600c423a834b05fa0302018cae30d52166c0fd84c10df61bbc37383550dfd009e0108023004201bc26382d10ada1ab431686a30c26180400a846303a20a24218842f023a048416787ab0ffa099c030401580de06941c68021098e009c01084c100de0b5c0fb86b5059a0b2c08a8ae30d52166c33286a30cfa0054145853f0f1204bc28c8705101e20440278471021e2eb426a40278042131c010802303a214fc04584330282009c3f74021837e0c6a00dc30904a1001e24f84a90a7900161fd82ff000e00140228250800f132c264803900360ffc107856f05fe00141288007024e093403987570062075c01081d510c60e5c032403987f6023a00dc56f07fe0bfc00282510036049c126401b87fe1d22002c00507fe049a002c4690c2e0e0c2a982f9114611a42a986170ade0fec26284c9000a001c00d801304321afc033401b88d2154c17c861707060ffc2b783fb01620bfc26282110992161c1288007053208ec3a4803900360f04029808d00b9014e029827f044e221415d80c28073027c13f8227045622140e08038808b0114047c4c504f1023623480eb04d20eaa045c861004e201a044c13304a1021e1cb8250810b0c3412840838522215c21987e481030cf4128407d87fa1c3203cc4f1049d01de0ea8a5c80e7049c52d8031135501be386806b800e06a2034c70d000e0c3a033c1c901b900fe44c803f04062602032c0170f66046c40f4063865a21ca027c0e506da013a030c2e305be08d40c581c28017074403086030d22002c1c64061875e1a92006c00d0565017e006806e80b700340324059801a22e202ac00d0b6d013e00685bc8097003457e4049812a0c2c0f840458ade04ca021c3ff0e1901061f0878e807f2264049822914b100ee29683d6801b0034367803f007610c4379403b8082180401d8083010e1c2411884c70e65010639186010106021c38184090e1d00fe020842f0c020034396802303a200fc3844041837e003201fc083010e08ca01dc713085e1c52006c03b0086003201dc03b007e1c2201dc70d00760034020843107fe1b62020c045001a00ec0418087034e046402086c7099613243a14045801a10c4388400d8dd21b9401d8049001a1bac04186ed0dca021c01d84cb0dfa08c4157804b0c0a18ac16f82c303e61c94301866d17ea0112025c6ed0dca00ec13384cb0df9003637486ed0dca020c043800d00962e1438e404b84ce1bf40ea84c70df1003637286e904ea00ec0418087001a01260ea804589921be2021c4330e250106041808704621fdc0bf403f88621b9201dc735085e1ca200cc74b00321f0408e87ac806b091c0ca828f05a60432018c75706160c340b587d10232207a013c5690d461aa4300859b001708bc0058788800f009c2258007044a074c1634027898a001e512844b114200ec01f80270aa61a6c45380070a460e94140819d0061001e013844b114200ec01a8a25114e23dc06780ef07fe001c1fd8553042e15bc10e402782ce00fc4508a25004e228402083fd006a00ec02285330aba23745fd88a302d208340214045800e0af4512844b0dea133429e83bd0652010e0a681cc800f228401d85310482001a020c1d3025900fe2258589045a14cc15b88dc8077112c1be838304b100d609383ff006a112c12d8107036e0bc41564007800e14341164035914200ec1168383006a099201dc8a1089614cc20c812b0de100d62258587000e08b40ce81050a1900c612b8264805f0fec386402b84d601ec1918754804f0e94139401f82ba012a00cc11b0232)) (q (ReplayFast.packedGroup 5 0x6386808300d202340008829105e20c4415882508da013c2ce86750cd6012463640018e1a0e340418069011a000443b888f004e2054444804f0a9a099c23680b70226189c32b86750a5a09dc16f8499006a0f62000c70d071a020c034800b00021e4c3ca879100f21d8a000c70d00760e340418069011a118c0098001101e2034409880b0e0a11b4027859d021219d433d8673087e10ec21e866b0c5a1a4463681ab026201b421a805480031c340418069011a001c0088001000601741888030800701a4046800b024a0144175809f011100063868007002200140418069011a00040ff82c503c2000c19b800d135627444e581d5092221fa002c0050016023402181d9010601a402b889100ba00c2000c00d00120002006c00b024d001e0058c5f042a083c1028003000e00cc00640138e1a020c034808d001600540098215041e0a0c00b807f110201dc409401780760e34034808d002e099c0238a86802f002c3a440138e1a01a40468011101e202c175804f123d00463868013071a020c034808d04ce243410481ff058a078447a83370022075443f4013810601a4046807f1102204c48f81d5066a004c47a4015811a01a4045838d0106055c0a9801500fe221c440881310ea075405b86270cae0b6c1cf82e0802b0e340418069002a13c443f880f016e1f7a00ac38d0016086c3a4400d800a0a2c4df8001022226aa004c9ab045626fa003c00500860aac09d8014800b01140418005000e01f41f5808d001200340a288ed010100360348083000a001c03e889307ce0fac046802f0012032405c835303ce022400e81f5004200e4160805a800f007c002804102960524064802d0216003400381f4801b00140a58009058200140a4808304aa0862004c053040e0016386806900b20234005806b000a0a0c19b80cd00ea246a002c00b000a01ac0dd808d08c6003400c8009002e00ac48f803714860ec408f803a80330034002808d00162844004802a801b002c002801900f601ac0dd8059011a00f40018025001a12445068a15019a01145b94025801601ac2318025142100f662f81c703f207f401f8748804b317c0388a93131220b401e8025148605440c081890ea6006c0e1400d80f600ac027849102a20bec1df400580b2002c093808d00d6271c4c980cd066e272c4d18189000a317c1078215040a000402289ab137e000c06b8b73036a00344e840058016049c02c89c700d6268c04680cd066e272c4c98061006222d444d800501b6005c138846917c2273c12e83d1077e018c3bd804d00ce017a02cc00b024e023403580731326023c45a805d00d6002c0398127011a) (q (ReplayFast.packedGroup 2 0x1a4046800b024e000c00281bb0e92088c3ab807b03c6022c0428c6d08da19a433586610d1e12543c4804f077d00164e480850689000e386800b024e000404180030046021400d804b0fae024441040038e1a020c188800b024e0004034808d1392088c3ab807b03c62a7c00780b1010e2a5c032811d0055) (ReplayFast.packedGroup 0 0x14806f008a1c3404183110002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20937 : (runProg 6 (evenMask 217) (s20937,get4 s20937 0) p20937).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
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
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h80 h84 h93 h94 h100 h102 h106 h108 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1533 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have good : Claims4 f s20937 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5198 u86 86) u90 90) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1004 84),Z7210,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u108 (R (R Z2289 u100 100) u106 106) 108),Z3528⟩,⟨⟨(R Z189 u100 100),(R Z5776 u106 106),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z7644 u28 28),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R (R Z2584 u52 52) u58 58),Z3806⟩,⟨⟨(R u1 Z402 1),Z6810,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u65 Z1703 65),Z2856,(R (R Z4210 u86 86) u102 102)⟩,⟨⟨Z663,(R Z6982 u28 28),Z663,Z663⟩,(R u71 Z2012 71),Z3257,(R (R Z4839 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5367 u90 90) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1049 u29 29),Z7273,(R Z1049 u29 29),(R Z1049 u29 29)⟩,(R u62 (R u46 Z2351 46) 62),Z3611⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),Z6723,(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨Z1373,(R Z7748 u28 28),Z1373,Z1373⟩,(R u116 Z2644 116),Z3858⟩,⟨⟨Z460,(R Z6842 u28 28),Z460,Z460⟩,Z1770,(R u116 Z2911 116),(R Z4530 u102 102)⟩,⟨⟨(R u71 Z748 71),Z7063,(R u71 Z748 71),(R u71 Z748 71)⟩,Z2054,Z3351,(R (R (R Z4925 u78 78) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5587 u96 96) u100 100) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),(R (R Z7445 u28 28) u80 80),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2423,Z3656⟩,⟨⟨(R u71 Z326 71),Z6745,(R u71 Z326 71),(R u71 Z326 71)⟩,(R (R u93 Z1499 93) u125 125),(R u116 (R u84 Z2696 84) 116),Z3895⟩,⟨⟨Z523,Z6882,Z523,Z523⟩,Z1831,(R u57 Z3020 57),Z4666⟩,⟨⟨(R u65 Z843 65),Z7120,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z2131 u106 106),Z3413,(R (R Z4956 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5714 u102 102) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1182,Z7541,Z1182,Z1182⟩,Z2453,Z3754⟩,⟨⟨(R u7 Z342 7),(R Z6780 u80 80),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z2766 u118 118) u125 125),Z4030⟩,⟨⟨(R u108 Z582 108),(R Z6902 u80 80),(R u108 Z582 108),(R u108 Z582 108)⟩,(R u46 Z1933 46),(R u121 Z3059 121),(R (R Z4773 u86 86) u102 102)⟩,⟨⟨Z917,Z7158,Z917,Z917⟩,(R u108 Z2219 108),Z3469,(R (R Z5011 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5260 u86 86) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z7241,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R u108 (R (R Z2294 u100 100) u106 106) 108),Z3546⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5782 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z7698,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R (R Z2611 u118 118) u122 122),Z3824⟩,⟨⟨(R u65 Z424 65),(R Z6819 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1723,Z2866,(R (R Z4215 u86 86) u106 106)⟩,⟨⟨(R u7 Z710 7),(R Z6994 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u71 Z2019 71),(R (R Z3261 u125 125) u128 128),(R Z4851 u102 102)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5376 u90 90) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,(R Z7322 u28 28),Z1082,Z1082⟩,(R u62 (R u46 Z2360 46) 62),Z3616⟩,⟨⟨(R u7 Z306 7),Z6731,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1389,(R Z7754 u28 28),Z1389,Z1389⟩,(R u116 Z2648 116),Z3862⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z6848,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,Z1789,(R u57 Z2941 57),(R Z4547 u102 102)⟩,⟨⟨Z773,(R Z7077 u80 80),Z773,Z773⟩,(R (R Z2078 u100 100) u102 102),Z3357,(R (R Z4933 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5602 u96 96) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1148 7),(R Z7461 u80 80),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2428,Z3666⟩,⟨⟨(R u71 Z330 71),Z6751,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1560,(R u116 (R u84 Z2707 84) 116),Z3939⟩,⟨⟨Z543,Z6887,Z543,Z543⟩,Z1871,(R u57 Z3030 57),(R (R Z4734 u78 78) u86 86)⟩,⟨⟨(R u65 Z851 65),(R Z7129 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z2160 u44 44) u58 58),Z3424,(R (R (R Z4981 u78 78) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5725 u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1202,(R Z7588 u28 28),Z1202,Z1202⟩,(R u108 Z2485 108),Z3775⟩,⟨⟨(R u71 Z363 71),(R Z6785 u80 80),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u1 Z1666 1),Z2826,(R (R Z4059 u78 78) u90 90)⟩,⟨⟨(R Z593 u80 80),(R Z6922 u28 28),(R Z593 u80 80),(R Z593 u80 80)⟩,(R u7 Z1981 7),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4788 u90 90) u102 102)⟩,⟨⟨(R Z940 u20 20),Z7181,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u108 Z2223 108),Z3489,(R (R Z5015 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5273 u86 86) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1013 84),(R Z7250 u28 28),(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z2310,Z3563⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5810,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1361,(R Z7733 u28 28),Z1361,Z1361⟩,Z2632,Z3828⟩,⟨⟨(R u65 Z431 65),Z6831,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R (R Z1759 u100 100) u102 102) u106 106),Z2876,(R (R Z4275 u90 90) u106 106)⟩,⟨⟨(R u7 Z719 7),Z7017,(R u7 Z719 7),(R u7 Z719 7)⟩,Z2030,Z3321,(R Z4862 u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5381 u90 90) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z7404 u80 80),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u62 (R u46 Z2367 46) 62),Z3627⟩,⟨⟨(R u7 Z316 7),Z6735,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u84 Z1440 84),Z2655,Z3868⟩,⟨⟨Z499,Z6856,Z499,Z499⟩,(R Z1813 u100 100),(R u121 Z2955 121),(R Z4571 u106 106)⟩,⟨⟨Z782,(R Z7097 u28 28),Z782,Z782⟩,(R u57 Z2086 57),Z3375,(R (R (R Z4940 u78 78) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5653 u100 100) u102 102) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1163 71),(R Z7471 u80 80),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2437,Z3696⟩,⟨⟨Z334,Z6757,Z334,Z334⟩,Z1578,Z2735,(R Z4002 u100 100)⟩,⟨⟨Z547,(R Z6891 u28 28),Z547,Z547⟩,Z1897,(R u57 Z3034 57),(R (R Z4740 u78 78) u102 102)⟩,⟨⟨Z864,(R Z7136 u28 28),Z864,Z864⟩,Z2207,Z3430,(R (R (R Z5002 u78 78) u102 102) u106 106)⟩⟩,⟨⟨⟨Z141,(R Z5752 u102 102),Z141,Z141⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z7592 u28 28),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,(R u57 Z2518 57),Z3783⟩,⟨⟨(R u71 Z370 71),(R Z6792 u80 80),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u1 Z1675 1),Z2830,(R (R Z4078 u78 78) u102 102)⟩,⟨⟨(R Z625 u29 29),(R Z6939 u80 80),(R Z625 u29 29),(R Z625 u29 29)⟩,(R u7 Z1990 7),Z3211,(R Z4794 u90 90)⟩,⟨⟨(R u84 Z945 84),(R Z7191 u80 80),(R u84 Z945 84),(R u84 Z945 84)⟩,Z2230,Z3503,(R (R Z5019 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5342 u90 90) u96 96) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1017 84),Z7262,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R (R Z2342 u110 110) u125 125),Z3570⟩,⟨⟨Z270,Z6715,Z270,Z270⟩,⟨(R Z1365 u28 28),(R Z7742 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R Z2637 u52 52),Z3835⟩,⟨⟨Z452,Z6838,Z452,Z452⟩,(R (R (R Z1764 u100 100) u102 102) u106 106),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4470 u100 100) u102 102)⟩,⟨⟨(R u7 Z725 7),Z7048,(R u7 Z725 7),(R u7 Z725 7)⟩,Z2047,Z3333,Z4875⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5454 u102 102) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1132 7),(R Z7427 u80 80),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2402,Z3647⟩,⟨⟨(R u71 Z320 71),Z6740,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u94 (R u93 Z1481 93) 94),Z2659,Z3883⟩,⟨⟨Z515,Z6862,Z515,Z515⟩,Z1817,(R u121 Z2962 121),Z4614⟩,⟨⟨(R u1 Z821 1),Z7106,(R u1 Z821 1),(R u1 Z821 1)⟩,(R u121 Z2121 121),Z3385,(R (R Z4947 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5710 u102 102) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1171 71),(R Z7512 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2443,Z3719⟩,⟨⟨(R u7 Z338 7),(R Z6769 u28 28),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1598,Z2757,(R Z4011 u106 106)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z6895,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1923,(R u121 Z3055 121),(R Z4746 u78 78)⟩,⟨⟨(R Z887 u20 20),Z7147,(R Z887 u20 20),(R Z887 u20 20)⟩,(R Z2213 u44 44),Z3443,(R (R Z5007 u78 78) u102 102)⟩⟩,⟨⟨⟨Z163,(R Z5761 u106 106),Z163,Z163⟩,⟨(R u57 Z1245 57),Z7609,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u121 Z2544 121),Z3789⟩,⟨⟨(R u1 Z392 1),Z6801,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u65 Z1694 65),Z2849,(R Z4099 u78 78)⟩,⟨⟨Z653,Z6964,Z653,Z653⟩,(R u7 Z1996 7),(R (R Z3234 u61 61) u64 64),(R Z4803 u106 106)⟩,⟨⟨(R u84 Z999 84),(R Z7195 u80 80),(R u84 Z999 84),(R u84 Z999 84)⟩,Z2241,Z3519,(R Z5047 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5237 u86 86) u96 96) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z7217 u28 28),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,(R u108 (R (R Z2290 u100 100) u106 106) 108),Z3530⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5778 u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z7645 u28 28),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R (R Z2585 u54 54) u58 58),Z3818⟩,⟨⟨(R u65 Z415 65),Z6811,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u65 Z1704 65),Z2859,(R (R Z4211 u86 86) u102 102)⟩,⟨⟨(R u46 Z665 46),Z6984,(R u46 Z665 46),(R u46 Z665 46)⟩,(R u71 Z2013 71),(R (R Z3258 u125 125) u128 128),(R Z4843 u100 100)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5369 u90 90) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1072 u86 86),Z7275,(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u62 (R u46 Z2354 46) 62),Z3613⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z6724,(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1375,(R Z7749 u28 28),Z1375,Z1375⟩,(R u116 Z2645 116),Z3859⟩,⟨⟨Z462,(R Z6843 u28 28),Z462,Z462⟩,Z1773,Z2914,(R Z4531 u102 102)⟩,⟨⟨(R u71 Z749 71),(R (R Z7072 u28 28) u80 80),(R u71 Z749 71),(R u71 Z749 71)⟩,Z2055,Z3352,(R (R (R Z4926 u78 78) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5598 u96 96) u102 102) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1143 7),(R (R Z7446 u28 28) u80 80),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2425,Z3661⟩,⟨⟨(R u71 Z327 71),Z6747,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1553,(R u116 (R u84 Z2699 84) 116),Z3915⟩,⟨⟨Z535,Z6884,Z535,Z535⟩,(R (R Z1839 u44 44) u52 52),(R u57 Z3021 57),Z4683⟩,⟨⟨(R u65 Z845 65),Z7121,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u46 Z2141 46),Z3415,(R Z4962 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5715 u102 102) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1184,(R Z7568 u28 28),Z1184,Z1184⟩,Z2454,Z3756⟩,⟨⟨(R u7 Z343 7),(R Z6782 u80 80),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z2767 u118 118) u125 125),Z4042⟩,⟨⟨(R u108 Z587 108),Z6909,(R u108 Z587 108),(R u108 Z587 108)⟩,Z1937,(R u121 Z3060 121),(R (R Z4774 u86 86) u106 106)⟩,⟨⟨Z932,Z7164,Z932,Z932⟩,(R u108 Z2220 108),Z3470,(R (R Z5012 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5268 u86 86) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1010 84),Z7243,(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z2295,Z3547⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5783 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1341,Z7707,Z1341,Z1341⟩,Z2613,Z3825⟩,⟨⟨(R u65 Z427 65),Z6821,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1724,Z2868,(R Z4218 u86 86)⟩,⟨⟨(R u7 Z713 7),(R Z6995 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u71 Z2021 71),Z3317,(R Z4853 u102 102)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5377 u90 90) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,(R Z7355 u28 28),Z1088,Z1088⟩,(R u62 (R u46 Z2362 46) 62),Z3617⟩,⟨⟨(R u7 Z309 7),Z6732,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1391,(R Z7760 u28 28),Z1391,Z1391⟩,(R u116 Z2649 116),Z3863⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z6849,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,Z1790,(R u57 Z2946 57),(R Z4562 u106 106)⟩,⟨⟨Z775,(R Z7085 u28 28),Z775,Z775⟩,(R (R Z2079 u100 100) u102 102),Z3359,(R (R Z4936 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5608 u96 96) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1149 7),(R Z7463 u80 80),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2430,Z3670⟩,⟨⟨(R u71 Z331 71),Z6753,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1562,(R u116 (R u84 Z2710 84) 116),Z3947⟩,⟨⟨Z544,Z6888,Z544,Z544⟩,Z1883,(R u57 Z3031 57),(R Z4736 u78 78)⟩,⟨⟨(R u65 Z853 65),(R Z7130 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2189,Z3425,(R (R Z4990 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5726 u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1203 u20 20),(R Z7589 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R (R Z2504 u80 80) u110 110) u128 128),Z3776⟩,⟨⟨(R u71 Z364 71),(R Z6786 u80 80),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u1 Z1668 1),Z2827,(R Z4063 u78 78)⟩,⟨⟨Z599,Z6925,Z599,Z599⟩,(R u7 Z1984 7),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4789 u90 90) u106 106)⟩,⟨⟨(R Z941 u20 20),Z7185,(R Z941 u20 20),(R Z941 u20 20)⟩,(R u108 Z2224 108),Z3498,(R (R Z5016 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5274 u86 86) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z7252 u28 28),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,Z2332,Z3564⟩,⟨⟨Z247,Z5868,Z247,Z247⟩,⟨(R Z1362 u28 28),(R Z7734 u28 28),(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2633,Z3829⟩,⟨⟨Z436,Z6832,Z436,Z436⟩,(R (R (R Z1760 u100 100) u102 102) u106 106),Z2877,(R (R Z4427 u96 96) u102 102)⟩,⟨⟨(R u7 Z720 7),(R Z7043 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,Z2035,Z3323,(R Z4863 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5409 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z7413 u28 28) u80 80),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u62 (R u46 Z2368 46) 62),Z3642⟩,⟨⟨(R u7 Z317 7),Z6737,(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R Z1443 u90 90) u96 96),Z2656,Z3875⟩,⟨⟨Z500,Z6857,Z500,Z500⟩,(R Z1814 u100 100),(R u121 Z2956 121),(R Z4579 u106 106)⟩,⟨⟨Z783,Z7099,Z783,Z783⟩,(R u57 Z2097 57),Z3380,(R (R (R Z4941 u78 78) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5669 u100 100) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1165 71),(R Z7491 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2438,Z3703⟩,⟨⟨(R u7 Z335 7),Z6759,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1579 u29 29),(R (R Z2740 u54 54) u61 61),(R Z4003 u100 100)⟩,⟨⟨Z548,Z6892,Z548,Z548⟩,Z1914,(R u121 Z3045 121),(R (R Z4741 u78 78) u106 106)⟩,⟨⟨Z873,Z7138,Z873,Z873⟩,Z2209,Z3434,(R (R Z5004 u78 78) u102 102)⟩⟩,⟨⟨⟨Z156,(R Z5756 u106 106),Z156,Z156⟩,⟨Z1235,(R Z7594 u28 28),Z1235,Z1235⟩,(R u57 Z2524 57),Z3784⟩,⟨⟨(R Z386 u80 80),Z6795,(R Z386 u80 80),(R Z386 u80 80)⟩,Z1680,Z2832,(R (R Z4079 u78 78) u102 102)⟩,⟨⟨(R u93 Z641 93),(R Z6949 u28 28),(R u93 Z641 93),(R u93 Z641 93)⟩,(R u7 Z1992 7),Z3231,(R Z4796 u90 90)⟩,⟨⟨(R u84 Z952 84),(R (R Z7192 u28 28) u80 80),(R u84 Z952 84),(R u84 Z952 84)⟩,Z2233,Z3505,(R (R Z5020 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5352 u90 90) u100 100) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,Z7265,Z1023,Z1023⟩,(R (R Z2344 u110 110) u125 125),Z3572⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z6716 u80 80),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R Z1366 u28 28),(R Z7743 u28 28),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u116 Z2640 116),Z3837⟩,⟨⟨Z453,(R Z6839 u28 28),Z453,Z453⟩,Z1765,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4474 u100 100) u106 106)⟩,⟨⟨(R u71 Z742 71),Z7050,(R u71 Z742 71),(R u71 Z742 71)⟩,Z2048,Z3335,Z4895⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5462 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1135 7),(R (R Z7434 u28 28) u80 80),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2413,Z3649⟩,⟨⟨(R u71 Z321 71),Z6741,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u93 Z1484 93),Z2665,Z3884⟩,⟨⟨Z518,Z6864,Z518,Z518⟩,Z1819,(R u121 Z2963 121),Z4618⟩,⟨⟨(R u1 Z823 1),Z7111,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u121 Z2125 121),Z3386,(R (R Z4949 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5711 u102 102) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1172 71),(R Z7523 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2449,Z3722⟩,⟨⟨(R u7 Z339 7),Z6771,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1604 u96 96),Z2758,Z4014⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z6896,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1925,(R u121 Z3056 121),(R Z4748 u78 78)⟩,⟨⟨(R u84 Z894 84),Z7149,(R u84 Z894 84),(R u84 Z894 84)⟩,(R Z2214 u44 44),Z3445,(R (R Z5008 u78 78) u102 102)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5762 u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u57 Z1250 57),Z7613,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2560,Z3792⟩,⟨⟨(R u1 Z396 1),Z6807,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u65 Z1695 65),Z2850,(R Z4104 u78 78)⟩,⟨⟨Z654,Z6965,Z654,Z654⟩,(R u7 Z1997 7),Z3254,Z4804⟩,⟨⟨(R u84 Z1001 84),(R Z7197 u80 80),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u108 Z2274 108),Z3521,(R Z5050 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5248 u86 86) u100 100) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z7219,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R u108 (R (R Z2292 u100 100) u106 106) 108),Z3531⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5779 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z7689 u28 28),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u116 Z2589 116),Z3822⟩,⟨⟨(R u65 Z418 65),Z6813,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1712,Z2860,(R (R Z4213 u86 86) u106 106)⟩,⟨⟨Z705,Z6985,Z705,Z705⟩,(R u71 Z2016 71),(R (R Z3259 u125 125) u128 128),(R Z4848 u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5373 u90 90) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1077,(R (R Z7297 u28 28) u80 80),Z1077,Z1077⟩,(R u62 (R u46 Z2356 46) 62),Z3614⟩,⟨⟨(R u7 Z304 7),Z6726,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1379,(R Z7751 u28 28),Z1379,Z1379⟩,(R u116 Z2646 116),Z3860⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z6845 u28 28),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,Z1787,(R u116 Z2923 116),(R Z4535 u102 102)⟩,⟨⟨(R u71 Z751 71),(R Z7074 u80 80),(R u71 Z751 71),(R u71 Z751 71)⟩,Z2076,Z3353,(R (R (R Z4927 u78 78) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5599 u96 96) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1145 7),(R (R Z7448 u28 28) u80 80),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2426,Z3663⟩,⟨⟨(R u71 Z328 71),(R Z6749 u80 80),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1558,(R u116 (R u84 Z2701 84) 116),(R Z3927 u100 100)⟩,⟨⟨Z540,Z6885,Z540,Z540⟩,(R (R Z1843 u44 44) u52 52),(R u57 Z3022 57),Z4686⟩,⟨⟨(R u65 Z847 65),Z7123,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u46 Z2143 46),Z3417,(R (R (R Z4979 u78 78) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5716 u102 102) u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1191,(R Z7578 u28 28),Z1191,Z1191⟩,Z2463,Z3757⟩,⟨⟨(R u7 Z344 7),(R (R Z6783 u28 28) u80 80),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1659,(R (R Z2770 u118 118) u125 125),(R (R Z4055 u78 78) u86 86)⟩,⟨⟨(R u108 Z588 108),Z6910,(R u108 Z588 108),(R u108 Z588 108)⟩,(R u46 Z1939 46),Z3071,(R Z4784 u90 90)⟩,⟨⟨Z935,Z7166,Z935,Z935⟩,(R u108 Z2221 108),Z3471,(R (R Z5013 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5271 u86 86) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z7248 u28 28),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,(R u46 Z2300 46),Z3548⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5785 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1355,Z7709,Z1355,Z1355⟩,Z2626,Z3826⟩,⟨⟨(R u65 Z428 65),(R Z6829 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1726,Z2874,(R Z4230 u86 86)⟩,⟨⟨(R u7 Z714 7),(R Z6996 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u71 Z2022 71),Z3318,(R Z4859 u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5378 u90 90) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1097 u30 30),(R Z7357 u28 28),(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R u62 (R u46 Z2364 46) 62),Z3619⟩,⟨⟨(R u7 Z314 7),(R Z6733 u80 80),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1393,Z7798,Z1393,Z1393⟩,Z2651,Z3864⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z6853,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,Z1791,(R u57 Z2947 57),(R Z4567 u106 106)⟩,⟨⟨Z779,Z7088,Z779,Z779⟩,(R Z2081 u100 100),Z3372,(R (R Z4937 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5611 u96 96) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1158 71),(R Z7465 u80 80),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2433,Z3689⟩,⟨⟨(R u71 Z332 71),(R Z6754 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1563,(R u116 (R Z2713 u100 100) 116),Z3967⟩,⟨⟨Z545,Z6889,Z545,Z545⟩,Z1893,(R u57 Z3032 57),(R (R Z4738 u78 78) u96 96)⟩,⟨⟨(R u65 Z854 65),(R Z7132 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2202,Z3427,(R (R (R Z4991 u78 78) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5742 u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1205 u20 20),(R Z7590 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u57 Z2509 57),Z3778⟩,⟨⟨(R u71 Z366 71),(R Z6788 u80 80),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u1 Z1672 1),Z2828,(R (R Z4071 u78 78) u96 96)⟩,⟨⟨(R Z620 u29 29),(R (R Z6936 u28 28) u80 80),(R Z620 u29 29),(R Z620 u29 29)⟩,(R u7 Z1986 7),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4790 u90 90)⟩,⟨⟨(R Z942 u20 20),(R Z7188 u80 80),(R Z942 u20 20),(R Z942 u20 20)⟩,(R u108 Z2225 108),Z3500,(R (R Z5017 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5276 u86 86) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z7256 u28 28),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,Z2334,Z3566⟩,⟨⟨Z268,Z6713,Z268,Z268⟩,⟨(R Z1363 u28 28),(R Z7736 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R Z2634 u52 52),Z3830⟩,⟨⟨Z440,Z6834,Z440,Z440⟩,(R (R Z1761 u100 100) u102 102),Z2878,(R (R Z4431 u96 96) u106 106)⟩,⟨⟨(R u7 Z722 7),Z7045,(R u7 Z722 7),(R u7 Z722 7)⟩,Z2041,Z3325,(R Z4865 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5416 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z7415 u80 80),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u46 Z2370 46),Z3644⟩,⟨⟨(R u71 Z318 71),(R Z6738 u28 28),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u94 (R u93 Z1475 93) 94),Z2657,Z3880⟩,⟨⟨Z503,Z6858,Z503,Z503⟩,(R Z1815 u100 100),(R u121 Z2957 121),(R Z4583 u106 106)⟩,⟨⟨(R u1 Z814 1),Z7100,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u57 Z2099 57),Z3382,(R (R (R Z4942 u78 78) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5708 u102 102) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1167 71),Z7494,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2439,Z3713⟩,⟨⟨(R u7 Z336 7),Z6761,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u93 Z1592 93),(R (R Z2741 u54 54) u61 61),(R Z4006 u102 102)⟩,⟨⟨Z551,Z6893,Z551,Z551⟩,(R Z1919 u102 102),(R u121 Z3047 121),(R Z4742 u78 78)⟩,⟨⟨Z882,Z7140,Z882,Z882⟩,(R Z2210 u44 44),Z3437,(R (R Z5005 u78 78) u102 102)⟩⟩,⟨⟨⟨Z159,(R Z5758 u106 106),Z159,Z159⟩,⟨(R u57 Z1239 57),(R Z7596 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 Z2535 121),Z3786⟩,⟨⟨Z387,(R Z6796 u28 28),Z387,Z387⟩,(R u65 Z1689 65),Z2836,(R (R Z4082 u78 78) u106 106)⟩,⟨⟨(R u93 Z644 93),(R Z6961 u28 28),(R u93 Z644 93),(R u93 Z644 93)⟩,(R u7 Z1993 7),(R (R Z3232 u61 61) u64 64),(R Z4798 u90 90)⟩,⟨⟨Z969,(R Z7193 u80 80),Z969,Z969⟩,Z2234,Z3506,(R Z5037 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5353 u90 90) u100 100) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1044 u29 29),Z7267,(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R (R Z2345 u110 110) u125 125),Z3575⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z6719,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1370,(R Z7745 u28 28),Z1370,Z1370⟩,(R u116 Z2642 116),Z3839⟩,⟨⟨Z456,(R Z6840 u28 28),Z456,Z456⟩,Z1767,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4486 u100 100)⟩,⟨⟨(R u71 Z745 71),(R Z7058 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2052,Z3337,Z4897⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5476,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1137 7),(R Z7436 u80 80),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2418,Z3651⟩,⟨⟨(R u71 Z322 71),Z6742,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u93 Z1485 93),(R u116 Z2693 116),Z3885⟩,⟨⟨Z519,Z6866,Z519,Z519⟩,Z1822,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4650⟩,⟨⟨(R u1 Z825 1),Z7113,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u121 Z2126 121),Z3388,(R (R Z4951 u78 78) u90 90)⟩⟩,⟨⟨⟨Z87,(R (R Z5712 u102 102) u106 106),Z87,Z87⟩,⟨(R u71 Z1174 71),(R Z7524 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2451,Z3743⟩,⟨⟨(R u7 Z340 7),Z6772,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1614,Z2761,Z4018⟩,⟨⟨(R u108 Z576 108),Z6898,(R u108 Z576 108),(R u108 Z576 108)⟩,Z1928,(R u121 Z3057 121),(R Z4750 u78 78)⟩,⟨⟨(R u84 Z906 84),Z7153,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u108 Z2216 108),Z3446,(R (R Z5009 u78 78) u102 102)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5769 u106 106),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z7633 u28 28),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3803⟩,⟨⟨(R u1 Z398 1),(R Z6808 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u65 Z1698 65),Z2851,(R Z4111 u78 78)⟩,⟨⟨(R u46 Z656 46),(R Z6972 u28 28),(R u46 Z656 46),(R u46 Z656 46)⟩,(R u71 Z2007 71),Z3255,(R (R Z4828 u96 96) u106 106)⟩,⟨⟨(R u84 Z1002 84),(R Z7199 u80 80),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u108 Z2275 108),Z3522,(R Z5055 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5258 u86 86) u102 102) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1007 84),Z7220,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u108 (R Z2293 u100 100) 108),Z3545⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5780 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z7690 u28 28),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u116 Z2602 116),Z3823⟩,⟨⟨(R u65 Z422 65),Z6815,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1714,Z2862,(R (R Z4214 u86 86) u106 106)⟩,⟨⟨(R u7 Z707 7),(R Z6993 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u71 Z2018 71),(R (R Z3260 u125 125) u128 128),(R (R Z4849 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5375 u90 90) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,(R Z7300 u80 80),Z1079,Z1079⟩,(R u62 (R u46 Z2358 46) 62),Z3615⟩,⟨⟨(R u7 Z305 7),Z6728,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1386,(R Z7753 u28 28),Z1386,Z1386⟩,(R u116 Z2647 116),Z3861⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),(R Z6847 u28 28),(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,Z1788,(R (R Z2928 u118 118) u128 128),(R Z4542 u102 102)⟩,⟨⟨Z770,(R Z7075 u80 80),Z770,Z770⟩,(R (R Z2077 u100 100) u102 102),Z3355,(R (R Z4929 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5600 u96 96) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1146 7),(R Z7454 u80 80),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2427,Z3665⟩,⟨⟨(R u71 Z329 71),Z6750,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1559,(R u116 (R u84 Z2705 84) 116),(R Z3931 u102 102)⟩,⟨⟨Z541,(R Z6886 u80 80),Z541,Z541⟩,(R (R Z1844 u44 44) u52 52),(R u57 Z3029 57),Z4702⟩,⟨⟨(R u65 Z849 65),(R Z7128 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u46 Z2154 46),Z3422,(R (R (R Z4980 u78 78) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5720 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1197,Z7581,Z1197,Z1197⟩,(R u46 Z2469 46),Z3763⟩,⟨⟨(R u71 Z361 71),(R Z6784 u80 80),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u1 Z1663 1),Z2825,(R (R Z4056 u78 78) u86 86)⟩,⟨⟨(R u108 Z592 108),Z6912,(R u108 Z592 108),(R u108 Z592 108)⟩,Z1977,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z4787 u90 90) u100 100)⟩,⟨⟨(R Z938 u20 20),(R Z7173 u80 80),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u108 Z2222 108),Z3472,(R (R Z5014 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5272 u86 86) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z7249 u28 28),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R u46 Z2304 46),Z3550⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5787 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1358,Z7713,Z1358,Z1358⟩,Z2629,Z3827⟩,⟨⟨(R u65 Z430 65),Z6830,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1729,Z2875,(R (R Z4271 u90 90) u102 102)⟩,⟨⟨(R u7 Z716 7),Z7002,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u71 Z2023 71),Z3319,(R Z4860 u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5379 u90 90) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z7403 u80 80),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u62 (R u46 Z2365 46) 62),Z3620⟩,⟨⟨(R u7 Z315 7),Z6734,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u84 Z1429 84),Z2652,Z3866⟩,⟨⟨Z496,Z6855,Z496,Z496⟩,Z1805,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4570 u106 106)⟩,⟨⟨Z780,Z7090,Z780,Z780⟩,(R (R Z2082 u100 100) u102 102),Z3373,(R (R (R Z4939 u78 78) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5616 u96 96) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1161 71),(R Z7467 u80 80),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2435,Z3691⟩,⟨⟨(R u71 Z333 71),Z6756,(R u71 Z333 71),(R u71 Z333 71)⟩,(R Z1574 u29 29),Z2719,(R Z3982 u86 86)⟩,⟨⟨Z546,Z6890,Z546,Z546⟩,Z1894,(R u57 Z3033 57),(R (R Z4739 u78 78) u100 100)⟩,⟨⟨(R u65 Z856 65),(R Z7134 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2204,Z3428,(R (R (R Z4992 u78 78) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5748 u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1207 u20 20),(R Z7591 u28 28),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u57 Z2512 57),Z3780⟩,⟨⟨(R u71 Z367 71),(R Z6790 u80 80),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u1 Z1674 1),Z2829,(R (R Z4072 u78 78) u96 96)⟩,⟨⟨Z621,(R Z6938 u80 80),Z621,Z621⟩,(R u7 Z1987 7),(R u116 (R u108 Z3117 108) 116),(R Z4793 u90 90)⟩,⟨⟨Z943,(R Z7189 u80 80),Z943,Z943⟩,Z2226,Z3501,(R (R Z5018 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5317 u90 90) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z7258,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,Z2336,Z3568⟩,⟨⟨Z269,Z6714,Z269,Z269⟩,⟨(R Z1364 u28 28),(R Z7741 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2635 u52 52),Z3833⟩,⟨⟨Z446,Z6836,Z446,Z446⟩,(R (R Z1762 u100 100) u106 106),Z2888,(R Z4442 u96 96)⟩,⟨⟨(R u7 Z723 7),Z7046,(R u7 Z723 7),(R u7 Z723 7)⟩,Z2042,Z3326,(R Z4867 u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5432 u96 96) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,(R Z7416 u80 80),Z1129,Z1129⟩,Z2401,Z3645⟩,⟨⟨(R u71 Z319 71),Z6739,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u94 (R u93 Z1476 93) 94),Z2658,Z3881⟩,⟨⟨Z514,Z6860,Z514,Z514⟩,(R Z1816 u100 100),(R u121 Z2961 121),Z4602⟩,⟨⟨(R u1 Z817 1),Z7102,(R u1 Z817 1),(R u1 Z817 1)⟩,Z2105,Z3384,(R (R Z4946 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5709 u102 102) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1169 71),(R Z7502 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2440,Z3718⟩,⟨⟨(R u7 Z337 7),(R Z6764 u80 80),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u93 Z1595 93),(R (R Z2744 u54 54) u61 61),(R Z4010 u106 106)⟩,⟨⟨Z557,Z6894,Z557,Z557⟩,(R Z1920 u102 102),(R u121 Z3048 121),(R Z4745 u78 78)⟩,⟨⟨(R Z885 u20 20),Z7145,(R Z885 u20 20),(R Z885 u20 20)⟩,(R Z2212 u44 44),Z3441,(R (R Z5006 u78 78) u102 102)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5760 u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u57 Z1244 57),Z7607,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u121 Z2538 121),Z3787⟩,⟨⟨(R u1 Z389 1),Z6797,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u65 Z1692 65),Z2848,(R Z4094 u78 78)⟩,⟨⟨(R Z647 u78 78),Z6963,(R Z647 u78 78),(R Z647 u78 78)⟩,(R u7 Z1995 7),(R (R Z3233 u61 61) u64 64),(R Z4802 u102 102)⟩,⟨⟨(R u84 Z998 84),(R Z7194 u80 80),(R u84 Z998 84),(R u84 Z998 84)⟩,Z2235,Z3517,(R Z5043 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5363 u90 90) u102 102) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,Z7271,Z1046,Z1046⟩,(R (R Z2346 u110 110) u125 125),Z3609⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z6721 u28 28),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1372,(R Z7747 u28 28),Z1372,Z1372⟩,(R u116 Z2643 116),Z3854⟩,⟨⟨Z459,(R Z6841 u28 28),Z459,Z459⟩,Z1768,(R u116 Z2910 116),(R Z4490 u100 100)⟩,⟨⟨(R u71 Z746 71),Z7061,(R u71 Z746 71),(R u71 Z746 71)⟩,Z2053,Z3341,(R (R (R Z4921 u78 78) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5502,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1139 7),(R Z7437 u80 80),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2420,Z3653⟩,⟨⟨(R u71 Z324 71),Z6743,(R u71 Z324 71),(R u71 Z324 71)⟩,(R u93 Z1487 93),(R u116 Z2694 116),Z3886⟩,⟨⟨Z522,Z6868,Z522,Z522⟩,Z1825,(R u57 Z3019 57),Z4654⟩,⟨⟨(R u1 Z827 1),(R Z7118 u28 28),(R u1 Z827 1),(R u1 Z827 1)⟩,(R u121 Z2128 121),Z3390,(R (R Z4955 u78 78) u102 102)⟩⟩,⟨⟨⟨Z88,(R (R Z5713 u102 102) u106 106),Z88,Z88⟩,⟨(R u71 Z1175 71),(R Z7526 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2452,Z3750⟩,⟨⟨(R u7 Z341 7),(R Z6779 u80 80),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2764,Z4022⟩,⟨⟨(R u108 Z581 108),Z6900,(R u108 Z581 108),(R u108 Z581 108)⟩,Z1931,(R u121 Z3058 121),(R (R Z4768 u86 86) u90 90)⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z7155,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,(R u108 Z2217 108),Z3449,(R (R Z5010 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5774 u106 106),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u121 Z1276 121),Z7636,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3805⟩,⟨⟨(R u1 Z401 1),Z6809,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u65 Z1701 65),Z2853,(R Z4112 u78 78)⟩,⟨⟨Z657,Z6975,Z657,Z657⟩,(R u71 Z2010 71),Z3256,(R (R Z4838 u100 100) u102 102)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z7208,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R u108 Z2287 108),Z3524,(R (R (R Z5197 u86 86) u90 90) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20937 ok20937)
