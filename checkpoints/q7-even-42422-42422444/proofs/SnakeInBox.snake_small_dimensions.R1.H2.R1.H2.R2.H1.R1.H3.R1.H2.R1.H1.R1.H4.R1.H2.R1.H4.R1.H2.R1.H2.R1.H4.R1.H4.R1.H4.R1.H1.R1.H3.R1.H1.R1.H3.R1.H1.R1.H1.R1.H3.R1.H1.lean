import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s11778 : Store4 := (node (node (node (node (node (lf 155653) (lf 135804653068487) (lf 1130485979774369812) (lf 155653)) (node (lf 12550643867) (lf 2023635) (lf 1130507971483648042) (lf 12550643867)) (node (lf 1062946280693907620) (lf 3309863) (lf 891789696731185164) (lf 1062946280693907620)) (node (lf 1507504) (lf 117659287601196) (lf 1507504) (lf 1507504))) (node (node (lf 11074117765) (lf 14832803997) (lf 1130512368188047382) (lf 11074117765)) (node (lf 1826967) (lf 16577781943) (lf 1130511271360757822) (lf 1826967)) (node (lf 167129056133136) (lf 3408201) (lf 999880488116797460) (lf 167129056133136)) (node (lf 5839118407) (lf 119861129461846) (lf 5839118407) (lf 5839118407))) (node (node (lf 148439304618000) (lf 1603336999258325028) (lf 137999715434528) (lf 148439304618000)) (node (lf 55528894341157) (lf 3227907) (lf 693631310173929480) (lf 55528894341157)) (node (lf 101716973625493) (lf 3506533) (lf 101716973625493) (lf 101716973625493)) (node (lf 745547) (lf 119861129461846) (lf 745547) (lf 745547))) (node (node (lf 954862087519248516) (lf 7449698347) (lf 1130512369127571492) (lf 954862087519248516)) (node (lf 3154485291) (lf 3260687) (lf 5534689831825006821388) (lf 3154485291)) (node (lf 34638576050203) (lf 3383707) (lf 34638576050203) (lf 34638576050203)) (node (lf 6107619411) (lf 138003608223752) (lf 6107619411) (lf 6107619411)))) (node (node (node (lf 1204357) (lf 14564384981) (lf 1130507970007253012) (lf 1204357)) (node (lf 18143888236565) (lf 2056371) (lf 1130525563669954602) (lf 18143888236565)) (node (lf 3288719403) (lf 3244337) (lf 675621314945531924) (lf 3288719403)) (node (lf 13624713411) (lf 117659824472116) (lf 13624713411) (lf 13624713411))) (node (node (lf 13221798021) (lf 1827033) (lf 1130534358420930582) (lf 13221798021)) (node (lf 158331889221648) (lf 2015416) (lf 1130525565012131902) (lf 158331889221648)) (node (lf 3959857203) (lf 3473749) (lf 108858631045152) (lf 3959857203)) (node (lf 14362927298) (lf 117658213859356) (lf 14362927298) (lf 14362927298))) (node (node (lf 3288473609) (lf 61029942616103) (lf 138001057775648) (lf 3288473609)) (node (lf 56628003266595) (lf 3178761) (lf 81366008102920) (lf 56628003266595)) (node (lf 31339772698647) (lf 3441003) (lf 31339772698647) (lf 31339772698647)) (node (lf 14631395522) (lf 8486484176279750525014) (lf 14631395522) (lf 14631395522))) (node (node (lf 152837888065559) (lf 1941733) (lf 1130496976098770982) (lf 152837888065559)) (node (lf 12483657899) (lf 3277079) (lf 6124985642184786214924) (lf 12483657899)) (node (lf 1126004372998078618) (lf 119857237147676) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1531272257522401300) (lf 1130485979237498892) (lf 1531272257522401300) (lf 1531272257522401300)))) (node (node (node (lf 1597603) (lf 1558297154224275530) (lf 1130488178931875862) (lf 1597603)) (node (lf 86322065875085) (lf 974951) (lf 1130512369932877872) (lf 86322065875085)) (node (lf 3154468903) (lf 3522869) (lf 7305739396888977145876) (lf 3154468903)) (node (lf 14161633475) (lf 117659958689846) (lf 14161633475) (lf 14161633475))) (node (node (lf 9887652997286160605188) (lf 827491) (lf 1130496975293464602) (lf 9887652997286160605188)) (node (lf 2885984291) (lf 2056379) (lf 1130525565549002822) (lf 2885984291)) (node (lf 12282388627) (lf 3359067) (lf 891817186803892286) (lf 12282388627)) (node (lf 4765294601) (lf 8043744272225569259548) (lf 4765294601) (lf 4765294601))) (node (node (lf 1812111379) (lf 108203214782563847118798886) (lf 138003608223776) (lf 1812111379)) (node (lf 1324114369164197927) (lf 3293449) (lf 999880487445102600) (lf 1324114369164197927)) (node (lf 101717107957911) (lf 3359091) (lf 101717107957911) (lf 101717107957911)) (node (lf 6375989323) (lf 16844587016) (lf 6375989323) (lf 6375989323))) (node (node (lf 32437539397651) (lf 909359) (lf 1130512369261789222) (lf 32437539397651)) (node (lf 26941055131685) (lf 3178785) (lf 7231790286609372577804) (lf 26941055131685)) (node (lf 34638576148527) (lf 1474612) (lf 34638576148527) (lf 34638576148527)) (node (lf 1761367) (lf 1130496974353940492) (lf 1761367) (lf 1761367)))) (node (node (node (lf 1409359877) (lf 9224371956933029675210) (lf 1130496975025029142) (lf 1409359877)) (node (lf 1269911) (lf 2023655) (lf 1130534360165761072) (lf 1269911)) (node (lf 7449468967) (lf 3547567) (lf 7969885233938512265236) (lf 7449468967)) (node (lf 6778691653) (lf 117661971955796) (lf 6778691653) (lf 6778691653))) (node (node (lf 11544002701) (lf 15504007331) (lf 1130511268944838682) (lf 11544002701)) (node (lf 11476983971) (lf 909375) (lf 138003608305758) (lf 11476983971)) (node (lf 31339638464533) (lf 3514795) (lf 31339638464533) (lf 31339638464533)) (node (lf 7046995977) (lf 102266795671606) (lf 7046995977) (lf 7046995977))) (node (node (lf 46732801187861) (lf 135805189808295) (lf 1130500274499485732) (lf 46732801187861)) (node (lf 15436529831) (lf 3260685) (lf 909818389160312840) (lf 15436529831)) (node (lf 9076653868811560468630) (lf 3449251) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7449862223) (lf 138001460477960) (lf 7449862223) (lf 7449862223))) (node (node (lf 1270046982634954770) (lf 15973843120) (lf 137999850209318) (lf 1270046982634954770)) (node (lf 97318390292645) (lf 3178789) (lf 8191020978444014092300) (lf 97318390292645)) (node (lf 12819325111) (lf 1753174) (lf 12819325111) (lf 12819325111)) (node (lf 103367511432038939215151174) (lf 1130512367516958732) (lf 103367511432038939215151174) (lf 103367511432038939215151174))))) (node (node (node (node (lf 286725) (lf 9076798001593970114710) (lf 137998641659924) (lf 286725)) (node (lf 120409073885339) (lf 2023603) (lf 1130511270018580522) (lf 120409073885339)) (node (lf 1062946280693907596) (lf 3195179) (lf 7231862344203410636812) (lf 1062946280693907596)) (node (lf 1597507) (lf 119858310889516) (lf 1597507) (lf 1597507))) (node (node (lf 13221601413) (lf 1826911) (lf 1130514567211335702) (lf 13221601413)) (node (lf 1827007) (lf 16577650871) (lf 1130512370872401982) (lf 1827007)) (node (lf 1450157) (lf 3457357) (lf 891795196571336726) (lf 1450157)) (node (lf 6912860231) (lf 126458199326806) (lf 6912860231) (lf 6912860231))) (node (node (lf 1140957193) (lf 129757741859012) (lf 137999849668640) (lf 1140957193)) (node (lf 10773348923200854310916) (lf 3252619) (lf 76967961526280) (lf 10773348923200854310916)) (node (lf 101167217918116) (lf 3539301) (lf 101167217918116) (lf 101167217918116)) (node (lf 6107553867) (lf 7822239236948668891180) (lf 6107553867) (lf 6107553867))) (node (node (lf 1237015) (lf 199018987405386) (lf 1130514568150859812) (lf 1237015)) (node (lf 3959791659) (lf 3293455) (lf 5682263784414951669772) (lf 3959791659)) (node (lf 1414164371814629418) (lf 1277980) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14430134419) (lf 16845176840) (lf 14430134419) (lf 14430134419)))) (node (node (node (lf 1335429) (lf 1777879) (lf 1130512368053829652) (lf 1335429)) (node (lf 18143888236557) (lf 1859795) (lf 138000118644778) (lf 18143888236557)) (node (lf 3288719399) (lf 3260721) (lf 7305604288900155785236) (lf 3288719399)) (node (lf 14161584323) (lf 119858847760436) (lf 14161584323) (lf 14161584323))) (node (node (lf 145136608681988) (lf 1810649) (lf 137999044313114) (lf 145136608681988)) (node (lf 19327623184) (lf 16510550200) (lf 1130534361105285182) (lf 19327623184)) (node (lf 12550840499) (lf 3490133) (lf 111057654333472) (lf 12550840499)) (node (lf 15436669122) (lf 119857237147676) (lf 15436669122) (lf 15436669122))) (node (node (lf 3288604689) (lf 57731273252903) (lf 138001460477984) (lf 3288604689)) (node (lf 1324087980348203042) (lf 3211529) (lf 747678904554258440) (lf 1324087980348203042)) (node (lf 34638307581975) (lf 3457387) (lf 34638307581975) (lf 34638307581975)) (node (lf 14631395522) (lf 137998104625160) (lf 14631395522) (lf 14631395522))) (node (node (lf 12282159251) (lf 1941677) (lf 1130500274633703462) (lf 12282159251)) (node (lf 102266125508770) (lf 3293463) (lf 6272559594774731063308) (lf 102266125508770)) (node (lf 1126004372998013082) (lf 125354795368476) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 119311307415701) (lf 137998104789004) (lf 119311307415701) (lf 119311307415701)))) (node (node (node (lf 106663500726404) (lf 1558297154224275482) (lf 137998775877654) (lf 106663500726404)) (node (lf 120956816408724) (lf 974935) (lf 1130514568956166192) (lf 120956816408724)) (node (lf 4228243499) (lf 3359035) (lf 828743702276407316) (lf 4228243499)) (node (lf 1613893) (lf 119858981978166) (lf 1613893) (lf 1613893))) (node (node (lf 94568470126724) (lf 843875) (lf 1130500273828397082) (lf 94568470126724)) (node (lf 2886000675) (lf 2056429) (lf 1130534361642156102) (lf 2886000675)) (node (lf 12550824099) (lf 3440987) (lf 909835983359918150) (lf 12550824099)) (node (lf 5973270537) (lf 119858310889516) (lf 5973270537) (lf 5973270537))) (node (node (lf 1812127763) (lf 131407143526599) (lf 138004682096672) (lf 1812127763)) (node (lf 10847144912193109418018) (lf 3178765) (lf 909809593067159560) (lf 10847144912193109418018)) (node (lf 105015777091751) (lf 3424627) (lf 105015777091751) (lf 105015777091751)) (node (lf 7449731147) (lf 137999715434504) (lf 7449731147) (lf 7449731147))) (node (node (lf 50029725442067) (lf 1958118) (lf 1130514568285077542) (lf 50029725442067)) (node (lf 26941055131661) (lf 3211553) (lf 7305577262904345001996) (lf 26941055131661)) (node (lf 4228341815) (lf 1490998) (lf 4228341815) (lf 4228341815)) (node (lf 52232775720983) (lf 1130500272888872972) (lf 52232775720983) (lf 52232775720983)))) (node (node (node (lf 2483101701) (lf 1810651) (lf 1130500273559961622) (lf 2483101701)) (node (lf 1564827) (lf 2023639) (lf 1130514569493037112) (lf 1564827)) (node (lf 7449600047) (lf 3162439) (lf 8191246162823429537812) (lf 7449600047)) (node (lf 116561454579844) (lf 119860995244116) (lf 116561454579844) (lf 116561454579844))) (node (node (lf 385041) (lf 1876069) (lf 1130512368456482842) (lf 385041)) (node (lf 12013854883) (lf 7449862207) (lf 1130534363252768862) (lf 12013854883)) (node (lf 1387139475112869924) (lf 3375461) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 7047159817) (lf 126456320278586) (lf 7047159817) (lf 7047159817))) (node (node (lf 810733704834072708) (lf 1108016365720846534) (lf 1130504672546062372) (lf 810733704834072708)) (node (lf 126456052375714) (lf 3162383) (lf 108858631045128) (lf 126456052375714)) (node (lf 1515577) (lf 3187075) (lf 1515577) (lf 1515577)) (node (lf 1728595) (lf 138001997414408) (lf 1728595) (lf 1728595))) (node (node (lf 1270064574820999186) (lf 1666396739890462770) (lf 1130534359494672422) (lf 1270064574820999186)) (node (lf 97318390292621) (lf 3162407) (lf 666609717644263436) (lf 97318390292621)) (node (lf 12819308721) (lf 1867876) (lf 12819308721) (lf 12819308721)) (node (lf 119311441748167) (lf 1130514566540247052) (lf 119311441748167) (lf 119311441748167))))) (node (node (node (node (lf 286739) (lf 1777753) (lf 1130494775867523092) (lf 286739)) (node (lf 981886983818403986) (lf 2056419) (lf 1130512369530224682) (lf 981886983818403986)) (node (lf 1062944631225090188) (lf 3244331) (lf 7969732107153134878732) (lf 1062944631225090188)) (node (lf 5033746499) (lf 125355869110316) (lf 5033746499) (lf 5033746499))) (node (node (lf 11074183301) (lf 6376087639) (lf 1130525562327777302) (lf 11074183301)) (node (lf 122058542629014) (lf 16577667257) (lf 1130514569895690302) (lf 122058542629014)) (node (lf 1466419) (lf 3375445) (lf 909809595080851478) (lf 1466419)) (node (lf 6912925767) (lf 126458467762266) (lf 6912925767) (lf 6912925767))) (node (node (lf 2214731789) (lf 129757741858980) (lf 138000118136864) (lf 2214731789)) (node (lf 810742502000967812) (lf 3260675) (lf 675621309442588680) (lf 810742502000967812)) (node (lf 101167217918100) (lf 3359079) (lf 101167217918100) (lf 101167217918100)) (node (lf 1663170) (lf 8043744281021662281772) (lf 1663170) (lf 1663170))) (node (node (lf 152835740327954) (lf 199018987405354) (lf 1130525563267301412) (lf 152835740327954)) (node (lf 10994520702001000833058) (lf 3162391) (lf 666609712812425228) (lf 10994520702001000833058)) (node (lf 105015911276699) (lf 116558702215196) (lf 105015911276699) (lf 105015911276699)) (node (lf 1531272257522516036) (lf 138004682096648) (lf 1531272257522516036) (lf 1531272257522516036)))) (node (node (node (lf 1335443) (lf 1777877) (lf 1130514567077117972) (lf 1335443)) (node (lf 15944730714125) (lf 1126035161941164210) (lf 1130534359763107882) (lf 15944730714125)) (node (lf 4228259887) (lf 3375413) (lf 891794094777696276) (lf 4228259887)) (node (lf 15235326147) (lf 126455917625396) (lf 15235326147) (lf 15235326147))) (node (node (lf 1155085) (lf 14899970264) (lf 1130493676758532122) (lf 1155085)) (node (lf 1335331) (lf 1769656) (lf 1130525565414785092) (lf 1335331)) (node (lf 12550856883) (lf 3539285) (lf 891803992664358950) (lf 12550856883)) (node (lf 15436792007) (lf 8043555121041219354652) (lf 15436792007) (lf 15436792007))) (node (node (lf 1204243) (lf 61029808136231) (lf 138001997414432) (lf 1204243)) (node (lf 1324114368627269666) (lf 3227913) (lf 891794094777597960) (lf 1324114368627269666)) (node (lf 105015777091763) (lf 3285391) (lf 105015777091763) (lf 105015777091763)) (node (lf 22280749124) (lf 137998775795720) (lf 22280749124) (lf 22280749124))) (node (node (lf 117659959222418) (lf 909415) (lf 1130507971215212582) (lf 117659959222418)) (node (lf 12483649698) (lf 3162395) (lf 6493920523659648335884) (lf 12483649698)) (node (lf 1126002723126591642) (lf 126454307012636) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 990910679573217476) (lf 1130493675819008012) (lf 990910679573217476) (lf 990910679573217476)))) (node (node (node (lf 1089541) (lf 1558295504352788506) (lf 1130493676490096662) (lf 1089541)) (node (lf 120956816408716) (lf 7986798679) (lf 1130525564072607792) (lf 120956816408716)) (node (lf 7449468971) (lf 3244351) (lf 7305766418486741418004) (lf 7449468971)) (node (lf 696389) (lf 125356540198966) (lf 696389) (lf 696389))) (node (node (lf 10470137988) (lf 15504023779) (lf 1130504671874973722) (lf 10470137988)) (node (lf 11208532131) (lf 2056413) (lf 1130525565817438282) (lf 11208532131)) (node (lf 12550824083) (lf 3473755) (lf 972886378143219782) (lf 12550824083)) (node (lf 7047012361) (lf 116560312827956) (lf 7047012361) (lf 7047012361))) (node (node (lf 10403094675) (lf 127008828350631) (lf 1130494776941264932) (lf 10403094675)) (node (lf 12215181474) (lf 3195149) (lf 82470351585288) (lf 12215181474)) (node (lf 100617327796375) (lf 3506547) (lf 100617327796375) (lf 100617327796375)) (node (lf 6375989319) (lf 137999849668616) (lf 6375989319) (lf 6375989319))) (node (node (lf 50031738724379) (lf 1958065) (lf 1130522264866586662) (lf 50031738724379)) (node (lf 24741897609229) (lf 3244321) (lf 7453151215494289850380) (lf 24741897609229)) (node (lf 1432179320012849198) (lf 1523770) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 48934106488855) (lf 1130504670935449612) (lf 48934106488855) (lf 48934106488855)))) (node (node (node (lf 4630585349) (lf 1810645) (lf 1130507970141470742) (lf 4630585349)) (node (lf 1826971) (lf 2023607) (lf 1130525564609478712) (lf 1826971)) (node (lf 1450033) (lf 3227975) (lf 891794097059708948) (lf 1450033)) (node (lf 125357547602052) (lf 125358553464916) (lf 125357547602052) (lf 125357547602052))) (node (node (lf 647185) (lf 57731139264549) (lf 1130514567479771162) (lf 647185)) (node (lf 15235080355) (lf 3187075) (lf 138004682096744) (lf 15235080355)) (node (lf 1387139475112869908) (lf 3424613) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1477237858288320580) (lf 117661971955796) (lf 1477237858288320580) (lf 1477237858288320580))) (node (node (lf 954862087519248530) (lf 1108012517094375590) (lf 1130507971080994852) (lf 954862087519248530)) (node (lf 1400875) (lf 3211535) (lf 111057654333448) (lf 1400875)) (node (lf 1515703) (lf 3219847) (lf 1515703) (lf 1515703)) (node (lf 5839167571) (lf 138002265882632) (lf 5839167571) (lf 5839167571))) (node (node (lf 1270064576834273307) (lf 2056439) (lf 1130500274902138922) (lf 1270064576834273307)) (node (lf 95119232770189) (lf 3227943) (lf 8781316788803793485836) (lf 95119232770189)) (node (lf 1556664) (lf 1884262) (lf 1556664) (lf 1556664)) (node (lf 122610110881991) (lf 1130525561656688652) (lf 122610110881991) (lf 122610110881991))))) (node (node (node (node (lf 1161964990027153412) (lf 5973401685) (lf 1130496974890811412) (lf 1161964990027153412)) (node (lf 1286173) (lf 2056403) (lf 1130514568553513002) (lf 1286173)) (node (lf 1062946280693858444) (lf 3178801) (lf 7305586274501646270484) (lf 1062946280693858444)) (node (lf 13356277955) (lf 126455380754476) (lf 13356277955) (lf 13356277955))) (node (node (lf 13221666949) (lf 1827037) (lf 137998776467478) (lf 13221666949)) (node (lf 158331889221648) (lf 2015448) (lf 1130522266477199422) (lf 158331889221648)) (node (lf 3691421747) (lf 3391829) (lf 891797393312579610) (lf 3691421747)) (node (lf 12027736550504854511682) (lf 98966515908636) (lf 12027736550504854511682) (lf 12027736550504854511682))) (node (node (lf 2214731785) (lf 1892455) (lf 138000520839200) (lf 2214731785)) (node (lf 1026919682161262724) (lf 3318163) (lf 693635708220506120) (lf 1026919682161262724)) (node (lf 1499191) (lf 3424615) (lf 1499191) (lf 1499191)) (node (lf 1786059) (lf 8486484160886587736122) (lf 1786059) (lf 1786059))) (node (node (lf 152837887811602) (lf 199018181902378) (lf 1130534359360454692) (lf 152837887811602)) (node (lf 11544125602) (lf 3227927) (lf 6051198665889813790732) (lf 11544125602)) (node (lf 1126004372998078634) (lf 117658213859356) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1531272257522515988) (lf 1130484879725854732) (lf 1531272257522515988) (lf 1531272257522515988)))) (node (node (node (lf 1597587) (lf 52232909840411) (lf 1130534358286712852) (lf 1597587)) (node (lf 18143888187405) (lf 2023543) (lf 1130507971886301232) (lf 18143888187405)) (node (lf 7449485359) (lf 3473717) (lf 7305658332095684329492) (lf 7449485359)) (node (lf 13624729795) (lf 116560447045686) (lf 13624729795) (lf 13624729795))) (node (node (lf 3020136461) (lf 6913040483) (lf 1130494776270176282) (lf 3020136461)) (node (lf 2617548835) (lf 2056411) (lf 1130514570432561222) (lf 2617548835)) (node (lf 12282388643) (lf 3359063) (lf 891813888269008952) (lf 12282388643)) (node (lf 126458200121538) (lf 8043600157037493141532) (lf 126458200121538) (lf 126458200121538))) (node (node (lf 1543675923) (lf 108203214782563847118798918) (lf 138002265882656) (lf 1543675923)) (node (lf 1324114369164140578) (lf 3260681) (lf 909808493555515400) (lf 1324114369164140578)) (node (lf 101717107957927) (lf 3482023) (lf 101717107957927) (lf 101717107957927)) (node (lf 5302214727) (lf 137999044263944) (lf 5302214727) (lf 5302214727))) (node (node (lf 1269787) (lf 909391) (lf 1130511269750145062) (lf 1269787)) (node (lf 1417261) (lf 3195163) (lf 7010429357724455305228) (lf 1417261)) (node (lf 1564735) (lf 1409068) (lf 1564735) (lf 1564735)) (node (lf 990910679573217428) (lf 1130494775330652172) (lf 990910679573217428) (lf 990910679573217428)))) (node (node (node (lf 872488965) (lf 122610245066955) (lf 1130494776001740822) (lf 872488965)) (node (lf 120956816359564) (lf 7986667575) (lf 138000521297968) (lf 120956816359564)) (node (lf 4228243495) (lf 3277119) (lf 7453376399873705295892) (lf 4228243495)) (node (lf 827461) (lf 126456051843126) (lf 827461) (lf 827461))) (node (node (lf 11543879812) (lf 15504007363) (lf 1130507970409906202) (lf 11543879812)) (node (lf 11476967587) (lf 16779149532) (lf 1130534361910591562) (lf 11476967587)) (node (lf 6863008549520194945170) (lf 3318163) (lf 999907975907491910) (lf 6863008549520194945170)) (node (lf 5973254153) (lf 119858847760436) (lf 5973254153) (lf 5973254153))) (node (node (lf 1220629) (lf 131407143297191) (lf 1130496975964553252) (lf 1220629)) (node (lf 15436406946) (lf 3244301) (lf 84664543035400) (lf 15436406946)) (node (lf 9076653869361651925158) (lf 3252619) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7449731143) (lf 138000118136840) (lf 7449731143) (lf 7449731143))) (node (node (lf 50031738707987) (lf 1941681) (lf 1130525563401519142) (lf 50031738707987)) (node (lf 26941055082509) (lf 3277089) (lf 7969660049559096819724) (lf 26941055082509)) (node (lf 12819325111) (lf 1736788) (lf 12819325111) (lf 12819325111)) (node (lf 52232641372183) (lf 1130507969470382092) (lf 52232641372183) (lf 52232641372183)))) (node (node (node (lf 10000375941) (lf 1810589) (lf 1130511268676403222) (lf 10000375941)) (node (lf 1564823) (lf 16577781975) (lf 1130534360702631992) (lf 1564823)) (node (lf 1369121227842879504) (lf 3260743) (lf 909808495569223700) (lf 1369121227842879504)) (node (lf 1630279) (lf 126458065109076) (lf 1630279) (lf 1630279))) (node (node (lf 647215) (lf 1603338648727339076) (lf 1130534358689366042) (lf 647215)) (node (lf 1351717) (lf 3195139) (lf 666609712007053320) (lf 1351717)) (node (lf 1387137825643986964) (lf 3457381) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 647243) (lf 119860995244116) (lf 647243) (lf 647243))) (node (node (lf 954862087049461892) (lf 7047274597) (lf 1130511269615927332) (lf 954862087049461892)) (node (lf 32438747504683) (lf 3244303) (lf 122052770775048) (lf 32438747504683)) (node (lf 1515701) (lf 3416479) (lf 1515701) (lf 1515701)) (node (lf 6107603027) (lf 138003205521416) (lf 6107603027) (lf 6107603027))) (node (node (lf 1270064576834265106) (lf 2023651) (lf 1130504672948715562) (lf 1270064576834265106)) (node (lf 97318390243469) (lf 3260711) (lf 7305604284502109274124) (lf 97318390243469)) (node (lf 1556656) (lf 116559775957036) (lf 1556656) (lf 1556656)) (node (lf 122609976631495) (lf 1130534357749841932) (lf 122609976631495) (lf 122609976631495))))))
set_option maxRecDepth 524288 in
private def p11778 : Prog := (q (q (ReplayFast.packedGroup 6 0x11742208113008e010206dc14701b6107c05e83a7855e118c2a081cb03120e9a22bc0df017a115a20fc0db0803037c0a3809b055e035400881cb089e1294200848681b7037c0a3809b01b609842408445023602f4198c49f08ad036e0a38099083e036c12381850662095c05e84608663051c19840db81b609cc05a8466883f037c04c809b083e09cc06f8247030a095c251844d0802121220fc4ab08a61234200c113093d0fce157854103961084168c1890362107a04cc099013a109404d841d0196105c16882bb08510b46139825708420b2e0da84268197027404d809905960b44209841d084a011c08b857f00820b7c1ab82fd0562156c06583f308310b4616884010b23011c025844688030b2c200858f822e0f122c3c2b10ab6032c2a9c3f308890f1607b83370602032c002800307890b46165809d0562100408b85530b0e03dc19b83010ab6032c1f9848881ef0b4417580f68aa7100408b82cb008e010c1f5805501f6100c222804f0ab6154c03245878802045c1658587069a0b8417f80d1048e0104139858d83b2152a2c3c4010596161c15d858b84ea114a200c2cb01360abc15880910896011c01582c9059a0d6c1ab82e505ea10022c4c44f0a8211322c3c2f705d2160615782b108030194053804d0b010b2e165840088bf09d42144401813210041f48017013a10942bf809b083a045c22f84128b0b0b24015440181320274212857f0136107408b8413008e010416d835b0592015420080190055160e07d83e88aff0abc0e881d50846150421042cb81360abc158814b0122112c023802b05920b2c1ad835d05b60b542bf810b0222123c240855d01f603b407783f7001a00c42c0c087010915fe04d844b008e027425480410afb07440d384a48adb029c2204459856211642b6847c8af302dc2bc40fb856203ec074457b808e110a028c051009e10bc04c841687eb021c045803307e915e615880f901d50f4e05a83d28aef058403c435f80a60192010c2b5055e0ac4004802500420d7a09cc047027100ce07f803286bf025c042432786be0c9a2bac1cb094915ce0768480827704a409d453b894a074c2554055855e0ac402a4091855e0ac400b801907ee102402ac0550122021221ec43104c210f2245c53b079d11c61eb848b036a1212161c1d503a211c2062c1410189080e15784870a821212083c10f00820b7c16182fd075a080c12381068ae30ac407480ef04050af61ab82cc81e303c415e804907a90af607880450ae2043c02082db057a0bc405584428ae30abc0e981d708e311cc2a0847086270d84189404b809601241e8456384f6158c19d4033804200ca1ffc1d303ae12ba1f9c0ad01d90eb605980cc834f0abc0e34185830a07dc0d34153855e074c0eb84930a821242081c053013610c2080c43b0a8210f207bc02b00020192078c04502020604081855d056a0abc0a980d50146026c00880b5012a072c078844708660fcc22c847d092a124c045820f01ea0eb2078c0f704c203c207bc2b5012a0abc1f8845708621114243848901ee022c10783ac8203040405a83fe8adf15ac02045618ac201022b5c2e706ae0b7a2b0c2e10a7a01922aac35b05c9127e00d845f808e103e01580410aaa0b22080c10107ff06041e9c15301a90eee1308422874f117c1e981b108c1041e15880e304da0eea080c00b0566037c080803681e304542498463089e12d4078804b03b2156206fc2b107fd011615982b101be041c02283a702020ffe05c80ec874f048c06f404588f60e9c24c83ff01be011407d848d0222028c04f84bb0852152c02082df05860bf42ad814902f6127a1ffc56b08a50e9e23d80df01de0e9c101804b08a50e9e2a580a30975080e0858558820f011406f80ef01fa03fc24684990212028c25d84530a96012c2ac410581aa051c032404587fe114c0228107091a0414051809f013612ec214843f0116014c2a585650082044423d80d5028e04e6032856105c904161ff80df08a6026c21f808b020e12341598105016a11ec0888011008a0abc051809f039612ec21484b70a96014c1078202820f037c08182b101f203b4005800d0136119c06f8103051205ec24f814307fe114c15a843f012a022c1d3813900b6103a081c2b30562040c083856d816e03b2101c07b00820bbc1ae82dc81bf080c2ae848d08a6028c04f809b097610a421f854b0a9e037c2b5c04707c9037e02985650082037c2b4c07905db158417645678082159616d8561857a0bc4054455385d20d3417f43c580ca00ac143c2e506b60b22101c561055e0a1c13e80a3013e026c25d84290aa612dc2a084b3040607dc1e2456386c20d422b0c2af0146026c25d843f0abf083c0e384b6858f0c0402082c705c5157615880e88ab702cc0654559823e01042abc3070aab0d6c16d4553887e114c2a782b5055e083c1d68551812a024c00f80368a9f021c044808b081e0ffc2a6c01f0065152e15781d503a20d4e2598541096d0cc623380bd816a035205dc0bb017a0a32155c29d02ba0aaa197c35304f507e61928361066105ae0fc832506c20cba0b4c2b102d205ac09980e68a93081c2a3c1dd03c91516004800f0335150e0b680b701cd15060c781ca818f016c00680c68a7f0bec1ad830682db0ac40b6453d869a0ba229dc3dd041e0f8229cc1870355) (q (ReplayFast.packedGroup 6 0x111c1f580fb034e1114025c261089d005e0168017082e1094057857f009610640708429023203c407e80490086160c20d40f18492109a070c017005a109420b857f015e09cc12380f101fa042c07040fd858e0332025c017005a10942bf8417015e0444025842904e6091c0668301066e0b8c02080f18092038613a841a8097005c1f983ba805b005c0508417015e028c20e81170826011c157804b019a091c0708273083610a412684210a82108c0e9804105b60d6c169802d04c21062070c11d02fd02be15880ad016603b420c404b814605fc05080170826011c20b80a3083a045c180833705c60104137845e805b008405084110826011c15880e901f603bc02683e8802f005c016804b022e052c07080f7008603c42c383eb05fa03ec1ab8445062a02ba07bc14b0b1d03d615781d303ae1622078c16f02fd0386010842a8097012c00b844a81b7042c1398247019a14fc090404b802e0144228802d0096042c0888447088a0156091855c8097008421582b100960524224817b088e012402a845304e6091c090830906ae0bf406683ad0aa5034e076844480ab111c0ec8571020e1112028c0a30895012e2c38301066e0bac1af403181de0392016c443002f008415a82af0562011c00b80a3005a10bc23b82c3006209d423d804b08d203b407d801107de02540e5808b08e6083c1d5404b822a010416d835b05e202aa018c017005a011c142827d08d603c4139847904ba012c01581b90376005400c846f08ea10140c381eb033500b60518047005a00c402a82f505ee0d5c1a682cd05ce0bf4185802b0002019c0f8805108b2125408883ad03ee091c0d6849080a3011c0284055808e02aa028c10b024100c60238050805b00b40a480a3008e05ec24e803108b60146067804b859a0d5c17a80aa8063008421a80470af20fd423f8565022201040e881a7093500b6023802100aa00b40288433085a15e40188430805b0154023805306be04e417282e901160d6c1a682c905c20bfc067802d0095033e00d802a805b011c01683ed0af20fc4018c1110789005e0108031002e10dc0298139010e024200bc031002e011c2c7401780620084023842f08da014c1af801702720b9c1f7808701120d5c20283150a9a034c2348113015f05840ba40318042011c057842f08da005c1f78031010e033c0bf40d381de03ec07e846b08aa043400d811f00560af41844031802e0fbc010842f008e0ac405380cb05ee05c40b0834d08d20c2c07480fb01de047c2354017804210bc02382b10116029c06582f702c20d3423482d901d203bc00b8030819f03ec23481610196022420281230a99032e0298568815f008402382b5029610dc04c8053015e021c0498095014e007c0bf82f505ee03ec1ab834d09020b0417382e10222019c02081f10196001c0d081830352128a065c01b08ba03fc01b40af8296024204cc2b1015a02cc2b9409180c600840528091094206dc11484a68123008421b805300c60294023809100ce0b941ad82f101520224045840907ee025e00f8034812307c411484a703ea128c032c1870351013600b804c80a3011c01080af078a03dc08c8337087e0c040284055808e042c1e24051819e091c139404d811600c2025c4590166044402080d302a6091c1398498805b011c1e2802b0216044408c80030036116406780fb048e09cc2464021855e0ac404e80cb0132036c01084770886115c234855d01da03bc0068085010e0c742bd80a702720bdc028834d080a0b6402a803107dd008615785930636037c04d802109021114023804b005a0102025c0df02360434246827508f900b604c80df088a011c06d8580804300b406d809901360084000809100ca044c2b74021805a164c06d809901360abc1588021010a0034007804d03960194174834d05c20c7c0208113022a035c25284ab048e095c0c284a2805b011c025802d088d0086010859101360084062808700820b6c04b835b05aa0bc407980a9088d03160898109091d0086043809b004200b404b80410226045413a84aa812f036c04c82db05be0d6c1ab82f105ce019402780a907d60154201402d808e069c220844e8043021c04d82b5005a010c04b82d501de038407a804105b60d6c178856d02fa02d401080c485ab010c2c980db0132026c01882d705aa0d5c1ae82e705ba01a402081f103ee044c08a84a30956165612b81ac8b27037c06d8099013a026c25484510912011c08985930082160616d82df06b60d5c17882e70b01164e04e82af0b25036e065809d01360abc0a380db08ee12a422880df0912044c05e8465093e164e2c584ad896a15040e584b1031206c4256458b839e074c25884bb0ab7095c13942f384c212d206dc0cb01360abc15880db0af611b422182c3063a115c234855d01da03bc0068085010e0bcc1ae82d500620fbc07d846b021a1562179c2f3014d115e065831d0586026c236857b0226103a20fc27508d50c7600b801907de015420242c3855e0b0a06dc2af01b60c6e0e881d903aa152c1398257038e12ba06dc09b01b60c6c1ad82c9083e006c18e845708950c7620f801b01b60c6c1ad82c901be0c742228457808e00aa200c11b09190c7620f80db063a0d5c16f81130082011c025844708021106130858a883f036c18e835705be051c04d80bd08ae) (ReplayFast.packedGroup 6 0xb741ae82ef00ea15042ad8077014e01e402983bb0851029e021803f00ee0b6c1ad82f101460584054844a80ef0b6c1ad82f1002e037c053844480eb108424284a300a615da01fc043014201dc059803f00e703d4229403f802e037c01b80d1007e01cc03a8087005a022404580db03a6069c211840d07f612bc019854d08c603bc00d80b101ca0c141ab82c105ce001c033818303e206a206dc1c300e1034610181d3091901de02180a3002e037c03b80d101860402068c043014601dc03a8087006e00b4157804105b60b741ad835d05e20c0c06280310a8202ac02584528063021c22680890116102c1fc80330a9a00c423040c5802e037c02082db06b60bc40168445018a02b6019833080ef021c01b802d002e037c2ad844d090a128c045811300a30fe4019849f08c1010e01b802d0042005c06f8043009a014405280b3008a045402082db06b60bc403b80ad014e1142056c077002e037c01b80430042014405280b3008a0454016804d055e083c05685410ace113a056c0370ace113203bc021002e037c01b804300a202940598045055e02b403b84b0815b01d40438021002e037c0168037009a010c02880a50166011408a804105ba0d7418182af041e02b42a0844f0112022c20683fb0066153407780e0815b083c0d384ae809b0abc13a858d0962162c0264051802e037c01b8043013e0abc0598051096212ec03bc54105e50146028820f057601c6157835280a30abc25184a90a82083c25240438406083c244403781b60344059801701be00dc05180ec806f0abc03882b1006e03c4059819f00420a1413e80a5008a09b412d83c6806f01c407880d1008600dc05180510196107201bc0f1006e02cc03b80ff008101de02180ad00a603ca021c0f1016601cc02180a301fe03a2038c07101e2034401b80b30042005c06f80770212010408380a504e20112084c0f105ba0d74177807b00a60b2a03bc07101e2034401b80b3002e037c03b80ad008203fc083c0a30203120408a84aa81ff005c06f8021055e029402281150912083c24381cb031206c424140ad85be0d5c17382db06b60bc407880d1014e02b2079c0f1055e1094107842305a2072a078c0d10166005c06f809f01db120425580af01a20abc0e581b103121282038c0710086028c0598043008a09c4074c043013e00b404380d1006e010416d82df06b60d5c16482e7015a022c074806703ee0ff4019849f08c903a61f48033019e1052056c0ad082607dc0334043810e034401b80b3005a005c06f84810956112c08a808b00820fdc16e803306ba117415f804281c30394058846704c20e9a06dc0b300420abc06680f10395034e2228089080d00c6058803081a3005c06f80370166030c02082db06b60bc40d380cd01a2111406280a7002e037c0438089012e101a068c0b3034e03340b0801701be00dc061804105c20d3418b819f050a09f412d80d9028e05d2066c01701be008421e843e818b005c06f8445004210c41f8808b014d030e0898400806f02cc0cf81a7006d02ce13a802c815b0144228402d802e037c016847d055e02b424885410926156c1308498815b00b40da8496809b150425a4043802e037c24082af003602c4003818304c215d2016c2b3005a09e201bc3ff0966073c25b402d8086005c1398257009a03bc016810901e605fc05184b9006e069c16484b506b6162c04cc2db008100de01581b5002a00dc1fc402d802e09cc12b802c809b005c13982570086037c0d380990912121424380a3039e01342ac4099834e010c0848099014605fa04cc01704e6095c25884b5039e1562021c017055e0c6c159804304f10136062810d0901010e00b827304ae010c08480990081010e00b802d81be11c200bc02d009a005c22184770586011c02082db06b60c1c021812108d5010e13a8042802f010c01682b1002e11440238275092a036c05680b301da122200bc04d008609cc12380210562005c21580470186033407680ad01f9033621880b301f9030e15781d103aa040200bc04d008609cc12382af002e030c02480fd03a207542c44049809209d422340c3856202b405980d2802f005c026804304e6091c157828504fa0ac4023825d033e150406180ad000a02cc076820303a2083c02082dd05be0d741ab82ef05fa01fc0b980d0818703f406681d105f60d6c13a83070242124a04cc5570241005e026804304e6091c00b809f005a112c04c84a9008e15f407e404d8086005c04f804d022e042c13a848e809b010c00b809f08da043420f4043802e027c021804d0232046c236404d88f6045c25540438086005c04f802d0562013423d8453095612ec2a5804105b60d6c17c80e1091a03b407480ad016e03bc233801b01fa030c12f84bc81c3008421f854b00820b741ae830305de0abc0b080b301ca03bc2a7855f00f90136021802d009a11dc0708489055e098425640e1855e0ac40768011015a072c25a81d301fa091c12681ab0961013600b809f02fe07640218021055e013421780e1087a15040e5843b01e306240d8843881c3008415880ed002202b407e8247049a06ac21d404d802e027c02682bb089501360ec80430082038416d835b05a6005c04f82bb0562120407480fb01de01341fb40e1802e027c15781c7057602be13084a48087011c024804308a6))) (q (q (ReplayFast.packedGroup 6 0x2ce05184e5016613e2065c0cb04ae037427940cb83e200440d784f303ee07d427c822909ed02a605480ca81bb028c06e416b83fe080405d408b83c2022a0b2c37106ee01641b140b383b2127a026c16d01360132045c1c101660842044c0890115058e11a829904ba02f4046415d816a034a0a1c563047d04f61c4836700b20e62024c1fd009104de0c88217039504d601381ec8263151c0ee816a81cb0784072412f832e08fa096c20d054d022e279850d0116142a095c14103010486284852103ee147202dc1bb0366148a007c19d001e016a089c011001e04dc05440f581720352077c11f0285038e193832081a7095c06b40af81c6058a04cc2690489025601482428027062400940918562023a041c2a100c20a32040c2a3027901860978131002500d626a81f709b5002e005821f010208b2005c20d0015007e10f822c8017002c10f82b1025604d400f8165015e05fa005c0d100c2002c0378083012a026401a83bd044a0784109833301220ed204cc3bf078206640ee81e5065201dc06980f5076d025610f82b102be02bc0c0400b843e04b404a800a810302040ae40918462024404c80ef0785040611b812080f301e40e64099824e0a5c04c40ef8182065c06940b38202098a01ac1c10332044c01a832900de01ec059816c801b0664077400b801600340b740958256057c0b8401f8126025400f805e80e30a540ee807082e3150c0a1416f80be024a0b4c1950a91059e0058011033504ce0998135002505860d4825c82bb028c0b4415783120722096c0e702d903d606083b2812f0d2404b825081df03d40778340823f0a0c15440dd83ee13e2059c0dd0165037e06f81e880fb01f41a04061825a01840bb829d02ba047c0ab4139846609b409c415982b60aa20a9c23304da098a03ec07d03d1052e0cc85468293063c0e2413d83c60a3201ac1df006a07e40f24139834a093a091c21d03dd048611c8012823f02e4073411d843e00fa089c1df03c9043611582b6811f087c15b403f84d60ada018c031007d023611a824481130224293808d0a010226047808909fd042e08584c9097e022c263410b8216130c04684d68217023c04484c08213048c0c04107853a05741544105846a0972081c10b01f9040603d833481ff01641ce40fb85620ada07ac231047d03ce11a8242818b09141218029018903c614c82a880e301c4077c07d03c903b613482b681d7049c09e40e98462038c13240e583820842070c20905360a9a06fc13d01b701fc19640b781f202dc07540d384620902068c29b04160a9a066c04f00a6138a065c0290025031e11b82a1051901860bb812d0099017614e82a880130184004805c818b06240cd40c38516091412180290316066a03cc079066902ce1188266806b077c10a4023804600d2058c0a9033502be13b82b6800f019c29e8006815b061c0cd40a9831a062c14640a780560a1c1af4025804a031a002c005091502661ac832e812f0d641a3409186b20cf2043c35b013101fe18c831080fb0ce4195407b869e0d2a03cc34f064501de1a7833e80ab0d8402a407586c20d12039c34d05ed01c61aa827a80ab0d4413d4007858a001a028c2af04310136158816680970a641534049831e06a2022c00507c1010e00283de808300141ed4037800a0f32019c00507c500c602a8036805b05fc016800507b100b6016800504ea0f9404e8030805b05fc00283dd04ea00cc06f802c806705fc0198005079d00ce00283d9006600fe00283dc80670ad4144827d0066056401b80fb012a001415783d5079a0f441e5814b011607041d7403784ea00b2019c275006500b6002802d07ad00ce050800507ca00c615d83e0805b001413083e48043010416f835705ce041200bc0410ad6019a002c005008e005c06f8445034e113c010826108a5008600280470091001600b8021055e00dc002843b0a82156c0664005807e00dc00b82af0066028c05080a70166001403a8541005a00c4177835d05ba01cc020403180f601f40298161083900b600b80370146029c06f80d100ee0102002c0b3006e001413781bf00e1001604380430166005c01b80330146029c050803f005a0abc02082dd06ba0bbc1818005006215041dd805300fe0584048844a8063128c0b08030808702cc00b80370066028c05380df01a20312019c03f006e005c06f80b30066029c04f8045022a111420c810300860bb403d4043802e037c01980b3006e029c0228115088a021c069808b012e0fc2019c0b3002e00b401b804d007e037c157804105ba0d741778043013e0114019807b00a6108420c8541077500ce15780510a8200b403c804b055e1504043802d011609841fd8033093e118a028c087006e00b4226808b00a101e6043801701be111404580ad07e1010e16e835d06060bbc157807900fa010c0b084a3015212aa03cc2af0086001403c84a3015315040574079855e0584018854105760bca002c4530956153c0b080ef00fe001407240438902122415d848c807f00dc00b82af0086028c050803f014e01e405480750a82156c039c53b02c202c40658072816310a40e9842280eb02840518037002e037c22682ed00e902a606f84850ab60342053c0a702260454251855b0955029e06f8481090a156c0614079807e010c05080a3006e005c06f82af0082) (ReplayFast.packedGroup 6 0x133c265824b00a1000e01d815704d2016c01c801102ce034401a8003000a009c06b803b04d2016c01c803501a2055c0088003000a009c003801d036a01141d1824b09b1001602b82b5005a026c0028093006201241d840118022027c0164003803a00d401b8007003a09a402d80390076055c0c98027036a06941d28003038207dc2694007803a067c134805b007200ec0ab819301a2000401a8033004e0084031819b030600540118011000e06941d28003038207dc29240118a8a0344036805d053a019a003c045074614ac26e852503460064023804f002e004406480068047151401981570a3e144c15280b1004605440364015807600cc134805b0072009c01080630a8a00740cf815701a200d411682a7043e00c414e806d002a147c011c1210089005600a81a502790076134805b007200ec0ab80d1006a008c0198027035a008429980630a8a011401482a70a6a0a74036801c805300ec0ab802301a209a402d80390066009c0d685330a52008428e84db008a018c0cd8047006a14dc0e880010a5e00c40c982a50162049401481130122005411981c100e20e6a014c14702a205340a785230a6214b402781170ac1009e068826901e2012c14c820d00d202c40a78028804709a402d8039013200ec0ab80d1004603c40258299041a01a406180290a8a0f4c0a7802d00dd008e02d809904d200ec0688035035a008403180610a8a059c0188027045a0a9c10f8023050600f403c8085009a09cc0358278807b0054119803c804f034413481ad0082008401d806300ee00c4061805b013202fc0c98205054a0a340928087004d01de0208076804300ec01a8031004101de04e82ac80430084116821f043a0022030c0d104d206b4020805b0076055c000803500c6145c266851b0a22030c2a2816700c201b4283804503e6043428c40618a1a011c14e80d7051a143c0a8814d0a0e03dc28a403d802a09b401e405b850a09fc04e82a680a307041e4403d8752020c1d5403b84d2090c13f82a7050a043201cc095048900d611381c7014600b4076401d806a016c0d981f30a6d006e044837a8003025c0ad800101a20ab400d82a905320e44102838f050209fc1478397034a06540988223044a0e4c00e839504be0182000c03b0002056c154829906da03441b381a5051e09fc140801b06ca0ab41028169032a0ca40988077044608940298369003a0daa000c00102b60422000c15b00020344156801b05520a641c0820506fe0a0413f828f070e05a40d28195065204c403b8223044a014c1c18385003b086c13480c500a10006017815b00020344156801b06f200c41028377007a0dc2000c03b02b602fc00d82a90072007413f83710012022404c80ff000100ee0ad803a805303cc0468163005202b2022c1c1074100de02281f7006d0276134810c812f0a740ac402786ee0d8c0138370811f06641bb408981120dba045c20d055501c61038070811303041b840878512023a041c22501150206093814280b303040178502801f07bc02c800f03d90046148801080fb049c09483b880f302240da810a809b039c0264065855e0192018c01d02be00c408f81448063050409582ad04ee043415781c7006101ce149813880df031c0808082802309b4008406b81f2013201ec127007901a611a8105030e0582033c1510161002e158800a80cb086c15b4059826a07ba01ec1dd00b200f40f3403b843e05f4084809b0aa1007e01d801e801704740054063825a08341408122804f009c02c803c806b00d426f4013833201f40094061840e152407181bc80bf014c117856280a7097c117812e80930e6c02c838a807b036c09f403b814605f2015c21d041a08b2013c05903d1008601381eb0a8a017a00ec15f01dd006e10682ac802b0db41cf80590719004e0cc823e8023054c11980968007070403c80e4800312fc27d8001008e1392000c013000213a400d83e7010e13f40dd84f7002206e4067802b09e2139c00a800300ca061c29c829f03f6091c129828d01fa040c099811109da02dc275401b807a006c27c81d503a213cc0a484f48037000427480a10146138407b84ee800312fc00084e5008e00ac008c2cf00e602ac272400180020f9c00d801d09ce13c405a80d701aa0a840aa806b0151000627084bf09ca000427b81bb09f5000625f8047000213f402480b509ce006c01582c90aaa004404d80cb019a019a000c4bf008e00ec01080530002006c2b084e7021e045400884ed01ba13aa029c0470042029c20784e30236026c277404989f6034c27981b5097d00ee0eb81d903a613cc27c804909e900860a380d501ea02d427584e7022a004405984be802313ec00884fd097e00840a380d904ae004a010c01109fa12fc023802109ce006c053802b09c60b2404e855509f201a40f881f70b2a13ca010c01109fa12fc0ae8012802312fc02384ef0022138c04e82bb09f1004625f8011002706d4279401180c601bc052803b097e0f9c0098011016a05ac27381af04b2127c05d81d3026e13d2009c03b097e00840e984f50232063c25f83e7017a06e427880290a72004c0308255010206a2010c053004100ee25f803b022a046c08784eb09de13b405c809f0136138427180dd0233139c00d80a7028e035206ec0bd02f202da043c119049203f404380030b09)) (q (ReplayFast.packedGroup 4 0xc1bd8005011e0ddc0188371051e0a6414d829d06fa0de41b9822f03ba0202003c001040a000c1bd82a70532097c1be400580060dec000820500960df412f8053067601d4070807306f10006007800100060dec002837703ba0032002c00500ae018a000c00500ae00c4000806302c9000606883790526001402b803106e2000c1bd800100c6002c1bb8375029607740948325065a015403f823d02750016000800306f60014047837703d20cb403f803106e203ac008400580c600140ad80f100620dc404b8373024e056c001837b06fa08bc029825f00260d0c1bb807f041a04fc00d801f000d0016018800500120054106803100060dec003804b06f900560188009000600941b1837106f60dbc00d854d005e14140f5819700b10016018837100060dec00a836f001600141ba401580620dc4001837b002a0ddc04780df024e004200ac221007e08340214011820e0dca007c0d106f1001e00380e106f1001e135829506e208ec106821d011603ec03e800f03b6017a002c129018204ec187830d00f60c4c07482b9015d000e1348065006a09a401d815700b6026401c801d033e00140158002800b03c414c8027020a0f4c016400384d2016c01d816701ae000c0ab80390022001c00e80d1006a008400281b509a207dc2624005836a) (ReplayFast.packedGroup 0 0x410282a7000e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11778 : (runProg 5 (evenMask 217) (s11778,get4 s11778 0) p11778).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h80 h84 h87 h94 h104 h112 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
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
  have u3 := (R (R (R (R Z3977 u12 12) u20 20) u76 76) u84 84)
  have u67 := (R (R (R (R Z3978 u12 12) u20 20) u76 76) u84 84)
  have u5 := (R (R (R (R Z3979 u12 12) u20 20) u76 76) u84 84)
  have u69 := (R (R (R (R Z3980 u12 12) u20 20) u76 76) u84 84)
  have u53 := (R (R (R (R (R Z4764 u12 12) u20 20) u76 76) u84 84) u117 117)
  have u63 := (R (R (R (R (R Z4767 u12 12) u20 20) u76 76) u84 84) u127 127)
  have u60 := (R u64 (R u63 (R u62 Z3265 62) 63) 64)
  have u56 := (R u64 (R u63 (R u62 Z3266 62) 63) 64)
  have u32 := (R u64 (R u63 (R u62 Z3268 62) 63) 64)
  have u96 := (R (R (R (R (R Z4755 u12 12) u20 20) u32 32) u76 76) u84 84)
  have u120 := (R (R (R (R (R Z4765 u12 12) u20 20) u56 56) u76 76) u84 84)
  have u124 := (R (R (R (R (R Z4766 u12 12) u20 20) u60 60) u76 76) u84 84)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2070 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2073 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u36 := (R (R (R (R (R Z4756 u12 12) u20 20) u76 76) u84 84) u100 100)
  have u38 := (R (R (R (R (R Z4757 u12 12) u20 20) u76 76) u84 84) u102 102)
  have u68 := (R (R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84) u100 100)
  have u79 := (R (R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72) u87 87) u103 103)
  have u15 := (R u79 Z705 79)
  have good : Claims4 f s11778 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z2232,Z6104,(R u1 Z5 1)⟩,⟨(R u79 Z628 79),(R u121 Z2956 121),Z6460,(R u79 Z628 79)⟩,⟨(R Z1124 u94 94),Z3505,(R Z6939 u80 80),(R Z1124 u94 94)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R Z4775 u12 12) u76 76),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩⟩,⟨⟨(R u65 Z67 65),(R u126 Z2393 126),Z6208,(R u65 Z67 65)⟩,⟨(R u79 (R u71 Z749 71) 79),(R u121 Z3059 121),Z6572,(R u79 (R u71 Z749 71) 79)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),Z3653,(R Z7170 u116 116),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨(R u36 Z1770 36),(R (R Z4868 u12 12) u76 76),(R u36 Z1770 36),(R u36 Z1770 36)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15),(R (R Z2585 u54 54) u58 58),(R Z6296 u80 80),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15)⟩,⟨Z882,Z3321,(R Z6715 u68 68),Z882⟩,⟨Z1328,Z3782,Z1328,Z1328⟩,⟨(R u53 (R u38 Z1879 38) 53),(R (R Z5157 u20 20) u84 84),(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩⟩,⟨⟨(R Z492 u76 76),(R u53 Z2735 53),Z6376,(R Z492 u76 76)⟩,⟨(R u53 Z1027 53),Z3386,Z6884,(R u53 Z1027 53)⟩,⟨Z1461,Z3881,Z1461,Z1461⟩,⟨(R u57 Z2095 57),(R Z6020 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u124 Z2271 124),Z6136,(R u65 Z21 65)⟩,⟨Z653,(R u121 Z2960 121),Z6484,Z653⟩,⟨(R u7 Z1132 7),Z3547,(R Z7051 u116 116),(R u7 Z1132 7)⟩,⟨(R u65 Z1692 65),(R (R Z4790 u12 12) u76 76),(R u65 Z1692 65),(R u65 Z1692 65)⟩⟩,⟨⟨(R u65 Z71 65),(R u112 (R u104 Z2485 104) 112),Z6232,(R u65 Z71 65)⟩,⟨(R (R (R Z780 u12 12) u15 15) u48 48),(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128),Z6592,(R (R (R Z780 u12 12) u15 15) u48 48)⟩,⟨(R u57 Z1242 57),Z3712,(R (R Z7472 u80 80) u116 116),(R u57 Z1242 57)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R Z4912 u20 20) u84 84),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩⟩,⟨⟨(R u7 Z340 7),Z2620,(R Z6312 u80 80),(R u7 Z340 7)⟩,⟨Z930,Z3351,(R (R Z6733 u68 68) u80 80),Z930⟩,⟨Z1349,Z3805,Z1349,Z1349⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),Z5791,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R u126 (R u120 Z2809 120) 126),Z6404,(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z3427,Z6888,(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R Z1496 u94 94),(R (R Z4743 u12 12) u76 76),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6036,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z2316 u46 46) u61 61),Z6172,(R u65 Z33 65)⟩,⟨Z683,(R u63 (R u57 Z3029 57) 63),Z6508,Z683⟩,⟨(R u7 Z1141 7),Z3570,Z7130,(R u7 Z1141 7)⟩,⟨(R u65 Z1703 65),(R (R Z4804 u12 12) u76 76),(R u65 Z1703 65),(R u65 Z1703 65)⟩⟩,⟨⟨(R Z268 u5 5),(R u57 (R u53 Z2512 53) 57),Z6248,(R Z268 u5 5)⟩,⟨(R u1 Z817 1),(R u126 (R u121 Z3157 121) 126),Z6644,(R u1 Z817 1)⟩,⟨(R u121 Z1277 121),Z3733,(R Z7780 u116 116),(R u121 Z1277 121)⟩,⟨(R u36 Z1822 36),Z5021,(R u36 Z1822 36),(R u36 Z1822 36)⟩⟩,⟨⟨(R u1 Z392 1),Z2635,(R Z6340 u80 80),(R u1 Z392 1)⟩,⟨(R (R Z942 u3 3) u20 20),Z3357,(R Z6745 u68 68),(R (R Z942 u3 3) u20 20)⟩,⟨Z1370,Z3833,Z1370,Z1370⟩,⟨(R u7 Z1992 7),(R (R Z5972 u68 68) u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩⟩,⟨⟨Z605,(R u63 (R u53 Z2840 53) 63),Z6424,Z605⟩,⟨Z1077,Z3469,Z6893,Z1077⟩,⟨Z1564,(R (R (R (R Z4752 u12 12) u20 20) u76 76) u84 84),Z1564,Z1564⟩,⟨Z2189,Z6056,Z2189,Z2189⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2342,Z6188,(R u1 Z37 1)⟩,⟨(R u79 (R u71 Z742 71) 79),(R u124 (R u121 Z3046 121) 124),Z6532,(R u79 (R u71 Z742 71) 79)⟩,⟨(R u7 Z1148 7),Z3620,Z7154,(R u7 Z1148 7)⟩,⟨(R u38 Z1729 38),(R (R Z4859 u12 12) u76 76),(R u38 Z1729 38),(R u38 Z1729 38)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R u121 Z2548 121),Z6264,(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u65 Z849 65),(R u64 (R u63 Z3220 63) 64),(R Z6704 u116 116),(R u65 Z849 65)⟩,⟨Z1302,Z3763,Z1302,Z1302⟩,⟨(R u36 Z1834 36),(R (R Z5088 u20 20) u84 84),(R u36 Z1834 36),(R u36 Z1834 36)⟩⟩,⟨⟨Z459,Z2659,Z6360,Z459⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z3376,(R Z6812 u68 68),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1393,Z3861,Z1393,Z1393⟩,⟨(R u7 Z1997 7),(R Z5996 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6444 u116 116),(R (R Z620 u5 5) u15 15)⟩,⟨Z1103,Z3488,Z6898,Z1103⟩,⟨(R u79 Z1591 79),(R (R (R (R Z4759 u12 12) u20 20) u76 76) u84 84),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2210,Z6076,Z2210,Z2210⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z2241,(R Z6112 u80 80),(R u1 Z6 1)⟩,⟨Z635,(R u121 Z2957 121),Z6464,Z635⟩,⟨(R Z1126 u94 94),Z3519,Z6951,(R Z1126 u94 94)⟩,⟨Z1659,(R (R Z4776 u12 12) u76 76),Z1659,Z1659⟩⟩,⟨⟨(R u65 Z68 65),Z2401,Z6212,(R u65 Z68 65)⟩,⟨(R u79 (R u71 Z751 71) 79),(R u121 Z3060 121),Z6576,(R u79 (R u71 Z751 71) 79)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z3675,(R Z7276 u116 116),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R u36 Z1771 36),(R (R Z4871 u12 12) u76 76),(R u36 Z1771 36),(R u36 Z1771 36)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z2607 u116 116) u122 122),(R Z6300 u80 80),(R u7 Z335 7)⟩,⟨(R Z887 u20 20),Z3322,(R (R Z6716 u68 68) u80 80),(R Z887 u20 20)⟩,⟨(R (R Z1336 u94 94) u122 122),Z3783,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u53 Z1885 53),Z5212,(R u53 Z1885 53),(R u53 Z1885 53)⟩⟩,⟨⟨Z493,(R (R (R u53 Z2740 53) u54 54) u61 61),Z6380,Z493⟩,⟨(R u53 Z1032 53),Z3388,Z6885,(R u53 Z1032 53)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R (R Z4733 u12 12) u20 20) u76 76) u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2125 121),(R (R Z6024 u68 68) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u124 (R u112 Z2274 112) 124),Z6144,(R u65 Z22 65)⟩,⟨Z654,(R u121 Z2961 121),(R Z6488 u116 116),Z654⟩,⟨(R u7 Z1135 7),Z3548,Z7061,(R u7 Z1135 7)⟩,⟨(R u65 Z1694 65),(R (R Z4791 u12 12) u76 76),(R u65 Z1694 65),(R u65 Z1694 65)⟩⟩,⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R u112 (R u104 Z2491 104) 112),(R Z6236 u80 80),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨(R (R (R (R Z783 u12 12) u15 15) u32 32) u48 48),(R (R u124 (R Z3120 u122 122) 124) u128 128),Z6600,(R (R (R (R Z783 u12 12) u15 15) u32 32) u48 48)⟩,⟨(R u121 Z1268 121),Z3713,(R (R Z7477 u80 80) u116 116),(R u121 Z1268 121)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R Z4913 u20 20) u84 84),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩⟩,⟨⟨(R u7 Z342 7),Z2623,(R Z6316 u80 80),(R u7 Z342 7)⟩,⟨(R (R Z938 u3 3) u20 20),Z3352,(R Z6735 u68 68),(R (R Z938 u3 3) u20 20)⟩,⟨Z1358,Z3806,Z1358,Z1358⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5956 u68 68),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩⟩,⟨⟨(R u79 Z531 79),(R u126 (R u120 Z2813 120) 126),Z6408,(R u79 Z531 79)⟩,⟨(R (R Z1074 u69 69) u117 117),Z3428,Z6889,(R (R Z1074 u69 69) u117 117)⟩,⟨(R Z1497 u94 94),(R (R Z4745 u12 12) u76 76),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2177,(R Z6044 u80 80),Z2177,Z2177⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z2318 u46 46) u61 61),(R Z6176 u80 80),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z701 u80 80) u94 94),(R u63 (R u57 Z3030 57) 63),Z6512,(R (R Z701 u80 80) u94 94)⟩,⟨(R u7 Z1143 7),Z3589,(R Z7135 u116 116),(R u7 Z1143 7)⟩,⟨Z1712,(R (R Z4805 u12 12) u76 76),Z1712,Z1712⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R u57 (R u53 Z2518 53) 57),Z6252,(R (R Z294 u69 69) u72 72)⟩,⟨(R u1 Z823 1),(R u126 Z3197 126),Z6652,(R u1 Z823 1)⟩,⟨(R u121 Z1279 121),Z3737,(R Z7821 u116 116),(R u121 Z1279 121)⟩,⟨(R u36 Z1827 36),(R (R Z5065 u20 20) u84 84),(R u36 Z1827 36),(R u36 Z1827 36)⟩⟩,⟨⟨(R u1 Z398 1),Z2651,(R Z6348 u80 80),(R u1 Z398 1)⟩,⟨(R Z943 u3 3),Z3372,(R Z6758 u68 68),(R Z943 u3 3)⟩,⟨Z1372,Z3837,Z1372,Z1372⟩,⟨(R u7 Z1993 7),(R Z5976 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩⟩,⟨⟨Z606,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z6428,Z606⟩,⟨Z1079,Z3470,Z6894,Z1079⟩,⟨(R u63 Z1566 63),(R (R (R (R Z4753 u12 12) u20 20) u76 76) u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2196,Z6060,Z2196,Z2196⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u126 (R u112 Z2377 112) 126),Z6192,(R u1 Z38 1)⟩,⟨(R u79 (R u71 Z745 71) 79),(R u124 (R u121 Z3047 121) 124),Z6548,(R u79 (R u71 Z745 71) 79)⟩,⟨(R u7 Z1149 7),Z3642,Z7155,(R u7 Z1149 7)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z4860 u12 12) u76 76),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩⟩,⟨⟨(R u7 Z305 7),Z2560,Z6268,(R u7 Z305 7)⟩,⟨(R u65 Z851 65),(R u63 Z3231 63),Z6708,(R u65 Z851 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z3775,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u36 Z1838 36),(R (R Z5110 u20 20) u84 84),(R u36 Z1838 36),(R u36 Z1838 36)⟩⟩,⟨⟨(R Z487 u76 76),(R Z2660 u116 116),Z6364,(R Z487 u76 76)⟩,⟨(R (R Z969 u67 67) u87 87),Z3382,(R (R Z6867 u68 68) u116 116),(R (R Z969 u67 67) u87 87)⟩,⟨Z1394,Z3866,Z1394,Z1394⟩,⟨Z2083,(R Z6004 u68 68),Z2083,Z2083⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R (R (R u57 Z2948 57) u58 58) u61 61),Z6448,(R (R Z621 u5 5) u15 15)⟩,⟨Z1105,Z3498,(R Z6899 u116 116),Z1105⟩,⟨(R u96 Z1637 96),(R (R (R (R Z4762 u12 12) u20 20) u76 76) u84 84),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2217,Z6080,Z2217,Z2217⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2242,Z6120,(R u1 Z15 1)⟩,⟨(R Z650 u69 69),(R u121 Z2958 121),Z6468,(R Z650 u69 69)⟩,⟨(R Z1127 u94 94),Z3521,Z6955,(R Z1127 u94 94)⟩,⟨(R u1 Z1672 1),(R (R Z4778 u12 12) u76 76),(R u1 Z1672 1),(R u1 Z1672 1)⟩⟩,⟨⟨(R u65 Z69 65),(R u63 Z2413 63),Z6224,(R u65 Z69 65)⟩,⟨(R (R u79 Z754 79) u80 80),(R u124 Z3107 124),Z6580,(R (R u79 Z754 79) u80 80)⟩,⟨Z1235,Z3707,(R Z7281 u116 116),Z1235⟩,⟨(R u36 Z1773 36),(R (R Z4878 u12 12) u76 76),(R u36 Z1773 36),(R u36 Z1773 36)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z2608 u116 116) u122 122),(R Z6304 u80 80),(R u7 Z336 7)⟩,⟨(R Z911 u84 84),Z3323,(R Z6731 u68 68),(R Z911 u84 84)⟩,⟨(R (R Z1337 u94 94) u122 122),Z3784,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),Z5277,(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R u53 Z2741 53) u54 54) u61 61),Z6392,(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R Z1044 u5 5),Z3422,(R Z6886 u80 80),(R Z1044 u5 5)⟩,⟨Z1485,(R (R Z4741 u12 12) u76 76),Z1485,Z1485⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6028 u68 68),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 (R u112 Z2280 112) 124),Z6148,(R u65 Z31 65)⟩,⟨Z657,(R (R u121 Z2964 121) u122 122),Z6492,Z657⟩,⟨(R u7 Z1137 7),Z3563,(R Z7075 u80 80),(R u7 Z1137 7)⟩,⟨(R u65 Z1695 65),(R (R Z4794 u12 12) u76 76),(R u65 Z1695 65),(R u65 Z1695 65)⟩⟩,⟨⟨Z247,(R (R u112 (R Z2503 u80 80) 112) u128 128),Z6240,Z247⟩,⟨Z811,(R (R u124 (R (R Z3123 u116 116) u122 122) 124) u128 128),Z6620,Z811⟩,⟨(R u121 Z1274 121),Z3715,(R Z7616 u116 116),(R u121 Z1274 121)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z4929,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩⟩,⟨⟨Z387,Z2632,(R Z6324 u80 80),Z387⟩,⟨(R (R Z940 u3 3) u20 20),Z3353,(R Z6741 u68 68),(R (R Z940 u3 3) u20 20)⟩,⟨Z1368,Z3823,Z1368,Z1368⟩,⟨(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54),(R Z5964 u68 68),(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54),(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R u63 (R u53 Z2836 53) 63),Z6416,(R (R Z543 u67 67) u76 76)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z3441,Z6890,(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R Z1498 u94 94),(R (R Z4746 u12 12) u76 76),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2183 u122 122),Z6048,(R Z2183 u122 122),(R Z2183 u122 122)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z2320 u46 46) u61 61),Z6180,Z35⟩,⟨(R (R Z702 u80 80) u94 94),(R u57 Z3032 57),Z6524,(R (R Z702 u80 80) u94 94)⟩,⟨(R u7 Z1145 7),Z3609,Z7138,(R u7 Z1145 7)⟩,⟨(R u38 (R u36 Z1723 36) 38),(R (R Z4807 u12 12) u76 76),(R u38 (R u36 Z1723 36) 38),(R u38 (R u36 Z1723 36) 38)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R u121 Z2535 121),Z6256,(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u65 Z840 65),(R u126 Z3198 126),Z6664,(R u65 Z840 65)⟩,⟨(R u121 Z1280 121),Z3738,(R Z7828 u116 116),(R u121 Z1280 121)⟩,⟨(R u36 Z1828 36),(R (R Z5078 u20 20) u84 84),(R u36 Z1828 36),(R u36 Z1828 36)⟩⟩,⟨⟨(R u65 Z418 65),Z2655,Z6352,(R u65 Z418 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z3373,(R (R Z6762 u68 68) u116 116),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1381,Z3840,Z1381,Z1381⟩,⟨(R u7 Z1995 7),(R Z5980 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩⟩,⟨⟨Z609,(R u120 (R u104 Z2914 104) 120),Z6436,Z609⟩,⟨Z1082,Z3471,Z6895,Z1082⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R (R (R Z4754 u12 12) u20 20) u76 76) u84 84),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2198,Z6064,Z2198,Z2198⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u126 (R u112 Z2386 112) 126),Z6200,(R u1 Z39 1)⟩,⟨(R u79 (R u71 Z746 71) 79),(R u124 (R u121 Z3048 121) 124),Z6560,(R u79 (R u71 Z746 71) 79)⟩,⟨Z1182,Z3645,(R Z7156 u116 116),Z1182⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z4862 u12 12) u76 76),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩⟩,⟨⟨(R u7 Z306 7),Z2564,Z6272,(R u7 Z306 7)⟩,⟨(R u65 Z853 65),Z3318,(R Z6712 u116 116),(R u65 Z853 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z3778,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R u36 Z1839 36) u40 40),(R (R Z5148 u20 20) u84 84),(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩⟩,⟨⟨(R Z489 u76 76),(R Z2663 u116 116),Z6368,(R Z489 u76 76)⟩,⟨Z1023,Z3384,(R (R Z6872 u68 68) u116 116),Z1023⟩,⟨(R u124 (R u96 Z1427 96) 124),Z3868,(R u124 (R u96 Z1427 96) 124),(R u124 (R u96 Z1427 96) 124)⟩,⟨(R u57 Z2086 57),(R Z6008 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩⟩,⟨⟨(R (R Z623 u5 5) u15 15),(R u121 Z2954 121),Z6452,(R (R Z623 u5 5) u15 15)⟩,⟨Z1108,Z3501,Z6900,Z1108⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R (R (R Z4763 u12 12) u20 20) u76 76) u84 84),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨Z2220,Z6092,Z2220,Z2220⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R u36 Z2244 36),Z6124,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z652,(R u121 Z2959 121),Z6472,Z652⟩,⟨(R Z1128 u94 94),Z3545,Z7046,(R Z1128 u94 94)⟩,⟨(R u65 Z1689 65),(R (R Z4779 u12 12) u76 76),(R u65 Z1689 65),(R u65 Z1689 65)⟩⟩,⟨⟨(R u65 Z70 65),(R u112 (R u104 Z2482 104) 112),(R Z6228 u116 116),(R u65 Z70 65)⟩,⟨(R (R (R Z779 u12 12) u15 15) u32 32),(R (R u124 (R (R Z3118 u116 116) u122 122) 124) u128 128),Z6588,(R (R (R Z779 u12 12) u15 15) u32 32)⟩,⟨(R u57 Z1239 57),Z3708,(R Z7300 u80 80),(R u57 Z1239 57)⟩,⟨(R Z1791 u3 3),(R (R Z4905 u20 20) u84 84),(R Z1791 u3 3),(R Z1791 u3 3)⟩⟩,⟨⟨(R u7 Z339 7),Z2613,(R Z6308 u80 80),(R u7 Z339 7)⟩,⟨(R Z914 u84 84),Z3326,(R Z6732 u68 68),(R Z914 u84 84)⟩,⟨Z1341,Z3787,Z1341,Z1341⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),Z5561,(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R u53 Z2744 53) u54 54) u61 61),Z6400,(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z3425,Z6887,(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R Z1495 u94 94),(R (R Z4742 u12 12) u76 76),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6032,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2310,Z6168,(R u65 Z32 65)⟩,⟨Z663,Z3018,Z6500,Z663⟩,⟨(R u7 Z1139 7),Z3568,Z7100,(R u7 Z1139 7)⟩,⟨(R u65 Z1698 65),(R (R Z4803 u12 12) u76 76),(R u65 Z1698 65),(R u65 Z1698 65)⟩⟩,⟨⟨(R u38 Z267 38),(R u57 Z2509 57),Z6244,(R u38 Z267 38)⟩,⟨(R u1 Z814 1),(R u126 (R u121 Z3156 121) 126),Z6632,(R u1 Z814 1)⟩,⟨(R u121 Z1276 121),Z3716,(R Z7752 u116 116),(R u121 Z1276 121)⟩,⟨(R (R Z1817 u67 67) u103 103),Z4958,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩⟩,⟨⟨(R u1 Z389 1),Z2634,(R Z6328 u80 80),(R u1 Z389 1)⟩,⟨(R (R Z941 u3 3) u20 20),Z3355,(R Z6742 u68 68),(R (R Z941 u3 3) u20 20)⟩,⟨Z1369,Z3830,Z1369,Z1369⟩,⟨(R u7 Z1990 7),(R Z5968 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩⟩,⟨⟨Z599,(R u63 (R u53 Z2839 53) 63),Z6420,Z599⟩,⟨Z1076,Z3443,Z6892,Z1076⟩,⟨Z1553,(R (R (R (R Z4751 u12 12) u20 20) u76 76) u84 84),Z1553,Z1553⟩,⟨(R Z2185 u122 122),Z6052,(R Z2185 u122 122),(R Z2185 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2332,Z6184,(R u1 Z36 1)⟩,⟨(R (R Z704 u80 80) u94 94),(R u57 Z3034 57),(R Z6528 u116 116),(R (R Z704 u80 80) u94 94)⟩,⟨(R u7 Z1146 7),Z3610,Z7152,(R u7 Z1146 7)⟩,⟨(R u38 (R u36 Z1724 36) 38),(R (R Z4808 u12 12) u76 76),(R u38 (R u36 Z1724 36) 38),(R u38 (R u36 Z1724 36) 38)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R u121 Z2547 121),Z6260,(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u65 Z843 65),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z6672,(R u65 Z843 65)⟩,⟨Z1282,Z3756,(R Z7830 u116 116),Z1282⟩,⟨(R u36 Z1833 36),(R (R Z5080 u20 20) u84 84),(R u36 Z1833 36),(R u36 Z1833 36)⟩⟩,⟨⟨Z440,Z2658,Z6356,Z440⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z3375,(R (R Z6764 u68 68) u80 80),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1389,Z3854,Z1389,Z1389⟩,⟨(R u7 Z1996 7),(R Z5984 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩⟩,⟨⟨Z618,(R u120 (R u104 Z2920 104) 120),Z6440,Z618⟩,⟨Z1088,Z3472,Z6897,Z1088⟩,⟨(R u96 Z1580 96),(R (R (R (R Z4758 u12 12) u20 20) u76 76) u84 84),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2207,Z6068,Z2207,Z2207⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u126 (R u112 Z2390 112) 126),Z6204,(R u65 Z66 65)⟩,⟨(R u79 (R u71 Z748 71) 79),(R u121 Z3058 121),Z6568,(R u79 (R u71 Z748 71) 79)⟩,⟨(R (R Z1203 u20 20) u32 32),Z3647,(R Z7161 u116 116),(R (R Z1203 u20 20) u32 32)⟩,⟨Z1765,(R (R Z4863 u12 12) u76 76),Z1765,Z1765⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z2581 u54 54) u58 58),Z6292,(R u7 Z316 7)⟩,⟨Z864,Z3319,(R Z6713 u68 68),Z864⟩,⟨(R (R Z1313 u30 30) u58 58),Z3780,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u53 (R u38 Z1874 38) 53),(R (R Z5149 u20 20) u84 84),(R u53 (R u38 Z1874 38) 53),(R u53 (R u38 Z1874 38) 53)⟩⟩,⟨⟨(R Z490 u76 76),(R u36 Z2669 36),Z6372,(R Z490 u76 76)⟩,⟨Z1025,Z3385,(R (R Z6881 u68 68) u116 116),Z1025⟩,⟨(R u124 (R u96 Z1433 96) 124),Z3875,(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨(R u57 Z2089 57),(R Z6016 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R u121 Z2955 121),Z6456,(R (R Z625 u5 5) u15 15)⟩,⟨Z1114,Z3503,Z6925,Z1114⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R Z4774 u12 12) u76 76),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨Z2226,Z6100,Z2226,Z2226⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11778 ok11778)
