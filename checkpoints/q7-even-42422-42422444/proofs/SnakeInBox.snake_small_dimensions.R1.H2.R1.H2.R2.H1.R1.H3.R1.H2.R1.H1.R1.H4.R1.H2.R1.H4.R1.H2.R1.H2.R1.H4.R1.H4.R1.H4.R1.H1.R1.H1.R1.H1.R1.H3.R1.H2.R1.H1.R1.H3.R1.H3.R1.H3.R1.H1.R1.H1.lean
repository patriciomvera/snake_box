import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s41222 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126452897726504) (lf 90117) (lf 90117)) (node (lf 30239321546787) (lf 102266795671606) (lf 30239321546787) (lf 30239321546787)) (node (lf 1777861) (lf 1130494775867523092) (lf 1777861) (lf 1777861)) (node (lf 202317723467824) (lf 7305577262904345001996) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1155211) (lf 126453166162010) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 126458870415456) (lf 3288719399) (lf 3288719399)) (node (lf 5704933395) (lf 134703462531104) (lf 5704933395) (lf 5704933395)) (node (lf 3252619) (lf 828747003763834900) (lf 3252619) (lf 3252619))) (node (node (lf 10403111059) (lf 1008923970718318616) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841255) (lf 8265105220901695832128) (lf 105015642841255) (lf 105015642841255)) (node (lf 12691792317210438565912) (lf 1103490772168654896) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3178801) (lf 7453367393773962166294) (lf 3178801) (lf 3178801))) (node (node (lf 18143888236565) (lf 1080949679992946716) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362477601) (lf 1130484879457419272) (lf 4362477601) (lf 4362477601)) (node (lf 15369789603) (lf 7969660047360073564168) (lf 15369789603) (lf 15369789603)) (node (lf 3359083) (lf 8191237164420267802660) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1204359) (lf 14362402902) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 12482986042) (lf 22542605918217) (lf 22542605918217)) (node (lf 927853687049044106) (lf 134700240994326) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056419) (lf 7231817308207136849932) (lf 2056419) (lf 2056419))) (node (node (lf 6346382602072256233604) (lf 954848888546885656) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 7896044233139708969014) (lf 1450033) (lf 1450033)) (node (lf 119311307530389) (lf 1130507971080994852) (lf 119311307530389) (lf 119311307530389)) (node (lf 3260685) (lf 6272631656766815633428) (lf 3260685) (lf 3260685))) (node (node (lf 116558232961156) (lf 1008892084880736284) (lf 116558232961156) (lf 116558232961156)) (node (lf 136352328261814) (lf 1008918473831350348) (lf 136352328261814) (lf 136352328261814)) (node (lf 1558297154224275530) (lf 16443179088) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227973) (lf 7453223280784909303834) (lf 3227973) (lf 3227973))) (node (node (lf 990878240020267148) (lf 868392) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235326147) (lf 138001058430984) (lf 15235326147) (lf 15235326147)) (node (lf 7986798663) (lf 101164196823048) (lf 7986798663) (lf 7986798663)) (node (lf 3506547) (lf 8191237165519779430438) (lf 3506547) (lf 3506547)))) (node (node (node (lf 2483134469) (lf 16107044875) (lf 2483134469) (lf 2483134469)) (node (lf 6862972516324592599178) (lf 136352327729216) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886822541) (lf 134700241387542) (lf 130305886822541) (lf 130305886822541)) (node (lf 974935) (lf 7231862344203410636812) (lf 974935) (lf 974935))) (node (node (lf 1695883) (lf 1008900880973791256) (lf 1695883) (lf 1695883)) (node (lf 132504104607917) (lf 9150503894947532996662) (lf 132504104607917) (lf 132504104607917)) (node (lf 103367511432038939215151126) (lf 138001058676774) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3277079) (lf 8191102047635353419796) (lf 3277079) (lf 3277079))) (node (node (lf 963857191810515078) (lf 123155772080156) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 483373) (lf 117654858448982) (lf 483373) (lf 483373)) (node (lf 6376087639) (lf 138001863278660) (lf 6376087639) (lf 6376087639)) (node (lf 3178833) (lf 882796790993436704) (lf 3178833) (lf 3178833))) (node (node (lf 10625756950164750401552) (lf 7114276904) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14295802051) (lf 1130488178260787212) (lf 14295802051) (lf 14295802051)) (node (lf 2040037) (lf 7969741112153366380552) (lf 2040037) (lf 2040037)) (node (lf 3506559) (lf 972888582535184458) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1122439) (lf 1026932871938015243) (lf 1122439) (lf 1122439)) (node (lf 97318390292621) (lf 131955623329876) (lf 97318390292621) (lf 97318390292621)) (node (lf 647239) (lf 137999044706330) (lf 647239) (lf 647239)) (node (lf 16711884985) (lf 101164465651724) (lf 16711884985) (lf 16711884985))) (node (node (lf 3288604689) (lf 16107044888) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 918836585679126586) (lf 12550824099) (lf 12550824099)) (node (lf 8191327264458147414166) (lf 1130500274902138922) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195173) (lf 828752501456273430) (lf 3195173) (lf 3195173))) (node (node (lf 32437539397651) (lf 8265006121918684200988) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115691405487) (lf 1080987063388209242) (lf 106115691405487) (lf 106115691405487)) (node (lf 1585320401457315872) (lf 6051162634893771505672) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277145) (lf 972885277557686304) (lf 3277145) (lf 3277145))) (node (node (lf 15235113123) (lf 126455380754476) (lf 15235113123) (lf 15235113123)) (node (lf 1468229558850871362) (lf 1103490769752735756) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 7584178223) (lf 8191246156226359771144) (lf 7584178223) (lf 7584178223)) (lf 9329000472)))) (node (node (node (node (lf 155659) (lf 11543830572) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 117659958689846) (lf 56628540203047) (lf 56628540203047)) (node (lf 118760544960648) (lf 134702523645972) (lf 118760544960648) (lf 118760544960648)) (node (lf 974931) (lf 8191020978444014092300) (lf 974931) (lf 974931))) (node (node (lf 1155085) (lf 1035951068658057312) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 126459138850916) (lf 4228243499) (lf 4228243499)) (node (lf 6107586579) (lf 16844980256) (lf 6107586579) (lf 6107586579)) (node (lf 3482023) (lf 693635711844433940) (lf 3482023) (lf 3482023))) (node (node (lf 14161240211) (lf 123151745499160) (lf 14161240211) (lf 14161240211)) (node (lf 135801968320663) (lf 1080969471202115648) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509781) (lf 134701986218032) (lf 123709622509781) (lf 123709622509781)) (node (lf 3309875) (lf 909809593470238742) (lf 3309875) (lf 3309875))) (node (node (lf 1946378261) (lf 1035922479140667432) (lf 1946378261) (lf 1946378261)) (node (lf 106115624272048) (lf 1130488177992351752) (lf 106115624272048) (lf 106115624272048)) (node (lf 1876069) (lf 6124994647185017716744) (lf 1876069) (lf 1876069)) (node (lf 3506539) (lf 828759099599880230) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1335435) (lf 737291) (lf 1335435) (lf 1335435)) (node (lf 1333088032240467976) (lf 12483117114) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1679437) (lf 1103473178237517846) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 7969687071156861091852) (lf 1859763) (lf 1859763))) (node (node (lf 7527046286980775231620) (lf 1116978477548142616) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737416605737) (lf 837769593363054646) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834406084) (lf 1103492970386636836) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211535) (lf 7305649324896429572116) (lf 3211535) (lf 3211535))) (node (node (lf 47830433718291) (lf 7527046286976412385308) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228341787) (lf 9150666036628746534988) (lf 4228341787) (lf 4228341787)) (node (lf 12765570287405265141786) (lf 134705074077790) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227975) (lf 7231871359099246788634) (lf 3227975) (lf 3227975))) (node (node (lf 14966579355) (lf 1008906378532012072) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 1130511267736879112) (lf 14161633475) (lf 14161633475)) (node (lf 16577781959) (lf 74772159660040) (lf 16577781959) (lf 16577781959)) (node (lf 3424633) (lf 999890383050244134) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630814725) (lf 963870384875814966) (lf 4630814725) (lf 4630814725)) (node (lf 837765199679471754) (lf 123158993305676) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1062970472097464460) (lf 1130525562327777302) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16712130775) (lf 8191093036038052151308) (lf 16712130775) (lf 16712130775))) (node (node (lf 1433759) (lf 1116987273641295896) (lf 1433759) (lf 1433759)) (node (lf 1080969475564880044) (lf 100062672404534) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 122610110881991) (lf 1130511269750145062) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162395) (lf 909808493958610964) (lf 3162395) (lf 3162395))) (node (node (lf 18143619768341) (lf 131951865233436) (lf 18143619768341) (lf 18143619768341)) (node (lf 368669) (lf 8486511197877514797142) (lf 368669) (lf 368669)) (node (lf 123160269340878) (lf 138001997496390) (lf 123160269340878) (lf 123160269340878)) (node (lf 3342673) (lf 999890383049900064) (lf 3342673) (lf 3342673))) (node (node (lf 2617548835) (lf 126450951569448) (lf 2617548835) (lf 2617548835)) (node (lf 14295867589) (lf 1130493675819008012) (lf 14295867589) (lf 14295867589)) (node (lf 7181262891) (lf 7305703361494888349704) (lf 7181262891) (lf 7181262891)) (node (lf 1105944) (lf 8191327254005001420868) (lf 1105944) (lf 1105944)))) (node (node (node (lf 1122313) (lf 1026937272333533268) (lf 1122313) (lf 1122313)) (node (lf 130303739125901) (lf 125358687682646) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972615) (lf 137999715434528) (lf 14966972615) (lf 14966972615)) (node (lf 2056413) (lf 8191264172823892541452) (lf 2056413) (lf 2056413))) (node (node (lf 11879456909) (lf 105560230330392) (lf 11879456909) (lf 11879456909)) (node (lf 34638307680279) (lf 1035930175722438714) (lf 34638307680279) (lf 34638307680279)) (node (lf 9076798001593970114710) (lf 1130511270018580522) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260711) (lf 7231871356900223533078) (lf 3260711) (lf 3260711))) (node (node (lf 10404224881745549475850) (lf 8486421093999130017820) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 105015911309487) (lf 131948912394330) (lf 105015911309487) (lf 105015911309487)) (node (lf 123709958095064) (lf 630578719991365640) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473755) (lf 999910174259494944) (lf 3473755) (lf 3473755))) (node (node (lf 55528357437477) (lf 7084387488397454164012) (lf 55528357437477) (lf 55528357437477)) (node (lf 14430036163) (lf 134699570298892) (lf 14430036163) (lf 14430036163)) (node (lf 925775) (lf 999873890375827464) (lf 925775) (lf 925775)) (lf 10469212171)))) (node (node (node (node (lf 548883) (lf 12483354682) (lf 548883) (lf 548883)) (node (lf 10847144912193109418018) (lf 126456051843126) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 58829979639883) (lf 1130511268542185492) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056437) (lf 7453160222693544607756) (lf 2056437) (lf 2056437))) (node (node (lf 81000834017446539126980612) (lf 131948912394251) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 516143) (lf 15435907174) (lf 516143) (lf 516143)) (node (lf 14430134467) (lf 1103473179177041956) (lf 14430134467) (lf 14430134467)) (node (lf 3211529) (lf 101165002129428) (lf 3211529) (lf 3211529))) (node (node (lf 10182728842672787832836) (lf 1117015860944044056) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076626847213796245654) (lf 1035933474525855808) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136904298930391) (lf 1130525564072607792) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244351) (lf 747682203089240090) (lf 3244351) (lf 3244351))) (node (node (lf 2214830093) (lf 12885426216) (lf 2214830093) (lf 2214830093)) (node (lf 1597507) (lf 1130493675550572552) (lf 1597507) (lf 1597507)) (node (lf 195719848296484) (lf 7969669054559328321544) (lf 195719848296484) (lf 195719848296484)) (node (lf 3309935) (lf 882806693175001126) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1597603) (lf 15301927012) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 116561118134336) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388872717) (lf 134702523662358) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007269) (lf 101164465258508) (lf 2007269) (lf 2007269))) (node (node (lf 1216014783430656010) (lf 123151745089560) (lf 1216014783430656010) (lf 1216014783430656010)) (node (lf 91880723694654925561987088) (lf 864791190053584950) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9003002018649834291348) (lf 1103500666968145956) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326223) (lf 8191093040436098662420) (lf 3326223) (lf 3326223))) (node (node (lf 10256777044238889312274) (lf 8412490002516081475612) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 105015911276699) (lf 1117009263874228308) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832804045) (lf 1130514569895690302) (lf 14832804045) (lf 14832804045)) (node (lf 3162443) (lf 101166075904032) (lf 3162443) (lf 3162443))) (node (node (lf 999903581552459926) (lf 1080966172666970152) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 55530505150531) (lf 134699301863432) (lf 55530505150531) (lf 55530505150531)) (node (lf 16175128805) (lf 7231862342004387381256) (lf 16175128805) (lf 16175128805)) (node (lf 3539321) (lf 8191246178216592326704) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221568645) (lf 1035930177937129530) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 131955086458956) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 1130496975293464602) (lf 5436465227) (lf 5436465227)) (node (lf 16577650871) (lf 7010528436916257636364) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187857) (lf 13690830872) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 1035927976967716918) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 1130514568285077542) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293467) (lf 738672804677025814) (lf 3293467) (lf 3293467))) (node (node (lf 48930482233367) (lf 7896026204447548293148) (lf 48930482233367) (lf 48930482233367)) (node (lf 4362592315) (lf 1026938369899003990) (lf 4362592315) (lf 4362592315)) (node (lf 1008928926440472734) (lf 1130522267282505802) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3473749) (lf 107764488110112) (lf 3473749) (lf 3473749))) (node (node (lf 11208532131) (lf 102266124582956) (lf 11208532131) (lf 11208532131)) (node (lf 14295801989) (lf 1130496974353940492) (lf 14295801989) (lf 14295801989)) (node (lf 16175177901) (lf 972878683709308936) (lf 16175177901) (lf 16175177901)) (node (lf 112159246352408) (lf 999910174259544138) (lf 112159246352408) (lf 112159246352408)))) (node (node (node (lf 1188972292932182020) (lf 117656804606038) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 130303739076749) (lf 136353804124246) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396644407632502292496) (lf 134701985955872) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 137455329968348) (lf 6124994653782087483412) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1812111379) (lf 112157300195352) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578646) (lf 1035930175990972474) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106603545) (lf 1130522265135022122) (lf 48934106603545) (lf 48934106603545)) (node (lf 3457321) (lf 8191102048734865047574) (lf 3457321) (lf 3457321))) (node (node (lf 102815008792731) (lf 1035913683048022044) (lf 102815008792731) (lf 102815008792731)) (node (lf 864796144299327646) (lf 9150666049822886068324) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1859683) (lf 5682263782215928414216) (lf 1859683) (lf 1859683)) (node (lf 3440993) (lf 7969741127546529169444) (lf 3440993) (lf 3440993))) (node (node (lf 125905692565637) (lf 8265105209906579554348) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503909063) (lf 1103464382010146836) (lf 15503909063) (lf 15503909063)) (node (lf 7181492271) (lf 666609712812425228) (lf 7181492271) (lf 7181492271)) (lf 1105960)))) (node (node (node (node (lf 1138821) (lf 12885426187) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 105565599039546) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385855918090) (lf 137998642053140) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056439) (lf 6051225687487578062860) (lf 2056439) (lf 2056439))) (node (node (lf 95118293049477) (lf 774704900767711256) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745452199) (lf 16643981418) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 1130500274499485732) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326217) (lf 81369229426708) (lf 3326217) (lf 3326217))) (node (node (lf 117108525670533) (lf 1117024657037197336) (lf 117108525670533) (lf 117108525670533)) (node (lf 12886417590) (lf 963882476483821644) (lf 12886417590) (lf 12886417590)) (node (lf 16711885013) (lf 134703463465030) (lf 16711885013) (lf 16711885013)) (node (lf 3522881) (lf 891797393312579610) (lf 3522881) (lf 3522881))) (node (node (lf 121506572181645) (lf 737320) (lf 121506572181645) (lf 121506572181645)) (node (lf 6644359235) (lf 1130496974085505032) (lf 6644359235) (lf 6644359235)) (node (lf 15369543845) (lf 7231817306008113594376) (lf 15369543845) (lf 15369543845)) (node (lf 3482023) (lf 972878685722574886) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 1106026) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 125357211287616) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713566560397) (lf 1103489670912180246) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 909804095509102604) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433745) (lf 837764092583575576) (lf 1433745) (lf 1433745)) (node (lf 106114751783085) (lf 8855301946572114755638) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106488855) (lf 1130496976098770982) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277077) (lf 7231871355800711905300) (lf 3277077) (lf 3277077))) (node (node (lf 118208171532435) (lf 112160655638556) (lf 118208171532435) (lf 118208171532435)) (node (lf 1126004372998078618) (lf 1117009263874359380) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690034775) (lf 1103490773510832196) (lf 53332690034775) (lf 53332690034775)) (node (lf 3342667) (lf 90165322481696) (lf 3342667) (lf 3342667))) (node (node (lf 53330676293661) (lf 105560230330408) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042021381) (lf 1130525561388253192) (lf 55531042021381) (lf 55531042021381)) (node (lf 1974503) (lf 828753600028393480) (lf 1974503) (lf 1974503)) (node (lf 3359103) (lf 107764488208452) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11074183301) (lf 954875280248963148) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 123159530176596) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 1130507970409906202) (lf 5302214727) (lf 5302214727)) (node (lf 25233924214) (lf 792710505600253964) (lf 25233924214) (lf 25233924214))) (node (node (lf 5435957261) (lf 15033171992) (lf 5435957261) (lf 5435957261)) (node (lf 11289668611578869858322) (lf 864793390150582330) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 135804653068487) (lf 1130522264866586662) (lf 135804653068487) (lf 135804653068487)) (node (lf 3244321) (lf 972859988789952534) (lf 3244321) (lf 3244321))) (node (node (lf 48929945329673) (lf 7527109337371195686940) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228341815) (lf 9150666042126304673878) (lf 4228341815) (lf 4228341815)) (node (lf 53332690018337) (lf 1130525566756962392) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490135) (lf 118759604551712) (lf 3490135) (lf 3490135))) (node (node (lf 11476983971) (lf 117659287601196) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172895966150788) (lf 138001058463756) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1080994217999302828) (lf 7453367386077380771848) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 125353386082328))) (node (node (node (lf 106507) (lf 117654858416139) (lf 106507) (lf 106507)) (node (lf 1062944631225090188) (lf 868442) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396716473473078755344) (lf 134702925594656) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 3187075) (lf 8191029990041315360788) (lf 3187075) (lf 3187075))) (node (node (lf 10134659219) (lf 1008922871206674456) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 8265060184905422045248) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769429) (lf 1103486374122078256) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260715) (lf 882806692101259286) (lf 3260715) (lf 3260715))) (node (node (lf 837756402579759242) (lf 9150593952646429409308) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1581121) (lf 1117024657037197418) (lf 1581121) (lf 1581121)) (node (lf 6778806307) (lf 6272559592575707807752) (lf 6778806307) (lf 6778806307)) (node (lf 3391845) (lf 8191147092427720228900) (lf 3391845) (lf 3391845))) (node (node (lf 125355399856260) (lf 9150593961442522431532) (lf 125355399856260) (lf 125355399856260)) (node (lf 13356277897) (lf 137998641659924) (lf 13356277897) (lf 13356277897)) (node (lf 843823) (lf 6493920523659648335884) (lf 843823) (lf 843823)) (lf 116557292929064))))) (node (node (node (node (node (lf 155653) (lf 126450682626059) (lf 155653) (lf 155653)) (node (lf 30239724216359) (lf 105565330604086) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564237449) (lf 1130496974890811412) (lf 14564237449) (lf 14564237449)) (node (lf 16175177905) (lf 7453151215494289850380) (lf 16175177905) (lf 16175177905))) (node (node (lf 1269899) (lf 7114276875) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 15033253984) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 138001997414432) (lf 6107619411) (lf 6107619411)) (node (lf 3260675) (lf 7010456383720266088468) (lf 3260675) (lf 3260675))) (node (node (lf 12013723795) (lf 1026938369496236056) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 1008911876090445888) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691900403601495457816) (lf 1130512369932877872) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3244337) (lf 882787995705966614) (lf 3244337) (lf 3244337))) (node (node (lf 18143888236557) (lf 1116978477548781596) (lf 18143888236557) (lf 18143888236557)) (node (lf 1441187619047604256) (lf 1103464381204840456) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007363) (lf 8191020976244990836744) (lf 15504007363) (lf 15504007363)) (node (lf 3391851) (lf 972867685371740196) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335431) (lf 14362001419) (lf 1335431) (lf 1335431)) (node (lf 26940786663433) (lf 123157785346106) (lf 26940786663433) (lf 26940786663433)) (node (lf 113263389532298) (lf 137998775877654) (lf 113263389532298) (lf 113263389532298)) (node (lf 2056403) (lf 7305604284502109274124) (lf 2056403) (lf 2056403))) (node (node (lf 7526974222789667537028) (lf 1008892084880637976) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35737416622121) (lf 837769592289312822) (lf 35737416622121) (lf 35737416622121)) (node (lf 117112149942421) (lf 1130511269615927332) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293453) (lf 6493992585651732906004) (lf 3293453) (lf 3293453))) (node (node (lf 954848892909928580) (lf 85769020833820) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16644571321) (lf 8855446073854818779212) (lf 16644571321) (lf 16644571321)) (node (lf 1558297154224275482) (lf 16845832272) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3342661) (lf 738675006653104154) (lf 3342661) (lf 3342661))) (node (node (lf 120956816359564) (lf 16107044904) (lf 120956816359564) (lf 120956816359564)) (node (lf 13624729795) (lf 1103486371437723656) (lf 13624729795) (lf 13624729795)) (node (lf 6912794663) (lf 882780298318970888) (lf 6912794663) (lf 6912794663)) (node (lf 3252619) (lf 7969885243834116915238) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 16644104312) (lf 4630618117) (lf 4630618117)) (node (lf 783720904639398026) (lf 116561923440716) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1062970472097464516) (lf 137998776270870) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 974903) (lf 7453223273088327909388) (lf 974903) (lf 974903))) (node (node (lf 1302663) (lf 1026915279751708696) (lf 1302663) (lf 1302663)) (node (lf 132503030833297) (lf 8265105215404137693238) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038939215052822) (lf 1103486373450989606) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293463) (lf 972878684514615316) (lf 3293463) (lf 3293463))) (node (node (lf 963870385950048390) (lf 125354795368476) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 483357) (lf 1080981565830021206) (lf 483357) (lf 483357)) (node (lf 6376054863) (lf 1130525565414785092) (lf 6376054863) (lf 6376054863)) (node (lf 3211601) (lf 909818389160312864) (lf 3211601) (lf 3211601))) (node (node (lf 10625756967207516209168) (lf 131948912263208) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15369543875) (lf 134699569905676) (lf 15369543875) (lf 15369543875)) (node (lf 2040049) (lf 8191102041038283653128) (lf 2040049) (lf 2040049)) (node (lf 3539327) (lf 8191246189211708604484) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1237127) (lf 112157300195339) (lf 1237127) (lf 1237127)) (node (lf 130304007577771) (lf 136353669906516) (lf 130304007577771) (lf 130304007577771)) (node (lf 778319) (lf 1130522264061280282) (lf 778319) (lf 778319)) (node (lf 1121531563521802424) (lf 7453340366678639755276) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5436088337) (lf 16643981336) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 963872580879171642) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571222) (lf 134702523826218) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162407) (lf 7969732112650693017622) (lf 3162407) (lf 3162407))) (node (node (lf 50029725442067) (lf 8412580074508629049372) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691405471) (lf 1117015860944044122) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401054597152) (lf 6124949611188743929864) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3359067) (lf 999906875724562464) (lf 3359067) (lf 3359067))) (node (node (lf 8338730055520019054755) (lf 11543593004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1468229559387742274) (lf 1130512367516958732) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 925799) (lf 909801896888844296) (lf 925799) (lf 925799)) (lf 131950455947288)))) (node (node (node (node (lf 286731) (lf 11543085067) (lf 286731) (lf 286731)) (node (lf 10846928735012546469922) (lf 12214550582) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1663051) (lf 138001058529300) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 675616912067182604) (lf 811091) (lf 811091))) (node (node (lf 42334217805837) (lf 123152416636939) (lf 42334217805837) (lf 42334217805837)) (node (lf 385067) (lf 15301689444) (lf 385067) (lf 385067)) (node (lf 14430150867) (lf 134704670638112) (lf 14430150867) (lf 14430150867)) (node (lf 3514795) (lf 7969687075554907602964) (lf 3514795) (lf 3514795))) (node (node (lf 7748434236364146507923) (lf 136347495645208) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 8412724209487914467392) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384981) (lf 138000521101360) (lf 14564384981) (lf 14564384981)) (node (lf 3359031) (lf 972859988790345750) (lf 3359031) (lf 3359031))) (node (node (lf 1946378253) (lf 94565113888808) (lf 1946378253) (lf 1946378253)) (node (lf 12953567416) (lf 134699301470216) (lf 12953567416) (lf 12953567416)) (node (lf 195719848542276) (lf 6493929528659879837704) (lf 195719848542276) (lf 195719848542276)) (node (lf 3539307) (lf 7305703377987562766374) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1597579) (lf 1138778) (lf 1597579) (lf 1597579)) (node (lf 1333091880732508168) (lf 131953878499386) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 44535388921925) (lf 1130494776001740822) (lf 44535388921925) (lf 44535388921925)) (node (lf 1728691) (lf 738667307118886924) (lf 1728691) (lf 1728691))) (node (node (lf 647185) (lf 94560953106456) (lf 647185) (lf 647185)) (node (lf 62125695672361) (lf 9150422830154240180278) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002018649834406036) (lf 1130514568150859812) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244303) (lf 7453223277486374420500) (lf 3244303) (lf 3244303))) (node (node (lf 47832447000599) (lf 7822194192156302082076) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959775259) (lf 8265105231896812109908) (lf 3959775259) (lf 3959775259)) (node (lf 15101305045) (lf 138003608961118) (lf 15101305045) (lf 15101305045)) (node (lf 3260743) (lf 7969741122048971030554) (lf 3260743) (lf 3260743))) (node (node (lf 12819095703) (lf 102260621656104) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 1103490769484300296) (lf 15235375299) (lf 15235375299)) (node (lf 16577781927) (lf 972852292208558088) (lf 16577781927) (lf 16577781927)) (node (lf 3449251) (lf 8191327237512327004198) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 1008906381149601846) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 125358016593996) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 137999044313114) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712130743) (lf 828753600296828940) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695903) (lf 12214255640) (lf 1695903) (lf 1695903)) (node (lf 1080961229026328720) (lf 1080963973643976758) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610110881943) (lf 1103490771497566246) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195163) (lf 972858889278717972) (lf 3195163) (lf 3195163))) (node (node (lf 13745439023113) (lf 136349911810076) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 1008923971389489238) (lf 1564735) (lf 1564735)) (node (lf 1008928926440472734) (lf 1130525565549002822) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3375445) (lf 999892582073188384) (lf 3375445) (lf 3375445))) (node (node (lf 2885984291) (lf 1080990361923141672) (lf 2885984291) (lf 2885984291)) (node (lf 15369609413) (lf 1103473177566429196) (lf 15369609413) (lf 15369609413)) (node (lf 1630361895557480490) (lf 7969786148149640167432) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 1138712) (lf 909835981749305414) (lf 1138712) (lf 1138712)))) (node (node (node (lf 22541666230281) (lf 1035944471588290644) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318390243469) (lf 126458199326806) (lf 97318390243469) (lf 97318390243469)) (node (lf 122059683872966) (lf 134701314785312) (lf 122059683872966) (lf 122059683872966)) (node (lf 2007277) (lf 8191327223218675843084) (lf 2007277) (lf 2007277))) (node (node (lf 11879456905) (lf 1080969471201902616) (lf 11879456905) (lf 11879456905)) (node (lf 34638307581975) (lf 102261695660090) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 1130512369530224682) (lf 1777753) (lf 1777753)) (node (lf 3309863) (lf 7305658333195195957270) (lf 3309863) (lf 3309863))) (node (node (lf 10404368996933625331722) (lf 918820093004709916) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 105015911309471) (lf 136347495776346) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101313244) (lf 7969624018563054534664) (lf 15101313244) (lf 15101313244)) (node (lf 3490139) (lf 999917870841004064) (lf 3490139) (lf 3490139))) (node (node (lf 10773096719422698307588) (lf 837764094731173932) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15503777987) (lf 137998105182220) (lf 15503777987) (lf 15503777987)) (node (lf 925743) (lf 8191327221019652587528) (lf 925743) (lf 925743)) (lf 918820094950866972)))) (node (node (node (node (lf 548899) (lf 12482723851) (lf 548899) (lf 548899)) (node (lf 127005875298467) (lf 12214681654) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979607107) (lf 1130512368053829652) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007267) (lf 675616915288408076) (lf 2007267) (lf 2007267))) (node (node (lf 95118293082253) (lf 136348502524010) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702699) (lf 131956831289446) (lf 11879702699) (lf 11879702699)) (node (lf 14430134419) (lf 1130494776941264932) (lf 14430134419) (lf 14430134419)) (node (lf 3227913) (lf 855765297221861396) (lf 3227913) (lf 3227913))) (node (node (lf 83418980732527781374738436) (lf 1080990361923141656) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651826838) (lf 8855473088855513284672) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885015) (lf 134702926594110) (lf 16711885015) (lf 16711885015)) (node (lf 3277119) (lf 101165404782618) (lf 3277119) (lf 3277119))) (node (node (lf 86322065875085) (lf 13690830888) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294659) (lf 1103473177297993736) (lf 4765294659) (lf 4765294659)) (node (lf 15906676963) (lf 8191029983444245594120) (lf 15906676963) (lf 15906676963)) (node (lf 3342703) (lf 891813892429758502) (lf 3342703) (lf 3342703)))) (node (node (node (lf 7158066364012550996100) (lf 15301640203) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 117660629778496) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495239061920104460) (lf 138001058545686) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2007253) (lf 855760899175350284) (lf 2007253) (lf 2007253))) (node (node (lf 1187979) (lf 7113867288) (lf 1187979) (lf 1187979)) (node (lf 91882494582086001678942224) (lf 8265006136212335362102) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1761367) (lf 1103503965503078436) (lf 1761367) (lf 1761367)) (node (lf 3178773) (lf 6494001592850987663380) (lf 3178773) (lf 3178773))) (node (node (lf 1252047979033067543) (lf 100066027552796) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 105015911211163) (lf 8855446078252865290324) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832803997) (lf 138001460625470) (lf 14832803997) (lf 14832803997)) (node (lf 3195211) (lf 855774093314916384) (lf 3195211) (lf 3195211))) (node (node (lf 35736342732825) (lf 963875879145439272) (lf 35736342732825) (lf 35736342732825)) (node (lf 55531042021443) (lf 137997836746760) (lf 55531042021443) (lf 55531042021443)) (node (lf 16711999717) (lf 7305649318299359805448) (lf 16711999717) (lf 16711999717)) (node (lf 3187075) (lf 999895880608383024) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 1035930178205564986) (lf 10000375941) (lf 10000375941)) (node (lf 3020251173) (lf 136353133035596) (lf 3020251173) (lf 3020251173)) (node (lf 5436465223) (lf 1130500273828397082) (lf 5436465223) (lf 5436465223)) (node (lf 1117028512710705334) (lf 7453250294686092181516) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1140957193) (lf 14227767320) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 8855473083357955145782) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631495) (lf 134701315129382) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326235) (lf 747680004065984534) (lf 3326235) (lf 3326235))) (node (node (lf 48929945346057) (lf 8264961085922410414108) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356211759) (lf 1035945569153761366) (lf 35738356211759) (lf 35738356211759)) (node (lf 122609909481630) (lf 1130525565817438282) (lf 122609909481630) (lf 122609909481630)) (node (lf 3490133) (lf 108863999754272) (lf 3490133) (lf 3490133))) (node (node (lf 11476967587) (lf 105564659515436) (lf 11476967587) (lf 11476967587)) (node (lf 125908377247941) (lf 1103478675124649996) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676941) (lf 999900281473581064) (lf 15906676941) (lf 15906676941)) (node (lf 116557292929048) (lf 8191327257303536304202) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 1188972293469110281) (lf 1008923970718318603) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 792728653582860428) (lf 15033172058) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396716465226540220432) (lf 138000520839200) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 778303) (lf 6493929535256949604372) (lf 778303) (lf 778303))) (node (node (lf 1812127763) (lf 1080976068271767576) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957927) (lf 8855473085556978401338) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769431) (lf 1130525563669954602) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162411) (lf 7305703369191469744150) (lf 3162411) (lf 3162411))) (node (node (lf 102814874558611) (lf 85769021243420) (lf 102814874558611) (lf 102814874558611)) (node (lf 864796144299262110) (lf 1080990361923174502) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6913040483) (lf 666607513789169672) (lf 6913040483) (lf 6913040483)) (node (lf 3490145) (lf 828759099465662500) (lf 3490145) (lf 3490145))) (node (node (lf 94569074278532) (lf 9150548925446248644652) (lf 94569074278532) (lf 94569074278532)) (node (lf 8486466157489704943750) (lf 1130485979774369812) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 876623) (lf 6051198665889813790732) (lf 876623) (lf 876623)) (lf 327691)))) (node (node (node (node (lf 1204357) (lf 13690830859) (lf 1204357) (lf 1204357)) (node (lf 1035927981531652230) (lf 112162668904506) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291233317385788735498) (lf 1103500665894404116) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023651) (lf 6125012663782550487052) (lf 2023651) (lf 2023651))) (node (node (lf 112710479093893) (lf 10469212184) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226795) (lf 136355548954736) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522516036) (lf 134702523777060) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3178765) (lf 972858889278324756) (lf 3178765) (lf 3178765))) (node (node (lf 85771907383428) (lf 774704900767809564) (lf 85771907383428) (lf 85771907383428)) (node (lf 136352328261814) (lf 8412679180088710447180) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711950553) (lf 138001998348358) (lf 16711950553) (lf 16711950553)) (node (lf 3547567) (lf 84667764310042) (lf 3547567) (lf 3547567))) (node (node (lf 86321998758028) (lf 15033172008) (lf 86321998758028) (lf 86321998758028)) (node (lf 13356277955) (lf 1103478674856214536) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 738665108095631368) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359091) (lf 999900283486847014) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483101701) (lf 868363) (lf 2483101701) (lf 2483101701)) (node (lf 102816082665643) (lf 126456722931776) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793849485) (lf 1103490770423824406) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121147479) (lf 76971182915596) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695889) (lf 864785690750451736) (lf 1695889) (lf 1695889)) (node (lf 132503030849709) (lf 9150449851752004452406) (lf 132503030849709) (lf 132503030849709)) (node (lf 47834326425623) (lf 1103478676869480486) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162391) (lf 7305658332095684329492) (lf 3162391) (lf 3162391))) (node (node (lf 118209782145171) (lf 116558702215196) (lf 118209782145171) (lf 118209782145171)) (node (lf 1126004372998013082) (lf 9150666041026793046100) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332690034767) (lf 1130512371275055172) (lf 53332690034767) (lf 53332690034767)) (node (lf 3375437) (lf 972867685371379744) (lf 3375437) (lf 3375437))) (node (node (lf 53328528744465) (lf 1080969471201902632) (lf 53328528744465) (lf 53328528744465)) (node (lf 11953868503918561476612) (lf 1103463281961631756) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 2040039) (lf 7305658325498614562824) (lf 2040039) (lf 2040039)) (node (lf 3383707) (lf 108863999836230) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221666949) (lf 963882479503720524) (lf 13221666949) (lf 13221666949)) (node (lf 3020201997) (lf 125358553464916) (lf 3020201997) (lf 3020201997)) (node (lf 6375989323) (lf 1130511268944838682) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161176) (lf 8191147079233580695564) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2214731785) (lf 15301640216) (lf 2214731785) (lf 2214731785)) (node (lf 12550856883) (lf 8855301948771138011194) (lf 12550856883) (lf 12550856883)) (node (lf 122609976533143) (lf 1103503965637296166) (lf 122609976533143) (lf 122609976533143)) (node (lf 3277089) (lf 999881586956828694) (lf 3277089) (lf 3277089))) (node (node (lf 48930482233353) (lf 837755298638151708) (lf 48930482233353) (lf 48930482233353)) (node (lf 4228309039) (lf 1026943867054456922) (lf 4228309039) (lf 4228309039)) (node (lf 53332689952801) (lf 5460866824533992112136) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178841) (lf 122058139484192) (lf 3178841) (lf 3178841))) (node (node (lf 12013854883) (lf 11543461932) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 1130507969470382092) (lf 1630279) (lf 1630279)) (node (lf 7584178279) (lf 882780299124572168) (lf 7584178279) (lf 7584178279)) (lf 125353654517784))) (node (node (node (lf 221195) (lf 1080981565829988363) (lf 221195) (lf 221195)) (node (lf 1062946280693858444) (lf 16107044954) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728595) (lf 138001460477984) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 693635708623208468) (lf 3195139) (lf 3195139))) (node (node (lf 10403094675) (lf 1080980466318344216) (lf 10403094675) (lf 10403094675)) (node (lf 135802505339063) (lf 8486421113790339317824) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287332377) (lf 1130507971886301232) (lf 53332287332377) (lf 53332287332377)) (node (lf 3309867) (lf 891813891356016662) (lf 3309867) (lf 3309867))) (node (node (lf 837755303000948874) (lf 8486529180390187106332) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 4362592305) (lf 1103458883646619656) (lf 4362592305) (lf 4362592305)) (node (lf 7181492323) (lf 6493920521460625080328) (lf 7181492323) (lf 7181492323)) (node (lf 3424613) (lf 972878685588357156) (lf 3424613) (lf 3424613))) (node (node (lf 1026915284114751620) (lf 1035922479409578028) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1777863) (lf 1103472078591655956) (lf 1777863) (lf 1777863)) (node (lf 13503521123394619293742) (lf 828743704692031500) (lf 13503521123394619293742) (lf 13503521123394619293742)) (lf 116553870016523))))) (node (node (node (node (node (lf 286725) (lf 9329000488) (lf 286725) (lf 286725)) (node (lf 56628003282983) (lf 112162400469046) (lf 56628003282983) (lf 56628003282983)) (node (lf 1613961) (lf 1103478675661520916) (lf 1613961) (lf 1613961)) (node (lf 16175169712) (lf 666609716033650700) (lf 16175169712) (lf 16175169712))) (node (node (lf 1400971) (lf 131948912263179) (lf 1400971) (lf 1400971)) (node (lf 401455) (lf 131956428636256) (lf 401455) (lf 401455)) (node (lf 5839151123) (lf 138002265882656) (lf 5839151123) (lf 5839151123)) (node (lf 3318163) (lf 7231817312605183361044) (lf 3318163) (lf 3318163))) (node (node (lf 14161207443) (lf 1080981565829988376) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 1035933474257322048) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691900407449987498008) (lf 1103492971191943216) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3260721) (lf 8191237156723686408214) (lf 3260721) (lf 3260721))) (node (node (lf 2214830107) (lf 9150666010240467468316) (lf 2214830107) (lf 2214830107)) (node (lf 106115691389105) (lf 1130485978969063432) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 675614713043927048) (lf 15504007331) (lf 15504007331)) (node (lf 3441003) (lf 8191327236412815376420) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597575) (lf 14362435670) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 125356808634426) (lf 26940786647049) (lf 26940786647049)) (node (lf 112163810721930) (lf 1103472078725873686) (lf 112163810721930) (lf 112163810721930)) (node (lf 2056371) (lf 7453178237092054122508) (lf 2056371) (lf 2056371))) (node (node (lf 7527046280383705464964) (lf 1026906483658555416) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695688745) (lf 8264979114614571089974) (lf 62125695688745) (lf 62125695688745)) (node (lf 119311307415701) (lf 1103490771363348516) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326221) (lf 7010501419716539875348) (lf 3326221) (lf 3326221))) (node (node (lf 116558702747780) (lf 94568469331996) (lf 116558702747780) (lf 116558702747780)) (node (lf 1531963) (lf 1080976068272013388) (lf 1531963) (lf 1531963)) (node (lf 1558297154224209946) (lf 134704671424600) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162439) (lf 7969732114849716273178) (lf 3162439) (lf 3162439))) (node (node (lf 10671579287) (lf 16643981352) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 1130507969201946632) (lf 14161600707) (lf 14161600707)) (node (lf 15504007367) (lf 891787497707929608) (lf 15504007367) (lf 15504007367)) (node (lf 3375481) (lf 7969903258232626429990) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2483200005) (lf 16643981323) (lf 2483200005) (lf 2483200005)) (node (lf 837765199746654346) (lf 117661435084876) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 990904631520952460) (lf 1103500666028621846) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7986667575) (lf 738667310071709708) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433735) (lf 1035922479140667416) (lf 1433735) (lf 1433735)) (node (lf 132504104607889) (lf 9150548930943806783542) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311441748167) (lf 1130507971215212582) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326231) (lf 7453367392674450538516) (lf 3326231) (lf 3326231))) (node (node (lf 963870386419851398) (lf 126454307012636) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 532525) (lf 1117010363385856086) (lf 532525) (lf 532525)) (node (lf 123710025162959) (lf 1130514570432561222) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244369) (lf 91264834125856) (lf 3244369) (lf 3244369))) (node (node (lf 10625756967207516176400) (lf 1035951066443415592) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 117111747289283) (lf 137998104789004) (lf 117111747289283) (lf 117111747289283)) (node (lf 136355549855972) (lf 8191120055436793167880) (lf 136355549855972) (lf 136355549855972)) (node (lf 9060024344) (lf 972885277557784644) (lf 9060024344) (lf 9060024344)))) (node (node (node (lf 1368199) (lf 1080976068271767563) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 14362034262) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 1130525562596212762) (lf 13893198023) (lf 13893198023)) (node (lf 2056379) (lf 8191246158425383026700) (lf 2056379) (lf 2056379))) (node (node (lf 5436219409) (lf 102261695397912) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 963872581952913466) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 138001058709546) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211559) (lf 6494001593950499291158) (lf 3211559) (lf 3211559))) (node (node (lf 50031738724379) (lf 864776897476165660) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691372719) (lf 126450951569498) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025212121) (lf 7231754255613330292744) (lf 123710025212121) (lf 123710025212121)) (node (lf 3391835) (lf 999907975236206624) (lf 3391835) (lf 3391835))) (node (node (lf 1351717) (lf 131952938975276) (lf 1351717) (lf 1351717)) (node (lf 1468229559387799623) (lf 1103492968776024076) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 7584145487) (lf 7969903241739952013320) (lf 7584145487) (lf 7584145487)) (lf 136348502523928)))) (node (node (node (node (lf 548875) (lf 11543863340) (lf 548875) (lf 548875)) (node (lf 10847144907794660253730) (lf 123157516910646) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 50032947060803) (lf 1130507970007253012) (lf 50032947060803) (lf 50032947060803)) (node (lf 1666396739890462770) (lf 6124994649384040972300) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 80999653353768227677749252) (lf 1080987063388209163) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 131956697071716) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 138003205521440) (lf 14295916739) (lf 14295916739)) (node (lf 3547567) (lf 738671705165398036) (lf 3547567) (lf 3547567))) (node (node (lf 1220629) (lf 1026943867054456856) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 1008911876761583680) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136903762043093) (lf 1103500667773452336) (lf 136903762043093) (lf 136903762043093)) (node (lf 3522871) (lf 8191327228716233981974) (lf 3522871) (lf 3522871))) (node (node (lf 18143888187405) (lf 12214255656) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953567408) (lf 137997836353544) (lf 12953567408) (lf 12953567408)) (node (lf 195719848542244) (lf 828744803935240200) (lf 195719848542244) (lf 195719848542244)) (node (lf 3211631) (lf 7969786164642314584102) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1335443) (lf 15033491552) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 136351925076026) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 1130496975025029142) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224480056518695862450) (lf 747674506507845644) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 385035) (lf 327704) (lf 385035) (lf 385035)) (node (lf 62126769446957) (lf 7822284278442500816950) (lf 62126769446957) (lf 62126769446957)) (node (lf 9002984002601856041108) (lf 134701180911652) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260687) (lf 738671708118220820) (lf 3260687) (lf 3260687))) (node (node (lf 1252030384833749010) (lf 774704903854850076) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 34638576050203) (lf 8855401042256591503444) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305037) (lf 1130511271360757822) (lf 15101305037) (lf 15101305037)) (node (lf 3293511) (lf 747687700647411744) (lf 3293511) (lf 3293511))) (node (node (lf 14966579351) (lf 1035930175722176552) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 1130512367248523272) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15503777959) (lf 999873890375434248) (lf 15503777959) (lf 15503777959)) (node (lf 3473785) (lf 999892582073499690) (lf 3473785) (lf 3473785)))) (node (node (node (lf 10000343173) (lf 1080963975187660854) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 126457528238156) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097415308) (lf 1130493676758532122) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16577781975) (lf 7969741114352389636108) (lf 16577781975) (lf 16577781975))) (node (node (lf 1695919) (lf 12482723864) (lf 1695919) (lf 1695919)) (node (lf 1080969475564880016) (lf 8412724203990356328502) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 135804250415303) (lf 1130512369261789222) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244315) (lf 999880487445594132) (lf 3244315) (lf 3244315))) (node (node (lf 48929945346069) (lf 7527091322972686172188) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738356244535) (lf 8855446079352376918102) (lf 35738356244535) (lf 35738356244535)) (node (lf 123160269340830) (lf 134703731048522) (lf 123160269340830) (lf 123160269340830)) (node (lf 3391829) (lf 101166881308704) (lf 3391829) (lf 3391829))) (node (node (lf 3422855203) (lf 131948912394280) (lf 3422855203) (lf 3422855203)) (node (lf 13758931077) (lf 1130494775330652172) (lf 13758931077) (lf 13758931077)) (node (lf 16175177957) (lf 882806691161735176) (lf 16175177957) (lf 16175177957)) (node (lf 100064618266648) (lf 8191264204709729747014) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 9740061028098951421956) (lf 116555346771979) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 130304007577765) (lf 14362165334) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192783) (lf 137999849668640) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007261) (lf 675621310113693716) (lf 2007261) (lf 2007261))) (node (node (lf 1204243) (lf 1116998268757737496) (lf 1204243) (lf 1204243)) (node (lf 65425170161703) (lf 1080966172667232314) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287348821) (lf 1130514568553513002) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326247) (lf 747680006884605974) (lf 3326247) (lf 3326247))) (node (node (lf 10404369013426366930954) (lf 8265105201110486532124) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 7084410014100092207262) (lf 8486529217773582450784) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101313240) (lf 8190984947447971807240) (lf 15101313240) (lf 15101313240)) (node (lf 3318163) (lf 828753601907441700) (lf 3318163) (lf 3318163))) (node (node (lf 88255274378863047984037892) (lf 8265006130714777223212) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14430101703) (lf 1103503963892465676) (lf 14430101703) (lf 14430101703)) (node (lf 876647) (lf 5534689831825006821388) (lf 876647) (lf 876647)) (lf 85771235835932)))) (node (node (node (node (lf 9518817198302440800260) (lf 12483387450) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 819750800901554310) (lf 131953610063926) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99739700883462732043010058) (lf 1130514567077117972) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007251) (lf 7969669056758351577100) (lf 2007251) (lf 2007251))) (node (node (lf 112710479126669) (lf 136348770959466) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702695) (lf 136354877866086) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 1130496975964553252) (lf 1744981) (lf 1744981)) (node (lf 3260681) (lf 882786895388737556) (lf 3260681) (lf 3260681))) (node (node (lf 10182981044251920580612) (lf 131948912394264) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653868811560468630) (lf 1080969471202246720) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272277) (lf 138001461477438) (lf 15101272277) (lf 15101272277)) (node (lf 3309887) (lf 855768595756744730) (lf 3309887) (lf 3309887))) (node (node (lf 121506572230805) (lf 14227767336) (lf 121506572230805) (lf 121506572230805)) (node (lf 5033730115) (lf 1130494775062216712) (lf 5033730115) (lf 5033730115)) (node (lf 15369789605) (lf 693629111553441800) (lf 15369789605) (lf 15369789605)) (node (lf 3408241) (lf 909828290939273254) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1089541) (lf 15436144742) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 12885639232) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495237412451287052) (lf 1103486372377247766) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023543) (lf 882782497342226444) (lf 2023543) (lf 2023543))) (node (node (lf 1187975) (lf 131948911853592) (lf 1187975) (lf 1187975)) (node (lf 91882494649641645491191824) (lf 8486367065097252634678) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232775721031) (lf 1130525563267301412) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195157) (lf 828753600833699860) (lf 3195157) (lf 3195157))) (node (node (lf 1252047979033059346) (lf 102265050841116) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 102816351084699) (lf 9150593983432754987092) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832738461) (lf 1130522266477199422) (lf 14832738461) (lf 14832738461)) (node (lf 3244363) (lf 882795691481792544) (lf 3244363) (lf 3244363))) (node (node (lf 53328528777241) (lf 105559156588584) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042086981) (lf 1103500665089097736) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892581) (lf 7453223270889304653832) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 8191327243009885143088) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 1080966172666970123) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 117661971955796) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 134702523695130) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 765688907835981836) (lf 2039929) (lf 2039929))) (node (node (lf 2214731789) (lf 14362001432) (lf 2214731789) (lf 2214731789)) (node (lf 3691405347) (lf 864793389076840506) (lf 3691405347) (lf 3691405347)) (node (lf 122609976631447) (lf 137999850012710) (lf 122609976631447) (lf 122609976631447)) (node (lf 3178785) (lf 101165136347158) (lf 3178785) (lf 3178785))) (node (node (lf 18143619751945) (lf 8412535038512355262492) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362592311) (lf 8855473100950141190230) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 134704670638160) (lf 1843297) (lf 1843297)) (node (lf 3359063) (lf 111063023042592) (lf 3359063) (lf 3359063))) (node (node (lf 12013838499) (lf 112161729380396) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289221) (lf 1130500272888872972) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676909) (lf 7969849198544423469064) (lf 15906676909) (lf 15906676909)) (node (lf 117656804573208) (lf 999917870841004112) (lf 117656804573208) (lf 117656804573208)))) (node (node (node (lf 79174032212100) (lf 1035945571099918422) (lf 79174032212100) (lf 79174032212100)) (node (lf 1062946280693907620) (lf 15301640282) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 101553901350691461298487312) (lf 16443179040) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 210014640521278) (lf 828744804740546580) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 3422740499) (lf 1117004865827602456) (lf 3422740499) (lf 3422740499)) (node (lf 101717107957911) (lf 1080966172667363386) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348761) (lf 134702523875376) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195179) (lf 7969786155846221561878) (lf 3195179) (lf 3195179))) (node (node (lf 6862900449933387776138) (lf 8412724189696705167388) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 864796144030826654) (lf 1117019159479009382) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7181475939) (lf 6051198663690790535176) (lf 7181475939) (lf 7181475939)) (node (lf 3514795) (lf 7305703376888051138596) (lf 3514795) (lf 3514795))) (node (node (lf 125355869642914) (lf 1035922479141044268) (lf 125355869642914) (lf 125355869642914)) (node (lf 14564253893) (lf 1130488178797658132) (lf 14564253893) (lf 14564253893)) (node (lf 876591) (lf 6124985642184786214924) (lf 876591) (lf 876591)) (lf 100059182333963)))) (node (node (node (node (lf 1335429) (lf 14228185172) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 116560715481146) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813212455107) (lf 1130525562193559572) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023635) (lf 828747003226963980) (lf 2023635) (lf 2023635))) (node (node (lf 112711552835717) (lf 819740897712504856) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226791) (lf 7084387493895012302902) (lf 12819226791) (lf 12819226791)) (node (lf 1531272257522515988) (lf 138001058660388) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195149) (lf 999880487445200916) (lf 3195149) (lf 3195149))) (node (node (lf 954848892909928580) (lf 10469310492) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136352328261814) (lf 963882477557563468) (lf 136352328261814) (lf 136352328261814)) (node (lf 1117015867454570708) (lf 134703731900490) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3178821) (lf 972862187813208090) (lf 3178821) (lf 3178821))) (node (node (lf 120956816408724) (lf 15301640232) (lf 120956816408724) (lf 120956816408724)) (node (lf 13624713411) (lf 1130500272620437512) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 747672307484590088) (lf 1892455) (lf 1892455)) (node (lf 3391859) (lf 8191210143922015158310) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630585349) (lf 1138794) (lf 4630585349) (lf 4630585349)) (node (lf 102815948431523) (lf 12885770304) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886871693) (lf 1130512368188047382) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147447) (lf 972854491231813644) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302667) (lf 954857684640038936) (lf 1302667) (lf 1302667)) (node (lf 132504104607919) (lf 8486421108292781178934) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232641372183) (lf 1130500274633703462) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211543) (lf 747678907372978196) (lf 3211543) (lf 3211543))) (node (node (lf 118209782210711) (lf 117658213859356) (lf 118209782210711) (lf 118209782210711)) (node (lf 1126002723126591642) (lf 1026938369496268886) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510338139) (lf 1130514570298343492) (lf 6510338139) (lf 6510338139)) (node (lf 3457357) (lf 792724797103849504) (lf 3457357) (lf 3457357))) (node (node (lf 53330676293657) (lf 1117004865827602472) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953940561512599404548) (lf 1130484879725854732) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16712081637) (lf 7453232278088559411208) (lf 16712081637) (lf 16712081637)) (node (lf 3408255) (lf 972886383511928902) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13221798021) (lf 112156226453515) (lf 13221798021) (lf 13221798021)) (node (lf 11068262641749675245580) (lf 126458065109076) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 647243) (lf 1130512368456482842) (lf 647243) (lf 647243)) (node (lf 25233924184) (lf 882806691430170636) (lf 25233924184) (lf 25233924184))) (node (node (lf 3288473609) (lf 15435874328) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 9150449853951027707962) (lf 12282388643) (lf 12282388643)) (node (lf 135804653068439) (lf 1130525563401519142) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326241) (lf 6125057705276382412822) (lf 3326241) (lf 3326241))) (node (node (lf 10330573015638421454868) (lf 837755299711893532) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11732417495893935570990) (lf 1035951066443415642) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 53332287299617) (lf 5682227753418909384712) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211609) (lf 999903577189629984) (lf 3211609) (lf 3211609))) (node (node (lf 15235080355) (lf 123156845821996) (lf 15235080355) (lf 15235080355)) (node (lf 56630687883331) (lf 1103489670241091596) (lf 56630687883331) (lf 56630687883331)) (node (lf 925803) (lf 8191237149027105013768) (lf 925803) (lf 925803)) (lf 126452897726488))) (node (node (node (lf 352267) (lf 123151745499147) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 16643981402) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 134703328296992) (lf 5839167571) (lf 5839167571)) (node (lf 3219847) (lf 6051225691885624573972) (lf 3219847) (lf 3219847))) (node (node (lf 12013707411) (lf 1117009263874179096) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 918839884214009920) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865689) (lf 1103489672657010736) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326251) (lf 972878684648833046) (lf 3326251) (lf 3326251))) (node (node (lf 837756402512576650) (lf 1035913683316555804) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362592289) (lf 1130480481410842632) (lf 4362592289) (lf 4362592289)) (node (lf 15504023779) (lf 828743704423596040) (lf 15504023779) (lf 15504023779)) (node (lf 3457381) (lf 8191210142822503530532) (lf 3457381) (lf 3457381))) (node (node (lf 125355869642884) (lf 8855473077860397006892) (lf 125355869642884) (lf 125355869642884)) (node (lf 14564253833) (lf 1130493676355878932) (lf 14564253833) (lf 14564253833)) (node (lf 1974385) (lf 7010429357724455305228) (lf 1974385) (lf 1974385)) (lf 117656804573224))))) (node (node (node (node (node (lf 548869) (lf 131950455947304) (lf 548869) (lf 548869)) (node (lf 56628540153895) (lf 116560447045686) (lf 56628540153895) (lf 56628540153895)) (node (lf 1777801) (lf 1130500273425743892) (lf 1777801) (lf 1777801)) (node (lf 974947) (lf 7969660049559096819724) (lf 974947) (lf 974947))) (node (node (lf 1663115) (lf 131950724382810) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 136354475212896) (lf 3154468903) (lf 3154468903)) (node (lf 6107586627) (lf 16442327072) (lf 6107586627) (lf 6107586627)) (node (lf 3350935) (lf 7305604288900155785236) (lf 3350935) (lf 3350935))) (node (node (lf 12013756563) (lf 1117010363385823256) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 105560230543424) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691900407449987481624) (lf 1130514568956166192) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3309873) (lf 8191246163922941165590) (lf 3309873) (lf 3309873))) (node (node (lf 15944730714125) (lf 11543085096) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115624272048) (lf 1103466580228128776) (lf 106115624272048) (lf 106115624272048)) (node (lf 1035953273856082082) (lf 6051207670890045292552) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457387) (lf 828755801064947750) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1204363) (lf 1106010) (lf 1204363) (lf 1204363)) (node (lf 1333091880732508196) (lf 126456320278586) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 113263322349706) (lf 1130493676490096662) (lf 113263322349706) (lf 113263322349706)) (node (lf 1859795) (lf 693631313797922828) (lf 1859795) (lf 1859795))) (node (node (lf 7527046286980976582794) (lf 1035913683047514136) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62126769446959) (lf 8486340043499488362550) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510330671253) (lf 1130512369127571492) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162383) (lf 7231862348601457147924) (lf 3162383) (lf 3162383))) (node (node (lf 1237015) (lf 7084324429206577840156) (lf 1237015) (lf 1237015)) (node (lf 4228341803) (lf 1117004865827848268) (lf 4228341803) (lf 4228341803)) (node (lf 1558295504352788506) (lf 138003206307928) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211591) (lf 828753601236353050) (lf 3211591) (lf 3211591))) (node (node (lf 12819095707) (lf 837769590141796392) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 1103489669972656136) (lf 15235342531) (lf 15235342531)) (node (lf 15504007335) (lf 909801896485847048) (lf 15504007335) (lf 15504007335)) (node (lf 3408249) (lf 972868784883367974) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630683653) (lf 954863185621057590) (lf 4630683653) (lf 4630683653)) (node (lf 837764100167843978) (lf 13690945612) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1062962225558880396) (lf 1130522263792844822) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16712130791) (lf 7969732107153134878732) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695879) (lf 1080958476085461016) (lf 1695879) (lf 1695879)) (node (lf 864788446912544912) (lf 1035927976699183158) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311441748119) (lf 1103489671985922086) (lf 119311441748119) (lf 119311441748119)) (node (lf 3490073) (lf 882786896194338836) (lf 3490073) (lf 3490073))) (node (node (lf 7896026205551422750854) (lf 10469851164) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 532509) (lf 8412724221582542372950) (lf 532509) (lf 532509)) (node (lf 123710025162911) (lf 134703462613062) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260753) (lf 972868784883023904) (lf 3260753) (lf 3260753))) (node (node (lf 1335331) (lf 1035953265466703912) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 1103472078054785036) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181459531) (lf 828759097586614280) (lf 7181459531) (lf 7181459531)) (node (lf 2684551179) (lf 999906875724660804) (lf 2684551179) (lf 2684551179)))) (node (node (node (lf 1630343) (lf 963886877550231636) (lf 1630343) (lf 1630343)) (node (lf 130303739125925) (lf 123159664394326) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966972619) (lf 134701180551200) (lf 14966972619) (lf 14966972619)) (node (lf 2056429) (lf 7969903243938975268876) (lf 2056429) (lf 2056429))) (node (node (lf 9731940489) (lf 1026926274868150296) (lf 9731940489) (lf 9731940489)) (node (lf 34638307680295) (lf 1008908577555562554) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002144061472918) (lf 1130507971483648042) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227943) (lf 828753600967917590) (lf 3227943) (lf 3227943))) (node (node (lf 50031738707987) (lf 9150449837458353291292) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691372703) (lf 1080990361923141722) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709958095064) (lf 7453115184498247565320) (lf 123709958095064) (lf 123709958095064)) (node (lf 3440987) (lf 972888576092618784) (lf 3440987) (lf 3440987))) (node (node (lf 55528088969251) (lf 136350985551916) (lf 55528088969251) (lf 55528088969251)) (node (lf 12027736550504854511682) (lf 1130514566540247052) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7584145455) (lf 972852292208951304) (lf 7584145455) (lf 7584145455)) (lf 10470088732)))) (node (node (node (node (lf 286739) (lf 12214919222) (lf 286739) (lf 286739)) (node (lf 10847144912193109426215) (lf 125356540198966) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 58829979623499) (lf 1103489670777962516) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023669) (lf 7231799293808627335180) (lf 2023669) (lf 2023669))) (node (node (lf 81000833945388945089052676) (lf 1080989262411497483) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 385063) (lf 136354743648356) (lf 385063) (lf 385063)) (node (lf 14295916691) (lf 138003608223776) (lf 14295916691) (lf 14295916691)) (node (lf 3178761) (lf 747678904554356756) (lf 3178761) (lf 3178761))) (node (node (lf 46731190542357) (lf 1080987063388209176) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 9150593972437638709312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272279) (lf 1130522265537675312) (lf 15101272279) (lf 15101272279)) (node (lf 3162431) (lf 738675003700281370) (lf 3162431) (lf 3162431))) (node (node (lf 2214830101) (lf 12482723880) (lf 2214830101) (lf 2214830101)) (node (lf 12953518256) (lf 1103472077786349576) (lf 12953518256) (lf 12953518256)) (node (lf 1603336999258325028) (lf 7305586267904576503816) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3285391) (lf 855785095410728998) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 15033171979) (lf 1597587) (lf 1597587)) (node (lf 58827026571307) (lf 112163071557696) (lf 58827026571307) (lf 58827026571307)) (node (lf 42336231399437) (lf 1130500273559961622) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040053) (lf 765688905285763084) (lf 2040053) (lf 2040053))) (node (node (lf 647215) (lf 105557411561496) (lf 647215) (lf 647215)) (node (lf 62126769446953) (lf 7896071254737473241142) (lf 62126769446953) (lf 62126769446953)) (node (lf 9003002017000365523092) (lf 137999715794980) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293455) (lf 7969732111551181389844) (lf 3293455) (lf 3293455))) (node (node (lf 1252047977019793426) (lf 8264916049926136627228) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 105015911276715) (lf 9150548947436481200212) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101304989) (lf 1130512370872401982) (lf 15101304989) (lf 15101304989)) (node (lf 3342663) (lf 792723697592205344) (lf 3342663) (lf 3342663))) (node (node (lf 14966841503) (lf 102261695397928) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 1130514566271811592) (lf 1613893) (lf 1613893)) (node (lf 1108012517094375590) (lf 828752500516749320) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3506553) (lf 8191237171017337569328) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11074084997) (lf 1080963973643681803) (lf 11074084997) (lf 11074084997)) (node (lf 3288703019) (lf 13691076684) (lf 3288703019) (lf 3288703019)) (node (lf 1695823) (lf 1130494776270176282) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 8191102043237306908684) (lf 16577781943) (lf 16577781943))) (node (node (lf 7600842271574581133446) (lf 12885426200) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1080969475564863632) (lf 8486511180285328752694) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 119311441649815) (lf 1103492970520854566) (lf 119311441649815) (lf 119311441649815)) (node (lf 3277083) (lf 8191327227616722354196) (lf 3277083) (lf 3277083))) (node (node (lf 18143619768329) (lf 7822239228152575868956) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356244527) (lf 9150593984532266614870) (lf 35738356244527) (lf 35738356244527)) (node (lf 123160269275294) (lf 138002265931850) (lf 123160269275294) (lf 123160269275294)) (node (lf 3424597) (lf 104465953177632) (lf 3424597) (lf 3424597))) (node (node (lf 2886000675) (lf 100067101294636) (lf 2886000675) (lf 2886000675)) (node (lf 15369674949) (lf 1103475376589717516) (lf 15369674949) (lf 15369674949)) (node (lf 16175177933) (lf 891813890416492552) (lf 16175177933) (lf 16175177933)) (node (lf 105557411430411) (lf 8191327255104513048646) (lf 105557411430411) (lf 105557411430411)))) (node (node (node (lf 1188963496839159812) (lf 1117009264881107028) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 130304007577741) (lf 131955757547606) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192781) (lf 138000118136864) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941725) (lf 6051207677487115059220) (lf 1941725) (lf 1941725))) (node (node (lf 1543675923) (lf 1035940071326973976) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 1008908578226700346) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882133) (lf 138000118448170) (lf 66526426882133) (lf 66526426882133)) (node (lf 3408169) (lf 7969741119849947774998) (lf 3408169) (lf 3408169))) (node (node (lf 10404369013426299748362) (lf 1008892084881145884) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 864796144299327662) (lf 1026943867457142880) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101296856) (lf 5534689829625983565832) (lf 15101296856) (lf 15101296856)) (node (lf 3408225) (lf 7305658340891777351716) (lf 3408225) (lf 3408225))) (node (node (lf 125905692565667) (lf 8265096202707324796972) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503843527) (lf 1130525561656688652) (lf 15503843527) (lf 15503843527)) (node (lf 7181492303) (lf 5682263784414951669772) (lf 7181492303) (lf 7181492303)) (lf 1026906486007955484)))) (node (node (node (node (lf 1106053) (lf 12886007872) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 136351656640566) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291179273090748661770) (lf 134700107169812) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007219) (lf 8191029985643268849676) (lf 2007219) (lf 2007219))) (node (node (lf 112711552868493) (lf 85764591550488) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819243183) (lf 16107044970) (lf 12819243183) (lf 12819243183)) (node (lf 48933972369429) (lf 1103478676735262756) (lf 48933972369429) (lf 48933972369429)) (node (lf 3293449) (lf 891794094777696276) (lf 3293449) (lf 3293449))) (node (node (lf 117108525670547) (lf 136347495776280) (lf 117108525670547) (lf 117108525670547)) (node (lf 136902151184567) (lf 8412670172889455689804) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904298930389) (lf 134703329247300) (lf 136904298930389) (lf 136904298930389)) (node (lf 3350935) (lf 882790193923620890) (lf 3350935) (lf 3350935))) (node (node (lf 121506572230797) (lf 14362001448) (lf 121506572230797) (lf 121506572230797)) (node (lf 5033746499) (lf 1103475376321282056) (lf 5033746499) (lf 5033746499)) (node (lf 15906676901) (lf 6051225685288554807304) (lf 15906676901) (lf 15906676901)) (node (lf 3457393) (lf 101166210482214) (lf 3457393) (lf 3457393)))) (node (node (node (lf 872488965) (lf 15435874315) (lf 872488965) (lf 872488965)) (node (lf 90068884532267570048622602) (lf 123158187999296) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793849541) (lf 1130507970141470742) (lf 121509793849541) (lf 121509793849541)) (node (lf 991351) (lf 891789696731185164) (lf 991351) (lf 991351))) (node (node (lf 1302673) (lf 11543085080) (lf 1302673) (lf 1302673)) (node (lf 91882494649641645491159056) (lf 864791191127326774) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 52232775720983) (lf 1103475378334548006) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227925) (lf 7010510426915794632724) (lf 3227925) (lf 3227925))) (node (node (lf 100615985488019) (lf 105563585773596) (lf 100615985488019) (lf 100615985488019)) (node (lf 1126004372998078634) (lf 1026937270387376212) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1826911) (lf 1130525565012131902) (lf 1826911) (lf 1826911)) (node (lf 3260747) (lf 909817289648668704) (lf 3260747) (lf 3260747))) (node (node (lf 53328528777233) (lf 1008911876090232872) (lf 53328528777233) (lf 53328528777233)) (node (lf 55530505150469) (lf 1130522262853320712) (lf 55530505150469) (lf 55530505150469)) (node (lf 16712081639) (lf 7969732104954111623176) (lf 16712081639) (lf 16712081639)) (node (lf 3416479) (lf 909834889216999492) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221601413) (lf 1080969471201902603) (lf 13221601413) (lf 13221601413)) (node (lf 3020251149) (lf 14227816532) (lf 3020251149) (lf 3020251149)) (node (lf 663631) (lf 138001058578458) (lf 663631) (lf 663631)) (node (lf 206716307161176) (lf 8191120057635816423436) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 3288473613) (lf 737304) (lf 3288473613) (lf 3288473613)) (node (lf 3691405331) (lf 8486367067296275890234) (lf 3691405331) (lf 3691405331)) (node (lf 118211661586583) (lf 1103500667102363686) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211553) (lf 891795194289324054) (lf 3211553) (lf 3211553))) (node (node (lf 48930482233365) (lf 7084387479601361141788) (lf 48930482233365) (lf 48930482233365)) (node (lf 34638576148527) (lf 1117010363385987158) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690018385) (lf 138003608223824) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424599) (lf 12348686368) (lf 3424599) (lf 3424599))) (node (node (lf 15235063971) (lf 116559775957036) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311429) (lf 134702523580428) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906480301) (lf 8191210127429340741640) (lf 15906480301) (lf 15906480301)) (lf 9060433944))) (node (node (node (lf 1138699) (lf 1035945568885194763) (lf 1138699) (lf 1138699)) (node (lf 1062946280693907596) (lf 15435874394) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396716473473078771728) (lf 16845832224) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3162371) (lf 7969669061156398088212) (lf 3162371) (lf 3162371))) (node (node (lf 3422773267) (lf 963886874261880856) (lf 3422773267) (lf 3422773267)) (node (lf 105015777091751) (lf 1116994970223198266) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882073) (lf 138001058758704) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244331) (lf 8191147084731138834454) (lf 3244331) (lf 3244331))) (node (node (lf 711654513434574986) (lf 8486511165991677591580) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 860289795624386718) (lf 9150666050922397696102) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6778806339) (lf 6124985639985762959368) (lf 6778806339) (lf 6778806339)) (node (lf 3375461) (lf 7969786163542802956324) (lf 3375461) (lf 3375461))) (node (node (lf 1026915284114751620) (lf 94565114265644) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630405) (lf 134700106776596) (lf 1630405) (lf 1630405)) (node (lf 843855) (lf 6272559594774731063308) (lf 843855) (lf 843855)) (lf 105562176487464)))) (node (node (node (node (lf 1597573) (lf 14227767307) (lf 1597573) (lf 1597573)) (node (lf 26940786663461) (lf 117660227125306) (lf 26940786663461) (lf 26940786663461)) (node (lf 927853687049044106) (lf 1130488178931875862) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023603) (lf 7010456379322219577356) (lf 2023603) (lf 2023603))) (node (node (lf 112711552966797) (lf 837755296490422296) (lf 112711552966797) (lf 112711552966797)) (node (lf 855780697969082534) (lf 7527109351664846848054) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 1531270608053633044) (lf 1103486373316771876) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244301) (lf 6125057704176870785044) (lf 3244301) (lf 3244301))) (node (node (lf 116558702747794) (lf 864776894657396764) (lf 116558702747794) (lf 116558702747794)) (node (lf 16644513974) (lf 8855401037858544992332) (lf 16644513974) (lf 16644513974)) (node (lf 52232909840411) (lf 138002266783818) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195205) (lf 7231862351899992031258) (lf 3195205) (lf 3195205))) (node (node (lf 120956816408716) (lf 15435874344) (lf 120956816408716) (lf 120956816408716)) (node (lf 14161584323) (lf 134702523547656) (lf 14161584323) (lf 14161584323)) (node (lf 6913024071) (lf 792708304429383688) (lf 6913024071) (lf 6913024071)) (node (lf 3424627) (lf 7969876236634862157862) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1409392645) (lf 16107233392) (lf 1409392645) (lf 1409392645)) (node (lf 102816082649251) (lf 131954281152576) (lf 102816082649251) (lf 102816082649251)) (node (lf 121509793800333) (lf 1130514567211335702) (lf 121509793800333) (lf 121509793800333)) (node (lf 974951) (lf 999876089398689804) (lf 974951) (lf 974951))) (node (node (lf 1433739) (lf 963864884028997656) (lf 1433739) (lf 1433739)) (node (lf 106114751766673) (lf 918834386655871030) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511432038939215151174) (lf 134702523793446) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227927) (lf 7969741118750436147220) (lf 3227927) (lf 3227927))) (node (node (lf 819742003734659206) (lf 10469720092) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 532539) (lf 1035945568885227606) (lf 532539) (lf 532539)) (node (lf 6510338135) (lf 134703328395332) (lf 6510338135) (lf 6510338135)) (node (lf 3490125) (lf 101166210138144) (lf 3490125) (lf 3490125))) (node (node (lf 10625612834976674545680) (lf 126450683035688) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 11953940565910645915652) (lf 1130485979237498892) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1974501) (lf 747672310303211528) (lf 1974501) (lf 1974501)) (node (lf 3441023) (lf 111063023091786) (lf 3441023) (lf 3441023)))) (node (node (node (lf 7231862348606289805445) (lf 1008918473160097803) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390292645) (lf 14227947604) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 1130514567479771162) (lf 6375989319) (lf 6375989319)) (node (lf 16712130745) (lf 909828289194442764) (lf 16712130745) (lf 16712130745))) (node (node (lf 5435957257) (lf 868376) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 8486421110491804434490) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571270) (lf 1103478677137915946) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178789) (lf 6493992586751244533782) (lf 3178789) (lf 3178789))) (node (node (lf 1269787) (lf 864776896402423836) (lf 1269787) (lf 1269787)) (node (lf 106115691405495) (lf 123152416637018) (lf 106115691405495) (lf 106115691405495)) (node (lf 1585320401457315920) (lf 630578716770140168) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227993) (lf 107757508788256) (lf 3227993) (lf 3227993))) (node (node (lf 12013887651) (lf 125355869110316) (lf 12013887651) (lf 12013887651)) (node (lf 1468220762757849154) (lf 1130511268005314572) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 7584178255) (lf 7969885227341442498568) (lf 7584178255) (lf 7584178255)) (lf 9060565016))) (node (node (node (lf 614411) (lf 126452897726554) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 125359358771296) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 138001863180320) (lf 6107603027) (lf 6107603027)) (node (lf 3227907) (lf 6125012668180596998164) (lf 3227907) (lf 3227907))) (node (node (lf 14161191059) (lf 117653784674328) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 8855355995265201438784) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769369) (lf 1130511270421233712) (lf 66526963769369) (lf 66526963769369)) (node (lf 3522861) (lf 999900282413105174) (lf 3522861) (lf 3522861))) (node (node (lf 1286173) (lf 8855473069064303984668) (lf 1286173) (lf 1286173)) (node (lf 35738356162593) (lf 1103463281693196296) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789635) (lf 7010429355525432049672) (lf 15369789635) (lf 15369789635)) (node (lf 3506533) (lf 7969876235535350530084) (lf 3506533) (lf 3506533))) (node (node (lf 1368103) (lf 1080958476085968940) (lf 1368103) (lf 1368103)) (node (lf 1630345) (lf 1103473178103300116) (lf 1630345) (lf 1630345)) (node (lf 7583965233) (lf 7231790286609372577804) (lf 7583965233) (lf 7583965233)) (lf 123154362794024))))))
set_option maxRecDepth 524288 in
private def p41222 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43ec0584b138f461afa4ddcb150bda2c4a4dcc9b90bba26ea871c285186631dc62b80f301c204b487191018d7e43fe3d186aaa1fb2e8414280dd18ee315c871814f01e643ee35690d1a01604b239bc29d0e6e074402a806521a1433e0e890cea1f30a148698bb321ef02c42ff90f58d5e0ad4383c6850e0d43ce00383e0a1cf172461f50dd80f601f462850d381ca03745d94737853a199439b90d2a17717b44f050698f661aea39bc7370cce0a7404090dd04ea019405b81af0356069c834807d051643cc85d821505ee421487350f380ca32646138c4d18d232d4070846321e6428c0a4814f17fa2e440298074a1e702040bf81810142014c5fe50bb853a020486e873720d20a2c03e81ab035e02dc85d8c73185e344423190f1173a012c0328074a1e300ec06d814f21df01b4870c0b120e741cc34750bb853a020486e873720d206bc032824d2176438407080e5191143b625e8134a1c30a2c03e90e10e0219e435390e39a56118c05850e185160acc2ff8d22a1bf0a7403290bb85ee0852834c29d00ca085417b8ce48e6f199c14e808121ba09d400e802d006242748709069016e032c0d780a50142109c214817f0e6e06ac86f4737805a42740e3801d0cce0a7486e827500ca01f414590e3217643a46298d111a0e03cc231851f0b92106439b816aa1d71e3c36750e9844a09344fb8075175d27de145807d08ba17244fb82350dea19f435480b101c2312c28f8c8ea17732646268c69196a32ac07980e1217541a614e80650cca0ddc17b906900ea3274873ccf7044a2e82871c667053a437413a866521c60ddc17b83071865438e016909d0062032c0d781ab084e30bc6138c1f187e312412685c90a3e27da86fd0df18594386333829d0102437413a90e105ee084c4c490e3135a3392834c665016e41a2871c6671392178c30289cc935b199411885ed135926264c585ed13114386016909d00620074333829d0102437413a866506de41b41bb83790142032c0d781ab02fe109c8708c2f185a308c6248c27050a01f487150e18cce09d486f90e121cb0a2c03e8d07195632146a990e3849a03842319076a1c319942e4898b068226ba86fcc6f19c231446798ced01c20a1403d80f32177118c28f90baa1bb19940ec8248a1b70de40df50d98cca0e1417b836ea1af0a0433280b120ee1aac1bc868106de1b9c172820aa1ab0de4172836ea1a70ddc1b982f7071d423e84786e2a1a3085c867c5b503f1403e158900f041543363d986e2a1971ed436550c98cce199413b827b010a0a6c86250c784f643160e98248a1871ecc39250c188a602c435386ab0cf21a043a0872908e214e41ef50bf8d9642f63da86a8a17705ac85cc6cb216f19f485ac6a901611cde367878f0e6d42ce36a81c0a14303cc850506b8cca41aa858c66506e6033c1bc844f037e42be05890ada0e61b52855c6652153020c0bc50a786ee0a5c1c7506f8c4a18640318065062241ba852c0b7058d428e07980b121431a9c35486ab0cf219f434086d50d961afc0e0816b0a7204ba84fc0e700e942760d39062a13703e409f50998d021a4c03950978d8242563c786e8a12704b403690918d76423e3d9868ea11b1b5c35ac7b50d69422e3dd879aa113199483fc08520fd400e0439002a10f1a143755085809601d23c1c7b70f05420e17c813ea1031bac05886850d5d41e63329078a0ff0a6c12241f583ea00740fe507d810641e283dc1cf041541e6080817ca0ef0ac483ac0b10e0241ce3d986a6a0e3014c050506f8cca030c0628376a0db199405b80b906ed1e5e0e882148d131a243cb506b817203ac834c38f06e5419e33386210c22013c028859aa0cb007c01881f2a0c71994830c08302f90dc631b865886df0dc4064836ea0bf1e9432c505d8c660f2429884a88d1b1a34386505b8c661434331505983b607743165057893a1a2e3a9865b0d161eba82ac1b50ac1414e04a844ca0a318dc33a504f8c9618bc18b8662a09b18dc32d504ba00e00ca824c74f0939411e32186748e171eec38550458906148a821c47f0939410609582f08f3f1e7c306474f8f561d3a363c68b0d8d40fe3a587638f761d8a81ec7630f761e9281dc60d0ece1eac3cf50398e961d563dd8754a06f199419c833b05c2090a81ac2c5057a033a819c02d005e161a818c64509ea40be09584c0a05b0a6c120502b8532090a814c5310ba60f4c22150278776005438e87b30ced409632b90238abe1dc63d487ab0ee1408623e849a83ab07540e9833ca03f136c269810aa03b018480dc0eb00e9406607e811a883f0e8c20f5017810e11941d18426a02b03e408d5013823600b40fc50118566403e37187b30e010cf6332833c8e1f1ecc387500d8e56402e3c786c08b5316942d4862ca01303040638032a00f07540eb862ca00b021c5dc900388ce109a800c52d08913ffe22884749ffb018403a4ffb81f204727fcc52d08993fde238872509cf1ecc3a0441f810e119420f44e189ce18742704ff58cd215ba2a6cbaf0a3e2ee22a4c54d019615227f9c63d09fe196a7f8c5d71fdf188c30a8fed8a6a19c27f5c6590b1a3fa63d387798f6e1de27f3c6230c2a175c7f2c52d0ce13f8e20785269fc31eec3dc4fdf821205da7eec63d0cb53f6e246848f00653f662ef85e1016108760ec829904393f5e29c84830a41) (ReplayFast.packedGroup 6 0x2c41ff85af0d561a0437380610cce1994311861100ea02dc05c80bb20da039c1b982e52192181418b9089080e171420284e50b36154c0f9802d038e427410885a319d62f8c12889f6916719f448d916512460ffc03087370cd2199c31086190b5e18144598913010e109c211801f073a427c2264913987e353c8a985ff122605442038d509167018433280bb0196033403a837706e6419c18b85c48f23115c342c45d08c2352480b8d4e8cfb246c8b28923116644148b28923123622cc5c280e1050a1cdc86b8b9900fa02c44d686a90d561abc33e86810d0a1bd4373879121f20a1433389fb05562dcc5d785c90bf6168c5d68605122a05441fd8bb696e7199c31086190816405c8b885af0c0a168c5b949fb839e01f433386210c3208d42e48baf22e2405c2d185af0c0a27ea87cc1cf00fa0a14332824b046a17248b885a321f2435410850d78cca021414d82450492092c8648265005a071c8ba909d21ae01ec5c448b381c2199411188b3010a0a6c124802d006242748c0918500f61f1c0a78c1ea303113c22b845d084e353a459c2232306460422b845d08c2456c61f814f0be622ca8c3cced202e33aa8c1c07d0f8e053c61651818446038414280b10d4e1aac33c86810d1e1b9c4d68c2d029e01b445980050bda08324d6c28501621aac34086e70d4e19e438091809237459414287370c42186448d90d3171a088c8c18c85202e16bc64184610b46200c4e491850bba31bc4d69074a3070a1403f845d01621a9c35586790d021c04373918318de4616042829b0cca0914124824b038e435a8c1c2852303199483d912305ca178c1b78379056d45fe0e785a3042145f683d820f0b4633aa8bdc7a30dcd45e66168c03173245de0a5812ca2eb087c1118b90a2e709641288c94923701841428665123601d405b80b901ce0dcc8648bc519120de4844807921ee0944637491b8cd2006c025804f009a42748648bc5033e31a45fc8c4b030e096410f891a9247199403181ab05f20dbc836837706f202fc066829b1246038406b90d3210a2f12491d07921ba018c334892318a231bc09f801b01f201d4601819d173206041118155112d26be36c89738f461a4a491d0791246312c83c8063027e006c01780f900ea109c5fa8b8918be088c0aa85c91165248e83c80630cd2199409f8145003600bc07c8075084e06748b986790d1e1b544d789731702248c60a497392e645d24d7c665171a3214491c2230b9226bc4e08165124525ce0c0815502ae2ebc5db85c9099615344b95175a2aa2e340c081bea2e70a1435386e3016211742309171044617dc8915171975e405c5d65155844645528b2c2850e6e19948b2807722e2018c0d582f906de0ddc1bc80bf019a0a6c65c813f20f2313c636916b0cd200bc07c84271802067466881810b9225cc058851f0d4e337433c854f0daa15540e151718e6e445603b916522e101de332807700f601f46278cb9034e44528b2c0d101ba2e540309164a2e31cdc615916b050a02c435386ab0cf21a0436a86bf18da45c40a78151172a101c66c5171a2ba1994096812f05ca12cc1b78379038a15542a4853f19b945be2e48cd0a2db053c0df516b88ba11848b4ccd1202e33328b3c0b1220204d28b2c0dd01ae2e548428bcca2bb03b4079915ca2c712cc25e855319b9458607280b0a2bf0e74226515da13a313a8add0171a912c4658885e3137545662f182b2a2af09345e45155807201b28a9ccd10b4635128a8c7b50d39453e6278c5f0b46405c62e514d9a9240446ab514b97c640445f7508b8b1a18348458776a23b015405051118f6a1bd287fd0ff0dcd4046234911096e7199488e8b7293fb33445d7912301ba40424fdc9fd13f545260c180b1011e451e35387b30d354516040804b0141450e33285dd15e125fe3328b6715e605944bf51418cd2012c02681a0a27f00dc8998071041a1a3c00986790e4a0f824fec5dd13f944f622e84611a891a1e39780b10d0e1ac2899c6e30dd619e4342868f0e5a44ca89dc68122731aac0585137a1a60a1486e8ceb1732118489ac0b10d4e1aac33c86810d1e1ca4899d0f300e144c61c9912f81620f84355912d8f461ca2893c07d050a199489384570bfe2dcc579823120eb41d4159512b8cf244a635380b0a24f33546a4912308c21bac342872d07c20f941cb84b31a9e119c2a95125838e0922891c1cf04194486681911f8b460e5c1f3511d84622bca88dc397223312f41f351178b460f8288ad0630536444e0168248a223136c2a9510f88ba1184886cd07202e340a885c5c9072e147c20d5079810641e2872c9fd0bda27fa67bd0171a951cde39b90c92112439467b8ce4a1fb1afc09650e381da03cc84e8c5099ef1cdc872829d00ca199403e8cf7071e0dbc1b982e5060e02dc0d781a7186631dc87190fd029201d40268c0aa21303cc87d49b1939a08c44d8510780da000c09650f781ca115c87b50f5a1ea02c287cd0f9220b115c5d94cf78e6e439467b50e9809a01d2872d0c921120a7403286690cca0bdc1b7906d06ee08541bc80bd019606bc0d3801d0062071c0e8819f084e43946398c5317aa32646708d111a0e060c28f82551259439688290e513ee09341288bc8a1cb32ac87490e4a20b19a40cf8bd1192a31446378ced19e609640c1851f1259440e88080b0a1f7)) (q (ReplayFast.packedGroup 6 0x441463d80db029e01b434786910f661ed435386bb0d3a48a40568281050e33ec6739157240209241258bdb005a0234915c17f02f548a60d38c7b029e036c0d48d3724523034077812f097a34bc80b8d3100fe116c0585229834e31ec06d81a91a6e43e45ed80790162116c22a845f22e9489e67d82eb185d489605b80c90cce09e463490db058d488e14381cf00fa1ab43749221816217bc108521f8cca0a5c8b4521d81e601f419682eb02d2477c58986cca437460c56c5219829e31da85ec015016242f433d46fb8eda1bea90bc6250c3205540a7815b181630cc69380f900c6483469592170282050c0d5830ca42f12cc2678d1b08be02c435587a30e5243162d183e49933199464c8ce1010a431290ac2f92331484e63d8385064547b60e991eca423109c655520f8e520f7a906c063035a132c0a0520b884e341a8ffc07b23fd1c863d18720a413074c13b520781f2246a397c7170e5d481613e920124070a2c65c5201810219941308244a3ff0d740b487150eda1b428fed147016147ee02a826503a607ca85fc32d016242fc0b444e78162139c23851f9816211dc273c4e70d4d47de06d8c6ca3eb03c40778c4f20f230aa8f9cce1065a33ea8f8c085237547be0bf818311d22f628f6c665010a097c1234915829624528cfc3850629437e0e890de988f467c62351eb8caa0c7a8f4c0f900c606ac09f51e7865a05a28f1c0d323c5479601b803917fa2ef44748c06a3c7023403791e192e61a7a8efc0f3025947761968232a3b7120c29c8522a3b319948ec51a380ca468a8ecc1a723af0a5c1b951d588fe126a8e9c07d046546b68d680b0a3a3418c07d81a2a39f020c33486650036016402a91aea39b0aa41558b14a38f0a4c12451bb8cca46ea8e1c1fd2386471c46f51cb8d5e02c422a845b08be456c64251c7834e06a48e38c7b239319cc64751c7834e053c8d39192a38707f463188dea37f036c0df812d23732c4c36c50e58f1e1be2631d06301f641e48728bf3122b055461148e58b6207e233cc069233e471462341fd85de26840fe8c53189619e45c4822318ae313c17b82fd18b20e3460f814f11c919e662581fd18a646e45fa86690cce0184026909f033e318430285ff122a26040d98b15071e19e41c641fda3722fd40fe8aef80c2013480d41fd97122bbc8c581fc96971ca41f041fd83fa307c625814f11bd07f662c91b917ea018c07c81fd0192050446f8c4b02b6318c26591a883fb46e45fa80f9134219a48e18c4f0442313402c811b033e03a413582cb0b7e07f2577c2ef15de46fc5a591c30c4a186418691c58cc20c8a8e1c2ef05fa315a5a5d1bf1696307c0a78c4aa3831d2438b86a4a37f0bbc1728665052e312c1b991bf01b606ac0d78c1f18ca053c037868f0f661aec3988133025a12f4004801118ba405c62f845b0a82106a5a5cc5911cb19944724aef95de318c33486190cca188c14b8c4b06e606ac0d78c1f18ca138c2b48b4a95df2bbc62c4b0d8df61db43514aef98c619a43328c61189615bc2ae8aef06a22c328dfc03700762f048decc4d223b03a413582c691d30204074826b22392396472835111d146e68dc8b8911be312c0ab840718c546ee0ec8299049146e646f91b782aa312a8d3d079234d46d614a82148de31e6437851b3816241ce839806ea363006c02591af834605ea857d0af038546b63c786aca33f467c611815b1709467e0a981511719311e6238c8d029e2eda5a5c4b70ab22d2a177ca13233e0d6417751ab816e030c87451a98ce631928d3c1a9234b19cc624505788fe13f482b51a3852a1e5a8d0c7710ac1467e3328a28a33b087c65042ef8cca0bbc51451998cca0e141b742ef85de284a0bcc0830cca05f40bc8669005a006c07d81f304d6068a8b2d16519791f0e2d6821a8ecb1ef4386c7b70ec90bbe8cc8a9905de29e432186690e1a1c6c3e186750a6e150429e8a6d150614442b442ef85a6190c4d082ef040e466e2dd8a90a333190c3348a790cb21e943dd87b920a214dc29e856b1505465e2b087710cb51ea63d587a8a32b1abc058519398b241e461b5191a0f2315a3a6c7b70e99463e2138d30a3130924673518386f219948c49182a31b19948c48ad8a3170e1462b518986b20d4455b518386aa2aa28c0c6410a7e19d28bad15b1a6145ce22e8d30a2af020c3329156a2d3069c1bb5157848e091401680c920c545160e38246a0f3069483c50f98106199487c51058106199401b803917b6303487cc0fb032605ea872c14f02962fe2871c7bb0f724142868d0d1130d435e62885c918bd434615087371226330411190d1174141ae05b906aa1a30a8431086190cce181469183ff0bfe16bc872454d8a9a2e22841c27f050232e2836ccf319d6438c876506788be116c8b44ca38cca06ac17c837696e7089464949fb81ce45124fbc0fb2139262605b80bd20e1248e4918989177a06045e04989831a060c5fa492397f2312c0c38bc49237018c0d5908292270a8433c48b3a1a21e4635686e9016217dc10846f3846a1a0605890bd0de919f63d986f28cf3459414287370c42186448d80e10cfa1e44459807f01621a9c33c869b07fe16bc34080350096013c02890c92112244c4c4821f1792328c2178090922745cc8ab8bd08d031cdc30c8621123619f48b289230f2222cc070828500fe) (q (ReplayFast.packedGroup 6 0x19a4117819f029e33a48ef91a70442088c35f87a30d9a03cc0bf80c9199205ac0b4851f1a823264688822d035e47ca6a0c0c92402447465a8c95035e48746504ce9829e036c11780c919d2424c140828718a648046284ce9845e0324111822119d133260bf814f01b608bc664878f0d821b6c8ef81330382317c2598555202e152462e84bd18c933260a780db0d2a33240374ce9a37a314a664c6ad0cd208bc0cf80db0196032405e8665007a332480b84230872027c69d8d41048a114c67482870161332601d80c91956469c1118cc8a34f053c06d9119851e424a664d11d1a0d0d3e334822f033e05fc0a780db024e032c05e8c4f00f603cc8ef86bb0d821afc3d9878f0f461a3c35686cd02d205ac1a78cd1084610e49238cc8869f01ec31286190a3e33740d78315198a460c1a78411016108be06580c9017a189430c866520f2069c0d49119234e48a4117831523ee331466e8c6d249e495c65c91570492092c016803102f6109c0bf8cd100fe472c1bf924d197a4924900878f179a1a8404651cb829e493c8fb81bf237e1b6c8fa878f18021a8487c808d179908be8d381a920f247c492f891508c608ba48ac6690c32188c03e807f18de33b48c39017097a13a42b58cef0ab621ca117d1f12452469c0d3822f19ce31bc06d814f052202c435589150f46000c87e4915a34e47c4637814f01b6069c673925f245202dc06480bd0cca1a9c35587b30f461a6c36a86bf025a48ac076837906fe05ec670817f058e4994125808c845f469c0d39079017a199491f822f122a053c63d922517f20a2401b80fb016205ec353817f0f661a6c046824b04aa4984634422fa47e48a48d381a7045e000c882812d0512440a117d23f2452469c05e8665045e05ec076812d0d821e3c3569266845f01a411791cb034e08bc934817f24be48a48d380b10d4e1aac93287b30f46478c36a86bf04a204cc9318c72a4d30a2413f8cfa845f05fc92f822f247e4994933c28b0161499691491a70d4e1aac3d987a30daa1afc096813301de4894931c53f038148965e290f917f108be0bf91f102be470c04480d323c6092c117825501621a9c3d986d5244a49860e891cf03e5497e8f89229234e06a40d380b7019202f43328d37191e33cc06d814f00fa0a2492f80b10d4e1aac3d987a30d361b5435f922b025a0de41bf80ed000603bc688817b183a0b1c0bf90f9049602345f7525f8352497622e8d53202e11846a55229a45206a4172911919ba47c4679815f2386032c06480c3017a0854018842724b717246a95229a34e44640d380cb019202f4332922923ee3314636814f20ce493c92b8cb922ae0924125802d0062074c0bd8427192605fc668807f24b61ed434e808d179a480465e837f0506089483b525b8d521b5c0588353037d495e88c924f20ce469c636814f034e33148fb807d051246ca927c03700722f3487c8c00a48f00f4037522988c647c48d381a7248e1ca439587a30f1e1aac360924f19ce0a2c914524fa48e1ca43d186ab23e2495c63780db249e01fc92cc2910161495e0af91c30b92493a92ac37f056d494e06580bd1956405c2138ca7072212f41ef5251a3e21e5c64a5247a48e493e8f882e5234e069c06580c9018602f43328215005a00c40bd842702fe32146988ced01b6053c03e828901621a9c3d986d506aa06fa923d1f105ca469c0af91c30192030c2e4821b0b3a16b488d8cea8f2f03240618796a477167410b522d8ab611da892c0c9017a199483d820b224a30b288cd1a700d248b488c91cb81b6434c6395119a45a446483c81a70c4a18640ff831502be470c0d480c92396088c1108cfb1a2231cc64c92230f1e1b0436d9249249a48aa8e5d119035241e491d828d212624540a78bf9191e43e45e28079220e1bac3b691caa20f032405e866520f6082c8928c6ea127441c3b686eb0416003c0029092a45b44640d480c9017a1994916923b051a493c9238c8f029e441c3b686eb20f6082c8928cf2a20f1a5c3619106a49f48b491d828d2232032406d80d3178a43e49008bf918de052c077907b212e04b2923d22d0ce648ea87fd0ff041d48ee88c81a7035202f4332910518f634dc06d814f00da1a3c34987b30f461aec36c812d026603b429f9246a45b057c8e181a7044248b491d9239194148ee064922d044206a491d8673223a32d2926c66506a22a8a91dc22102be470c06581a9247602f433486670b9219cc8af8d52a497321480b8c82a4931b6c36080bd0cca053c096813301da14e4923c17b02fe070291dd247249548b6110923f03520de4916923b2492492e3398cb4a49306a4923d1ed248b19cc67952438f1e1c4a920cc6f23da31a291fc0db247b037c644523ba232057c8e181a924461e3c36086db239248ae05e8665029e48aa916d11902be470c0d380bd0cca31ec65080db029e47b467392230f1e1b0436d922b825a06fc076922aa233057c8e181a9034e032c05e91a705d648b463d8d3704460884101820701b633ec65091ed19ce01f423185c9016234c43559017084e1e8c69783910e524462856c0b1215a071291cd1ed19ce032c06480bd0cd2199c88e85c91a62457e211915f084d469e83c81a7234e30da91bc5c9185948d61bc923384960b1a918d201177d48be22d845f187e405c61e522d834e032405e866505d6) (ReplayFast.packedGroup 6 0x1e3c37486f9220e088c1108c7324820b1c558c1cf065a2a96125823289cf03cc03d84e71906322405b80c901be114c05891670d4e1aac25987b30f4615243a086e70aaa441c23b82230bfa0b3463944e780f6405c2648c850a92104420785551912037c2734aa18e8211c23a3c2eb249a0d4429b81270c321994311853d0a822a94550850f09c5179603b8c6c869f0d5492642a38cca2ac41ac8ad4840319cc662407785460d3c10085e500ee0b948cc8cc080ef1794151834f040206bc66e906722ba01dc1178c4f029e036c06491df237e1b040c1878f179a1ab49009203016117961a782a30402049c88a8cbc840306bc0a780db045e032c05e874717b2179436c86db0f461e3c33f86930d7e1ab46a0806d0446080c1008c531a2201ec07980b1002a116c1c8920a9a83053c06d8001000604bc6a082230406344405884bd08aa116c8ad8d069a83053c664c0db00e517965ec8747035e053c06d81c51a821aec36087b30f1e1a3c38086ad0dd233240368001000a1794688855b1a15179614082b7016217941064cc981b608bc111820318a601ec6644d4181b6053c0e28bd9035e08bc6a0822318a63444079853f025d350606d814f037e05fc0e28fff17b206bc11790a11a82426438150a1989a319429f812f01da03bc5fa805902353ffe3328bd9029e036c11780c9017a0884565868f0d261ecc3d186bb0db21c0c0e281bf1a82314c14082b1049609341228c509a8305fc0d780f30302060c097853f1a222fbc60e8281056233a6125898897b31d1c17281af029e036c8cc8d2b17b2327456586930f461b640e2855b1a452f661178c5700f6053c06d91ed23de339485082870162115422d845f22b6347a3a3c22f23961d1c6298c57070a33a23a3d1cb029e036c03d80f323be46fc35d86c102fe060c3d9878f19d21a3c3568acb237a0e143a34acb844200ec036474797b223a464e434f8546053c06d822f069e1d1c8e58acb18b233ec07991df237e1aec0bf81830f662f6c347806f11d200ec6504acb869e1d1c151814f01b6032405e8665051a424c1108acb048a350407991df237e1afc0bf81830f4633a4388838d06ba0cb45e888e91929350611780c9017a199412290dd238631440e78c6108ae1724058914f0d5645ec1084acb8e8e053c1a780db051a424c11091cb024e189430c8315054608bc3108acb2386314c62691ed18a233a416090d70b92405c8a785af0bba2b4a565c14f01b60a3403d80f323be46fc36086bf0f1e1e8c67486ad0e220e3416080b106ba059456485df15951d1e1a78127045e06c4151814f01b603246278cc501e6477c3a391bf0d7e2f340bf81810f46300438889891a8232e41448357865a0d721a7c127045e06c4151834f189e33140c283569a83092c9008265197a324c141822500760ac403689730e050d5e3a38bcd045e313c151814f01b6032405e8665037e19dc36d8357065a1e3c65c87050492091490081d3049632f4649822505611d1e1178c4f00f60a8c0a780db019202f43328183037e19dc36d832d0f1e32e43508245049600dc046467781e601ec8fa8168869f049c11781b1029e036c33482eb18b203cc1a7817f033a067c6a081bf00a60e3436c86db0f461e3c34986bf0e8e04bc25985490aaa01bc05b80c9017a00ec01e8ca11a5a09ac05282cb085210e42fe8d331ffe34c21a7c22f05d6316403d918901b6049c05b80bd1a6619dc01a8037007600f45ed8ca11a5a028405188e9049610e49138d3104460a0422890768547053c06d8127045e02dc05e866506f20a8c172836f069e0bac62c807b1a8246246998677006a00dc01d803d17b6328469680a311d210e49138d3104460a0422891f7a1c201ca33bc22f18b203cc03d81270362053c06d80cb017a19a4037868f0f6619dc35d8015025e0e4425984270a9234c42b78395072e34b41fa8d2ea313032405e8665038e073c8c44d41829e036c0bf91f703821b643d186931a8147de117866505ca0dbc1758c5901e6049c0d8814f0aaa1524259812f0d761ecc3478d418cd208bc0cf817f0cca0b941b782eb18b2049c0d88537029e036c03780730076088c6a09226a3eb1b3436587a30f6a1afc36b812f234f07048afc4b30aaa15221a7c3790cca0a8c172836f06aa3312151c379029e036c11780b701920d3c6748c4f00f6477c35d86c10f661e3c34d868f0d5a45ac05882a3192600ec0368225197a0b1c902824b23ea2f32151c0db016e02f4151806d006a00dc5e688e9014232f41329082854708bc627807b06f2036c05b80c9054632f447482c7179a092c88cc03723e933a611780cb017a19a43338ce92396469c62991c3223231348f6915f21ad44660a780db044244628d3d1cb19d2053c06d807b23be1aec36087b30f1e1a3c35691a717aa46f401b822100d9472e0a780db04460a0484951a7829e477c360878f0d761ecc34d8ce9234e036c05b80c9058e092c8fb828f239547de03d80c9017a19940e3800504922f448fac1830119472e03d8790a34f053c8ef86c10f1e1be403d80db016e03240e78287058e092c911823499d3053c06d80b7019233a403d91df0d821e3c35686e90df2469c1118221237a4804163911d049632540e78287244208d28dec0c919320a1c664d10f01610d3e1bc822f0cd2067c1a78ce900f6)))) (q (q (ReplayFast.packedGroup 6 0x17a40588fff20ed26e615582ad137126c603b91250e6e0e348f8822f0cca45644d88b0915b62c541188c5119ce19cc0b3816506b233cc0d68c2d22bb053c8df49b1a3e219941bf82a91362339a8acc07723e2449439b87b7071a08bc8ac90dd21ea17cc58a515986fe456422b845d08c245d28acc37f045e316403b91f121ba41d40588fff844a1aac6508fff0f461e5c61b86bf05ca4462892c6670c0944660a791dea22b34dc0d68c36a20f001403850a186fe0cb44f450998b6207d27ffcca11a2a0bf43cb47b7a4d20a0c6734791a1ba3144273c1cf17b101de03b81ab09ce17be14782911989139e91f80770356139c11785ef19ba34dc632879119e60cb492e87b699ef33dc6a947b78f2233cc0e7822f18ca01ec06580bd01621aa435587b50f461bd439482390b92354c80b84271a960e4488b4791845e319403d80cb019202f433282490062074c2138cb51aa6088401d845d212917be91f8077035617bc3c887b70402032484c8fff0446088464c5099835619cc8c44fff88c601ec05886a70f661c040d58bd90ce6032405e866519ce33ec122824b22b11ede03b81ab045e19cc62c479180ee06ac2f7838d08c608bc03e8791189e31646258c53039e088c1bf87b68bdf118c91f822f019602f47ff91c3189e426486e8c5121ae02c42e49017084e1aac8a785ef18b9426611780c9240247b45e08c4d00f200dc11090958162419e35387b30d1e01c27ffc07703563ffc3398c7a9fff118c91f807b01621e4435387b30d3601dc0d5867300f6032405e866519ce0914900824b22322f6a7ecc67319cd1e4691f80bd019601dc0d5846300f602c43c884270722405c35587a30e523f64636911719053f6603b80bd019606ac231807b01621e4421184290d4e1ecc3a086731a66156c23847918cca19cc3c88d308d4719943518c7a8d5f172457546a3990a0cb42e4851f15d501de2738077045e032405e8665183e30ac624807b0d4648bc3578c2d049200c40e98c2704420a3c7ec8bd901ba034c9188c2e9fb3032c06186190c4616742d18c3d07e60fec2714bd9a1020832357c07718560a1c2738c49245e08bc60f86650d5e30fc3c8c51f0e8f17241958aea8d5f08bc60f807b019602f480b8427187a0e442d183e10e521e8c35580b101b6308a273c077045e189430c8665035e06b418a8c37183e30ac2738223044230bc61391ed185a0cb43578711840e17b455446af80ee06b461584e7044630bc1178c1f035e30dc1108c2723da30b419686a300f60a3461180db0d5e1ba631086190cca08e457886f50b5e1ed480b86a9187e1b8e22e80b08d5f06b403b8c2b09ce088c617822f183e06bc61b8221184e47b4616807b051a308c06d80cb017a17242f98c3f0162405c21386ab187a17be1c885e58f462d2a273c077035a30ac0d78c371846189430c831509ce460c1a786a3045e307c03d828d01b61794375876d0d5e02c4208845708c2456c61f45e5851a0d5410544e780ee06b461586a3045e307c03d81af186e0a3461180db0c4a186418a84e7041a17bc61785a3187a405c61f845d01621a9c35487b30f6a1a6c37a85e5185a0cb42e482388bdf1a8c1178c1f00f630dc150838d231a17bc3db46a3819202f433281c7039e092461644e780ee06b40d78c37045e307c6158c2301b6139c03d828d0c4a186418a86eb0dc61db43d986af0e021a8c913838d056e3f648c646a3835a01dc61180db045e307c03d8c2b035e30dc14686eb0eda1abc05886e70f461bdc35185e5185a073c19685f30471179611781ad183e01ec61180db019202f433282452402092c88c8bbe89cf01ec14680cb019202f433291250dd61b9c3b687a30d5e1c44058835d065a30b41248031084e0d5e22e8c3e80ef03243128619024e01dc2f286e90e8e0d2c14682eb062a1e445ec8fff01a6419c2739107178a1b9c90087a318de1c441ab50678696049c11781b09fff0d2c093822f03620bac146879117b2139c88386eb0dce1db43d186970e220d7419692411a8300ec0384c8d88ba118492544e785d62f641a5838d0546139c55b4c47849609125ecc22f18951e461178c4b0442088c175828d00f631cc91f9241039e0cb41ae87130f1e1e423a3c0770e8e31ea588c5c919cd1ede14780dd01621a9c35587b30f461c0437382b7041a17f42ed859d16211d1e03b89a7191e17941178c4b0f6e1d1c1178c4b00f631dc1c28c7301ba31cc2319185135a31ba3dbc22f189603cc03d8223044231dc639924117b24662374c077045e1ba44d387b71895269e0d78c7a8f6f03cc03d86e906f2179403b8665191e1edc1118221134e0dbc63b8c7324822f66172923f050e118c8b384b7191a198490949a7816e03248c48cfb19420b1c8f6911d2472092c6738bdb050e034c23186f28f6f01dc3748c8f06f21d1c63d479d8f6e1e7430647478bca01dc332836f05ca0a3c0798747190a116c03d91070dd61db4357923d01611d1e06580c9017a199480b8427190600c425e8249026a31bc3608287212a41ea374c3790bca01dc093822f0c4a18641a582eb062a49348c187471896139c37486f98cca0d444d346e980f60a3405b80c9044608846888cb5058e47b488e824b19e62fbc6ab81cf065a034c22b86810465139e03d82eb051a049c05b80c900d2139c62391df0d82) (q (ReplayFast.packedGroup 6 0x1ed437a8b1517f3352c64790170302060c6a98c1d17de17244c4824b046d2c56339898b9a5e34dc80b851f1a6109568c3851f19e50586117807723e24374230816118a22fe4933416182c2199412a8aeb0bda177457485b915d909560b0910b04aa262c58a81af134e456461b4b15a2161184117807723e2437458a80b10516482c0798c2c962b47944c5d10b08c2058c4c581af2416463a0b0c16122160954230822f00ee47c486e91f9162a02c490e83db0c32188c27491a4962b442c12a85e9045e01dc8f890dd0d521ed4365816b01e62c5461b51f982c2442c12a8461045e01dc8f890dd02ce47e4058920b243b06bc908c28b19cd482e03b91f1019602f41458c6f185a33cc25e851f18fe33b436084270f1e0e4439583dea3f3095435386ab0f661e8c36a86bf23ca14dc0d791a7934e44540a791a718fd479635587a30d7e1a9c3d986d5221617a403b822f0cca06c486c8c7723ca43560a781bf21aa477a8f2d10b08c201dc06580c9018602f4624851f11ca30fa885c25508c208bc03b91f121ba049c0d5911519ce0a2c05886a90f6a1ccc8f2910b1a614796117807723e24374230825519ce0a2c05880cb0192030c05e88e482c305940b0898b035e262c0d583db00ee47c430c862309d2463c8d2c28b185a33cc25e85f51681463e4c581ab0bd201dc86c8461045e47c486e80b10d561e8c35f8c77186631fc25e8d2a931705fc12a84610bd208bc03b91f121ba339c63d828b0302060c0588c0d17b61aa447489890f6a3284125867b0dea262a12ac461045e01dc8f890dd052202c412a8bf899d34374674816f01e64692674c32d24893046117807723e243741198237039632d42e4925297f3118403b80cb0192030c05e91cb11cb463c2134255845e01dc8f890dd08c20a4405886ab0f461afc35387b30daa0954472921118dd239612a822f00ee47c486e8461052202c435487b50dea1b2c19688e502d11a8e214842284ab08bc03b91f121ba118414880b10d521ed437a86cb0bd202dc06480c3017a05fc12a86a312462f7c19691f902de003c07882331822092c02b80a097bf31bc0c08c028d470954117807723e24374230829101621aa43da86f50d961a8c196816f11cb004400782330496482a351c17f045e01dc8f890dd08c20a4405886a70f661d0434785e9016e02f46778c6f03062f44474805301463254214803b08e206d4037425582fe08bc03b91f121ba118414880b10d5a1e3c38986a90f6a1bd42f482a102ca239412a86a3000a00ec8f28c95179233a411946a3845e01dc8f890dd08c20a4405886a70f661a3c33486a30ad606b45ef818518462fe4909c14b00dd2f7e351855500ee47c411790dd0522118405886a90f6a1bd40b285e90d5a1e3c38988e504aa05fc35387b30e8202dc05e8bdf030a32245e280a3085211c2351c07723e208bc86e829108c202c435487b50dea05942f486ab0f461ab43c7871311ca09540b1817f0d7e1a8c0d685490966484c90e8c2317f248860a5812ea43b060463f8bf2a42708bc03b91f121ba487463f8bc518de484c634521d985a2efc613921393122a960e58aa498ff053c0974255830631bc63481cb04aa08ca351c22f02ca05fc1a581b10d4606040c18c7f0ce6307263fc0f902362f7e03b91f1052211842f4822f21ba02dc06480c300b6014c5e891f917bd1a8e03b91f105220d2c23085e9045e437406580b70192030c05e8c6f191e47e43518c7f073a109a472c17f00ee0a4411780b70192030c0e888e9042e085449182e500b20d741bc88e50599484633b9244a41708bc03b91f121ba118414880b10d5a1e3c38986ab0f461ca42f480b70192030c902c3e10b3a480e10d82c705ca0de41ae51f981621ab43c787130d561e8c39486a90f6a1bd41c983e10b3a085c10d81c705ca08cc91a835ca39701dc8f8822f237f435c8e151bd8b92106a33bc22f00ee47c462881ad185a053c8ef8677069a06fa8c7c6ab0f461ca41c8803124760f828bac2e5042945660a78676a24b156c8fc50fd934e323a7ffd0d91a552c5686c8c328f2f25cc3a245e980ee17a43cb873719f51e5e2f4910f0f2d2c262e48239046e003c1a4816888270a241968011002605bc20982388f2f08bc03b91f121ba17a4670828901621aac3d186bf045e17a4629807723e23384196866718e619cc68881ad185e053c079812d0cee0b940bf81810306301c5ea879704ea26224dcc6731a2117a62f480770e6e31ec584807723e21cdc3db85e9045e43743328c8d01621aac6258c6f071a1e8c1968ad90e5217244dc4b0980ee17a439b837b18f526e664680cb017a17b46429017084e320c1c883e09363405c6a9498b80ee47c4673822f21ba032c05e803b0396005411a83910b92463a2f4c07723e2032c05e8667224a1cdc1c687b7136226e42f4837f055e339c68a8b090062074421382751a6217244c54b0980ee08bc62c91f121ba03240618217042a16b417282fd1a5e30dc230814f221117a689280770e6e0e344d889b923e21edc2f48b088cf31e8c87e45e9845e01dc8f890dd0196032406180bd0bd241dc1128679042a49448c6803103a217249084679845e01dc8f890dd0bd202c4356878f0e261a9c3d986d505ca0d742ee81fd160e0cb40b28ce5037e0bf433c4b09845e01dc8f890dd18b2) (ReplayFast.packedGroup 6 0xa5c90890a10b46459289dc98b222e3312572d23f04aa19cc145822f202e118c03d80b10d4e1aac3d987a30e8244ec5729210a2cb45946604ae58dce1ca420c8ae4a42334bc66689ad1a0544ee231807b04aa19cc14580b10d561e8c37387290d4e1ecc3a0822f202e44ec905d01700ee199420c91e59a5e0dcc1c28d1aa2772b946a4497f80ee1994662897f06e541b6172837695cb0a2c03b866519aa34cc0e785a306ee0b9410845e9873a03a422644758bd2109a20cc0870a8214f41ef8471072210a42124255845e405c231807b00ee186433286230ce610648f8825519ce0a741bb837323f20b941838379185a13a463780f3097a45748b381650bea2b9220cc67308c601ec20c847504fa0a6c149898b198a33ec2d180dd044644d223ac419045e01dc33291f908ea17bc142828f06e632f44bfc385198111d60438665049200c4212842903a609141258619202e18842d7846300f6199c05886a70f661a6c3a091e723ca480404f86050a7a328c4bf847519aa168c6a44ca38bba178c8a1816512f91066339822f202e118c03d8cb919ce0a3c20c91f92276328a20cccb9051e09541178087019a108c2138429072210646774ca38d7e01dc332837705ca41b46168ca319c947e606e80d301be33bc685920117d5479e01b8090a3cb2f345f18bc9234f168c1109134845f147c231807b045e469c67686731a620a7414b91f523cd472e2598144a34f08bc28f91e4845f147c231807b00ee19941178ced051619cc698837705ca47d405886ab0f461afc37391cb234d47d606d8c84845f147c231807b045e03740698d0724022f9a8f3ccd11a0e26b611189aca3cb0a6c3398d30a3970c1c58a91191909469e14580770cca33443398d3106ee0dcc17291a6845f199404291bb049233440e9828f045d469e83d82231a3e0e1468351a588a2463e1cb83e0a1830e1469541618cca46ec1248cdd03a60a340b08cb4a143117c897507181621a9c3d9874108e5419e1118bd897f3094485047c387be12cc0a04693838e004c0e783e12476334233bc17f017603040c08183182a41c45f345e9804a033a20cc07b01be4302117ccab02c302c4110803b20cd01de91f822f02c201dc62e90172395029e196816e80ef029c117807723e243743328419035e06b460885e90d26405c33b87c30d961ed435491a501611f0e0b5816d01e60cb461b467780ee05840d78c11045e47c486e8bf90cee02c22f4c419035e029c0b086650f8617a48c79017234b45cc19685f315d5463e89e8aa588ae456a2f4c7c300ee058420c81af182206b405385e9045e47c486e80b10d4e1aa43d987b50d1e1b2c37a8733154a405c8c780f302de0cb463d8d31029e469c8de518f986e30fc20991bc954b34bc1968aa48f8701dc0b08419035e30440d691f117f21f0a20cc07723e21064608828b0bd2442e86c8ce4883301dc2f481612216029c11791f121ba02c420c90d9035646948c78c77202e08bc03b91f121ba02c435487b50e661a9c3d9868f014e30cc0a791a7237a347a8d3c00700dd46960b08d1aa31f01dc8f88ce488331aa43da87330dea1b2c86e841902da05ac00890e7065a34bc80b91bd1a61106605b80bd02fe439c8c78d2f18f6405c0c081831a6230345ed85c900a6106421480a2a31f19941968aa515d6405c8acc67324b5439e9228ce68d631ac405850d58ce6354a851c32d0b920d2411b4b159892147c61f49898ce6352a053c16100ee2c540d781ad014e30444c490a30d26405c8b9832d06ae45646464693835a06bc0b0822f00ee47c486e8c83187a1a4c079814f23e9428e8f88bf898230a2c8f8829119cd26260538b15035a06bc0b0822f00ee47c486e80b10d521ed436586f50d26405c33b898902d2003c07990e70471262658a80a70cee1aac3d186bf0d4e1ecc36a81af0a6e059c19691a68cef1aac3d186bf0d4e1ecc36a81af00ee47c4673867718dd1a4e61e8ceb1a5e03cc8f340a7962a06b40538c8d00ee47c40b08bf9015e05940bf85e9045e43740c0818308ae11748ad8c3f182a2f9c0a788e9131232ac125803b039608cc37b87a30d2601ba5fcc45d230d029e58a81af00ee47c405389a785224842053cb15035a05940bf81610bd208bc03b91f121ba02dc05e80b10d521ed436586f50e661f0c5529017030a269c64284130b92105c11b84290116092c0538bc4954b05fc64181810306304c5f188e913122a9465347c3845e01dc8f890dd01621aac3d186bf02c203240618ceb18de30b40a791df05ca1f0a58ac161045e01dc8f890dd0cca09548858b1503620a2c05886a70d561ecc3d186d50d7e2fe46088c4921aa323a608cbf900ee47c40b08255045e2c54145910b21ba147c8519017190a304461f50a382c208bc03b91f121ba320c61e8c11829e428a5fcc22f00ee47c486e81612216095414580b10d521ed437a817f02ca2fe40b2817f045e01dc8f890dd0bd205848858255162a0a2c05886ab0f461afc39486a90f6a1bd428f918f202e321461f8181030630545f388e91312092c608518f82c6320c61e854118fd2c5603b8161221647c412a822f21ba06ac4c5832d051202c458a86a90f6a1b2c37a8169001e08e43398d4b202e496a885c4631a9611744d84b1582fe01dc8f8816104aa06ac4c58289065a08bc86e80b10d52))) (q (ReplayFast.packedGroup 6 0x33a33bcd4f0b9219da584cbeb214233ba552c6cb0dea2c2233bc3db0c42186433290c119a907ae33b81eb154a11840f55235810e109c1ce80250846199c14a80cf01d23fe20f5c677010e08bc233842700ee153c21184290722154c25981eb051201ec05886a70f661d0435587a30e520f7c2aa847122b519de11780770cee48d491d923da44a351291dc45d0ced48e61bf8ad8a46b0f6c89e520580e6214e4d781c48cef07ac144822f00f601dc05886a90d561ed43d186cb0dea1afc33b8b091a8a40442348c3f0aa603cc25984c9025e054c6a84851a29a310a20cc07b083119de0f5828900f602c435587a30e521aa43da832d045e01dc33b855309660f7c349c6f50d9601ec008801302d20d24119467783d60a2403d80b10d521ed436586f51612214403286ab0f461ca419680cd0d2608cc1258677049e341a33bc0bb019a019403d80b10d5a1e3c38986ab0f461ca435487b50d96481403d801102d219dc642485187b607ac144807b01621aac3d186e70e521aa43da86f50d960cb403b86210c3219942d78b0919a2454c0e78bd90422450c42888530466088c1aa8af30496341c56b9035190a0f8433b801102d12c26196828900f62c228afc55508ed1b7e1ef915f08e107ae117807b03d61b7c2308aa48dbf01dc23385530966021c2138391004a00c480b834b0cca48d48dd82490bde0a4c05886ab0f461ca41ef86df199948d62338087084e0e442059187239648c639487a3245f1aac92c41eb845e01dc0f59225227907ae148822f00f601dc05886a70d561ecc3d187410e521afc0f591f119da3364675901108d230b42a980f309661324097815319e148a623b915f07bd472e03b922899b30e5c8f88cef234a0f7c25985490aaa178c23b41eb852208bc9008255239608bc148807b01621aac3d186bf03d60dee03b8ccd202211a4615855301e612cc264812f02a633620f5c085052202c435587a30d7e1a9c3d98701069601dc33281eb018a03342a984b30dbe40442648d0f044648bc123824b06f60ac2917c6ab0f461b9c35387b30d1e071c0e9820b05d635046134d0fa44e343c617922382a604ca36fc0850d561e8c37386a70f661c0414880770cca340c11186df0496091c01681c704160b94175813f18791b7e14882b106fe320a0f5c08500ee19a433282450492092c0e381d324461a9c3d986df1a06329c111803b03d5472e042829100f602c435587a30dce1ca403b866507b648ac66891531a0e088c106820f038e004c17282eb04920f9c61f80c5239548ae03d80b10d561e8c3948077072e103465e8c93019a48a62a984b307bd324e04286a70f661a3c332824903a6324c01d822500e110361cb808501621aac3d1872900ee19942d191a507ce12cc2a980cd0492342c0e3906684ab021403d80b1045e01dc332829323da428412282490496071c12a9225081a3512912c669244711a490ec5530a9e2f26264856e881b1aa43da867b0d4e1ecc34d807b194e2f8c01d840c84ab01ec05886a90f6a19ec35387b30d362f2401d921119a22f341cb8254a423168c1108bd897931aa43da867b0d4e1ecc34d807b19562f241cb803704ab09540465201852201ec05886ab0f461ca403b8ced1972482c675901108d24804616520b8b46469467752018aa603cc17584b322cd47e6175909295cb0a0c1468cbc883303cc1759166845f08bc20c90171a962b949008d431a6e3ffe7ff828b08c201ec0e790810b4648445ec4d43a40201ec196828b202e352c23080b10d561e8c39486e723f2482c6888d431aae199c33285ff0c0a17b457a4d4381621aac3d187290d521ed437a913507c208940098393196a08cc6a181d10b32017412581f6a417405c6a58461051602c435387b30d561e8c39486e723f2019435487b50dea1d0414a8d5724160f842ce8217038e17b411c520b8516021c1c88013084a08e421485dd08e547e61458d4b08c201dc31086190cca33742d781cf0b46084442883e505ca0bac259814518912b961178419202e352c230808700f633cc8dd8cdd051e168c8fc8ae5241634da8fcc22f19e603748fc82931a21482e04391bb19ba405c6a5920b226a48461118d10a417021c1498160883308bc20c920181b6323a89dccdd0c4218643328d4b218316bc851c5a315e142861499200883308bc6a9845d083234dc8508fff99ba3ffc39b50a1845e2b94679807b210226b4688508180ee199414b90c106e52b9603d80770cca02148dd829b19ba09241bb828f038e074c1728cb5044242041054419845e117403d829101621aa43da86cb0dea10648f88cf30b920cb48518239001e05a220cc22f08ba01ec14880b10d521ed437a8cdd083233cc2e4832d039e08e220cc22f19ba117403d829101621064688822315ca17fc6ab4ae5852202c435387b30e020dec15b4419810a1aa43da867b0d4e1ecc34d822f00f619941499201048a09245f7824b038e00dc206d1e7011a103412ac163002908be91f8255045e2b94339828b08c601ec05886a70d561ecc3d187410e52428439b898b083234ca850c46300f609541178ae50ce60a2c05886ab0f461ca435387b30e820a549058d3321b2348a572cae50ce6428406e80df1a660a5c68550a1845e09545728673010e0334213839104fa405c231807b01621aac3d187292276) (q (ReplayFast.packedGroup 6 0x168c2d7887f11022d9457480cf0bba0a4c5b38ce7057608c44fa4989872e168c897435782c207ac03b86250c322c144c484611a92405c808831506ae45ac17585f315912626231846108ba26c44c44b0582c201ec5e48b050bde02c435587a30e521afc11b837b17920584582807b00ee17bc05886ab0f461ca411b8553096614dc20c8850960b07ac31086190cca0304066846908ce430466a8d4f0b5e168c5b28ae90b920d442ee9201160a2d9c893c2c104892f260b084138ce6355a0b0c457082633140b081eb00f601dc5e485530a9e12cc2aa85ef224e188430c83db1396168c2d7872516ca1ecc2ee915e979307ac03d846908ce34bc69885a3072e46948f2872708371ed4399441388ae058403b86690836154c2a785ef1792104a558c0850526033a209c0770aa612cc03d80b10d561e8c39489cb0d521ed439986f50d961a9c3d987410d1e153c2aa8ccd08e210a42098d450dbf021c211441383d601ec209842d237a2f8c8508cea883705840f5807b08d2119c2f780b10d4e1aa435587b30f6a1e8c3a087330e52106c6668cd1072e472c36f441b80f602c435487b50e661bd436586a70f661a3c30c862108d216bc23381eb1562351420d841308292ac60f5866515620cb4655c5a315d12ac603d80b10d561e8c39492010b4647b489a91a5044232aa0b0c1eb00f6058469d8ab1241534ee22a845119ed2ac60b085ef1312329c03d80b1202e1aa43da873303d601ec5588d3b237a435269dd0170d521ed439981eb00f619cc69d4ab18d521ed436586a70f661d043478ab0a42302c435387b30d1e01c40028bd8a41f0b0c067520b9a5e405c69885ef01621aa43da86cb0e664794008816f068605aa8f2d1bd082a339c21690a117b534ee6a98cf3082a42842168bee994f19cc66e4ab183d601ec003801100de01c40b7816b04420cb4334856b248206d45af85dd08ed106e14680bb018201ec214842b085a34ec5f190a100ae33ac55880a4882701ec003841300e233ac11091ed194d05860b085ef08a601ec20d80b0a39746f42168ce9997242845e6441b88a60f6c35587a30e52272c35487b50e661b2c35387b30e821a3c30c86210b5e106c0438423084e10a41c884730bc60f8220dc6690ad6114c1ed81eb00f633a41f091530b46106c66e8c6d0bb648b2674c1eb00f6001c008839707ba01bc0b58c85036a2d724e5c3db13960f7a0b0c45307b607ac03d86210c32058469b8cc50bde16bc2d180b116ca1a9c35585dd0f661e8c3a0872908ee14fc1f24bdf97b64284673416188a60f6c03d85ef08d602c435487b50d96472c2598161018e07ac03b8bde82c301ec05886a90f6a1b2c06680c103d6057c3328ce902c247b412484bd184e071c9088c2aa3971aac3d187290d521ed436586a70f661d0434780c108a607ac03d83df07ca0e440038011084a01bc0b5842908e206d42d18c6c97bf050406680c100f6199401680ed01f209240b7816b065a2f7a0f5d23f03d5457e3a084769393199c30286210c32333468185af044617fc4e451298a9e154c33486250c32199414b837306ee15bc1c284cb0621449e6979011099230dc69a80f302a641b60589101025d348e05886a70d561ecc3d1868f0e52347e037800707bd2bde3d1920e845f47c467741eb83d608bc03b85530a9e19a457ac50f0add08de23083db00ee154c259823713970e441cb87b922a60f923dcc087084d08de23091ca83d707ac11786210c32199c23482371a5e43043dc8d030c0a1cdc2ff8ccd0b5e088c4e4c9cb0bda27323dcc077019a19940f5822f08d2479411bc1eb045e11a431086190cce08dc69987b91a16181439b8cd50b5e168c11189c90bba272a3dcc077019a19940f582371a6609561b983851a4508de0f5822f08ce199c3328255046e18143dc87371a6233ec2e485ff06562bd23dcc22f0cce08dc30282550516119c234844f00f6188430c85af0f721684058497f95e6178c57a47b980ee341c66891530446449a2d0c6ab0f461ca435387b30e820e5c8d283df0b4612cc65e85490bfe457a11bc1eb045e119c4bf82371a62436468f4237a0da25fc0f5822f04aa0a2c22780bb019a031c29b807b0cca0e5c2e4823715e216842f18af50b86085c57b81c720a208e489487b90dee1ecc3dd87a30e821e9439484770cae13cc1ef42378b3a46942dc872705961ed412586f5046d41b6195825492ff07ac11782550516119c22780cd00f601dc33280b10d561e8c39486e712fe073c2d191a5042241b4698425583d6095490591f10e6e339a905c22f04aa119c234844f019a03040af86650d3a0914125913695e719948a18af2a26f442c03d922b1a0e334411185ff20e9442e142828f19791a760348ce11972088c2d1913684ab07ac12a91f12216339a12ac1eb045e119c234844f019a030403d80770c4218642d7869d24962b7c12a90a119720a3c343920a95bf19a43338089085a112456f524b8cca33b48a98d31048a450c1b982c115e52b7e3328ae10bda2b7a34ec1eb045e113c066807b00ee19940b2924b0d3a09548508ce706e60e146724255845e119c2278bd104aa2f32925c22f08ce113c6768cd104ab0a3c12a469d806e0e5c216808f0d3e1a743d187b50e521d0c36f524985d648ee2e48aa8a18311a46a441eba47e07aa5f5c065052a) (ReplayFast.packedGroup 6 0x17fc6558223010a167483a8bd9049645121bdc5ef00f602c435587a30d7e1a9c3d987010d46029c3338605040207ac33285ff0ce62bb41a882b704460dec66e46cb8d46029c3338605040207ac36591f1110e0cae6978ce70bfe405c1954887a3e2029c3338605040207ac44384691681221e3328ceb0bfe0cb457646cb83d6029c33386050d461b2c80b85ef019a030403d8665110e331469885ff04462da483a85c904960914673488783d6029c33386050d9611a406680c10cca221c1248245038e092c653807b01621aac3d186e703d6088c83b820b05ca0d3a443c20103d62d02365c6210c3216bc65546a3814e199c302820103d601ec67d8d03193a0a4404291bb016232f435587a30d7e1a8c4dc80770aa6136c25984c91a1d1a8e05384691371080605381eb0c42186433383db0c0a080439b85af1956168465e85a3046717745b24201939647c44d381eb014e199c3028c9d040201ec05886a70d521ecc3da87410e6608cc67385ff19b2221c23986a31a6108ce4e591f1134e01ec05886a90f6a1bd436586a70f661d0434781eb014e199c3028c9d040201dc579832d04652bce2ff84770ce615542a78cf29397029c10081eb00f617bc05883db0c3218842d786670c0a01dc35587a30e52272c259855315e632ae2ff85a095e726e467d432b9a6217245b4420183d6029c10091f10e6e199c3028c9d134e01ec05886a70d521aac3d987b50f461a3c36586f50e522bcc195823383d601ec332816f15da000c0078071055608ca64ec66523e62bac608c5dd15d92bce333860519ce33842ff8b690ce617b467991a508ce33b234ecd11097a30ba2d0cb690bda2d9a100c0a72216033403d80770cca02c434e86ab0f461b9c100837705ca45fc8b24201814e442c34e822d00f602c41ed86190c4216bc333860503d608046088c9d19ba3314233832d0b42454c5794c1187b6186431085af0cca32f48f98caa8403029c8858c110402327603d82230b464842608c67319f51a7605380cd018219940af869d048a0924125803107b601ec05886a70f661d046088c9d226e11aa64ec425085232262ff84728d3b0f6c34e4c11997a469c64c4161a1060a1c65e40a780ee0584053844f08ae118c22e82559aae353c91a854e814f09540b0829523e201ec03b8665014e0ddc172830719de0a2c05886ab0f461afc64491191885029e053825502c247c40f5807b1792304405886ab0f461afc69986731a952f268608d33168319cc4fa40a784aa058414a91f103d601ec03b8665014e0ddc1728307179234ec0798b41193a154c11784b30516459a5e4c0a702c201dc14a866506ee0c1c172825523e207ac03d8d3b168232742338cef1a9e0a2c5e44b4187b61864311853709d22d0269dc0a702c201dc14a866506ee0c1c12a8c42979302c466c841b0d512d0603d80f3097a2d042fa9166814f09540b091f100f62f244d380b11a6619cc0534bc984aa05848f8807b1a76269c0588d330d521ed4399825502c247c40f5807b1792350c2338cd91a9d34ee12a86731a6523962a9854f0e8f143c272425584aa058403b82950cca0ddc18382e521b247c469d425584aa058403d807711ca304405886ab0f461afc3a38d4b1a6e48946974d4ba3e207ac03b866513ea154c2a7923519e20cb457585c9247933c62598ceb09b613246168cf101e6054c09749f58cca352c6799017065a1abc6a9474782c223948f881eb0cca19cc3a348e584aa05848f881eb00f601dc47289a701621aa43da8733014e339c69b8cd90a9e48d469840a78d561e8c39486a90f6a1ccc365816123e207ac03d80771a86154c2a784b3246a0f7c4fa8011014d350e0f5807b19e6350c66c8d5291cb09540b0829523e201940f5807b134e02c435487b50e6619cc6738cd91a62021c472425582c20a548f880770cca09541bb90d905ca0c1c69dc07b19ca0a2c05886ab0f461afc619921923bd346e8dc81c499b30e5c8de4c9d9ffe33ca12ac25502c247c40f58665193a1d1e6738d2f202e1d1c6984c9d82c247c412a81eb0cca19cc63b832d15d617242f68ae90b5a352c2338d4498ef33cc2348cea84ab05848f889a703d601ec05882550d521ed43998c771a6e119c698839723c931de0b091f1134e01ec05886ad0f1e1c4c35587a30e521aa43da86f50d96095405d829500ca07ac5e4832d02de004400783e1046616741259202979347c4679846713eb1aac3d187290d4e1ecc3a091f119b233b212ac16103d601ec03b80b10d561e8c394867313ea095468a49f58a6e0f6c30c862309d230dc25e8b410bda0f9212ac29500ca0bf48da821b005a16740a384b307c9058603b86250c3219940b0829706e60ddc1c2831104aa27d42318461229927d62278453225234ea440c5c919c9095644081610cca0a5c03b8254910322040b08665052e01dc1b983851982199414b807706e60e144fa92251a3527d658286690ad627d48404b0580ee0a5c3328373070a31da4fac07b051e02c435387b30e8207ac2ad8b5f0bba48b2440c1610cca0a5c03b8373070a220466049b198da19a42b58cdd0ab62d7c2f68b5c910301dc0b082970cca0ddc1728373070a0de403d828f0b4602c41ab86a704421ecc63b8c9d0daa485c8f781be86af43fc058416182c20d5c699487f998a188430c866507b6))))) (q (q (q (ReplayFast.packedGroup 6 0x20c03b817d01f641e46708c03185a0adc65c4423a4d21edc67042eda47e300c61682e78072484a15bc14b22a904c605391c300ee19940988c592326020c0be9105005e03ec606814b056e01f414585c91a62109c227923f23650ade09882330526339a098c0770cd2199c15b813123e20a5434289ab010e108c21385e917d504c615b80a700ee19941738131010e405c2138c5d005e05f2098c2e70bde0adc05391c300ee1994176808320f242ac0be868502fe03b407d82930e4a154c25987470b9233446a28c3f182a132417580390296354409886bb0f661acc089849907ee34f23a3c48119d91c9614984810d8319cc67b44818cca020c03b817d01f603b483c80a7238601fc22e85c91972300c616814b05d604b4360878f0d5a02c406d8c6e85db029c03b8c5d244a46a2173c5ef056e029c03b8665110e154c25987470816021c2118427085200c40178391073a418c62d8c4f229e00f423083e70e4a1c9c39687b30f6a1db438e867b0dd60ef41dd91c7014e470c2ba90dd18a2073c891917f002a088417682e70902422a3a3c2b700ee221c2a984b30a9e0f6c2f786190c46272483c874693930f6c89e80a7189e317c4d585a3072e47b41f38c4d0e5a0724110876d0dd60832443c2b7014e01dc4438087084e00bc83191a8910f0adc05391c300ee221c342829322b24912342c6690cca1a124d5c0a7237d19e6616915d18dd0ade15b8679019a030405391c300ee19942338c611a9e05f42e4802d049233ba33cc413056f113c06680c7018201dc33280df13560adc4fe91f10522272483c817d005a03b407d821715d2102c80b9187187a304c03e814b016246d435582e50cf12ba61f7846a93fb26ac2f789fc856f033406080a7238601dc9128467056e17246a249fd81be113c06680c100ee19944e4907902fa00b407680fb04920a8c2059017230e333461e8c1300fa0bac0a590fa8547113c05391c3054601f405886ab0f461afc2e48cd1187e272c60a42a3889e03340608069054632e4616807f05d602c488091789393037c22780cd0182029c8e1866518ba405c86b8c5f23da4284122807f189a2f0412580b1007610b48a380909357033406380c100ee19944d5907902fa00b407d82911166085c2ce89c908ce037c22780cd018207ac15189f5987e305403e8039029646ca4e4c9ab1166031c33280c100ee05f401680cd042e1674124829101be113c873807d01621a9c35587b30f461a3c39483e1000e318c03748b38cca0334060807702fa00b412480fb01da41e44e484670522029c8e188b31386168c8b749cb85d645da459c0df089e033406081eb19a20a8c61f88b31829272683c8665019a030403b817d005a092407d80ed01be19cc1488cf319ba312460e88b380fa073c175814b1165270e2d18cb89357029c8e189ab23e2270a4d5c0a70522037c22791c3189e168c4d589c3a1ae26fe23391a89357029c8f690a1189a2f04110913e910f029c8d446cb851a32e2342c083215605f401080fb0d0a033a351c4bd24423062342c0e903450dee1ef832ba1861a3a119c0a700ee199462c8ce7010608ca15bc0a700ee199462e823319d50a8e05380770cca317c6768233a22605f20f5c07f0d0e4692053c0a701b6037463981eb014e036c58241eb80ee07ac05380dd01a6037c1194255998a188430c85af1a5e168c5b242338c4218643328d0b1a662c24196867315d6355c2e485ed1a9e2ba480b846704aa16ba117c37f15a908061a782a2814f029c1008684814f029c0f5832b045e1cdc885823306f601a431086190cca26ac4e085ed046217242ee89bf13fa405c2d74233845e0cac1008cef053601dc332837705ca0dcc1bc8cef010a46ec844824919aa092c0e382230502403a117c2011a6608bc05381eb065a08ca123c4b30aa508ce3328aeb0cce1814608422f840208bc100832b00f617bc05886a70d561ecc3d187010dce08cc1238d3303d608042f78665065a2bac8ad916f03d6088c15b9122848f0804699820119aa01ec2f780b10d4e1ecc380832b03d6088c3518247056f19942f685e315d60d4415b46a3846607ac8c3840b24022d02123c08501621a9c3d987010cca0d5c5ec82e5038e0d3c123824b056108ce03d85ef01621aac3d186e706560f6c11986a3065a331411185a322451a8e30c86210b5e07ac3328aeb0bda2ba2119c6190c420f6c2d785ef065607ac03d8665046633146738223010a168c5b28bd9038e177411bc247049641d2119c07b0bde02c435587a30e520cac1198cb90d4608dc65346a3819a324a119c1eb0c3218841ed85af00f617bc05886ab0f461b9c35387b30e020cac33282230d46021411985fd20ea0adc125834f048e0b940e3820a8467186431083db0b5e07ac11946a387b619948be85a306b22ba2119c5a304662d9a195c201014e342a100c457014e07ac333860506561cdc10085ff13860dee111916484030804053832b0e6e2724885807b197a02c403b86650d521aac3da87a30e661b9c1bd8ce1010a0a6c12483771932071c172822104150dee80b8d0703d601ec8de839507ee33fa195c0a70cce181410081eb00f601dc33286a30d960dec8f889a7065602c435587a30d7e17fc3398aed13ea0cb4678855286f717bc35180a70cce181410081eb00f619941bd8cc50656) (ReplayFast.packedGroup 6 0x109e6a780e319090d3e69980e318f50bb603b8b8d01c62eca119cced08ba01dc5cc80eb00c6058486e8c6f04660bb405880d5210a2f42176c45d0d561e8c39490e72022154c67584b3072e270c1f3423398de33b422e8161046602c4173c0e319dd08ce22e86ab0f461ca47ec8c77072e270c1f0420f8096427a0b0c16105120a1c66241618d96339a098c51f1a55029e3c786b880ef04c491f80a70e6e04c40b0923f014e01dc332829d06ee0c1c172837306f247c4043820f215605f4176817f01da1a12107c077026248fc1a780a782c2021c03b8665041e029c0be802f084e0334227910b05cd029e0b0820f202e04c405386210c32313c62e8c5304460a042d784610b461e44401918482c304c405391c300ee19940b091f1053a0dcc1bb837905ca0c1c24091f50466020c855817d02fe03b42e48678890304c40b080770cca0a741bb830723e2120433289ab010601dc0be80ed215605fc098837705ca0dcc1bc8685851619e2240c13102c201dc332829d06ee0bdc1b98481071e0bb6332808300ee05f4076802d215605fc098829d06ee0c1c172837306f247c4032868518c619e405d844f00fa42c405882ed18451206098816100ee0d3e332829d06ee0bdc0538c5682c304c4312861902c208cc83c8747056f476490f8385062108ce06d80a71895058609880770c4a1864332823304fa0dcc1bb837905ca0adc0419079215605f4188817f005a03b41c2824902c219e215bc665026201dc13e8373014e313c140918b18a508ce11980a70be6470a119c23302620b9c14d82b700fa01fc67642b7814e470c107813104660b9c14d840d01621a9c3d9868f056e17244d68cd085cf1994041807702fa03b401690ab02fe41e4098837306ee09241bc82e518c619e403e80b10d4e1aac3d987a30daa1afc0df812d184508ce10780a718a6317c627845d0446029c62f807f026246144d5420f8262029c03b86250c32199414b837306ee0e148c883108263029c03b86650262083c62c8cfb010641e40be8747005a00bc07680fb05ce34c480b8427084a34bc066844f08ce10a41198249134e01f424080b085cf029c10791c305ce33148f88b1085db1aac3d186bf22ea04b2173c131041e33ec053919318b21994041807702fa03ec606814b0e8e455434787b30d761a9c140807f01da02c4097844f08b612cc2a98d36841f04c410782e700ca47c42119017010e102c05380770cca0bb462e817d005e109c23386c085db021c03b8665069e0bb40be8747005e03b407d8427084a113c233842913721204058807d185a245467944818d4e1aac3d987a30e821afc6448c430d46355a176c0a700ee314c60f90dd01ba118405886ab0f461ca417687b907220f7c25984bd0aa631921a7c0a700ee41e462990dd01ba118405886ab0f461ca417687b9005e0e443e142ed814e26fa173c13115ca083c80b80870816029c03b866505ce443462e8ccd01ba41e40be822301f61eda173c131041e021c03b866505ce05f401784271166119c20942e795ca102c0538c53189e453c23080dd04460a8e9089133046f002c106420f841e47c44d58665010601dc0be80fb02621d1c83c80a723860a4411b8c3f182a33b401c814b00fa41cc2f980b0846f083c8f889ab0cca020c03b817d01f604c43a39079052201fc37180a7238647c491b86a70f661a3c2e482e71805083e09882a30bde08dc332808300ee05f407d874720f2083c443910c841f17bc09882a3046e41e43128619062a120422e9157049601fc332808300ee05f407d80ed215605fc3a3907901621a9c35587b30f461a6c34786bf05da083c9278c2b180202340a58bcd00da09945b9420f80fe02c435587a30dce1a9c3d987010d36092c05391c304460acc83b85db069e2f64107840f000a07241758091184e09945df42ed985e301c4e58cbc846f029c4d58c5318be3174627807f08ba088c06e8085014e470c33280b10d4e1aac3d987a30d1e1b9c1768c1f05d60d5c10585db038e08da176c22301ba029c17680f917ea46dc8aa42ed80ee019c09f82e5220e082a151c131054647c43a389ab0cca020c03b817d01f641e414883db227a0bb44fa8cec85db0a4403f80b10d4e1ecc34780a7238641e4332808300ee05f407d85c905d917a61bf81be881b341c2e48ce0854704c42f7840d0cca020c03b817d01f603b4016861920f21d1c1ed8623054623942f78131081a020c83c87470cca01dc0be802d01da03ec15183db227a21dc05886ab0f461afc39281310bde103483c88770cca020c03b817d01da1d1c1ed913d0bd21a748ab824b139121de311861907b613a431085af00fe30fc6a99153097a21da4e4c22307b6186431085af20ee41d42d19143069a0d5a34ecd07244e30bc34e807f22cd17a6206808320f21d1c332807702fa00b407680fb05460f6c89e85e9248a341c03e81cf22a6419a151c665019a0924151440d87b644f405389ab18be313c03f80a718a6037420691a88f6f30f43db8c12910f334461f8c1504461ede175814b21251d1e06d80dd18e517a61cb845900fe2b94332808300ee05f407d80ed20f202c435386a90d561ecc3da87a30d1e19ec35f86e7056e17a4392cc2b1802458c91045e98cca020c03b817d01f603b483c81cf002a00e46038bf304460bac83d42b78cca)) (q (ReplayFast.packedGroup 6 0x2f1406b80b108321aac61187a320221ca488f8c828dcb01ec1bf80e10dca2f340c186ea8dcb01ec375818308ba10640588bbf0d56452c3d183970b461ca41f3467782c219dc36586ba8cef0e34334819f0cee4722371d0e9124519de332837f0ce62fbc0c1832912ad0a7e5728cbd18e6443c3398d110e0201ec5ea80d501621aac3d1872904aa03342a984b3083230bc808912084ab02143338665218e0912117c161071a2b9403d86210c32199c14f86e5045e1d1c03082550102039c06784690c0a16bc3c8832d0cee1b8c35487b515491e466378cef06fe12062ff89ba84ab05841c686e50cd2067c3c8822f0c4a186412a832d15ca01ec2348aa50f6a1aa424086778cee35223c8c66704ee19946378bd106fe060c493834112ad1d1e03b866517322e342e4832d24711b9657286250c3219942068cbd19c247cc56c867306aa2a948c18d110f6a0c54372901122fe340a392c50f0ad11c0603b86cb17391bae0e1896512be1b6c20891ac8dd31ab4058422f82c20e3411786cb0cd2199c3328277033e1ba419686eb0e02147c6478bf917dd1c063328ad513d60dfc1288bc48dd719946398bd51a22060c28f895a8dd333845e88c6f19e6060c1bf851f12bd08be03b866517322e745c6854d065a08ba371c45122c11b2e0258061213d1b062a78af50aa5120622880b101ca038c639434f8cd215ac6708c6f19e633bc1bf851f0ab62c0a12ac54f0aa615bc2658315069d05863328161017a032412a8c5918be313c03f828d0d2647b4850824508ba31345e0824b0082120411980d5189512062168c6084ab01dc12a848107fe2e9234ecd331a6219a43338bdb0892067c216818312d51a16027901c8903095403b848107fe2eba240c66502c2032405e8685048a092c85091ed04aa01ec24046858c4a1864342831504aa0ffc360448187fe1202342c161035a09541ff86ba869f19a433386650892067c34e832d069e1b2c1758cd518da1a145e646cb8cca308c6218685177d1a766778c6f19722f44616842d03060bac4a64685830610b44ac45ef8ab62b9a1a7c66515522a8c2078a9e84ab01ec0b0913d0bde0d3c6988cc51a5e46241cb85a30d0a30dc07982550b92339c5ef91ed1942010400a867b0f6a1aa439380b12236035487e42558c32331469785a300ee2e9431085af0cd2199412a8af102ca25f48d5819c8d0b331469785a30c3218842d78669024e445463d851f04aa17246738bdf2142060c0cf8970869f18640b086210b5e032405e86250cca0d3c66891530d0a0c5461f82eb154e2b4419683510bba33b455a912715a51a160d690d4869f17bc30c86210b5e44f403d86250d3a0c54365808921420d3c371868519d11b8e17586e3065a30b21a7c665069e1b9e196923a8d8301dc5cc832d0d811b2e30c86210b5e19a43338449033e1b2c66a8bcd18da10b456f818306b22532365c6670cd2112437486e70d951a760b080c9017a19940d686bb0d3a1bac873416182c201dc3808b8882c3058403b87011749058603d866502c202141498245049642848f6870100ee12045d7470182c2021433282930dd71b0c124448188ba1202374c2eb18862efc1ac8ade8d971b2c56346e78b4635245f1842d0bda2afa365cad1081e2af2361c0eb0d451aee03b86b98ce62ee2357c4bd16311a8e0118679803a01d2240c077172a2ecc5c88b7d051a010421680d9046747f40484161a1ba19a411986930d461ae40b08d310b9219e490e83db87b6262c35d41618c4a186418a81610cca0cb42408cd1187e073c07982eb155219cc2f68d53042211a42a986eb09661db4361813489030cb43128619062a199433c86af0d961204373467988d219e2373c51f162a0bac66e46cb865a199491d46b98d461a4c30c80770c4219942d786cb174a34c46628d2f00c203ac2d185c90d720952365c6190c4216bc35186930c4a08cc18a8665065a1b2c6688c3f22a60bac55346cb8d461a4c312861904660c540b090dd0d951b8e33282eb187a48dc85146cb865a1994357832d0d8244f436586e30d0b33543428c6c8dc7073c1758c3d1846310c91b85a301c61ba2365c6690cce1994554840f153e101422146c180ee19945ca924917091a8e34986250c3208cc18a8ce7197230b4175834f244a4912240c55309923fd42a7434f8c4218643328ceb0b5e270c1948aa6846708cc349834f090240441ed81610d4634c44c585c90d7734dc63d86690ad634cc2ad8b5e8d4740441ed869321ba1b04196901107b6049c332845d0b922bac28f8aa5191e1ed435480b101c62142240c6190c4216bc24080eb00c619943518d31198a34bc43f85a30b921ae6578816512fa450403a46a38cd21ae433986a31aa51ae6334869d0d47153c2a984cb0add1a7619685c90ce644ea349d0d703f90d3e119844f02c2437433c9011069e34c46688d45084e0cb42d180b10d521aac3da87a30d262d2a1a7d0dd046619e48088537089e058434e8cc51a5e0d3c4c4469d824e0cb434e867710a11a7619686190c4216bc22786650b922a9457887b50d5202c40718c6d0b46320a33cc46b07b619e486a8d308cf319a42b5844f02c219e469b8c8f1aae1a1607190b7154919e628f8bc90ce631ec2ad85c916bd120603b86210c3219945ca8ba5175e0cb42e48aeb0a9a40442d790a31759) (q (ReplayFast.packedGroup 6 0x2dc0d78161082619940588297070a0dcc05b80c302f2421433280b1052e0e141b980b704aa0b1a0bcc1790162199414b838506e606bc05b807f00ee2e545dc8b9908b60a1c0e782c7049608d41ed86f482f305840588665052e0e141b981af016e030c05e807f02f2104e8f690a121121034125801d00ea0d3e03b8b89171a15345c88b7d01e601040c180d5011a05ac34d82ef8f661b220bcc66501620a5c1c28373016e05e416380c3210a095633382018d0a09e20bcc0770b922e620b0c0b10cca0a5c1c28373035e485460f8b1502c248dc583833f15d5058605892150cca0a5c1c28373035e307c58a8c230cd242840cf8bbf0306257c19f895a81630584058825505cd02c60b080770826058403b834f02f20bbc8f88423071a058412a807f20f201dc5ce90d3170a2e341bf8419170203bc0a4842703522ee422d80b10d4e1aac3d987a30daa1afc0e2812d025e0b9429c8200884f01dc83c8b8500fe42ac0bf81bf0db21b6c3d1878f0d7e1ab409780b10966113c22d85531771106603b8b99173a199c33290f916fa09dc128832713d1104e12a8ba4869f09545d742ef82c241e43128619062a05e41c6831884ab09541a780610cd201d484f80b705dd095607d91ab20c508be0778149025905e6117816102f201dc5d2834f00ca406a0bcc22f00ca05840bc80eb04a905f62e48cf282f308bc0b08077175e01dc8f88b9908ba0a2403f82ed01621aa43da867b00ee01fc04186650ce62ee40d4922502fa05e45d680ed01f62e441cb8b810396011400a440d8cca471a173c077174108be0b0822f00ee0b9c5d2434f809a020c334866523610bbe0d190aa845f058483c86250c320c5411782e781d6018412ac0830cd2199403a9085003601348d7422f85de020c03b8665175e17245cc8293049200b483181a90d7105860b091f10d2608bc698816123e2339c2e48c7b00ee2e94032820f0d3908be117838d02c247c433282551a0e3214676837f065a2b642ee85ed08322b6a14fc1d103f109560b0822f071a09548f8834f065a0b9c14f806500ea19a405b80bb0d810d3e33386050cca33846378cef06fe17fc1948ada853f0d3c339832d1a22323c1bf829e85cf19a43338665009a012c8a080511246112c4ad895d081e256212ad1f100ee1d1c5ce422f845e34c40b091f119ce172403b8ba518f619a43338d33080e101469a856f088634b42ae842b164108be12a8077175e05848f88ced134e0a5486e822f1a9e109c22b80b105ce03ac14a86a90d5a1ed43c786f50e26477433b923285cf0194340425582c247c486e841304aa0b9c05580eb23e2269c14a8065045e17f42e48aa50f6a1e342fd859d08190b9e8f882e718dd09560b091f121ba095420989a7090208bc35d83ff227a02c235dc0eb052a019435486ad0f6a1e3c37a87130cee0b1c12591dd0d03071c2dc82168cef0cb4075829500ca0b042dc92028bdf0fc42724481a3e2269c677845d09020ffc6754481872e02c435386ab0f661e8c3a08729045e17f49144413a3e2269c03b8b9908ba2a941edc7b50d520bb4058425582c247c486e806500ee09545d28d3119ce31ec69b80eb08b6147c4d385c907b634bc66c87330f6a1aa405880d5210a2f6a12ad0d502c21aec8f890dd0d0a0952206c679042d09562098673191e038c22886690ad60a4412a867319e60cb42e481cb0d0208e212ac665192a32d4634832d0a3e17ba117c68501d60a548f880650cce0b2c842827882c308bc0b08c5918a60e34625837f081a314c62c86250c421864333860518c217fc4dd82550b5e0c540d69010883316e456b440d82c208bc62c838d18a6312c1bf8c65189601dc5c4806118be07f4334866718c215ac2ad8b03081e2be41078448845f08bc0b08d3100f645cc20c8d1519f631ec0708cc505020e3433386650c0a34cc2ff8481010a103412282490496074c8ce9074881b0324066840c8903038414080b10d521ed437a8ce7039e172411a91cd139910666988d370a3e34dc63d8cfb0cd2199c3028d330ad6156c2ff8b60881b19a431286190a9e154c2b7851109960c5419042558cca2b6c1ac8ab8845f0584572807b0c4a1864332838d045e02f4064825519a2341c642837f01c219cc6a981ad062a30fc8c682eb153a0cb42f985dd19da311c87a4255845e032405e8161071a189430c8665083206b418a840d048a0954132867718da31cc6118c6905d6087c37c84808cef092c3128619062a0804572807b0cee0dfc070918d0822177487a46778c4a186418a8cbd244e0df4240c6650dd510363128619062a0e34332840d090231b46378c2305d61b9a240c66506fe463491b85c919720bac375440d8cca10348f9921a8833058433b89b8853f19942e48ad8845f05841c68ae500f619a41178cd11a0e32141bf80e1053e19cc6a984190d82113c37244199a0e3214070807b0cd22f9c0cf8255030603344b2854f0be61554857429f9a0e32141bf838d0cce1994676832d15b217743028ada845f05841c6822f053e19dc20c848100ee1b2c5c646eb86522a72240cae50cd20dfc37586c10c42186433384690c0a33542d784808dd703841bf807b0cd2117436086e5810a199406682450496099487b9077043e32ba20cc53715ca01ec334819f04aa03342a785530aaa12cc3728c6d191a) (ReplayFast.packedGroup 6 0xf4c2cd4b6789d6159a5b2c53d0a492d7e824876696971be43a14b418f4e196a58cc3af0b152c5608c84ae8b0316042bf8032962313e424e810d03452c2615d920e960f14542b34b0585821812581c07f00f22bb2579c07f00fa2b7a578c7a90f092bb6237843295d70a841c64ae9a3b62b9e3b38ae58f52196a56fc5750b952b6e23f852695b30a6c1999168846f1cb48969087046e44e256bc07f08ba44aa56ac01b03e522ce0df88b301192b4e02b80a295a31b7c3dc839d1ff12b2e02c81f8959345443934ac781be034c06e8e58957f0f841958070957b06340464ab985060dfc1ae4aa98c6207e2098c28306fe4654098835c954f14bc0d14aa5807a0f84551c32b00dd2a7e02580a2953b0694080817493fb175c22549f5834a04fa4f5c2eb025927a606c8043086202424e6c9cd08aa117c7e549cd9fa2114c7e649cb8b0e18b24e4c531138718cc33849bf810206824ddc5330ce126e6365819a936314d405243a5874e0e9431649ad80fa0a2485f49ab8a5a110a4c5d08f041905f6175817d212e082a4c4c1c91596423c105498188d205e24bfc455225525f603181ab019d25c601b843100de25ae8f0808e92cb06b409f495f80363ff24aec1ab052e0e1417c836c92b7115c83849598b9e19c24abc373129b0dd4496c2db0679249e2e8827886c70d8c06749238a16122c82e49158aba11c2472c39307bd22ce8a886d6910f004c1f04881935e070243fc431011d21de2ae81c090a318bc33848038ab212dc0e091b9025d1fb689590b28227126408947c3873605e23ddc02303e51ede17291668f6b12cc2ce817884e309c433847b3a00e07ea3d5c97300e11e8e0278ffc8f430e4c1f0479f807201bc34a86db21b60c621d0c3a100650e7e1d0839f0c59110602a8271088202923cdc06d2122477a3ccc04d1ff91e4e0908533033d1e460a083138ca20c32185c30b0c3e0c4a119c07904651e3e0728c8883d711640f5478d80fa47723c3c0df08e11e0622a922c8efb14dc48a477b850649523bac07f23791dce03c91e28edb0164809476b88a60f823b0c07923cd153603b854c8ebf01640f9416980f605a2048c079012108d603e823482d701ec0b5416f80f605ba046c0790119105e03f841682db01ec0b6441580fe1052047c079011d08e603e82388eb3018c87447578f561e7a3a9c7ab0ead1d263d5877a8cff1e8c33f47318f461d7a35bc7a30d6d1c6e3d987308e331c6c38c46ff8e361bfa3a3c7750ee51cfe3ba876a8e7b1dd43ac47398eea1d4a399c7750e7d1ca63cc87868e471e6439e471f8f321df2341c7bb0d051c5e3dd87808e2b1c5c3c947138e2e1d22384c7170e450b663b682d88e031e3c3b046db8f1e1b6a33dc7b50cf51be63da871e8dc31ed4370460d8f421832341c79b0c190b6638482d8802b1a0c00a467f8cfe005233dc67b00291bd603291b48dd7192482d46e7810a40aa372c08520591b8e02c90188153020405440a58102029210ac065042910860438420884b021c212421980ca086210bc065042d086e032821a849302141244241810a0902121c0850485091604282448673199419c44ab8c6612aa09fc063027d05160318144828f018c0a340a38102028a050c0810141050e03181428283018c0a0459b8c62166a258c633096112b631984ac895318cc25444af8c6612ba331c62f0cc50cee332833a866f199419b46cf81063f7a0bbc08302ed05d6041817482f7020c0bd4075881601d2206c08508191b2603b9170843b019410e46c180ee2ee235fc077176d1aee03b8bb28d7301dc5d746ad80ee2eb2355c07717511aa603b8b9c8d4f01dc5cc469d80ee2e52349c07717211a0603b8b8c8cf301dc5c2467780ee2e022d0c07716f9120603b8b88884f01dc5d244198db206fa209c15b03810fce031909a87b71574902434f8bae09d215bc28301c20dfc15842558096018c84f420f8bae110a0bec2eb23bd058603d816082f3019c1f9416182de08e487286ce82631db438a40758162189430c807520f20ada03ac0b1052e01fc334866500ea0ddc1b781ab035e04c48f690a12112067c12582c102fa05e40b0820f03f905860588075052e19941bb836f02624224160807f035606bc8f690a1049605f40bc816104a905f603b834f1709058605882970cca01d41bb81af233205f2098c07502c204c40589199052e19941bb8ac905ce06bc4e0817916ca081c4d88cd482f3188430c83ff0b5d04c60b081fd01620a5c332807502610586058807523322202098c377035e4664098407581620584837817901d601d40428679081905f60988c5680eb05e4058816120de05f403a83da841f083c209816519462602209c66512fd0f6e334819f01d643a44918946841f16842f18b6482fb02c4837820e80eb02c430c862502c20c440d586690c42199c0cf8075202216bc34985c9197231bc5e88ceb0306168c4b8840f089225a203ac693016205e40b0906f00ea19a40cf80eb02fa147c37187ec80eb01d42e48c6e84031c5c39c4075816205e430c862502c20c440d5906f00ea080212ac5dd0b410806058816120de05e40758669033e199c3328ce521d2248c4ad8231040224b203ac29701d6033c227807f0a3e103c66e8cf317de0a1c06a9149006a01d20bcc2e702c302c414b807f0cca0e141b980bd0186)))) (q (q (ReplayFast.packedGroup 6 0x1f8c3ee85db0fbd1f163e28513109521ae031806120e5212e42587c50cc2031c06185510042005c09080631cea416a425c5190f891fe643587f88fff2b2404747fd83f21fde2ea86708f8b17043e487f10f8a1ff400b802303f2428411090aa8f8b1ff406280b500ca018400b80231bd6370465387ff1b56170c2e082cd1b9607e46db821f0fee1f123ffc7f1209e01940308dc100c6364400b80230b8207e46db821f1b960e146ea82eb101d1ff642587ff0f8a13d484186490ff9364e032806302a6056c769484ba16e212c324908a9097413c84d884b0b76364c8599080a16f42dc32587c9105a13d427d88211112207285bd0b70b7642c285fc6030ce142de2e085c3016a03141668017004607e485b4edd89723b72552c393154942de18c902c9f171a5438085029edf3dbc1128f8aa167192444450b1901e081c41a50af843e08846e550ab80c60184851cee31b6e053c79d50838ffe420c27a88890ff94286032806300c2370484fceef029e3d1a84dc021002e422c44481210f9239c6032806300c2426c6c481591ce1426e032806102a605346bb508b90421f2427a882ca10b054c76e488980ce018c24584e4909716ec3e69083109613ec435c86b040e211a425c84b040e2222841c7ff09f61fe2824c6f90775364e3e684f51096222410387fe8f9b1f1482487cc90eb019c03180611bd6364c25c8de090931ff442482070b7621d2840c8751092081c3fe4ca7818e030c6538550a0f737440a88d8ca0e739d48398d7d00c6018483ac1491b1941ce0318e7500c2368273ad073029e055473a50739d22052c76a506f8422425c09a5067829e3d6a82dc0611ba536b603180611b2636b40a48d828fef1ffc0de87f6a093081c3ee504184be0b1a81cc8690f91389e7138808a05b01940308db91f1208947b64f73844608847b9502b9ffa007410a4d1f8d2a1cac68f501b8c4e18ac0f150198492404e16d8338a02306942678140a01f07247ffc28f04191cd6069845b0a3e0e5421784150e6a08044b987210d4a01c41de81e901213fd6090811b1fbf14cc2544fd988e21eae3d587449fa31144215841507761c8439a4fcd8b5a31ba7e5c1d904c61b9a7b4c4391ecf0e742104f63a0b208520b7c51f02dd2c3613f8b0c9ec3124478ac3ab0c593c0e00e811a9d270a1c108412583260492741c3ab08413a0639487689cb3050418a4e3391b6250c0878a5a90d31f9c087881c8fdf21a408787ee9c4f20c40f487f09c3f019410b8029019d384e3d387790b15383e33286709aaf122c328862c9aa7146482e4d518aea162a6a7c52f0ad5352e337819f033a014c0524d498e661dfa6a2c65109bd350e29e85209317175c04f8276902b262c038480d901a205269ec755098134ee0878cd09a6f07a42c84d358a26329a699cd331c2610ac7074d33885a10bc7814d31850e44aa697c511194d20361a0880c9a0f14b46834d2d8c1a345639c849a9a2314d42244d0f9d223a040c18dfa9a0f173c6734cfb81020064042802903f209e267bc081010a09dc13985d5193133c628a84a899df19bc13b4cdd8102020c66e45ef8c9a17ba675c52b0a122dca674ce8d030637ca673c08701021122672c1e919c315d42c64cdd8a5e067a66cc40f0a413356322904099a311f4278849c999b191409584f1021e130481c849c998b103c2e547938102009c00c80830f26066a65cc5370a4532d65548278993b09e464cc019005207e2346cc990d190bc631e82f09933326474981871c651a3664e8f1485e30bc432d868d0f6132be29e85228ec300dc03791e10ec132ae337819e994f19243314ca3831a06047134ca18eae1efa64ece83031a387a64cc181030637f264ac1871c79324e34383de991f0a640ec8216991b42440964c89852a31ba642c1df03c218b2641c62d03c20cf263dcfd709e614e4386876f0ac131de03e827f232931be0e8821698db01fc22d912a98d331a42ab855d1ec531a67e4855b1ec131966328fd30ab63d9a632c5570aba3da2631c0e904c20292630c2930485316e149825f03a6090262cd0e30f49315e2ba8fea98a711fc2914c4d9fd2196261fc063187d163e2ba858e989710b42158dfe98931a243d64aa395460f7a623ce0702a637b2621c7650a4530fe03384e0987b147c20a4b0d84a22c3237ec7150df930de02c8120961b023458691d2985f03cc0b44c2ba3c20232089c0470225309e042829b019d308e198836e983f03bc0798dee983b041c8304c1980ba30562cc81f8982701740194c118b063036327862c8153166c2e985d50151301e13f81cb049a08d2601c1a50202051a600d10302650db60d3833305360db2372c3330dc92fe61a58bf5845a0cda167c0e901490b2616780b905912fce1af82db066d2fbe29a8b9097c70a5c1bb4bdf840e3e3a5edc34b07152f562b9858c979b11f4276849c978b11f45e24bc989da14fc8c085610e8e1f025e2c4ed230212743a787be978314ac2544bbf8c6e415a092c0fb02e9047e092801b023d2ee61e484b0976f18643384bb385360dd25d7c7490f092eb63918434975314f42b04ba58f4e41325d0c74d0ef2162c305849a973b15042944b9988fa1d3424d4b958c6219c25c8c09f03452e3632884e89713122c2564b858a7e13cc2b04b81879e12c25bec7290b952dce24584aa96d3) (q (ReplayFast.packedGroup 6 0x297c53c8a83153246de56d8c6915cd46c68d891b70f713d7629e81b906aa3d728dbc27b047a16fc8d951b5821e415a8d9c01f03f146b68d68a30a3631ee40af801f073a0eac582840b04ca02a48d451afa07a19628d4c22d230646148d68347127e46a44a151ad946a28e48d4cadb16fb15d45be8768a34f0afc13d51a1943a0cfc51847718ee219725d7cbaf0b95316662c865aa33b14fc2b051998e721ebc82651938a36159a8c8c3cb0b3546364a48347147d2f268c08a6c978b28dc49b8a33178a063c5e443d787ae07c42cd518b92820d1c51b43cd879a00ca473c1b511cd462651c9187868e250a8c2c93b068e28c28c1c94722ff0d1c51e517d837a226a8bcc1d9053209228bbc31f071545d62d785c49f8f28ac1a1894891ef13cc47b4f5f92760d0c50e4ecb9d363b2c2ad8ece9d9b17b45494c6989d63b342ab855d18d2126474e4ecd9d9a3f1c2ac8f5ea2e728941a18942a28745bc8a1517189f213b4538516f868e0cfc49a5163863634928aaca290686251a578ca41147a28e4826857515e2172a8a1c93706862862766c4991d9a156474c513d89f213ec47150fd8d3a19c27ecc0df1fb11cd601d873487b7037c1ed4115808e0452873c0df153d1a1e22f8686996b19ac65a4d1f81be347a7e8c3951fa12c3606b8b0c8827036c209417d851a05f23c7c4570f1d07ae06f81eaa1bb0a548154d578c66355a862c461218921fe06c887e999b11f46664abd807e2af25cec483173925c606c89708f1b0a243c6478181c61e023bec1270ef91dee070877a8eeb11743ba50b7851645fa3b9c0370ee533c62958cf0a153076c8aa508380ba450a20ac451082940460d4913ca00b06a40bb4c5f807e43f262ec535210531460809010989f0d5482349f5820227d203bc07720091ede03d807f18be405c62e807d18a247c462786210c32458a0bdc66502f600bc85480cb0f72069c058469d8cca008c06282490042030c83190dd00c6018433c848101e6019c3568025018e1ee435c8459216e019434e828121ce1b042a984b30162434c3db83769ff706a47fd50b38a1a42ca367c1a90d9d45962e885cf22de02ec8b2516f8b9e1b7a8b5c39d095d45a62bd85ca8547168c1515165814a007c21251638b4616bc41b516188de157a8afc3330719457603f88791fae220a581c07b00fe2d94441482f8c3e0cda40dc5150add14a60e882148a4f0b6c18644338cde12a430e866284bb149c420825d00fe01e4294881b105e1da43918432905f20a4581882f22ba207c28a866f00f601fc29285370ad114a6581882f1052457440f85150cde01ec03f85d320ba20cc41d847b0ace2bcc29b87890e7e14a28aec07b00fe2b6c3b4872922ba01ec03f8adb0ed21c8c293884104ba01e4219c5ff08652c0e414807b00fe2c0c3b48b649607149c42087230e522c0c8aec81b0ba6208e4198af310751e2e5738fd68a4f19bc03d807f00f2173c2e6883b103620cc57987890e661cfc21a83af076a207c8ae882f1052149c7eb847b10461bfe28584a884bb01e403e915f108217442e6880b107620cc579878b0dfe09740f487f2a2bb01ec03f83af076a207c28a915d0951457e2ee883aa2bb11ec293882897ab07a45ea515b852a086a377c1e9045308a45ea87790ddd045624c8114a2b300b400d81f89a47348c000800d154545561798218a2a7074410c514fa25600341ef4c498c02312432e514d81ba0a8a848d09100dd452e0d7854e9d27073c749514980b2048a78ec3b50b1d38a61a489e6992b38a464a8f1ca28f14ac255514581d60b327fdc10920c12a7e2ae84769263039c54f492b809a3fea494c92912620ed4495514384be16648a0c1d303ed08ce06c8457046544fe316839f21ff16140194415872a10ac20a46e783b21b9a7b7cf6f044643fa89ec4670a9d44ee48e892503d2250a89bc2c70ba20b32894c52f21a90c26043806306120c1482c862d075600ca893c1ab06e9448e14a8216a243015c0504b4b8862010c06c845307262d2c4728727225a1be43a283bb09f611c25a5c4310086036427884f507762d2c2384e1380f603cc85e4b3589e213d427b8b348d0f01ec25a868711c918e631c85731c2619627ffc5a31ffd26c605a80171362028288fc5350345446e29884aea22b185430784e8a22707cc2cd4c77a3a61bec63b510d85ca0db2459c0d5116538a60c681811c51441e21b8670a20b12f409751038ce2180c1655101868e0ac287fc2211ee91eee00b87baa1fb063406a808e92b314b44ac50f78c4e12ba874c531091612ba873c537018e030c033806300c2009401086230c3219e43dc906309d212f42a68870a1cb072410550e38c3e13a286dc63b0cb53cae79581831c9943661439122931308844c450d798b20dc286ac5d10ce142de03090b70d51431e06280b50599430601080170c66048285bc0c700ca018401287b900eb01d435c4de39bc610bc6b446838cae1a0c3d250ab8e5644b48059139001204ba30dc6270c36139284dc28d23f1422e32688889e333be40a78f509c47388c78c81871c6d388e0c681811c4510fe21f8670a107175c04f844ca103468432e4d5d9aba35cc6ad9073830635c26aecd5d1abe061c6ca4d5d831a06046ae4abf8026001455f505b88520f626eac5730b15329e160838e8f8b1f14425c5c30b76) (ReplayFast.packedGroup 6 0x1c7c6a84d499272250c1da8575175e162c12b8d489e2b0ea478a4bc58062007c5e2524d869238a42f685b713c1492e925857522260ed41a489dd09f2471a925c34913bd444e1a489d48f0b0d1c88947338f0a1e243a487331e3a096c21a524985b60d7c19c52458692278a889c34913a52f161d5839d222520be6a28bc509be0dd44175203a4061efa91bc5ed147548d61da91c78b1646c67f4904c9a93352421a51a992720d1c517497b8b7225ea871c5b914b940f62dc8a4ca0770ed48104baf9272250c1da8bae9ebb199416d8c1096bf16fc0db8b0516be10ec13b8279057645647ae894d0196069c3dc81d5236525360bb894c9ebb0cdc19d82e1246a07e25afc56b16bd31a681e8ada96bf2c145af9184978b2f140d381ab21c60cf25e2c3370676187c0d284e896bf2d7c06587b9005e007c091839d0752199442881b7160a405c2058f5d0696069c0d5836b067a187c274918b178a48044c1834718d224ca7aec0cb0f720e743328851160a102c19b82d105b63d748c591a90aea48044c1863708fe40ec8ec51a994ea2a3c6348a0e96bf06dc5af833d0c2e383a5afc66510a206dc582901702be05dc01782e30f720cdc0668375238e4614205918b22e248048d88982836f06dc91b8b5f036f06dc420c52d0ad506de0db91a9108147262da8836a0130ea408490090f71210641d85dd108146a62df91c9036e01ec20591a8a393102c1168b0523ce4722486c1b903662432920c64d0b5d48fe298923d8c66383a91dc0871fb612a4255839d022e00ca8b5c0870066046c8b548e791ce258a91cc02f0f712cf629f8b3ca46b006c00f817701961ee258ac53107aa2c52912c5310792046c25741b7836e14d404f9225246948de04f8535246b0bc49169061034230dc090827b003a48ce1498248a45b00b40178249019a1ee2178c0c901960bc2915cc3720c20682914c5dd16754876012921ca44f1244019522596be06da910c323193548662ee8a9a96bf48645af52058bba2a325dfc5dd14f52d7e116840b16be2efc52d85750b961e143a48c5d075e35425dfc535172214d43328851013e102c9028b7d0e9e29fc2ba85cb0f121cfc56d815f034204345df88d896fb2a3c5be8a86a40b14d43328851081629d453e8a730aea13e49024b5f94f22d7c52f521f805e007c090521d818e1ee290dc3ab0f71486629a8b118cca2e523a7c47f0a6a47643b3874f16213d7e1d78c5c96bf199429a840b10a22d7c5c8cc5d0802159a5afca990a6a2a0c5af810d172106de0db8f5f1f8e17748aa4f5fa43245bc8aa822d081616fc7af91730aea172c3c4873f15b6486c0b28b05126d486e5828a18a43328841a1893ea3df192426f4fe78e721dfa178c24900621ee20dbc40b05e247bc7f381b7242f47b452f41b7836e177490751e3928a0d1c51d4983a3c624fa2f9c5dd130506de3188665153610a454b89491fca2a1453d84f90a7a4764386876f0be615842af85f5036e41c290ac1a5020205da909c3551425483e2da91dca07f3f5c81f8bcc9fcf47bc178901708163f9a900c94b068e29028fac37506713f9e11691c90a5a1994338860f23923f9c8fa91ed1fce177453d8949151a11fc2ba85cb0f0a1e243a7873f15b614840c48541093a29bc27584dea3eb2a6453c894714be18dc23f91f50cae1e9c3a6870d240147d627584ef09be29b25afd1d908fe13e45af51c9a39247b48fa920b8bba2a128fac5dd23e948162e5878524071ea4826520195b6062424e51f594f62a345becb7d23b147ce1a5815f067147c68c69182a3df0bc48f3d1e723c947b62ee8a60a3cf16ec1e651e5952e466e2f1919aa3c70d1c51a518d8bba46328efcffd0811477654b85e315213d861d4802f0c5e199432484e91ec20b6c09f43cd8bba3b32178c22d08162c1417883cd0a5a170c8ee51bf8cae11fc8df51dda39216fc8e691852372477453a91ad151d47762ba85cb068e1e2449f873f23b311fc6a151cd946a28c451b91ad1481472652f91af94f22a0c54c91ad88fe350c31b91ae95e300cc17184930c590f3620e80cb018e15ac3028b05202e102c57883cc98f711fc8e48ada95e30984226866510a208ec1168b95230a31ec1a58375238e462c8b88af1068e24fc8db894a98f70ebc8c291cb05c60ce40af810118f646b28d8d1b115b531ee20084e118f5472e53c8a83153211fc27c8d43239340fc24d43cd84c2113411e808707992ebe2ba8baf0b152d262a08b48a38f124c09d8b8ca37b2e843d34c7b98f6462c1a3917ca36318dc573501980ba07e2178cb05010e1ee401283ab073a46c4302826104be2c24568859b0b861ee4017801f02460e74116840b05e20dac8de42f18f7200bc00f8123073a08f411d822d08160ce480c82d10362049c17851c38bda2a228ded183237a46e41a3893f129624cc49d8c6998d211fc7ee91bfa07a350a8deca35126e28dc8d6853d030a062474e4f5d94f2251c51e8a831eba284a63dd18b230a45c45788347127e252c63d893ca377039483851b78a7a435a178d185236e0bc463491b9868e2502178c34712960bc449951b7946e31a457842f186aa0bc28d8c7b9073a0eac5828665045a057c19a91b104c2097c568859b0b8600bc00f8123073a0eac1d4840b089a19b43168635237246b41a3893f127625048db894aa373))) (q (ReplayFast.packedGroup 6 0x14f48c18533247613ac8c988de811716c404581fb8b862a62045c5b11f0210945d78a8b00621b7c0668243003e07ec05d80a513c62a0c53c8a4f073a0ea40c5865510822fcc31b853d011619bc25484eb217741343d28fe10cea39261a59176811718cc7078533128e268404581e91c912b965728bc49ebb49144a34dcf8cca373a59ec53d167916c62e185b097f30d548c04b7d8a1a47ba2d8c18b20463e0421283ab075200c436f80cd16fa405c0c58633081629f4543853d0bda2a542d88f5d04a62a3c50b861f0c9a29c47eb87690e7e1ca43e08adf17f2411a78ecf1d1481415e32785850c59414e2a0853d169d2df67c0842507560ea400f802f00621b7c066921d202e062c319840b22e22df45b3905704862fcc8b285332476383c27590530b7249bc85d505394fe29d450788db1fe617b43d490531511459636f80cd084a00c45b3824317e60eac01780cb202e05dc8b285ed24be27828b8c18b20463e04212801f006248740c5863322e214cc91d84eb0bda16e431b8a3b150229dc46e853d232706f48cb5171884a0eac1d4802f00621b7c06580cd202e05dc2f691e31eba47d4129516b8dce0cda6a4c6270c3a35228b2d0e30c3e16bc12986e7053a0cea871c33d06720a6c12150578a56353c8b5505384a6187c5e250238a5615aa7ddc5d11c1d3e060c58e298b9e48fa6e7c2db1aad352610985ae968f15045a34d159c52252a634cfe90cad313602e8059095d2f1629e87670f7e2d944a6d1f320a1062e0c5894d14bd2ebe2e68bc48c9718bc33282db0c9618b25c8c5ed14b92df62e68425160a2f125b3c5d116092d7e811904c930731346a8478b89e61e2a4a6c18b0bda438a420d25913c51dfe68a877e905f11f45a247858f0a4942399c53520a506de0cb82788317062c0db9193031606dc2e88733248a2102399c40b031617442e7866f036e159c27585cd0e6649542ba8d4f24c60ed48e38e291a911cce5478a750c6e353c719905711b506de2e181b684af28ec1a289e0836f062c2e785cd081606dc54591cb076a293a0dbc40b031617448b285cd0b9e10941ce801f006207ec0db4253842a16ba0dbc1b704ae2a1c52989e714fa2df429e83b504a63e0212bc575105e48d49398a49076a1ccc56f825304ae3902417c9dd24e6276a0dbd24b151d062e2e1818b036e20bc420cd4f128d20be0db840b235d1b4e3328fec836f170c0db46cd8ec649aa0dbc1b70d9a18c43698bc5084a14b470746d38c62383c297852d0dbe109406680cb0c0a00bc1d5839d160a253412f859a8d9b06dc42086cd036e062c20586df084a02ec017801f014a1b4c4178d4f129520be417852f0ace048427581a1209a057c634482f9a922492369cd4f127d1b360db818b1306405c20586df084a033405d80cb089e00bc00f8391160a1b4c297856709d61b345478a7d14a611fc8e646cd8aaa17f43668b5e8da725341168bae8d9b11fc31b8325209a1e9c3a6870d105e12742908adb01e215040b486cd0da644b438983e71ffa0c8c6e78fbb01be11da5afca75127e15d42978b672499260e2968b9116bd20be2bd847f0e1a1e0c3ce8adb130645a23a4c82f146d06de2df818b036e1d248b84fef876a2e823a4c40b1fde2a3c53e8a8716fa15d423f91d90a7a08b43b3873f17e61f0450b90470c860d2c3a487569fdf405c205926924da49c4939894113ba3fbc29a8e0f0c1e49bc27584ef09be299a939c47f0aea18dc8ec853d0ece1da439f87570e521f041688adf17f24142938ca7313b613e4937c575209a1e9c3bc87830b1a094c56f526d8816492a934c6370816492c2ba9235235a27744cd924f83d23faa91aca73148e13e491a524b94ea46b453f51cd876a46fe9278751093545c60db840b0e9e473441791ad1e3b0d144f3482f868a27723a7ca35068a276a0dbcb05036d1d261688336836f102c4178b5f036e1d3c04f8a8f14fa2a1c13c91d903ca1d9c3a48f5f0b1d1d3e31b840b16be06dc04f827903ca3c743a78c5714fd3c7662b8a74905f405c20586df084a03341d491bf151e294c53e8a8708fe2df478e822d09d620bc8b851bfa37e29fc5248a7308fe3c7427e88d8a37f18dc27c924b0aea46fc926d235148d492e27c8637237e29d278ec3b509361d4438f87230e523c7421a8adf03ca022411682788317492c0c59244a497062c0bf8b05230547d630f91f4930708b492547899d3e168c754418b82fe1e240c58b5f2499062e0bf8425005e007c091818b160a49320c5c17f0dbe02ec212801f01460e7401780cb019a102c0c591890b7a48023c4c17f0f12260c5af834924a9492e0af82d10679260e0bf90170dbe109406680cb006200bc1d58b05048605dc5e28bf3067a085430f85af249615b48e184eb0aea48d4889478982fe49a4936817f08161b7c21280cd0176032c017801f073a028c091818b831608b44a6418b82fe2b7c3c48983068e1cfc56d8a2f0312062c1da8dfe929b05dc4a6526d96be1e12935c5ed14ee4764540526982fe16fc8c4494d929a0cea933c9d7069224ea86ec0eb21b949961168ade8e670ed439952638b9e0d2449c5261868a28ba92fc3491289250e1a48942a32719bc8c950bb8ba242ea92ec1e91329496e3278310a4b30d1451e5257868a277a92ac5b92175494e2f68a94a4a324941a28936a49f) (q (ReplayFast.packedGroup 6 0x1ddc4ea435b86b6480c1d986370bba10444d18e290ca6264a1adc0f724060ecc31b853d08221fcc1ad898c8fe749243a98994882307a4941435b8a7a177431b8b15132a1fcc939875108220d6c32d4b158aea493a1adc7a50f5e3f843a390510ac2157c1ad8ae781c641c23dfc53d0e9318dc85d40f7876603dc27f88b7076603dc27f8345119d19fe27987488a4f13e481b40f79082480c1d980f713a622dc0de86370a7a465a12bc9d3116e06f44e78fdd0f5e1d1c5d440f781ee19fc245863324060ecc8ec8e5923ce14f42ee8345147e095c3288c8302be1efc828834b0646149a3dfc7bd0e1a1efc5b24257919e205c24585330c6619945018ff30f522f142f6840b081e095c517864d0b9e2c5489f84428f7f103c4918a2e8cff480c1d986370a7a19fc1a289d70edf1b441a583390ea7057c57346d18c6e316233fc53d0bba28c440c8a3f24e61d442088a2f0a6a0b643b7855f0ac2038c2fa907085b328c423f874d0e1a19fc24d40f7a4060ecc93482e50aea164c31b874924a6120c0bf8325188646040af87bd0f7e438c3ce8753038e03dc26082d90da230ba934d20307661b34818525386960ce48d8c15f15d140c64ec89cf0a72120c7ee87a50eaa40c2366c6cd15ca0d1451985390906195c3d2875524d1029e4e980a706aa273a2c6d1b10b19480e1d989db14f2235c27f91c1933207a47f450478b7229da724d203230134f669e87a495d313cc57447b18a162dca3b2c41708de10ac31c85fa8e33103c5e2467f875e14ee2e78e49088614dc20585208767479c54c91e70bba2a6c2dc92528707173c22642d78a7a32bc3b2904685ab470423840a789f2276c4f1880b13a6273c23f85750c7a3f743d387af0f621d343ce87470e32475424e82d505ae0ed41d983b90cfe00543a280a7022206f41c185610ac614ec0728473054e44e2629c34514691c6e38d869a95cf2b9c6294fe99fd2197263bc27f18ed4a0e32b8fe99fd23382940c4fd09de24023bbc5cf0da5163e3bb858ea2d708b42e5452785b645ac2934c438c82120c2a08c430ce9476601691d888eb021c23a45d98b8617628f3c5c323cd49fe4918a5ea4fb14345b9415d821a057293dc53322ed49e62ee8840968714f429f8b4291ff14f429f88fe9907199464190e2a4ef07a445646ef840e1bba8b8d17121c5152e233854aa4eb127c7f38d50a4cb11ec63dd25714711d4620783b523aa31ec3a8815f0e52499419e4d35863234d23bbc7630eed49c61d28178a4df138c27284690a9d2eb65d68768a4db06740cf926b80a60482818d031116d49a681888ce95d318ec5744c49855e3122931c1050285498624883e90759497e23386dea4b30ebc221520b8d6a1c9a5d9c33d17660ce28b8c01d005a482a23dc5c108f5417e233842088f711ec2df8a7b0bc616d453b447b88f616fc8fa46cd868a280a23dd1710d9a417c23d85bf249a483e2ee8a509723057c0ce447b88f616d45c8505f8b7e483a366c47b14b22a0c524840f0c6e16d4366905e8def072c33f86f723a531860e98c60a4a30a4c1c6468b8c7a1a2a8d6d1ad0cb61e9c2e3879c8d171a2c8ea416982d243ac00a4c0d88fe3f8a2bec6310afa3032926c40f235932be23f8caea497405c26f521985c20cda905c121033942c64eb9037868a28c2816c0bd206d08fe01181e3047e033a72cc0830052438a724c18b088511ee1e7847a979314f453c4baf868a273a588d26113a92b9631e863b14111d264ec8345146511ee2e0847a8b2714fc29e8a6488f714cc8c98b1108f6164c16d91f5248a39245e44653881e2b922c9cb1122e247cc23d91f5248a2f24826834b0f4e0ce4386815f24160e341508c4908de1774527447ba43214cc23d862b09520b6c18e82e10c522c448fa87490c62199433887930232045c2cb83fb0b6a0b244f982570b26194c858902c8ca700cc1d685db175e29e22c9c991068a261a23dc6310cca14cc58886712432045c2c98e5906960ce419b815f02e21b9c23d81410c5a16d4191830b0ca5491690e88d909ee299a5e4d1f523e641343d28fe1179217748c08a6e9cb347d472c921d0e9139668f991f5209a1e947f08bc90bba27ce4f28345147d11ee90c862b0c3a11ec588811722e247cc8fa921d13e647cc8fa8e59243b13fc27988d493e745c4588847b13e647d290cc533033a057c58892450a6612c4257848f0c56187423d84eb22e239668f991f5209a1e9c3d6921d0e1a1a241a5920b06720cdc0b886e71cb20c7c90c846f0c020a841c35219949e486452352458a6612c42579171162206740af91f508f613ac4f9523b866e0e3491ac29301d20b2a90ec7a51fc21e9c3868bc9243246045325219a3b63f8c522520b94de476c53d51f5a4322a624f9c9f3174947ce9058a8293e71c344f98345147a28bc7f18a3493e7278c4ea8fe313b5232646484f513e547be0418085067547660b990e2a39702ec2a551c785c20b8c01949bf810626fa8d7c0cd01760b2a37fc48b0a661bfa8b2c64d22c9464e24586fe9cb30d7c16d8e58a2ef122c28684a8962314cc2e68b10a06f03240d79036a2e318c433285d31fd94596332803305c244fa7c0c39d08492df62458b7c83f7196c3d787470a7a157a045c18b204616c40fd85b11f02022c5b38a8314f2109400f8031243a062c5d7ca3d0c6e) (ReplayFast.packedGroup 6 0x922572c5c904692b76018802d20c242740658ad18f7202c2562c311061a06ac0a04abb8c4619c21dcc0b707711d3e144832d0e9d1e463c8830a905f05a44178b3094fb193c555862c905720ac53e4ab7807201ba481c9031b5e3dcc7b64ab5820a18b21b9c0b9016e0dca555c2dd155527ce17a862c920727cc4814aab85be00ca53ecadd06b22aea51ac53f1689285655b85ed156927f691b8a3c93e7089410f8db8923314cc7ed8033022e12aa484c09f1a2123fe47f89090a822402481cf891ee6371a44ac05b0241224e520833f145920ae1aa835115551fce09e8b8c8fc314bc42847df81fa03fc316453b8c6e14ea3edc53513f91f2e191830c8f7f03ec0cf46618cc23ee21b1c35505ad0d861b083628ecf14bc3384751802e0094030806707b210223a5c4f711f5107620e90008e932cec48c84f116b11076568841d20051a0e0b884eb0d051cf6272896509bd1b3692f85b082e305c4341c49b014d05c60b88515014d176611685d88b1f163c7f145d98816172a2e3c0b9016e0dd21d9c32306210b66297856882e305c405383b314be18dc32b87a70e9a1c3411fca7908fe1274086852f033a057c65c8d4e83c315042ec41718aea0ecc0b882d1047e078431b86cd13b507860f091c0847f1d9c4eb41e188fe15d431b868282e30b641d9874b02e207844eb89db139e1d44053852f13aa1cf47ee41e18ece470431b84110ea2264c31b80a70a5e1d220b8d1d9014e33742978bf324920d7c3738171071a0af4162824303ea00740f0823f0242068c6a780a508ce173c2e347678c6e10444ca474b85b20ecc3a591ed014e2efc3b3876f8bba28523b3c63d0cb611fc1ad87538a6e353a3a5d1d9014e2fcc1af838d0526090c91d801d02422a9a16cc84121620b6416d82d107661d4c2ba834513b6273c23f874a8eaf04ac77e4753a1620b6416d82d1076628d423f857514061d2e31e868285b3210430683b321620b644ed875113aa029c4ed852f0c6e1d2632d873d8b9e11fc3d3835b0e9a14dc8ea85b124b10b661a283b30c1a42c451a8751145e029c29786370cb60b643d34645852e0dd2306d27913e51766241902e890f0ebc31c43b38766121c053852f15ea0b6c16880a714c62a645388a170aea11f4322860d0e7a353c4718537205d0ece1d980a70aef14bc57a449b8a5e15ba1d9c57707661d243a98b57164e2dac23e83b50a82126c3a587630a46057c2ec475394a61d4453e47498aee0ecc531467fa4ba275a1d9c3b3014d1766053852f22e115de053852f090e47d42e7856b0aee154c23385c78886029c2978579880215ba2bbc171205914ee32086431589149e20d8742890f029c297847b8a3615ba1dcc0bb0aa50ece29786650bb221420b4c47f09062cba07bc5330955029e05380f708f629fa07bc47b014e2a2c243861f0c5603dc053847b07660ee4299816909d613fc5b984a911121f6c08c83c1238d05a623d8169090e0b6c07b80a70aed0ee623d848705a203dc05383b914ea296c23f8526876711ec24382d101ee029c1d98a7514d218dc32d84830f4e1c343ce85c71fad149e31b91ac890f14ec0b486650a4e0d7c5f984871aae078492882428a4f11ec07b80a70a4e11ec05380f702d215de53a91e70f7d121e23d80f7014e0ecc53a8a690c7614e42418486876713cc1d9453b81ee029c23d83b914ea14f431b876f14b5149e27f88da877313e452d43b389fe240a12bc355188505a6053926481ef11ec05391e7151d029e0538a830766029c07b82db13ba283431e8c58814f03dc17182e10c56479c05381690a66095c27584ab095204641dc84ff07821f7c3f091c687732254449852684af029c07b82db23ce2a644f18bc9068a1d2451e4169814e0ecc0b484f914bd05a607b83b3014e18dc168817f064a20ec52f8a7908fe41343d3874d0e1a1e745d0849d195e15dc2bc83b901e205a2053c67f076603dc17182e10c3e18ac12b80a709fe1f2c3ab40a78cfe095c05383b301ee0b6c17182e10c56479c3a485330a7a209c415850b0a75095e1d9875309f2095c4eb4753876603dc30b82d10ea6276c4eb92730bba103c3f947538aea18dc20889990d9a26523a7c0f123fd095e31b8752814f19fc1d980f7014e1e4c16d82e305c2187c31587570e9e095c31b8411068a26423abc53309d6222429dc4ab09520464293c3c10065029e07b83b305b605fc29380a713ad149e07b83b305a2314c29385750c6e17741a28a3f146211fc93987571a5a103c3b383af0a762c4233fc0f70cfe164c16d83b315ca479c90e90ba8d9b11fc341467f876603dc16d867f13b6276427990308cff0ecc07b82db18a619fc36648bf8c9a18b42c1c58321fd03de07b8a8301ee277445f863718b32c544cd453b8a6a14ea543c54106b525361e284ae917f03dc8f38a868ecb13fc27988be890f0d6c32d40f7876603dc27f88df076603dc27f84f909d6476472c848724391d4e58a8994890f234c3e486330a66122c5b984a902320f042f6916511b903de90183b301ee121c46f465388fe0d6a243c53d107641343d287af0f520d6c7f08747178a121c82885610abe114414881bb0d62080438a876486b71e9c3d2870d1fc2253429140f786b603dc90183b323ce18dc2ee89e50ea638a432989d48ea714f431b89d70f7e1d4c92447f393ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x310461d8c3901be2a92406c6170052021400c80811cb232d440652b181be037468452af868e24f294dc99b14fe07a44ee513d84d607d224bc4eb0cda125c89e84fd09fe15bc94d52ad83d2275a94dc63314b144f60ac8157021a4a6c336913d03454aae31792a7864631d294dd2a7253544f63658b8a892f125c31788e2892f13ac317863311a644f446c84972556235c29b861706e2435c3d3835b0e1a23341948522a55719b42b352a9865634f2953c62f09fa043c4a552a583924a8e140820ca543430c38e529f88720f623ffc0d91a7a10b43ff529d81be491a392c5450e494a6e317863314c5243e27c84fd121d2ba60238ae8a533193c18a529787e249024ddc63313753f161d487b88cc319847e2529597422d02180c62d0b5e41641805293847a0cf2180c29d06020852948c53107a612a2947c55b03854a3606e827f0dd14a2e0e88acaa51318ec29c9024a50f14bc0bb4f658a663d92800c04b20014a16568839d01611a2e27c868aa4f318dc4c14ceb99d614ac284926980b612a266cc48319b13c4e31e86589c3b49a47898e1ca4e714cc25752718cda0672934c18d1c39386e0c681811c350a8e23082a29e2f034c0384e9b81c61ac274bc531096138867108187030238d2710ce21031a3c5a73fce7f1c013a567188df49d0f381c74581831d353a1674281831d2939fe74b81831d0d38c673f81831d1d387671881811c393c4e0c38f12a4cb07a4547525d941e07a44e7468d86b21a3292cc03b00dd494e0e187058db61c1283dd07b02b6053c77e4ef5a4a6056c0a78ef4a4a749646c546d1a4a6056c368525982a2372a929cdb702a2361a17fc21b042e0bfc82c5251805a046a079c0f3025d493e8038acaa49714ac4e1523b81e605aa91bcc85048148ae0ad81bea4070a0c85651ff8b4e18b27e5cfcb0ce147d6146912aa3d70e5c22c83e0a3b300dc0374ff3835a0512438c8711fe635ea68dcd1b02591c2638486a490ef038c43b497792a624841038976a3ab076414c8214a3a33a7410d8105019204fa688c1011a2140560269014a383013409051ad88ca0e8c0bc51a7846e0f848ccc00d00262f628b8c39d20bd459623184570abd45362e88274a27f03e40a151098356051287fc5390ac1434622884729c9313cc7244ca188fa13bc8cc849c93df328433a48bd93de230427c88bc93df13fc27e89eea0cf14c42264f659fb612a22a1c5430dd1124e24984e49e0f400c9254eff89de2e62778c28122993b8e11d80a6802b0e5402480149db7064c0bb4e9da0b2086273cd0a902f249c401882ff0431310e25b8c429ce7117c4724dad88a612e44724d3d88b20e5c1ef4ae9872626be24c83ba90e305540a78e728da3053c771455181ba01c225dc635105a019c0328063097613ac4d7882121b61e947f091810696154440783150c5216bc41a85ed1071154641680c70186154425d89af104213ac86d87a51fc221c4368422f81b608bc01c909090eb1a540374871935e0b948f546d180ca14fc36891808faf018c6d687d71d3a053c73c47d78296055476d44bb89762082368d0ff1f3512ee43880c70186154425d80c70186154443a87c5105a018c3f284f51e1a053c7b544bb8c8220b427980651f56018c78680671f9e12ec69e88751de2053c06d87d709e61904368828d15d13bc66f0882c86bb0a341ae4de189e6374e320919690d704844354ae98cb61ebc3a387a50eaa1e9c386848315d23f5c2af84c100f61144884448581de12142604dc39dfe419c6e94635905a18d441080c70186019c03180610aa214fc6e18f071bc21f240a78f649b8720b431a88210a7e031c061855121a213cc89f904d0f5e1d1c41688210a7e019403180c70186154477880611b861f240a78560a27f168c41a864f101e1954368831f21fd34f636882eb1a7a436a87fc06305d63bfa868c635135f20b442188210a7e1f120dfc0db037e26bc0374871905a14fc29e887097bf0b9418f46358c6a031c061850b17bd30fe27c91968c6b031c061863517bf153c61f46358c92210c275864d0ca2192431a861f105a03140618065101e207441a865b21a20ddc40883590fe20c7c5ef50d1904e42ee29e86529113142c44450a580ce01947c984bd1f3542762898c3e973341345cc87a6a113175487b859a9a3f114c68f50758292310a3edc09f0fb52da6296847a87af175c1eb4add8ba62da255ec0d515791e7e3328adc888f06043cf4445888e19bc2224aa3829e347c8058c7f0022000c5515053857e0ae4067503789060594291503184f609e415c8248a05f2fcc1af825f071940b604991a688970204043844aa003039c0524ff382aa05246c54fe3891e41825b1c1a3033e03ec61b4a35a0a628d45b14e758a9211aa6bec0cb0dbe02c24fcc33f13a1232646489f88b4339d46d090751af9094635482510b413dce33287669cef0f4c2264e598106021419e42c7816602fc1634dc785260912696c67123a2067a65cc0cd197134460d2814099bb03248524cb981760b1a128d08921a20944353487f808621fa653c2f1245a48aa641c1a720c12b560168ad498b31d8c5b249f78d3a067c0d1808315ba03ec4fb805b01620e740194c5396d63a6c6c0814f1ced310e077812e971b0b0413d4b6b968a36440aa8ed8968b05240a58daa96630c7c6534b118536) (ReplayFast.packedGroup 6 0x34f28fcc28500fe1144071912b0e82101c07184511c0e24542028c4aa2db37e411280e5050a17fc64782b3049a37da8a4c1d903a209e433781db067a00b40d18176a23b0e146fd4147828e37b2868c3931bfd41c625a905b880e381a78cc0df00e13b2617e8dfa849f093c3b546fd851608d437e85fa9d8f119c7e24e6d85ee37ea70ec397072a38041fc8dfe89cf01f42734dcd85ca352e6fb836d1bdd0b0e70285a308c203942ff8d4b1ab6101c7038df105861d14896824f07c1352e072828f04460a8a40ac0010016205263bc429083d1c5e6f68c4723f10e665de8bbb0ce1093e1cb8e03072637fc003800d050a17fc07284530d6241c438987150852093c2fd859d0b4637d41cc91711c110e6607285ff08ee0a142ab86731c0e37f4201829d1ab631bc84a82251be5093e1cb83930732004c00680e508a610d439d87170b96093c87a833f18ed343e23085a300fa0a3c1f0912d2272338e06d8df0996b0ffc70084051bfe01f414785a308c20e4c6f883e12576381215bc2b706fe494a64ec5cf1a95228e45088a309f222a226cc341068a2862266ce1d1a1d131626684c50c59134e26984d920b131567ac8da102a63b5261cc15302b2056c7364c0f81b645b25eec8b7124a043c4eb4bd79e3237325e7cc4b1d8d1eae3d58ec9085e38123d5c4310856380a3b9c0df0f561fea085c14f0265005608582c12596101c00a82c10ee618cc8e08bce853f18c414f4bcf8c5e0c8c96984971a492a7e25c81328ee7042c16092ca8587114c54f410b8c5e0b041918633002a1dcc93582c118ea4b4c0858bd70aaa0b0c690815501b617f492c86950d321b6c38981c108f205fc2148bce97af1dcc08580150c660b042fe8c7501b649ac9698155092e3494690925917ae1a64834871317ba1e046944bdd8c5e18cc28e920d096641d46184bd781b600ec3478bd71a4a056c92c4bd78e821a3c06d862f0c6614740378781029e34a42658c30979f17f456980a31a2e007c69084250ff634723b9c2c117862f5c160824b0ee605fc317863306462f3a5ebcbd701be1744085803b0c5e0b04125832317862f74046869f12e601c41108cbf17db16e49664bdd8c5e05fc9644bcf823e2f3c9694bd78c5e0b041918d20979f063463a4bc780ba0f623b0c0d30ec12f0e317832317ad26de02b86310c662f1a0f6c42b0ff617240bec7430836105a085c2bb0582042c06d80d318ce44745e1410b83da0054318863305760b04125810b195a34fc643911d04be01740be8be9196a416c3b0410b83da005431982c1049626dc370810b18fa2f740be877302fe06348a48c0e8217097c65a866d0c6218bc31982c10ba201741ec8449254e18c402e81f903a2008c319825f196a0f6421480150582092c2fe817d021645243b08bbb007201bc34c87130f02400c5f6410b8c6218cc65a83d9085219b431782c1049605fc0cf8773179e2f2c085874522f62f5c1fb831b17c22f9617290b6821717f43c0847317da113c0d4810a978f0e7494f41ed83da26de160826b0dc318bc91041ed85824aac01e83af002a19b42e885fd089a07b45f48bc704be05f465a806f0d321c4c3c086e117d91fee21590d08dc3115c82f847308562f920f6c0150582092c3179221007a18cc0be806f0ee61a440bf818d22a245244f48c1682fb18cc0aa8c3725a5042e31882c30ba22c2455880811939005631782c10646005408580f9186203ec62a92cf0c62456464d802d0cda18cc15d82c118ea053c0be811f033e09844ab4015a59e042c07c8c31002a05ae0a78c74802b032c08580f901f63154318915919364b3c076802f003600b431982bb02fa06bc694811f18aa01ec33686310c6605fc0cf8261013e338c1ec84210396345c68e80150a3e43ac0b5417d9862183c30b830f1a26085465f8221039205f2085c021004e00b430786170c5e185416182bb05820c8c37087fb021630c40f680cf034e0c3c689821511960bac65f41ed8ff61b8496782c10c5e0c8c318915919364b546928d2101be07b23fdc6e10c5e0b0419192d30202315463a92710302226a370d2cf058218bc4db41eda59e00ec22780ed005e006c01686310c660aec12585fd07f601bc34786910d3241a4866871308e610a41ec85b9042e07b461d8c290b4630e20f6c1ed1996331c882842b19b6119c66741ed8dc200ec3198221039207b47ff8d39076a0ec43fd867aa2c718bc8b152d58582125c969c62f06463022968c0df08ee1e5c03752cf80360b0c1608ffd25954b366478c8904f14b2e3178323173d32d6018801f19694b26319811f136f0c8c63a81551811248683690ab123f00441ef48b1867a069c19b4897912e22c40de81b5123d22c64db81b31241225e45888af0372225a21bc43722e14b1e07c812099f7174467d52c588de158a961c47d09de1272960c5d325813a1e64a8e86a58314c41e9844aa0e70f3c8c94b818a5614545c04927810202144934fed8bae3fb2674cce91cf93c3e7158f0f030e3a3273fc1871c59388e8398d72925b388c73f4083810a020c49652bf8916142427252bd8306070295dc72f1d352ee628c8bb8a573174442850f78a620f4c87b8adc98d331a46a8515fa2be09da5cac5d517294ade13c92b581d2028a89ec63122794ace67e83f71a0139661da8d509883298c1da8a529873)) (q (ReplayFast.packedGroup 6 0x6ac0d381af1bda37bc60f8e090b6e4b8c703818510054b8e8488d5b0d460ff470045b78d4638040a892e8815b381460085b72122356c0568df10d46380405e8df5051a1ba436d92e31bda06b4704855b224a17f497d81c507fa4bba97dc0b701920de41bf82cd1bf14bbe0d693051c114b8e05e8df51c0a3004056828d227245ec3518e0105d6084400783fd21f643460a88e06815b381460086a31c0202f46fa807b015a37bc0d281a7035237b46fe8e0925c612dc97450919be2381460080bd1bea434403d8001001237bc0d281a71bda37f40a7909113d543467028c010d46380405e8df521a20a3c89c89731f9b491c8794c0181c637c22dbc6a31c0216dc38bc3ff1ab516de38b80bd1bea0a3410482051bfa4bec7e685b68e2f1a8c7008c010e2e43ce1fb8dfe8e2f4bbc05e8df5007a491c38b868f040e41a4895807b001237bc09681a51bd9300698186a39c0a30046ad80bd1bea1a8c6f68df101c6114c0d28def00f606ac6fe828d227225cc89690d10b4643cc0374c019c0a114c3518ded034a37bc03d80bd1bea37c407181ab1bfa0a3489c912d035a38242038e07096a4312351ce0508a602f46fa86a31c0e37c40718c01097a38240d781a91bfa37bc60f828d05d601ec87d814f260f101c6ad52fda25a0f92600ce051be2114c0718aa31ab6416c351cdf11c0a038c2ae81510d462a7e58986d910ee0d1c0e246a382a202f46fa8a9f0d46300297dc1ab21df37c40a78dec8e2f4bbc05e8df521de01ec6f781a5034e1c5c6fe4c0185d637f23cdc0e11be11a8e0d581a7035e37b460f91051c1116de0d581a71be24bec6f640bd8f3602f46ad8ec90d4502f686880bd0f3637c406d81ad1c1206ac6fe85b700da25cc60091d51bee118c94f4c019d921e6a05ec79b0192030c05e8bbd177600ec01e8df31bfe074410b82150c9e0c1409b8c128f371e6c6f68df126123002878ce6d1bf9300635182e5180237b2815c5ad042d1e6e6f6879b1be13f36805869500e5323622f93008f37356c0a792e10f3600ec7e68df28f37053c2db90f101b61e6c036800919191e6e86885b701b643c43cd90ef1bde0a440d38dfc8d47032410a80b70d4516de05b80c9260e16dc81592fd23f14c1e97e8ded016e03248688d5b1ffa00747648214a5fb4c1c97e8d5b0b6e4c2e0a78df0a60f02dc0648215003a4c1c7fe90d11ab54c1e0648215003a02dc7fe85b6a5fb4c1c2ce8df10b5a380497e930982a2416a97ec4051bfe0b946f88e0508c20e4c07192fd07c237f439581a7035e402c60f90ed1c114c1e05b80c90d46085a600c407080a0ffc7038dff1c02381454f900d1b5916de0648d5b0b6e31bc10d8df324e237b46fd82f7180116de2db8ded035606b497f8dfc8b6f16b470084610b6e4c1c70481af180116de6ad80b7019208540e88df3044a37e46fd9309059a16dc18d53099ab637ec1128df9070a30066008df0a60f380425e859d05ca04cc362872f26014c1670380b701924bbc6ad8df11ffa054400e8ded1bf64c146fa82fd04294c167038df102a237b40d28def051a056c6ad84051bfe0ffc7008e0501c61a1a868d0d125df381c0ad8df0a1a337c40648bbd1776053c6f68dfb21a237d417e821b25de08542d584c720b14346970814f1bda0fec70080db035637f414881a51bde01ec89c912d260a100486883e0a60b168c981c3fb1c014c0625e83e4a5ff19cc70450f185ca47546fb828b00fa032410a81d11be6007410d80b71ffa356c87884610b5a3802600cd5b01b637f40648c0105ca14a48ea821b1be637dc2d68e0108c239e694f897324b130066ad80db1bfa032c0648bbd177637ec14892fd1c0216b410b8c8f1cf237dc25984d300fa38242318c00a5fb0a4423092fd097a38240d48def183e01ec87d52fda156300403e800d1bee0f9c2ce8c8e9f9b356c06d80c903a23f346378e010b3a11845528c191bfd4bee88c8deea5f3475403e8df6a5ef097c16552f585ca0852979cded25e60a7425e8e09035e12cc2ce83b91bda12f470480290046007406784671c0a380c0f58ffd1ab54bce0ec828b1bed4bc62338e08982b114c14a80df25e64bc401a803b007a37cc6ff81d118294bce347897321860f842ce8c8f043637dc183929f1bf94bc606f8453052a3c646888def00f64bb42ce83e1225a4bbc183922f1bf94bbe10a802d02854bb614a8c89043649c46f952eb8726038c22987450e2644b41f0859d191e37dc03e828b0d614ba61fe8e06a5cf167414c8df7253e44b42d683e51c014b962a98e08a5c70bac837913922ce45ec0078210a0df0024005906ea37717fc8dd4ab582062ad2970c4571c09423e8478070a5bf03ac6ad8df11c0a02e496f8df525c64b8410b52e39be203ac6ad814f00fa034492c868f051644aa970cbbd1776114422984551c06380470484d323594b7e03e82870442115c87852dd829e4b6e09f8deca5b3136c704512588aa449296bc33322f14b56337856ea59f0ffc8388e00a593018407580cea5570a0c89552a79bde0c940ba529f80fa0a2489c52718442494e6fd82fd1be9304e1cf8c12a3f337ec17e8deca0e341c48fc8df8a0e341c47048405189637fc07580e308a2101c7fe8e07003624543a2912d1a7a36b42598ded244306b40a05071880a312c07184510ab611c43a2912d20e2) (q (ReplayFast.packedGroup 6 0x4ac25b8e0707ea0ff46ff92471ab504d60828ded21e203b409a844f08d211947048e031c0a01fc6009167096e0fec7034135820a1dec805869507fe356c09a8df90eea1ed63cd8fcc826b4b8409a400584461a1c002820a8ef704146f680ed025a16a62d48d5b0eeb0fec62345a987fa43446f84135820a37b487880ed005e16a414a82931bea37dc03e813525be44e22d5d0971d2516a60828ded21e203b40108027015a033c96480d11ab637c40a7812d21f6118e805800110e9116614a802d25e904d6589917b026a1ed47494357a2ce05861728218820b05840808def00f6041408190f1177a2eec1ab8df905260a546fb8df508b2118c65a8d5b0b5616a470045ab88c2338c85a4463820237bc03d90f108b248bc96f90b488b304046f7816106ae37e414b8dfd052637dc19682951bea073c06690f1005e444411c85c925c50d5e1ab8df5005a040c0828bbd177637ec17e82190b5647fa1abc35704461dd21abc79b08b2382423183570eeb356c16186e987fe38021abc1011bde01ec8789139225a465484380ad0dd238042d18fff06ae004c17283e709660512374c1011bde01ec8789095007a43ca22cd2e10f3605840808def00f6041408190f1005e4654383908708b237f46f8877b0bfe381222cc0cd053637dc0e78fff1c022ef45dd84db0b5205e20b0c4591c06058491c445988ba009c01080ad02c2033c06891351bfa04046f7807b020643c407684591c021ba409d901f06ee382419290b902dd1ba622c8e0108ba1dd40138021015a058406780d1226a37f488b8df5020237bc87880ed005e05e42ce86e925c9116688b8df50b461dd40138021015a058406780d1222e37d48788459234d1ba603d83570dd20b948758fd88eeb009c01080ad02c2033c89a8dfd222e37d43ba8e0107fe356c1118dfb1bf20be41c285c68eeb009c0568161222e37d4878802f0b460b0c6fc92c91ab638140f592e284030be46fd4161a26a37f488b8df50202040c96f910702c238041618df91bf60cf44ae41619382445c6fa92df220e37dc0e7844f226a37f40808def00f643c4076846908ca3824701851f0b921ac40b08201064a1dd470e8d5b044637ec4ae8df893834b7c8838df7020237bc9758e0108d211947048e030a3e17244e052eba22e37d496f91071bee113c87885a309cd463e2338e02a20f113c88b8df5020237bc03d90f1177a2eec89c912d231e119470085a325d60e4c6ff802f005a090c21285d7220d4bae22783e0a31f04046f7807b21e2113c88b8df50dd243ac89c912d01da00b47018249064a05bc70484691c02168c8c752e988b24b8e3dc8e02a26b44d496fcc011c0948be081810108c6118422e8e091c02380c80f91aca26b04046f7834b222e37d408190f1005e00b48938df7039e0cb489a82390b92380c80192fea26b01ec878911125c242d2898c45d1c02405c70151278672092288bcec9222d44660168216a22f00b410a50f1a15609f4016821521560a4487850ab851e37d27ecc16f064a0dda63bc2f904fa0a146fc8385224d13166ad855708aa30041fb8dff248e1a643898c770f0d0776056814083b7155c22a8c0122561d043c38c77212107667ec8bbd1776134c70481db03ba1314703855703b237dc1fb8dff202e05f622b8e030f5642442e4839502f93f660188179235a113c2348e031c123f646fa81d91bee17241fd83ff07ee381c6ad8dff1896155c1ca817d0f0d3f662348e09089e0fec1ff83f71c0e356c6ff8c4b0aae0e5401e87871fb21d0c110841b1be6105c0e985c91bed3056600814f182a3f14347897320d204b40048aa49f8b30040374c1598020004001812d16262a9622b922e93d737dc03e90e090e7118488b4687844615422f2ce010bca168c6fa92eb0bc61e022f2c55b0a6e38041c98453180202b41f0912d0e8a1e042038e070ada12d42f5867313d61a1c6fe807d10e637bc6fb84e1066641f2184cdff1c020e4c2298087180202b4233830900c203ac9648beb15620a5c6fa8df71bfa168c2f2929e8613021c2338df11c0237fc0568bbd1776356c2048aa50b3a168c6fa8c89052a2fac6f9805f191e456c10b8df7005a4b7c7e283091bd92a961c9845318022a941f0814f0e5e37b42658c151a2237d46f7828f00f63a6a848cc011c061eac2288470a06302b468dc38506e9307e6f88be581b62b960ad806e8afb3004230828b00fa1ba489586b120161a3c397857d15ca168c6fa8c8922b637cc172803b00e24bb46f684bd123e43b2572c07d051611842be8c01232a421c358872f015a44d498083e51bda12cc9768df517ca05122becc010d621cbc0568bbd0b3a44d498083e51bda12cc0a0814505be0414938857d22b237ca4f5cc01080a44c46ff46c5852a0b2c166846708f2380c3628df710070a2c0f546c588ce380c12f91d503b2098c818835f1bfa0a440f546a385162b9223cc59d0b4637d414a915b059a0b2c96685d50b8a0c5c6fd40bda1560f7a056ce0518021a8c70080bd1bea02b422a8e09035a06bc0d48ded1bfa37bc6f882eb08f2356c0a791190b6f402c34a8fcc88f31a8c70092e9017a37d470280ad08aa38240d78dfd035a37b41758df10352307c3518e0108a2380c600855d02a227ac68d86c525f61c4c2fe8c7708f102b67028c011be242446ad80ad1bfa) (ReplayFast.packedGroup 6 0x70c70244e7a23a37f20e1c0bd1ab60a3c1f382211be6097c6fb857d03d6070a1f3c0bd1ab6300415142ff82de0b0417f8e04873347548d1827885ff02f46ad86c51c1215f46fb91d5042308446f8416f82fa033416580bd1ab638146008cb9089e041405683991bea0bfc6f98dfb070a37c46fe816f23aa4b7473c8df6873302f46ad828f1bf60e146fe81eb1c06119c97f42ffa132322211bc0cd177a2eec17f9103089e033405e8d5b020a02b41258399226e098c1368df71be601f40e582211bea37ec1c28df1034637f406d82370512465437a86fb22921e341f3446b8dfa38242e4918e85ff113c70080bd1ab605f47028c0122662afc5de8bbb1ffe37d417f8e0308ce38242be8fcb1bed0bfe2278e0102fa02f46ad8e0518022afc8998fff1bea2ef45dd840b08d642fc362417d85fe37d42d1817d1c0111e696e8df082fb0bfc6fa828f015a019c1fd83f71c0a37fc23c8ab102fa37dc704807d03b505f60568067156237dc05e8d5b007a38146008e070b3a115c0be91ad09b6311c4f5806e82fb38140be855d1be111e623484651c12380c03f81db87ee37fc1fd8e07017a076c6ad42ff9c0a16746478df7015a0a2c14a8e1f09ce380405e8d5b089e30042be8e0908f2119c3018e03072e172417f92cd19710bfe05e8d5b191237cc01d8295042e071c8ad8c8f177a2eec5f989a124e237b46fd8e1305fe3fec6f744e7852a076470244d38076423a231c357007a1cbc34c8f1888b301447fe424d849a0aca184c2852271070e9788e02817b1ba41848df9050a38146008df1038637b482d845302a212e405e800d124102f60a880bc861310146ff8e051be20ffc70085e520e238241848e02838738140ee81c31bf2101423184591c12136c18444639be24b3c701445987fe10146ff85e51be1077608281dc83871ba40e184051bfd070e22982851be23004082839308b24834704855b038511661c98df108a60a146008e070aba070e6fd8df1020a02b40a0813f123612cc1728dfd07be0dfc395912d0db6490c89c81c3157201ec0bf92a687cf05d46f740bd897202f21abc4530f4107660ec902a82670a6c1fd8469177a2eec6fc835702f212cc26d84d31bda311c3da868f20d204ca1b6cc01053a0a646fe8df700fa2a92099c21905ca04ca1abcc0107220e6c1d18dff1c0611446478df70bfe07b2161c14f23f10a6e8ad82479be208de70282119bf605be17282fd05ee37b460a8dfc826b00ec60f413184460a043cd8105015a25cc8bd8073000a311c172813e8213050409f84c709a227ca082c02f026a3804082844f25d1041696f8131026a38040828ded003604246fc8e051be22a8c80e8d5a821304d47008109058637d2098d2df021237d409a8e01046e37f40988297053504c610881051bda04246fa816f1bf604ac17282371bfa04d470084b91c0e43c4056913912e6091c098871704464c1a098c1091bea04c46f790f1005a139c5ec8df703920ccc372836d1be6316c125837920ee37e2123c20700e64c1a11bc1051bda04246fa82eb02df04246fa81351c0243c42d1816f04230844704802f00fe400c7014109821208dc1088e09052a37e43cd829d1bfa0334056824725cd08de1088e0902120a646fb807d21e20a546fc879b020a37b406680ed005a02b41238356821304c46f78109005e006c0108027005a2ef45dd8215042e169c53e4211805a08446fa8237053a4bd41088df5046e04146f681351c0212f40988def21e203b496f916700fa4b5c6fb42378ce637f2108c1051bda08dc17582111bf908de09a8e010b4604146f684bd21e203b496f906f22cd08461088df9026a38042d18237015a0b9468d8dfa846f04d470081051bda03b414982971bee37f417585ab21d9084609a82c31c0105862d1823723320f9a098c1311bea04d4700829b042204c46fa81051bda0a5c6fe82eb25be0582108d2df026a38040988df504220a6e1618df8842304146f681311bea05846fd82eb1bfa08448184161826a380423090f100f61ac43979195210e04c46fa85a302c1084609a8e0108c204c46fa85a300f643c417292df02df465435890870e5e05864438210826300b409881610f36448c6fc4161826205bc016829b05320a7414a8df71bfa37e40b08458853704c488c416f826a11847004131805a04c414e8e6d042904c696f859d1bfa05bc09a8e0108c204146f6807b21e203b435891670e5e12f425c8e091c0e04c46fc8e05234a380c2008308826316746fe816f026a380423084591bee0a6c03d813088b301ec1968131826237c20b7c1351c02118403d90f101da00bc01680ad05ca11646fc879b042a475485a86b1019a37dc865872f065a1ee4701839702de0f9c1238e0885370c948bc4135820a37b409a85a91bea37ec1758dfd07fe356c97084630b3a0b9487880ad053616dc38bcd1b1bf116de1ff8d5b25c2118c2ce90f10f36088c40a921085370a5c14d8df91bee1e6c11184e68b5316b4231ce05005e16a40bc84631c12132408283ff1ab6311c60084b31bda03b42db812e88c7300422a8717005e16a40bc84b3020a37b487880ed0eea04bc231906c8eeb041487745a9820a37b487880ed089e11947018e0500fe30043ba906d0b5237b23bace05180204146f6844f08d2382487884651c0601fc895868f026a)))) (q (q (ReplayFast.packedGroup 6 0x491a084c0131bda02f49858d5a802704cc06880bd1ab6041405681dd096637c409a90c302de004c96e815b058637ec7038df505f2133c6fe8e01051a453a009c1471bea04fc0b781350266004c06880bd1ab604c41108df31bf60be46fe828d225601f46fb8c5b02120de40b0416f9c0a0774229845525b23802084c1471bea02f46ad81311bf608846f98133002637c470280d12106097c6ff82c9248e17f434c871325c204248738e068263051c6fa813f0266381406881310f8e25cc10082fe82c3051c6fa813f05ca04d4387832506be0d746fe41479d9204fe00981dd017a356c0a38df50536193409f4147826637c40ee81471c02136c7048e0508aa133c703855d0ada04d4068816107e227145678837040644aa0b0c1331be238140ee81471c02133c703855d09b615b4704813501a202f42628e0318da081410489a8828f04d486181dd0966431209fc135218604cc00981dd096602e405e8d5b177a2eec14d859d1ec6135c70092e107c904d600981dd017a356c5de8bbb027e37d414d864d026a381c26390590dea04fc929413583ba04cc05e8d5b002604fc6fa829b0c9a1a3c6f880d1016a02cc0828bbd1776056c09a92471be637fc8d181d1060a304a09fc7410d1e04cc0098df11c0a077425980d1017a356c09882211be637ec0848e0702b6491c6ff90831bee0fdc1438e0108a6348a084c1331be238140ee80d1017604140568bbd1776133c26384d10996042470090071c12114c60c855b08e237fc2148e83212104c60998df11c0a077425980d1017a356c0988e07099e38042298161051a37ec63b8dfc8263056c039401383ba004c70084cf017a356c6fc81471bea04c436c81dd0026380426d8e09099e381c6fc80bd1ab604cc0688df102b615640e28dfb06f20dfc6fe82f90b8d004e6fc81471bea0a0405e8d5b04460774259813f0d1e430c86685a3041a004c1f1413f820a02b409f80bd1ab637e40a38df504460774259813301a202d40598105177a2eec328816f1c1213542658e07026a01c46f9803d0386401c6098dfe82df0a0405e8d5b0446117c0b0c13301a205820a3c105015a3b2409f41339c0a05f40b78e0100ce051c0998df5050202f46ad82230f36041405681db1bee08e46ff803d03b24254347807f00164334701820b08ca0b9461381ce847305bc11bc3f71c01076e0be8147026637d4140879b00fa44e405e8d5b028e04cc6fa82231c0a25cc0ec8dff02de38041fa813083b300f478c41c3820a02b409f82f51bf505f6898816f817a356c0a381331bea0a04111879b054504ce0be81471c0a0a646fb807d04fa02fc3cd80bd1ab605bc6f9813308ae1e6c05e8d5b212a074403280bd1ab6041401a803d006637fc1e181f88267051c0be827d053237dc702807d026638040e181d8826702f46ad85ad03b604cc70441d99bfe02f46ad81470f3605f413e82991bee05bc6f98e0507260764123915283b316743b5912d06d905be03e803b044a01c434786970cfa1c1c603816f0bbe44aa0e1c0bd1ab608946f981d1183105f67028147017a356c056817d1c02070c2ce82850bfe076411b82251be637ec86f8dfd0ce638240f58e0308ce11d211bc79b017a356c78c8035000e00f401d876b1bfe37cc396859903a21c1c0fb824b0565076634790c3049d070e0a382a1017a356c6378df30076089478c86970e0e45b20b7c27f0499051e6fc81471c0a05bc6fa829502fb16b40ec416f9c0a115c6fc817d02de37dc1438e05180201f489c917b1d260b9411b814700ce041405681c31c06021c0678297039f37f417592da838737e40be816f1bee0a1c7028c0100fa44e48bd8e93232a1bec0e781c30b920a5c11c83591bf908de0b78df7039e0a1c7028c011bf2051c0be80cd089e119470181c38b9201f435891950e2a1bec2fd86a30bfa092c165416f817a356c0b782211be638146008df9028e019c0568ab1046e11a423285fd1c12380c6f8807f051e44920b7ce05180237e40a3806702fa02b40e18ab102de113c2328df31c06072403f828f17b1070e7028c011bf2051c033817d015a37dc03e828721b245ec84383e70386033c2279194838737dc04381c31c050f9e6fb807d18020a5c17fcaa51bf9070e2e4880482df38146fc814700ce02f46ad80ad156208dc84184650bfa37fc701803d0ee5051e0b78e0102fa02f46ad80ad1c0a300422981471c0646948968745038637dc0428beb1bea0bfc23585fd08e6312c14783e7210608846f942ff817a356c0f5828d09cd070e700817d017a356c70281471006380a0a3ce011c0a114c600816f02fa0414056808717d637d40e182ff08d637dc16682971bfa4a7c896917b07ca42dc25982e505d6051a235c0ad218e2ac217fc16f015a021c5f58df51c02114c05e8d5b180205f408280ad051e0f9c1108df31bf60e146f88dfd046e37dc4f5929f225a45ec1f090b7000e0b9496e806e846f0a4c97b41c382de02b40438beb1bea381470080bd1ab60a3c1f382211be6070c16087bb2069070e7028603177a2eec33880bd1ab60a3c1f382211be6070c6fb857d1c1210dc6ff83931a1d070e149904082df38040be80cd046e19bc0b781c3059a38142fe82ff17da37d217fc24b089e02f46ad828f07ce08846f9825f1bee15f40e7846a838705bc0be82ff1bea) (q (ReplayFast.packedGroup 6 0x14dc41c883d06e2435c3d3834b0e1a05cc5148351147a0e341a0832913c6062c82985470311062e0e685370a8a0626536904514f105ce0e6853721ae0d2c1b88189147a484c2ca82db039a14dc41c883d0a5e0ce419b817314f204d41ad8a6d08fe0e820c4c3710f4e1c343a681890a5e15bc275823f0315127e23f90430a46120e0868b90831303d454b8371128e0d244f181cd0a6e178c54890d706960e3415c847b14be29e433287a70e1a11fc1ad85230c56185c30f862905b606247b18ca10b5e0fc4536447b8a56206a1eec3f10c9a122c26f42e9989226820e6c1cd2046297a0fec5d71c1d04a609490bc839b237c07a8a97092a07342b3852f0a5a251c08f8a4f14f2043c1a18a2903fa1ce43d7918305d23b3c2a08a6d23ba16ec1f88a9909c23f7490a924914250ba627e8227a3362a620fec47f2086127c27e83b51532170454541cd8a36143c54c8a6d11be353c4a3810f1941062e28a8a5e82cb13dc3ab412d876a40ec7f3858a81eb170c54c812d0e3e1eb482684eb01e904b62dc8a910b7e2a2c2b989a10b862a645ea89e301ea13ac28a850f0802297c536820b149e317409640f58b8603d42b38a790a5e251c2958a5f153218dc8da88de825b03d42e7852d025a297c8aa818b08860ebc5cc412d825a18cc4ac412d928e19940bd81fd1452059453c40f58b862a6407a812d14be13f446f412d81ea13ac2e385ab14d903d62e18a9908f641343d287551fc21eb437887a70c0a0a8429b89a1025a16dc2a38a7914da120c31b9051097e130423080f4825b26842e18a9908f641343d287551fc21eb437887a70c0a0a8429b844f0a8a29b453c863b0906414425f84c101eb0a4441d85b91522167c2d183dd0f3a08ac11380f505d200ec0e690bd0cf601ac35e812c8b6f11ec3028839107a40d42db45c788f614ac31985c31532151424584a906e22a6429b87a51fc241441a592850ce116de58488408b57170c54c84f711bd16561a3894688f719bc2ca85ab08f62a622d5ca6d0b9e293c2e68a8b25aa145452f85a9876a3bfa2cac66f15e90e861d08a5e8afb278c1a083491452029c4a3454b83ae165456545298a522ddc2f68b788a5317742f18b7489cf193427244d78a6212a2268c07d0de50e8631986650ca2122c2848dcf19d612a464283a0898f139407c873c898b086c14e833688f33cfc773814f1b7111ce229847288eb010c1dd8709011d11ae2799282888f07d40fc85d124110f9e28a812087c7053c0a88d6a8787114c551437b82ae044a1b6c2030b0e40cc781435d82aa111a184c349068e27b2182cddb085a376217fcd331e010b0e01b8041008636c2159c94514ba043c46e40ab8a021d6c39890c30db20f7c05581c08547107c204429b82ae21dc84681128533116c61e42879e32114c1bd424f876a49d2126c0ff244d091e07d81768473014c0514237846e08e46cf82211e7908e6112821f1b3908de7978d9b04463cb2108c5d1193908361d5842484170ed42c5420987aa446a102c6e72531080e017801f02350806530810f1291077659a81dd09fa13fc59541dd966a2d3c59a84fb165d076e59f853f16b9073e5a18b6082df05bc48888fd09da241a0e1c1a90a9505f60d4906082df05bc94088f882df13e447b4161a0f631520a3c3c91d2d04fe2ea859a826b120c5434133868a27c2098c60f176d042633289ba820b175c48440bd9b323ca41108f1e815f047c2d040ad88723e02039c0fb1db501b607083088027147c357400b81c625fa002c0052156001400582911bf9002e00280af002500169708005001637d4009ce6d002637b409980d1017202f46ad8215043616b47028df11c024bcc551400b802637b405e8d5b2616002c0098ded0266034405e8d5b015a37e4036837900e61a5434b86db0e0e37c41588349181d01ce005807280db002c002810500d901ce09980d1017a01cc6ad406d801601b2082c0131bda04cc06880bd1ab601f403d8df71bde443484940ad801600140098ded0266034405e8d5b212637ec172838500da01f403d8d4a80db04cc06880bd23ee356a005c005002637b409980d1017a356c11182211bf237cc6fd83851c0a37c40a7806d225644e4347912d248e002c6ff8007000643ec103876b046d01b60098ded1be202f46ad814f00fa01ec6e68130801704cc06880bd00de356a002c0131bda04cc06880bd1ab637f40028df91be2053c0058df505d6262409a8df2801700146fc81091bfa02f46ad91a31be600ec09980131bda37c40a78e0501a247546fb929f12e63f12002c13301a202f46ad80131bda37f4005913922f644ac347806d1bea0bac002406d821202f46ad806d007637cc0e8813301720852036c10902660344005912b0d1e02e429481471be5002e0848dfd002637b409980b900fa00040058df7027e37cc0e980ad00da1a3c86681050a5237d2082c2eb041502b609980b9017a356c11182151be901b609980d1017a356c08280ad08f201b209fc109002637b46fe80bd1ab6089409f8df505d61fd209fd2f90213042409f8df4828f02f46ad822502660344038413f9c0a02f41088d5a82130b940098ded1bfa04cc06880bd1ab6042484d8989044637cc6fc8135826244ac87d868f000601ba098c133002637b406880bd1ab601f40048df7025a420c8058dff0d2a) (ReplayFast.packedGroup 6 0x23da24ec0c5016a0b2c032806300c2005c01187c903e6127443882368ceb3acc6bd82211d45127641f82ab10110bae5ef82eb0a2a1274010801710d51276175850f05ca019403187e50faa3c4c3d38675093a1f344c4449d8e9a145428784eb0faa1f4c23e856b1a9e16d42968731093919d63f2814d0a6e2f6c86b42eb8fde1f643f182eb0bc6252c3ee42eb9e261e947f0863d00ce019403187d50ff2205c77e8f991f7a0bac25e86748ff314ac2b747ef8fca1f66031806102c11f4634e80b5002e2a9c89487f88e63205c3ec903b0e621f423ecc7ef0fb1205e4bf87d509de1f4a3fcc95901491d463fc88670ea2211a3f5c0651ce23afa3a8c06500c604ac777806500c601840958d931b11053640e91c502991cc642c885b11fa1faa0a6c731029a1fc403088171b6e26ac3a88dca902f205c3f882230ea227aa40bc14d21421f22398c023002e07e440b881c829b1f2440e806300c2008c4f6886f0e6205324f6c7510f921fc4032806300c225b611b8ef502b60544368821f1b1121be56588178b820c8a3a8c817218e16fc2b7847b0a5a1d4240bc7c90fe2205c033806500c220b40de89ed09fe13ec0a690c112da08dc86386030b86102443784a721f927b640b87c9105a06f43f8806300c236ac62990a112da088479d49eb8f921fc403289eb02a63ddc1108f8c93d701940318edf13c70884772496d903a008461b896d06451a1e866868f0d0d271622983de9297019c031861b129527060958ed8829b018c0308c391b0a05346b949ab80ca0184112821f1b8126a62df8750903b20743e449a18a3a3d624c4d0a51dcd207603180610042005c40e84950242168240ec06300c220740b0850b0a2a12ea4bfc4fd09ee219a4b7c4a51129198e323866292db42cc25d45138a26146c25d495d80ca0184481494d844a37024a5c06700ca49024a1c94313bd24863168335246d241e29984b091fb043c961457f8c661f7c2518544878f15fc83283c70b3523de47b8ce8830f23f40c381831d3123f600281811c7523e64b7854112d923de787818d030238623d0c5930f4229ca471c07900fe38923dac55b0f69237e23083e49147145429584b0910f3f6c2574875872620ea0b7c1dd02dd210625c84b71f6120ee230912e88d718ec23542ff9a660bfc41d8e10907b013c7fe80b9219e31ba41dc4311e1120e60ee88a2902b115c2ff8476900b01540fc48038686252a3fac1531e8d179603885e5007200123a5c4ef0e951f1e3698ac913d11eee03d912a8f6b11440718c6d15411e862a08a668f3b0804470479b88ae46ea3c6c36f238e2eca3bdd00d01e51dd603e827f22710bee1c782fb07191dce0d484672472418a224c4492242110a320c6410ce91dc6247811a8ed74a443138adc8c7f18fc29e86748eb711bc300475789f2410a39cc50b023d1cc661c81570e3f05446b74717810209ca38ac02f003e048a382c0e105621c140e2470f89162f02384c8e31296043c53146fd859a09ca144c28d05123e1a143cf511ea636847988f570726012414346fb86b2460237aca1f068624f2379c07d25191ba633289f68d07162434141718b1205c2372c51509351b4e22988e48d8b098491a46bd8a622532128d0c904a11ac62988bb88d5f173c4d5465b81a647622fdc2c12299179601b8f168bbf053462145cd896a39ca2e3c5d1171916de0d2907c86bb036c1ae45ab87463d820f0c64103c1167e86090fc87b7056c1ed4595829a2d122bec52d15e9159e16e90568a8f07d40fc81d319dd151602c904a8a4f035495e441588b610ac2ad84150a4e1e1a291c52d0add145e0d480fb032a05da25fc52b0a2e159a242c119022e160a223c3cb08850c3e2028c5c844f0ed427c9294830b13fc3b8905481eb03d45418bc9090a2a6407a8a83044e061407a8a830ac212143b88a98830b061451e80f5088e2a0a174c485153203d4541830f14be13e4174846f149e19743d3857d1516121454c80f515060c3c52f84f9030a2e847af918285d3121454c80f515060c3c52f84f905d10e068de865c861f237c1878a6d090a2a6407a8a83030a28f40de84ff0cba1ebc3a392c51246293a187c485153203d45418185147a13cc31d86570f5a1ebc3448747061e293c237856307021802187c4bf061e251a174c18505d228f2187c0f5061d12fe0c2917e890b16ec54885c3097d111e0de88de869b17444dd41cd869a07321d0c0a70bae1b4a0c2c4851532111c536863b01ea2a0c2798a790742293c32b87a70f5e1c343a38fd723b643fc20580f50afa06142eb8909128d0e8607a8a8307422a5c23780f51506111c53684f3251229e2260c5890b89111e07a8a83088e12141138a98897f178c54b4447890a2a642238947097e41343d3874d0e1a29e429a80f5150614f424f927e897f293c25f8485153112fe07a8a8307422a5c237865d0f5e1d1c5e4855e888f121454c8771088d12161d091e4888f03d454188df036a2f242b044198ba20b042238b8c874303d45b3857c86a311f431d84f90cb630fc3d387a50f5e1d343aa87472586408426084850abe011c0a4811101c61adc20c432989661522187c3c918ba15f2169c6cf09c9089e27f88de83c706f427d856082e7084c0f140f581ea2a5c0b98226847f101c2d041cd85a633520c5c30f0313485419c4173839a))) (q (ReplayFast.packedGroup 6 0x3d2447c89115e6223a49acecd01e90b3e13582ce920b050c89f848f228d0f7628583dc8e971d2c59684fd120921ae4358935124922f645e8349127613e44a04935868224d21b0c3610715270e53784f711c125561a38954936314ac443432b865647aa3c6c6650f1926ae2858b88935318cc2e886651ee61e324c4c11b00660f04304480f967a203a4bfc0590335257627183f509d1252e74a8e1b1cfe3c420edc1db0a7a2d2248cc3411449243e48e8349130d23f62998886917f029c26c488994020d044e748878c9a0fc4285848b098e1ec2248c02f09221cf2438ca250682277a26cc4d913f2274a437c6cf09c121ae1a4834313a121a62eb89c890cf279442dc3411455162e319858a90b327941a48948909b03e491047df81d208e208ec7df0239212e02a8059034521264f083410692289c0538944908f243c59984ff11f5210e52880f5081e29ea41fc0ff112920d606482cb816e0b2a03ac075016120c6519833f143d20b6328848b04a1209e6e88ec302aa3d62410c33f144920762858f58902f14f453a4811878212fa0fbc031003e07da407cb4716b5202620f80b0900f263c1a08986900302dc05d854e840b0b6c1af80a7040912ae05b91ca840b49245f9921504090946319862d0cd212aa03ac07504a11ff631983170b010da61b4836b019d1fc636582788fdf09d440282768fd7005466e47e78276046a3f2d269095507ee31b81fa8fc71f8c46984f714a91f8e27784fd11a91f661e0803286a314fc1a8418983120c523ebc1170c111f5607c83108fa70d9c06745698a5615a23e8c3af0e1f142438745698a1215a23e6c38f07162f8c0d78d4e8f93027c29a819e8f8b0b14302478d869a029a3bfc4f30609162e245858a846308c456f46d18da21dfc79d81531da11dfe3688d9a8ea31d443bf842d085639723bfcfb70862397a00bc0171bc610ac2188d668ea339847df842f1f711cc618f838e8d3b06ac274463581d20b322bfd007203106764fa819c8027004c2bf46098026221a2a2c0130a89167e009878c890b004c242424d802609322c1c0130b05162e00988be8b03004c53e4565802616022a9c01315e1144e0098f648a23004c829436180260d8225fc013123112ee0098aaa893b004c8e3444780262ac220cc013184d0f160099034819f004c0674033802600ca18bc0131fb50c1629c8dd285f706f496242f783fa1a0a175c2f922110ba62eb885082eb0ed411386070c121dfc2c541679fde2d02061c4fd018505362eb809f04f1031e0b390bc81873fbc5d240b585ee4752031c3c509ad018607c814080432ad40a04017860a3592009c013002e16ec40085c30bc6201a00bc017002616ec41a4017802e02d40098175029a34bc18b82070b86178c4264017816a030c00b8013004242cc09081750a22018c03087eb1ce22daa061c84b002502d63e48175016a004c06380c30aa612fa05ac2e9103a053400983170042005c09080b51ce20bac27885bb0ea10bae4248012816b005c0108121016a0ba6289801282eb004c3e28537213a12ea062c393077502d6031806118a5004e3f887c9002618d40108017097622240908827105a031c061854f0a7a1f5a033c4f3251101967c28deb04423eaa012c21f1725008e2e984468027053434e806500c6018406280130582174492580230e62167c338895d05d2185c307831f20720c546a7834b046e14dc3f187d8804705342df80b5002e14bc29680a30831004e06285bf004205d4062852d0a5626a428785650a5e26c40619287002e00941ec802303ee008408e80c70842019c03190391c4e39bc7548ea71d5a3aac73e80051d6210c40094175818a1a7400b802302ea0c7c0f9895d0b7e180c7138c9b0ce10ba603280610f9a0ba46bb821f1af50ba611082251d6505d60ba82e9002e008408d802303e61a742df86031c4e0bac81c8bfb0ce10bae34e89c285d3005c01081750236008c0f980c7018616fc71387cd207214545b98553204505d60a6806500c6008400b847b02421f4433586170c1e0bac18a83850c09031617481750fca1f5400b80c5016a0b2c0a680210fce0bec3e9812109391f4e06380c300ce018c28a92bf0fa51f9629787e68fab1a7403380650faa19c430786130c6245d23f1c06500c6018443887dd1852088c5c147dd829e05245bf47d582ea008400b87d504de1f9c553881b02411f562ea814d05d205d406180210b8a1f9c1c6835f0faa418493647d9a1ae1f923eac0c70186145484587d38aa60b62398c69d002e008c55487fc85d7019403186170c1e0c42174c2eb101d05d6175880f0f921f4c3ea8731002e00840bf811b00c6018417481751cde35d40a78e8c85d305fc43485150a562dcc4518843107e20c441083af0c76260c1744175802e00840bf811b0d3a02d403280610fba05d405185d70ce22dfc1108bfe82eb0534010817f0186019403187d902ea0b6c1af92990b891f6600b802102fe046c002806500c21f623eec17f018602d403280610042005c943852d01461f640024731802e00840bf811b0d3a030c05a806500c218c42ea8b810ce240e4943852d01461cc400247d99d2a088471147d5802e053401087d30d3a030c0118aa903f21754338928724920d0c40847d3869220223e6c06500c23a7c6ba82231d451cc67118e310442) (q (ReplayFast.packedGroup 6 0x41429986e50ac5159638789b1075e35448e1456389fe18f432c87a70ef213ac922848b09520ebc6a88a7e8a13233c08284fd14621b94082846389fe28da208d0731601073651c8a330fa2260a082c0f5020a232c0e68105175e280a0e6c411039a041454841cd839a04143b741cd8b7e04143b78105039a283c32e87a70f061de42ba858d1aa2281c0f283af1fde24320e6c6550642041420885d10cba1ebc3a381cd141a06f45d48a0a882304145014287868a22da082c5dd050e041417dc5b512690a1e143810523190a1e08292050c7a195c3d3877919c2041420881e9050e177432b87a70f06279417d8a60850f18f432b87a70ef235441d782870caa0c84284846311ad142631e86570f4e1e0c54185d888c718f432b865506420a1c3d387791aa20ebc38789f314c910461438655064222b420884630aca1762231c63d1341104631e86570f4e1de46a883af0e1e27cc4cb430584f248cc13d4287850e0c141dfc831119d0c1632a8321020a0a1c1df8305023e104423188a51c663a42231c11f0c7a195c3d387830ef219546a88af314be3d6474885c5080e0fec3ce859d1b423d4c03585e110e9104608f8a37126e06d4518810f1d210c1614383050caa0c8452f881d104d0efe44b8f590b8a101c20083fb0b3a36847ab8f5108c63d4a182c655064224dc51b81b506863d64285841114650a1e0828509050e18f432b87a70f0622b445f88e111b623645418c4908de2342143c5630a1219540828321117e0a1c2ee863d0cae1e9c3c18a61151a0bee0b38a8314a10a1e1a2833f0c7a195c3d787470f4e1e0c3bc84950a662a2c0ce83051892176c2f0828705f63bf420083fb080e3be477d8d8d007a0d5c1c9872722221be41dd83bf085633840f391d315bd158e28481050c7a195c3d787470f4e1e0c2b145658c7a195c3d38783150626722b1c8bf1336268c4ce81bd15064b144c94509820a177451f4287879231720f1d0030115078608c81170ac904162df8104839b492c54b82871a4d04160e69189039a27f4284925711b6296c31e86570f4a1d5432a832103c229a40828a9914fd041631e86570f5e1d1c0de81e30ac60cfc29b8a250116041453a8a4b13721a2a0f0c8db03c229d2284c1cd13fa18f432b87a51fc21954190870b12c617442848a7f102e313a385c1cd13fa18f432b87a50e1629a447389a912c50a1e20182e6839b27f432a8321039a234c4ba86550c7a195c3d3877919c235441d784b3050e0d1c8b791850cca059c49c850f22c62562143c11f03ca0c8452f8f591d2216e420383fb056636841438207044a3cfc8ad8f4c92eb18f432b87a70ef235441d7870f14be2072469c96313fa25d40e6865506422a6431e86570f4e1e0c54188d3067e28844e98a4691a7234c0b388d0948f29640b38a4893a718f432b87a70ef21e0c5418d510f5e1d1c0de91970ac614dc4e94a21943a059c50d49d3811626e45d48a46937310ac7aa49a1932a059c4c94975839a18f432b87a70ef235441d786fe839b18f432b87a70ef233844fe81cd137225d41a3913a92eb18f432b87a70ef233840f2834712ea24f4095889a92eb195419089a1068e45bc8c289750cca059c4ac89389343297c4d049b98c66209c295916f1f761e12413c65506420cfc4138831868e226a413ca5f255e10460958ed50286300c8848ff302060ce47ad8a210a72288a0e6c9fd0c7a195c3d2870b0f4e10444188827137205c40e649b98caa0c842e889d3137244a400a86049373101c17349758ba230c400a8a8704e9209e31e86570f4e20c43c186550a3a209c46981670bb22a0c468483190622952413c655064205944138c03227e26e2208c63d0cae1e9c3bc8d51075e299c55185d8839b25d40e689d10822263a551c5d1152d299e4fe85330c7a195c3d28fe10caa0c842ec819d14ce2a8c5fc88d894cf1e947f08a670b26313a551c12b18660d32550c1b510392a6628789d3a2c6349c8944991932207a44e94a97a496188c67849fd8b7227f2548c3471265142692585091a4d2a2e31e86570f4e1de42999193075e35449024a87828605146019109020600b4064912695074a0c2ba8c6914fb07941d7814c90631e0c941857518d23fbc0f283af148a05340b88830904f059489f882691af1454678848d084a3f04468840f11ad299628a8cf1091a10947e08a45081e2992486c14d1409239e46d81cd14492296452890d11ce2c2a45fc8bf0f091f162e787c482eb13e40ba42f78a6a0bda40ac0e5102924560718914907f038c94743c381b60f0a251c4a3107d1ba633486e891c701ec47146bd891a1af2206c66704f6103413c4a798cd2012c02681a283db11440f645538cca154a3cdc2850f3529ce07092aa856f038415b491588a62452536c2231de10bee09582fb14dd067689f819c85f7291417d8a6692eb0cfc466496398f617660b884d8829b05342ec87da914b258c45281bd12e9297e1a3917d1281258662b80f491730d1419f88b886130c244b04a4f8ba2492a51ec09d00b61132514c64d07e2122c285873c9427026c02f4a0183ca4a0a4fcc4eb0ade05ba4fbc3f10c9a122c2638b888faf1f5c01947bf8a5e1efc55349f38a2a24140b24867814e219a4f6c0a710e10c1654288e114de06f41828a7a93d728fc19f8a2a9043208451c49cf8bba) (ReplayFast.packedGroup 6 0x1a242c88a4a80cf089c0b280af0b26243c4c9899b100e1e3447e89a3132e11bc033899883f711bc0fd459391ce059411385930c6e2544451459393aa02bc0b2822706e21e947f089dd0b2621ac44488fd13b21bec4e84593815e0594113837113ba1ebc3a3865511721e3447e87650b2645844f248b993ba232449288b913b5228e4ce8a4b06e21eb434489df1286164653f859112321e34546422782ca239c113899d1326266c0ba8994844f239c0b2863711462544113459185561d6a113c8e706e21e9c3bc863713ae275411383b525361642451c9ed1296277a0b2c16511ce228c3a9c3710f4e1de44ce89951326396407a4165815e1d4c37281650c6e239c4a8894282cb1b9428a88c90caa0c7c47389b1120a05947bd84f713b105960b2925c8ea7239c4688655063e1d4a468c3710f4e1de431b894b13be24a4889926711a2059a4a5c3710f4e1de44a18d370692499c1da8938925344ec4948590815f02bc4a6894b121d253631b88e7129a253c4a8cb1501e9253e49a89e0929b2a2449ac5ed01e91fe695d83de815f02bc3fc88a38dca243a3fcc0af114613ac3fc48a3815e253432a831f126a07a445149358a2a3dea451c8e7015e1b944a688a30caa0c7c1b887a70c6e24d44648f5d075e4a0c387925d227e14540b2c16513b1228e1b887a7126a0ebc451494d91ce1b944a1494b814e201a1c4c31f071102be4248655063e02bc3a9c38b06961d4c86b40af8caa0c7c468894b1192143c203838b221202ba4a5c8e7023e195418f8f7b1d862f741a4913a926b1de46ea859122760d244f0492f867e28ba460c0531181189e8c185ed23c5078631381e124e50f361e680f4922317747e3490d8a6604640d1490b81620e14173417385ba05ca47ac05f00650d7e1af838c91db17744d1413f8a6604fc0f0908889073034241904285970c7c165484981ea17b442448e78b7e23664e782fa919b23341a1889a91af276c1a4893e91a703d42ed899e91a3232427e9266919322dc1a4889a918b0d244ee470585060dfc38248c38ca218b427282f90161230641282390172092245cc53d0309186e75b8d7f04423a922d2c5a50c351bf60428081016602fc37e48a9805200ac2c347658eca2322452c90b081e23d2276cf6f1b76087c6e442cfa00e272a02ac055059d11f623e84ed23991d963b288c109ee27c214ed15b04360a741c64817902e2ca22c7ce211d0a0012271c3b50b1d0936019824d01f2138a40ec2390176207244fc44d00a6028422180bb243515c62b88b189133101425441cd839a110a0d9c1b3113206f44bc474ba1c61d2c123489991da06cc4b348978b9e221e1e490668e97032412188b086eb0cdc45883748e931d2c3a441b9837222a2413c1cf0bc6076a1d6c62b0759209695b8274836706d40d98b0e837324440dc88ec903b05e4204469d8c3e18ac0d7869c849f11fc1274817876a2cea3e8c61f0c561eae27183fb09d11dbe80b873d005e3c1a1acc359113d16c62d88d5c8e17428c110909e8def081c453468b8f562f3c762463d9aea087c6bb45e19c2a0f8c71e45d99e1a052c76745b191ee08844a541539f32054c77342bd857a0e1412183368b1b16348578db704463dda2c6cf8d129a3dc22b2c0d52159158e12f8c608a1300e401b8004839f2d0c0e743ad8c520eb20e7cb4d0a82073a165c38f07162f8c14b82ca891314ac28d848b0f6219248bb83f7098d121e60885830b01104621584311ccd0c76042808104f10c262ba898314fa3382143c48915e62b7c14586f6839b46b4204413385c208f419e88b1048d041607a81050266232a082c133020a13f40e68287155a0d1c4a74287839a041427f84f702660a1c2088309077e0c72208caaf15660efe2959072850f073408284ff09ee04cc1438309063a1c3c1d786371306255218ec34712a50c2627b834712a10a1e5578ab3136228520e6c10509fa07340998a06839b041409984f70a6607348398a08839b0414299813309ee13fc0e682870e1e0ebc93c8a0e850f13dc50441cd959a2b0c4439193090e2b3a099c1cd02660c741848286863b04cc0e68287063a0d142f685b511890c760e68133050e0d14461868311710a1e4678133820a13f409981cd216104ce09981cd050e233a184c347068a2262099c1cd020a13dc27f831d061204cc2959073020a073427b8309068a2762099c133079e1bfc1a38345125d0c2618e810509fe13dc0e68563082214cc184431d8c7a19643d38779077e159408283bf09ee0c7437292ae877f073445f431d820a13fc27b81cd146e18f432c87a70ef228cc38783af1aa231ea0e6c1cd063a0efa0e6c31d020a13f48c28509020a13dc18e852b039a163483985b50b7e29ac2ed8a6e8b1b18f432c87a70ef24abc38783af1aa246220e6c509020a13dc0e685638a5641cc51941cd8a12041427b863d0399142608284ff23160c7618e85dd0bda23842dc88dc863b142408284fd0ac60cfc50e831d0c6204142b1858d0a5e13f47dd91ec863b0414284833f0ac613f432a831d0b1a287427e863d0cb21e947f087a70f06199452d857513063fac52b83af03ca313c2ee814d0a6e298452185b12252103c68e458d89fe13f452c4563820a13dc27585330ac616342999073104a0f3c5c08cf10232189c28981ef027d163683992448ac7))))) (q (q (q (ReplayFast.packedGroup 6 0xd2c305815f22d60cea1acc3591139244603e828b10e9243e21884c18d4a1c4c34f8721225a0e4c1ab8473077a16742fe84c0920b03e41cf854491db068c0cf80fb238123ae4c88a3891af133c0a148d180ba015c18248cf957612ba464cfd31f563f3c7da8deb08ba168c53648c78ba64642462c3f10c9a131a12fc25f03e922f62188ff706ad22ee228842b0f0d0cc61988c1c915b01f4698445fa0d2430c25e845f123e4412420c03d00de4a7406d8f4489db050c0a2801b016e3ff2155c4ed1f690aa615582a9117513b64208ef7096a3bca10fc8ad117a231410f84ed09723622462cdb30972361a45ecf6f044a088c76e471f819222f22cacc5318721c7c2ca81571b091c7e61c871f1ae50aa615782a9118d23067c28fb5043e3eaa155c2ab055223aa456c8ad09723b7c4f18d8a917b02dc16648b992da163205fc0bf01660b1c49382cc8def1bdc44e48b79efa375c1108f9c916b47548ad8272915f174c7f248ad89da3dd23eac203023612ec3ea43d582320f5244cc4071131073e2ff81ce91573e4c22f8f9a91471e742f182b2861b3ff441e906b0619226e6888caa855b22d445582ad115d0f4e28c904e830f061c78d818719463a2209fc3d3027d1c9639280ce91131e7c93648678c0617123d2c64f0f4921264f281e9134520ee34086bb0d26118c360430b86ce04f41854831a4ee22da35ec2030d79209678a84248eaf142c3ab881b82320f449394803900628b2408c9e7068228b2403cc8510490f561ea8a128f9b354407a47c58a8240da3d2d25b01f22b123b8d2a101891d9611e92188e2f02644864085810a1c5a3abc8110a251d5682e8771028d1d4e20e81048df70fec2d745f5a14e0e2a20ec4490bea0f240c7844918ba1072363c3c9088917d60c78449083a2fbc04f8535033e03ec2eb8895089916a62008c5c883b107407a85f50bba16a22fac5b9083a21222d4c867031d164e07c926c88c7156c94d441d831e1124231809f0bae10746a7459189d6126a231c18f0892148c275865502e20c7c3e6444986be019a018c03123650d6e0f2835a87d709c45b143b783ea019a0c7c18f02090eb61f583ac86c314b440d418f831e0edc1b084490a62175c91e444986e2063c07a87a716ce17743d787470e1a1d3426180f506c2063c1db852d0bae383c2ee8b670caa118a1b0c18f01ea17745b38fc6831f063c7ae85dd10b10af631b80f5162a23b20c7c3710f5e1d1c3d3874d076e0af41b0886b1c52235c4629267117a063c3ab436186e21e9c3bc8590857b0edc2e7852d1a0e1f14302844910d6022c70783612006185c01882bc86c3022c23383608b2316242b8d13b19c2251a0c7c8c5031e2ea2261c94914f6298454284f90eae32bc0c08ba888c70c7c08f879d18110ede093835f83ca18dc4b0435b9fd203d21a1c57501e9049e09388e7230e019c4738a39024f019c09391a882bb2304182412786b6019c8a182db08c60d1c8c18127127a18ec2d48571076e46e2093c06708c60d1c26191b9068618dc285848b068e460c4c186590c4e0ebc3d785ef13561b1c1af883114be049c0ae446386b6019c8a182db08c628cc31d85a9230615c451b83b789e631a432b83b70f4a3f843d3878309e614fc09a918116be3f441a58bf515bd15c62d491850c661e148a1852b1f7647c2231c067098628dc0ba91850caa233c49b846306462a82261c067230618dc4c183af076a1c3c8c2446388c6233a1d8c70f0ae2355a1afc94109fe226a1adc06702090d0e49d8175127105ce2c2817280c7123403140c780f6031a193d15712410a1e071912483db0e540f6422790ce21620fdc0e310e9079e0cf81a301f6320a0ddc343126505de00d817682cf2b646554109821204a65f9826306bd019e0b3806703f60a1c19380f5044e483c1b887a70ef235446708049075e1e0c57987af0e8e1e943aa86370bba0ec454289a30dfe079c90e8a6f11c2459429f8de10bda17d40dd81291076130a113c227241d0c9e143806702ce07ec1b887a70e1a1de4297835b064e03d46a885dd075e1c3c5838a6f0a6e33645df435b850e273c528432786e21e9c3bc80f51cb2485a143c06702ce0c9c07a41fb86e21e9c12581fb01ea0c9c907877901ea354467080490762244419285dd150a03d43c1870d108629ec1438d42864f0dc43d387830bf608b42f68adf207a103c82342278bba2a140ba8a6083f72d9c0fd80f506e21e9c3bc8d51075e1c3c2ee8a6f1f8e33c4315835a83f72d9c1b887a70ef203d42ee8a511cb229820b3c06711ce2d9c4e78a8c815f338407a4067815e0dc43d3877900ce059c0fd822702ca264a113c32706e21ebc3a382271336201c3c68999134614f445684ff22c10d6e09a8a7a864f0dc43d3877902ca243a0fdc0af0dca07ea113c3710f4e1de40b241fb91ce019c057816706e21e9c3bc86370692247489d8d371fd60ebc305870f19e224f4315893f0a820d6c435416793aa11ec4ee88b90a6622dc27f816713a203d41b887a70ef21e947f087830c6e35441d7919313b2460429f8327204a10ac56f416793ba1e344ed81fb13c902be03388e7015e0dc43d387790ea6059667280f4815f18dc4ea89d702ce13f445b406780ce239c4ef8943015e0dc43d3870d123249245258a5b02be29d460680f4815f1b944ce83710f5a) (ReplayFast.packedGroup 6 0x1b4c7c984c909b63e6477380f31e4e041c79f855d082605fc802410b80063e447cb80eb01ce3e2472580dd80f210c43cd400180023cfc06e8f930992136c7cc81511dcd03760018f9101ce392c0218f97086212cc369872722a2105a000c0031f22001c7cb8db901ba3e4c22984790206132c4b28f9906062d2c7c780011c95037626484db02a5000e7cb800308a601461fb8f9280073e5c0018f99080636e40368f3e8007014406e8db90006056c79f40dd89d6001c30f862b01ba0fe427240dd800e187c31583030206136c39e400380a2001c6dc800301ba3b9a001cf971e7e15740688a9f1e7e12cc0038f9701a2042c63f80f305ca000c7938c2306f2003206ec30302062592028cf3f1f1e03746dc80510386100c7cc41c381ba36e40758f8906fe0a0c0008e4b00f212cc0038f97016e02cc2ae81c302ae054475a8ee709b60fcc7c984bb07221fe20e1c0790ac903760008e4b00f212cc0038f9701a200dc0368f990aba056c0068be50d1e1a54834912b0db60a241a985270826488c793817f1dce0cd454e40019f2e034407380e91b723e2479f837f00da3e641ed800d00020372036c4c903863e4a006c55d02b6214c5f240079f2e115c0c88e4b00da3e640038db91e7e056c7cb855d01d23e2400685ff25a1003631284b307963e4479f80071b7200347cb80b3197e330401c803b1d6a3db42f38f9307863b9c26e84d5120903760ad8a7301b918961dc800c8bcf0fd41e5c06d1f32001c6dc81911c963cfc0ad8f970aba03a47c488410d321c4c40a419183223cfa123c4511f2907ee65f8cc10ce106460038db9006e01b47cc800d1f2e2f94348915103223e442f381fa8323001c6dc806d1f3200dc5f2869122a23e5c05b843110fe317c1234007800e0ffc7c9400781ce392c0368f99001a3e5c0c88f910bce3e5c2298f3f01ce392c0368f99016e24543a28743225a454462f8eb5082e001c1ef84b309720f2a20bc0e71c9607ec79f41919e7e039c7258f9701a210c402189150e8a1d0c896872122a236b40628ae9011e3b9c24a8eb502fe24aa036c40700da0fec7c9800d03223cfa1ebc4b30da506467258db91f2e114c068841703860c4c3a281911f220f5c23885e7885210b48b88f9487af155425541fb81a202dc62f8247011d06460c88970838712cc26583c31dcd01b600683fb01ce0c4c0fd80e91f12039c6dc8f971f26034401e806f0d1e1a644b987130bfe3e5c86186d309663cfc0748f8908a603443fd84771f2a15540e18f2700f601b2189cf3f062636e2006c3d7001913461fd8f9287af3e5c7cd855b1e7d07ee2008f90801b3e6c1eb8f93001a07ec725441b880a3e4220bc03700d23e5c05b912d12e6196c5f2847902aa3e6475a80f900c212cc36982f192de3e420fdcf9708aa03442688f8901d63cfc6dc82f11f2a0e5c21684710f6a1d143a181fb0836105a178c4d11f1203ac6dc8f3f1f2e0bc42f387810e8a17e40fd45e789a23e2479f80eb1b723e5c22a80d10176179c45e8f9103f61d142cdc47108523d9a0fdc0b7225a25cc46f8c8d0cb612cc773815503f50bc66dc80371e7e01e47cb845501a202dc00591390d1e44b45f28f9908020bc2268c0791f2e0a142ff82871e7d00361eb8f931f363e5c0748f891e7e00347ca807f050a17fc143400d9f2e115406880bb001a11c421486de801b3cfc0738db91f2e115406887450e8244b4268800b0b361eec00684791e4e0f7c2598d1089a303a41428f8887af3e6c1eb84d1202e3e522eac8810cb513467cb8455016e13443a2874312e645441428f8901d203ac7258f3f1b7210b462f80370cb63ad45f284791f32133c03045c987f236e2268cf9701a211c421583f487af3e6c1eb8e4b01ce03a47c484d11b723cfc7cb845501a21d042cd87bb02b611e47938c511f31166e3a2874112e6002c000806e89a320547cb4423883e3e521ebc3d71e7d0fd61fb8f9087af01e47cb8f9b08aa002c7cb80d10d1e1d0423884311f220fd47cc83f91b7200dc57242479d6a05fc0c182471e4d0f2e0308ee6862711e40aa84cb109a3ad2178cdb91e7e196c23c81551d6a018425984cf124a3e4a0fdc0611d6907c679f8db908f205541f98eb481bb1d0436a80dd0aba071415790e683df18bc1d040a989760c4a04bc6690baa025c054859904ca1132054c6250c42186431183cb0b35025e31083d7027e1754125809704f202a405684050d4e1ae434982ed039611742e4828b09a1025e33485d50b32113409f85d50c420f5c04b81f111d2108c33485990886405c0bd87b703de1aa46818d0b18e633fc887883d07263a6c65e872f10e507c633485990886405c474817b0f6e1cdc88581ef1a06342c6398cff197a168c0fd41ef82f61edc2148ffd0f361aea09fc13f0b321f6c0f781f117de1f2407d90090b523fd20d0c66505e2418a09fc84b0a6a027c09f85d50c6219c431186190c421894206879f0b3600b444a81a09097021c1e587da847708ec13b459b8c62166c333862c87d7456442583eb111207e21f5c3eb03e91c6e71987530e11087e10f858c85330e5421782990e36023a2f8c01d24a1105e2f88416924b23941f285a31f21247e48f89a483e7212c0f9492182320c5a48fd26513cd246641a838c913b08f4053460b86e21e9c3c1870d0a7a103c86b8d4316ca)) (q (ReplayFast.packedGroup 6 0x3fc3ac8db8811f010c0bf80030aaa001c0c884b91f263cfc0e086d722a206fc0474191808605fc0cc872b0d4206440478f93037f10a42178422833305fc0018555000e1b6c0e08f3e83230e4c23083de81ff196c069896a818b12cc07f406d84fa033a001c0c503223e4402d92c71dce3e5c0368f9903223e440cc8f93080a000c6dc41ab885a392a0ccc19107e904be861906907be004409741919e7e06440928db883233e5c0368f990aba038c003929d0d2a1a6436d8713038205fc07481de80db3e5c000806d023903ce3bd86d280db01b40d540e9800210a421882391c9501b600384011f224a7434c87130d2a1b6c34782ef20d201a479f80e3018a04340008cc102fe25c4725819303323c9c03d81c10ab63e6c036884d0a3a3b9c07480f32476064447d87fb207d06ae062811e8323038c00380011b7200f494e81bf0d1e1a541bc86db038211b4895827d054e0b347c440e984222142001c0031e7d03160628f991f2e03a40e28f9103223e4c07f81aa8323001c1ff8db9253a1a64389819111763e5420f842903bf115c3c341ab818a07147c88f991f2e125400381df1f260ffc6dc929d03561a520efc1c51f2203147cc8f97092a001c36981ab0e55071607480c51f323e5c00383f71f263cfc2ae80ff1201039e003865b0d321c4c07384b51f363cfc48a842d20be3e52073c0070cb61a5438080e70a023e542ab816da0be3e6a074c0c51f323e5c24a8007096603a47c9816d038a1bfa0b6c0c501d23e4c49184b31f323e5c24a8007000208e4725816d1f2207162028db91a3e06ae38085010323157479f416d8da6010c218877081d3248c7cb8495000e00041ff83f71b723e4437f803d253a107c11c86911f2a1d4437c80e881ff12d425c8f9b109a3b9a062cf97092a00042528f9101fe10a4062811d8f3236e2062c007007a4a7434886f9018a134207fc0ff000e142c46a40ff894a3e447cb8495000e0fec7c98393023a04946dc803d01fe4a72092c0010f3104762528f91000210c4725805304723cfc0bf81931e4e04747fe8db8823b038c2598007007a4a740df868f0d2a0bbc36d81c10ab63e6c4268ee7067e30ba085d29d08560e5407fd0490d2103a61ca83ba81cf4aa432d4007800e3cfa059c11f023603fc25440a98a2a047a01bd12d11bd001e00080071b7200dc77381490f323ad2049c0011ff901ce2188474806f001c6dc8001080e3e640ab87591d690086000895f08063e447938eb5030248347cd83fd1f2e22ac071855b02a61b2c725400780d205540ad84791d6a3e6407c83131f36001c01084cf11ae050468887a501963c9c3e191ad1f223e5428f84151f2d0086034815b1f320c4c23c80211f3606ac3398f8e804300dc034815b1f320c4c0aa8eb508f203e40a080211c96142c93540219e4e22ac7c9818301f205042598020806f01a40ad8f99062622ac0aa8eb508f206940398e4b006e05fc90a40379f26344425980f9004325bc7c888e50e4e454443f8f96800f01a40ad8f9906263e6c0aa8eb508f203e406d8cbf1982187c31480071c9601e401b80b306060b6c16e896f1f22039c7c988ab0042024c2db8f268127036c0c180928043032413e8021227212cc89688e481273e3c01b8f9b012603a47c38289015103a603c82410496023414891fc81cf133c6888f2703060a647ca86fb235902ce0038e4b00d2056c7cc831302aa3ad423c80f901b647a489f88d709663e4c455809385e23e3c03c923111c9001e314861f00d2056c7cc831302aa3ad423c80f901b632fc6608053000e06ac0d28f27012644fc46b80b30a160472059c8ab1f2612cc03d8f8f0192014c040817f0166077c019839107be44b489c82831f12098412140b39f263e1c4d6929f00222bda049c1a51e4e01ec0d58f8f0192014c0408f9b01f20b6c16e84bb027a046c1c8817f01263e1c144832d01522b8c28f8f9507463e4c4558c9281531504196807b02da43ac2a140939f1e0904125826104ca3e241c3890306fe0adc4da85391365001e02980810c52187c1898479197e33040f8802106060b6c05484b3099e3e3c09283911f2622ac793807b24620f7a000c0b3016e001c30f8f3f0322392c0738db9012605fc000815503e23ad402987d48003064472580e71b7203a47c480011f363cfc7cb855b08aa001c06880b7055e3e1c085824b04ca240c66487050d1e1a5434c8f8f0db61c4c19881c50f023c9c15387ba855f156c22a807d04fe1bcc3ba82870db625cc0e282af1991042e0c88e4b01d23e240008f9b1e7e3e5c2ad8455000e18a430f862b01a202e465f81df04820c9c1978f271f1e01ec1bf92028127064472580e91f12039c6dc80011f363e5c22a80d105aa1b6436d89730de63e1c049884124b201bc7c88f6d006a166413291408127001c0c88e4b01ce36e40748f891f2e00047cd84551e7e0b5436d86f31f0e077c0858103016e02e40aa81f11d6a0b6c02982410126046a16ac1911c96042c0748f8901ce00047cd8f3f1f2e156c00380d1016e20fc0e0837f1f1e0c0c0f841c3a3c227a20a9c43105aa21fa085cf9700023e6c79f855b01ce36e40688ee708f2070436c86d512e6117c42083f51f25000600083b8820f0ff47c9400389720f0a000c0071f2e12cc0018f910002042c6dc929d0d1e1a5486190690db6) (q (ReplayFast.packedGroup 6 0x26bc7cc400f80a200060738e4b00163e5c2ad80e300123e540038001072e003c7c884011f3212d44e2872b225a1b6c3a2804b10ed003e0048f95072e002c7cb855b01c6116c003842b012611c46dc8745001e44b44e2400f8016000c25a80a9097a00847cc400b80123e5422e800b01ce392a005c00f1f22002c7c7829100223e647cb80091f2a01fc003800101c6157474d87ed0e26012e0bf81bf15a5003e0088f9900163e3c00780e31f2d003e0048f9500fe0a4402a8db9072a000c75a8499008e001c89c90b515ae1adc39091110daa0eec214842f1c96012c498900102fe092c07081131f12003c63186a31f0d015606d90e100c5002e0088f9900123e540018eb5000e00047cb80e701c61574725800b1b7200e40498be525a23e4434786990bfe015c33e87131f1206fc0528c6300aa092c7c38f6d007f072c351400b81ce392c0088f991f2e038c7cd80091f2a000c75a803f1f2610147c8842b001610ac574403f800202040d780091f2a11a40678419052e3e1c7c485ff03da023a008cf9b07f63e4c0048f9500063ad400885490966132c69e803f1dcd00462008f9100123e5400385551f2e024c2038db8801300240088e4a801301b479f80031d6a001c0008f9701c61b7c06584671f3600242ad81c102fe060405181771e4d00fe8069074801300fc7c88009000e1b644b9929d1b72041c36a8007007e3e4436c8973253a36e48968f9b1e7e002400186d30152117c010c0211dcd00fe2008009807e0314004808f87f23e42004c08f02fe002479380031d6a03c47cc8f9705363cfa047c0c50022392c01f804b01563e6c0048f271f32000c75a80070002028c21c8e971f2e3e442ab849901de140428384b30caa023c074883881df000c75a80f1000e1d7435a811301d3060479f40c58022392c01f804b01563e6c7cc80031d6a00047c984b5018a028c21484391f2e3e4436992a115d103160558f9b1f323e4c01f80031d6a002479380f1000e05fc062841a807f02ac7cd840b007e3e5a055d25f0022392c036c43d087607ea004c0091f3601b40bf9005005e400a036cf971f32004472580091f36119c7b48f9100063ad4003806d1dce03bc08986b3218636b480b8f9280db00247cd81a908ce021c00081010b6e259416d83690f21002e3908745122900267cb80111c963e6420580031d6a001c2ab80ff1e7e02ac07181c10db21b5436e8b130e26177c77381a500123e4421c878101d21082004c0e30aae001c0e086dd0e261b6435b86d5010e102c0018eb500020dec3c0800901d201b400540ff9f2e0044725817f081600fc498843b13f6175c0fd403f9b72037c01f40ab8ab2000c75a800707220e741d18f911f26126425a80aa8023000c75a80111e7d039e0018eb500230634008403f9f323e540018eb51b7200e40038f970aae115403792d10d1e1a64861871308e210a407480e7007d03a68618f9508ca3e4c25a85e311bd039e7cc8f970aae36e422a800700063ad401c806f0d321c4c2cd403f9f22173420f8f92802303a46dc801100063ad47cb803f000e03fc214842d1f2a0e7482f8f9b01ce3cfa074c40500233e5c7c8887f0d3e1adc896800700063ad401f80111f3204440018eb501de03c47738f2718a234441eb8f92802321fc34f86b701b21264089801100e5039e0018eb5031a156c0cc40e181c217a2062c5cd2416044a054c4b3097a3444773408f87ee0fec0474093a53a1e5c45d408f80063ad40478ee701de3e447cb8f99000e0ffc6dc929d0d221ad408a408f89363cfc7c88f9900063ad424c80031d6a001c68888a103023c9a001cf97024a36e40018f9108ae024a031c03d17c9000e7cb83f71f26023c003800100061d144b980c51f2a018c725865b0239018e21c823880070fdc7c98063025e02a47cc845300b6023c0018555000e04946dc80df01d2039c2388e4b1f2a10a432d83d90d2a1c042cc81270a0a12d40b6412f811e1c52073c0030aaa037c07481ab08e103160548f99225a031469e40638152023c00080e7005e0e740318f9515a6392c216812f080a36e2073c4951f26023c0038001080a36e4073874512e6196c72583c90471039e06f80a91f32114c001855501d211c4725842901cd04be003865b0d321c4c34a86db01a6023c001855508e211547cd900503223c9a074c08f1f2e000411c80030aaa037c0df40a98006023c0544093811e000c2aa800701d24a743cb8786811f000c2aa800702fe023c72580531e7e04bc7c88f9701c6070436c8973253a024c6dc412f811e392c79f81931e4e01ec0bf80030aaa001c7cb80e303821b6436e89730e2607147c984530fda04bc6dc8cc924b206fc23b82a51eda01547c4412f9f2e07147c984531e7e000c2aa800702fe038c0008403025e3e620e2c5c9011e392c79f80030aaa001c0bf8f9701c6070436c8973000232fc66092591eda11043b341bf885210e412384708333034c0cc408f9e7e023c6dc800301a605fc2aa8199800e1752047cf3f1f2e000c0478f91033200042018f9902fe155400383f91f26114c097c12f0eb23b9a097c1c1097204bc36a408f811e066606a8f3e811f05fc0018555011e3e640cc83fd1f2e3e4c2298152833305fc2aa80071b72175479f41918a4e3cfa047c08f1dce05fc0c884311f2d064602180070002) (ReplayFast.packedGroup 6 0x163c5a58186801b0aa42e081f5209e0b3408f85c30c9218bc8f7805f06720cdc4fa8919001a09041ff82f680bf47bc15485c103ea047c82782cd0b861924317862b05c6017c39e833b07fe27d4181c595023906a6181833b066e27d40d487d0860708f436288f485ef124416c873d0c560ce490a886e85a747bc288856311620cec31589f503521eaa0ead15912361cf427086cf03aa30640fc804f081103464fa80d0852700140fa82931d3e3abc75688f71d4e3aa45a586f6852744ec92e82071c61034616984e0801b07d41bc86c5235e0a4c22392c901a216540748eaf1aea3ab474685090019017e315862905c60b8439e83ff07ee0fa412085530d8a017a166c21d21521312117c075021a08bc5c482b30b860c0a117c5c300ea228c827864907ee101403a85c30b820b34086862f092a122c491927d07a22df439e84e50cd210dc07689f51d3a08bc18482f702b2047217bc2f7256a08dc0ab811c85ef011408685b111c60c3c17b8d3d072e0c9c39383131b7d0bde6d282f71b750c9e69e83970ffe1c9c6b18313839219ea187cdbd05ee369a184c0450b1a4ad464a8309044235ac6ef8de50ffe379a184cfa71f463e943ff8e4c845f0aa4827822f1b6e3c941ae8f3a845f043432a83091b6636d469e872b0e02140c0ab822e8613056401c85030e021a5455b8be501be3ce2166c10d22b2228c24582cd17110c0e2f1879c814b232c052893285f7165446642f782ae1bda051c0a1069e028a17ad14b07190b566e081571b3901d62e18074856f417c2704075835601d417a42af8d9623b203ac649209e18bc2dd82af0b822a2415b82f7144e0d044f08fed1fe20c3c04f876f00e90ade2dd904f056e29742e08a891526047452682d509f60c2216ac3b5209e0adc2e085bb055e04747f7879505f60b541818309893606fa181caeb0eb50bee202849b0cc211bc0e242f5835616ec5aa85dd16a50bc61c281a303362b64677416784f6059c13942ef9d7a001475d87c71d710b66016801b2066154a16ac2a9070a16348ac8c371236165215bc649056d0b361fb873c856f49ec24580f707ee08ea157d04f05390ab68ac8c368553198c2e183cc854f273c54942a58bc629ba14dc2e713910a6632a82898bba05ea13ed24508f61f8a123c02d022e03f43a542418cea18f411282231d3d08ee24584c6808f011c769422f9e76366c0ac8e8c81a7034c06f80d91abd034e6d480d31c75089e71a8e3b085638e2108cd53127106de33781b684032b1c07280d71ad102ce05984b0821f2654087891c83fb058408e41fb8c76195c3d78747233a178c29f85f90bee2b9c2af41f3829608ba0d3d15311690446081811082f701b454d40978c2205ec33386690f3e07cc1358d2d034e473c0fc80971af907c62c285ae83db01a438541df8a1627da0e2c9cf0b862a120e0c34b071106fe8f989350b722a020d5c5c30b3a0f320ccc48b0ead064615d823a831b0aa4156418991e6177447841778a62025a0b6c0d31856179209fcd15014e2042097c429024d049629681fc823b24d446e80f50bba16e44704115a2120e32089d19f063d044617a8142820f38fc71b84bd1c150406452891681ff0b6c0c44097812e2e52078d25d131903be48f8c9a81d320c446d40e78ce2185c19b40e196fe125c5da40c387e21934514850b092502ae89f9263223502960878a0681274004476406d91b201b2047c0f5014a024c04788470cba1e9c3a687af0e8e1c340368227027e130a052c08f01262a145308a7b249a2942049c0930a5e252431b808f14c229ec8da88e0812701b43188665115e210c31b8a51011e298453d847f012619643d3874d0e1a1484241853709d60b62049c6310fee2162036c093014a29bc0478a6109de436c3d3874d00da2a143ce8bcc8127023c53080a514de13bc54690db0f4e1d3481d8a510c76024a036c0a514de023c53084ef151a436c3d3874d2076294429688e11a7625246a7853700da29ea052c0a5150a2a340478a6111c2030c2be8a50814b023c53084f90aaa2a340ba865d14a21e9c3d7874d0e1a1e0c3a380a501560ebc07a8575044e053426140ab811e298427c8381151902960478a6109f20d6c546408f811e02ac0528a8514a203d47e3860b14f502ae05588d9151902ae04780a5150a02ac0708a6f00ce079423580f481c3029454288e109fe19743d387790dfe033e1d787cc815702945428a3f015629bc47081bd09fe19743d787470ac214dc37f83dd075e18e454940ab947e029454288e1037a1dfc53d40a5814a270c0558a8d0e1e0ebc31b80c5930603d2055c3bf1386029653d808f0c6e0bec546904d0ea602944f58067140203d2052c7a70ef2199416d83b1026a29ba047c08f014902a631d878b081640a2052c5310c6621640fe8fc6811f0dc43d387830ef218dc07a80a5011e2a32052c6e5027e089a049c7830ef203d4047c30913ca1a0c42d406d8e9a1c34668849f0401015602980fb0326046a028ceb11d8208846c1404b874a137a023c7f51b3900864cb81e913b10046296852f024d003e7708daf029e3cc2005c82b1e9d00263658105000f2a540008751137a081c560400180023cfa001c333162100060058f970ab6038c0048f9508b6000c75a800700023e4c0078f91008e0e54215809308e236e43a283fd0e42)))) (q (q (ReplayFast.packedGroup 6 0x6fc3d084f51e1a04ac49981b51ed5014608582a9028e005c00684b3209e101406a8385022a0f44028811b01fa03ec19c88cd037e1e8427a806480a3101482782a900be035408a801707a24ad400681470b76042c1c283030966300c89f8111067216c40b188b700a20d620b1c4b30a7e23e2028c06500a213d40ac897705a904562dd915a81ab10141548147022a058c32f85bb209e003406a862f1d3a128c1814163822a101400b81630019045600684b3209e04520b1c3f7043d051e00684b302161522052c0a50566081c0958eef1dd63ba47068b4b1dd9042e2b7904f001a12cc0a384ed0d9614ac297805f0ada14dc1dc84591ffa007c82f811d023e058c345810b05fd058e49c8a43199a28120a3c56f0a5614bc08f800d0966413c2b68ff30605028e07a8a2b0bb6289a02fcb69001a12cc2a4862f00be0e8405186cb223e14d406880bd20b9028e0c3800d023a06fc27a805f0b8207d429a904f0966067400b86d124ba028c064c5bb0539017e006811d037e061c00b84b3209e032489f811f0be21d7c3b5805f09ea1b4489d925d036a2702064c00d023a06fc27a84b3209e032427687a1028b3b3c78681491ed50326006811d037e13d40c380170966413c064814702c503260a18145005a2b5406487a1042a01920b1c11f001a04740df84f50966413c3d085d902c5061e0d381870a6a14c408f800d023a148c0df84f50b8616ec4518eca834f148c194800c830f003408e8523037e13d425982e90f4215246ac41838d7e19e425c86ac82c712cc2a48deb1b02364447f810b82560292079c4f109ea296206ac6c10d7e12dc33c40d38b762602068c2af023d02f636591ab1fc6067a051c12b03da364203aced702b6363a023d07f0083371c1c6400d801a005e2e189a30b76234a006c5bb008e413c03a800d0b82005c02081e500d22824103822914d1011e0068a6a802f0034535800d002e413c2e080750146047406885f10432282410380bd14d2008402390851ee103460068a6b001a01d400b904f0b820474051859500d2011c05ec5c70549028e601913f028613b401682190b6224f202fc11f009a1d52023ca0914d627643778a68802f01d482785c1002e087410c91530436456c00e80b90145005e365800d00ea413c00b80418eda45640a18302802f1b2c0068075002e0104023814700a61d52023c075023e0c0a020c2a90d96413c31782eb0286051400d802f016e032c050817915a2175c21f8408802f003403a904f00821b2c03a801700ae4ad445c811c802f1b2c0068075002e0c0a020c143022a006c95a401784062072006c075209e1924117800d0912248c020823b07da011c8278649001a122c03a822f008208ec1fb9177002e27d428b87aa808f17c410186490102014c95a82f50499005e00689230c92413c03a822f008208ec1fb820307da10842f8821907fe17043b68489008e017c00b80bd01a23ce479a8431044d03460ad811c817b3e0c2088f7e80bf0aa403a85c1001a413c24489230c9208bc020823b07fe0fdc2f8821904060fb421080470eda122c24a805f01a202f410840d19c8235847238e431c8a00f406840bd8586060c6cb8f231e4a02f479080d182b6042a02fc8e31e5a034c79c8f35046e3cdc715845100860e141ca8f33077647d438e40478916125432a805f023a06fc10881b5008e238c6d18d9d1b2a36a46af8da7008607247e8839502c6409a023c22101a23d047168f111e86011c39a84db1e9103460ad8f2a80bf005c110803b00be03440ad8f8b17c903467a08e2d085e3d0a02fcf9f08223e9a020c9230916170432482a9209e18bc1bc927d171219a41fb840507a23a7406884e516fa1cf40d68437004e456402f8385256a16c430d800511c603cc020913b0496144422780d51d1e08846b940d581aa22cc04681a923ea1a6a079cd751d5e3a34284922a801b08bc2e0864900ea413c317811f01e627d400686cb080a0ffc002818703ea069c0d58bfd23a1061e00683ff080a1b2c82780f313ea01d408f822f030d06ae002829305c60c220d3c2e32275003631782a9209e1924079822f00ea047c33b91d113ea00342e085c303560e140dd86c511d2186c120811d03aa069c1968e8b1ae2056c73d4241835204720ddd04f023e18bc324867723a206ec08e81a903ab1c4451341bb8552413c2e0811f03560e1431786490cee47444fa811d0352075410381ba835306a46bb41d5928a1a3450841ab871a017c48d41a99d7e056c74740f3801a01d408f80f305f5069e6bc82211d4103ce03a811f045e1704324904f0d9610141ff800501a2061c0fa82e322763a9c7578ea91d5a39f47378b4b01e5061e002824b034e0bbc0c38945040e24ca02fc02d22b20864120400d80ea08bc0d5811f001a017c1f683e907ee0ffc2e085c30c92413c31781d523de0e3416c851105a606a20ead04f05520b3408f83850482456448d830280bf413c15482cd0b821924317849101a20bdc1c28cf703aa090416c86cb080a246c39e805f1d8e138217bc649209e18bc8f782f6830f24b42c787c7030d003682782a9059a047c2e0864903ea00341c282410d9610141ff800506120344171430983ea44ec4538eaf1d523a9c5a58eac85c707d449688f71d0e163c0c38b4b01d1017e00284450d1625a4477892d1d0e) (q (ReplayFast.packedGroup 6 0x1e18d8006806702ec3ac40298066127494940198916194402b88e70032248c28580290782012c3108251084a02c4328805b12ba139423481af0eda126c2a7405b80ba194409d80c905f20c32025c0190c66015c47380290ca2122c2bf4029a32626ac37f866900b2355c1b6850b09161f9c2f7401991ce015c328848b0c66017c00c8029010222a4206862c8033017c02586ff0782122c40d8073022e006402d86510c6600cc03a8c8f20b20c8c33387f105cd01d6245804b0dfe142c05e801900b6015c32883b31246012c37f91710916206c1e08073022e00cc02f80190a16239c02d80570ca218cc09e8075190a19443e5808d067a064c13c886704e502368eb914d0b8901d633280c901620dcc3ac405f80961bfc1e0848b103601cc08b80750066084c02f4075803202fc042404b80e6142c245804b09521f9403a404b80e6142c49188e700ae194424586330cde19a429584a71aae0294099808d0b0e007c1d3804b1002477a046c50b091617bc1f89015081101ce285892311ce015c328848b0c661ec404689ab105a03dc337866907a201cc18e858b01710066285892311ce015c328848b0c6600640518d5701821ec404680f70cde02e2060c6330146194402b848b0032239c6ab88a906da066464285fb00b61712051c50b1246015c328848b0cce1884334831d04a212a43f28f8100ea02c408b902d06ce0d94392926f0eb2032200cc50b1246015c328848b0c6617bc1f883dd02760064310825124be230c05880a320d61d6200cc50b091617bc09d892300ae19443198c110ace034c00c8199090e48543f292490cde029200cc50b091617bc09e813b07ba0064060811b0aee153a069c7b1135619bc1e8831d00650326051839d1e0d0296052815c81470b9c48d80b080b7016c1e780c924fa143424587e500b6015c03a80a30c421bac069809f0dd1034e24586331f020fdc46140a380ae122c319865100b6143406487e524fa01d41cf86eb00264ae492786fd097e32141fb84e5240e0cdc08b8487014627ac19f85e3147501d603a811a8193016c02b8651091618cc33786690a6214cc6ab839f0b7602e62c382cf014b0074403405b8a1a015c328848b22ee49ec26b8b890cde19a43758d570be2152c0ae85c106da169c2d2920701fd015e02d805705be0b7416d850b13561bfc069811a80b7015c16f82dd05b6016c29885d708960354874803302360e8c3ed405b80ae0b7c16e82db09160354874811b01721f2202bc05705ba0b7c3ec83cf05ba0b7c02b8793023603243d8405785ba0b6c06a805b00ba015c46880d30cde14340d180a481ab122c2eb809d0412016418240d389161f94337853311a22e24371815c819319bc0fc831c817b0fdc6a240b985be0b6c0be87f320c102960938802811b0f044d540738802194409d807280eb04ec328873900e70fdc2494065836606e2031c765014d017e32683f103e1013e86e804f071d01466048c0b0ce1013e00b831e808f243c4f440178b76005a021c1d11009005e006810b00260474079904f0966010c276801715de15240278144802f003408584b30a92003400b810b0086413c009811d01e6011c7fe801d04321e8c460804f8a7e0712023d04f05520034085804300261b2c25980b9017612ac10d8047009e01442e0800d0216004c08e80f3209e12cc02184ed0d96017c00b8031178e05e40528ecb0389014605b80b9071a0bc40538376809f47042e09158808f413c05c821b0216003425984ab002e047400980f30f422302021c5c10552197c2e180130216017c00b800d209e18bc0e2811d01e61afc0278047151a283c54480431495013e08e8a0714ba290c0218a60808f170c153800d023a042c00980f300be170c2b9812d0bc62942021c12b040e11bc78591d11f4d004e2dd8013009e010c7ef890702321e4c289904f053a406c085889d0026013c0218fdf120e04643c98513209e0a7480d86231376011c131826902ce0e32021d04f019216ec2028013009e413c00684b30a66067400b83f70306087c4dd86030799004e02785330026010c2cc84a88087004c02786230b2e26ea009c04f209e00342598533033a05fc24a810b00be18bc8ac81f5006232640098fdf120e10943118921251626ec1a68271038e074c13680630f4602f41ff85bb09560c9441382ab008611744e6404380e60234028804300ca2c347d640739faa39ac0328fc880c7017c02784251fbe188c1a6810b001a12cc2dd806301a605e42278827009e125400b807300ea03546f48fa904463eca06ac17f00c901d67278d6d0446396a039cddd1f42088c7d7406581b2054c039839518c9018e2dd804f1fbe241c49081c70a66188c1a689bb0496413c00684b3033a05fc085838d1956320c192854900ca01d415588c900c6023678284b91f85018e06b8043011a2c3434f8f4b1b8a25cc031407582160034259882680cb12cc2a4810700ca23fc2f083e3096a01d2032c8c900a3385c25c8e6480270aa464c803103ea013c827800d096614cc0ce862f00ba07e40eb865f080a0fdc0c1801304e2068a027c05100ca1b2c02786850b82151c20280b280cb413c00684b300a204742e0876d22b2050c2ca4051823a01440a3800d0966413c06a84ad24c6019206ac147001a12cc827913f00cb042c00684b3209e) (ReplayFast.packedGroup 6 0x97a001c00301d602fc00a866d0c62183c31786330c2a10140fa840707fe13943ac805f04aa0c8c1c183b70126030654a891f0e121e2203cc71b00a1000e001862f002a19b431881f500d71b84965832301d223ac63a814f02b606f46188d252536132c2b540038c5e18c400a81f5017e17f430786170182000c08e891f171e324464d838518ce0c5464f815b051a32c42658cb300f232b2001c015017e18c40fa85fd076e10a40358b8f192232b406f828f000501ae00a80bf018218cc035867f05ca02fc06480d700020c2c06a40d7802a18c407484fd05ca02fc3078617070a0c5409e80d518d6335c265850f19a6118c66d40d5802a18c41db822100760a3c87286ed219a1cbc34784b30cda19ac67383c5218a3c641f68d46819318c400a83b7085217f4064406b802a18c41db8429017e17f403580c997262e7c1c28b8b17462ec4071828d000501ae00a863101d218cc52d84fd076e10a405f85fd01920e14069806b0442330c66982910005034e318899c819318c430786170622000469284cf044234642d189c6818318bc31881f5063e2e7c64d8001123e088420e899c817f005406080bf19120a5431886330436085c00e802d024203245c78b9f01d20bf45c187dd1715032628784eb019203541fd80d281ab0bf418384cb1a2619cc69440d3a22a14dc0df811d2102053c0aa8bf081930054318862f123e047464d8bfb02aa052c061c2fd184103063619122817f322414a80150c6218cc10d821705ca007401680bf05fa04842ca80e101d2319c61281f317f502fe319812100bd00260048cae817b14f423f89ee80fb13cc03e4073897a01ca05cc0d704b20ac205bc1bf104246840ba80a2814b457c92440a3925e286a046c9cf00d901fe2e98e768007000c4ad407d800607ea03dc00310e901e6001828680eb000c89c40738006459a032c00321e9017e69284971811015e936811e80970e8c1d585ae80670ed45d68c0c8053027c55340099d023312002c24710d5000e00180050cb218dc0014005800a00243d38783104500263d387830b7e01fc03e88910b9615ec8e440058bba1e9c3868009000a222a004c70d1605001603d807f11062b6c5ce852510da21e429b8568800700cc40c8009108a00cc025800310320d144054003805207bc002805f000601e403e925f00ae019472b800300f201f472a8e2f0ab60712032c3330335015e001800524be107c03c805f0cca18bc10684250dbe0ea4065864b0b56066c0328335104a191c41b821d0f42015a032c07900fa395c3398e50800b000c03c805f000a01fc03e8e5311c60ccc7318e390ce639a42a4806506fa1f3a032c07f00f205240ab8e110996399a02fc0650cca000c47181950c5e017a032c66500061b7c0658467041a10941d485ab0c9601940cf8533243d01960ca92b9011a028c039402990320cfc409400380061edc04f807b00fe00a41a685bd00ca218442f885d16ca1da43948af310c50196419807b00fe01e4032887d14b22b6c1da8bac80cb20a403d807f00f22d943b487230e5210d457983b510d900a60018029013e07140528064805301ec03f888d10ae221403a8b650a7a1da439f87290f82313c42790130696223c31f8028814b01ec03f807915da177439d8c591105028e05280a310ad029603f807915da177439d876322b9028e03d8885109e095c43d408d91161774446407590ae0cfc42a407390ca01962ee88628007065c317800300bf0974338404b80be000c02540579c9e168c732400380fe01e403e86650f6e000c5e8805717cd000e3db879f0cca027c0328003049202c406686de80cb1edc83c807f00fa30b4676877d0ee633ca02fc07f00fa012c3db915719da1dcc6a7405b8a36005a02bd22d0341012e12e87e0806721144148033002e146440f403380f601fc03e8adb0ed21ca407a8af3106645a4014c5b3106d009e1a4824b0b12009c1b887a70ef215c2013c24b014e0dc43d383410ef205944c7401394c613c4538400d982e17fc602400b86ca1f4a004c3470fd1001e00480190b7628a40618103000e0f44013813913ea26c447e83c1001a0c8408280650015003600389230032002447e83dd1362142c24588c510022b4c51480c30b7627d41e78b6722b2049c18f84cd0be62612004c00d001200645988009000e0f3c2e2400d800e0f3c0068cfb0ba2002400c83d10782142c2458013006603dc0cc81171126127411e802906ea01540c840338012004c900400b8b3e2ecc005401380320412006c0090032041429440098a1600640098d34800f00344d5800700b2142c37f89230032122c1018ff501f2002420f82b6801334d4190870f0dfe142c491803303be454c69a832112460022006c50b0966003402580190e61012e4d5800700b21bfc00c848b0a16248c25986850fbe012c00682c1063e3fd415180f902c21d440c4404b8dfe26ac28580070d0a016400c848b0e1e248c69a83211fea0a8c07c803382c20c84082810100ca3d52003c01900ae34d400c81df232619bc49189ab0dfe012c3ef8279043a015c2858203000e107c82f8421054600cc27040078fbe049c003405780961bfc49181270032077c28584b3001a0b04294404ba32619bc37f89231356006428584b304f624c411c80b707e607f4025800d063e07f2025cd350641))) (q (ReplayFast.packedGroup 6 0x92c8fd801b008a088c6698bcb0086331a022c02123f6074c554805d0c6207d41258bb116f62e9c021c9e908621a94389878e807f00848fd81d31552017402c80350c6207d4125801b0006268c01f8201007617fc6698be9050201c40b686970e0e440201fc0031a122e6c5e98cfd03860762010c01b004a008201bc01b004a268c01b803b8bfe2ec201bc01b004a268c01b85ff19a500de009801b004a268c01b803b0b3a1a1c95240378bfe32b2012c037004a2e3c1118c90804b0894012403780062e6c64b822119750086009859d0042006c00189a30bfe2e6c64b8cbb2562350434790cd201d008600d80031762334c6848cad2562088c26992a4803718c431785c5003618bc02185ad006e006c01f86310c1a0de40fa859d080200842ff860f0c5e18544d18225193632c402284e505fa0c7a022c62f0c661d22010cd47195a0a14112803b00421a3c34b90c30e0e47ac05c8d4d136e2fa201fc5ad00361674028803f1a8d00de00d862f006e010e0238bb0806f006c31880371a8e17fc4d18225194a01140218d3901ba2f8201bc01b0b3a00dc01f801b00a318bc023c5ff02f500fe00192b11a7e0a1403d4037800619ac022827b136e00dc6568d4d00760cac0104037850a17fc4d1822503d632a200dc59d000619ac6848b9b0b5a037c6808047006e2f4c00d827519ea02d467c829100f607ac0288cfc8037000c2ce8b9b0b5a3404684803717a6037c0238c9708ae18c4317860d123e019c214801b00ae33f44db8d05234a1b9c3938cdf222200fa02bc0df06ae44b43a284730bd601d200dc003173600ec6848d0101be167400d840119fa0e4c1ab87270e5e1be434c83bd03d201c200dc003173634042048d0d136e34141cb801a806f000c68480df008e325c01d866d0c6218bc335808904f6183448f8067085211342008d0d04b602443b0869f09ee00da023c0030c6218bc022829f008607d467e803517a6092c0234051936e3412022c05d053d00861128550803700ec2ce801b00062f94638401b8d1e430c23083e0802b48a459c40138c6218bc2e240038cda18cc00a82af002a0114001801b00262e3c08e8c6700d6017a009c0150c5e000c319811d0042004c00a862f0c62008448f8003023a0144317800300ae18cc5318a7114a60d0c09640578c6218bc547402180060114317801b06460474033802100d2014402b80d280d318bc31984eb0a46077202bc3710f4e1c343a6866d0c6626544c380271a9e14dc24f8998804318bc0bf804500360dc43d3870d0e9a0c8c0338633000604741bc866d0fc6014402b81e900424ab41a881bf1a9e14dc24f89da80af0dc43d3870d0e9a0de40bf80030cda18c43198a6914b60d440df8d4f0a6e127c53a40518b522fbc6458bb5017e053c622401b8006006c08e40458cda18cc89e8b628037015c06a401580360284319811f00060a84318860f0c2e18bc034805105ca0c8c1bc8385062a3444060870906e21eb4344807917162e8c5c98b87051a06043a78b97012604bc5c7913b008a092c00a82610f3a2dec119860080f319b433580788183000c336862f0c662dfc20389f918350286319811f0c5e01a402882fd014204743848bf716fe2fc42038151183502860ff8633023e0a84336866b06e21eb4378822b023a043c03c8b7e80a318cc08f866d0c5e19ac0288b9f0e1201e607586850d961164226812680d318bc18f80788037006c08e8633023e19b4317866b00d22fdc028814f063e0bf45f840698c6218bc319871b029605540618c74803704740348633023e000c31780a1003614740b78c8b02aa306a050c60f0c2e18bc2d081130645006e336856f07f615ac2bc80030c5e06b491080d5005a006c55483230c66047c31886130c1e18bc33585af0b8a005416280a11ff2019c06040bf8cda18cc688859280af2e7c63a866d0c6619ac05f8155034a014407c805681ab31d4336866b173e02fc0aa806100a101ae633862f063e19b4319815501aa2fec0d2813700ad017e06a815500c22fea001c00307e2017c00186132481017e03580030b3a12cc30a85ad023a017c2738407017e0e1406b80d9190231e4148840118fa321c06f807a81b3036c0a78c3b186a118414892fd00e9035e001861509ce101c2ce8b8b17562e8c1488401174e2ec4071807a81ab18c43198155029e2fc41568c24817f02fc618405f80be0c1c03582fd07150326318862f03ea03ba02fc63100be07d4064883500d618bc319831f1936247c074841d14b613f4692840701ad017e336862f0c66035418f80d1080e017a06ac0d5019618bc18f811d01af2e7c63a866d0cd605540a7805107e630c206ac06b057e0ae4406862f063e04745cf838b18ea25f40a78c3080f319b4318862f0c6619ac08f8078819316e4001406b81aa01ac06480150cd6000c30982970c6a0e6494b40d580d6000c317831b1a2619b430986110cd6041441580e723aa4a5a064c0c90c5e0c6c31881f5193623ac078864506aa344a035c06b01931fac38f406b8c1e185c317806b052e0a543e5406b8192005465c82c7259218c40fa866d0c5e01aa064c0030c1a18d48a2824b0b3a12cc317863307e20c8c9658bc318ea348468c84530f8e0f0c1f28d1718621c9c09d9151112a2af496940038c6218bc00185c4817f05ac5cf40938c62) (q (ReplayFast.packedGroup 6 0x1994002809f194e262a001c38500610006473852f00021b2c3df8aa70ade01341f34001800611ec0008067001d00062978000801f353c2bb805b0a5e003c1c6847b13f200d4015853700060d2c547882f006e205c00a83b50bba2c9a01bc015174246fc3de864116ad00d61c7838d0063244c354400f8006003c6a78029a4be242a007c49b0a5e00a4137819f0f7e09b402d80030a1e145444d800f006e00c40be8d4e801f2a9c3df896f023a003c01a8bd6806f016c18f403583ca019c6208a8e806314bc094803a805f14f4009400180020faa016c001104900ae00090d4804b0004894402380023fb200fc0011ee500760008766802f00043bb400b80023eea002c3610016146400b80050632002c28c8017000a00741e4892301561ac408c85490b86170421987331ffa31740b0803c803b002c28c80171aa6188c4e485d70f09002e49180130056002c1b08023003e0072011c00b0056200a00ec00b00560014012880280171b9400283c9124602ac298800b0962047418f823e8017002c443802b0bae174c00e400b800a00ac04f80230ba6002a011c02d124600ac0c98005079202ac4e485490362008c1908105006d00b6015809f000a248c2a4836f137600b451a8753101e16fc165402d8d961b02015c00100560e84372802b800a48fc2e985d700561d4c4a1402ba47e175c68a40258ea645ca011c31f0be90076002800b827e1d4c4384005879214c449180050bae221c365800b039a146400e81770b89007e0df80a90de900761e48531000a175c225888718ba1b2c491800b039a145408e8519013a0074304898901f22d9c19185490f42370a00ec0050bae221c1e4809d18ba00b4912862310d1002e2da80050bae221c04e83c90a62083c2258c5d12461af401c80b30a321b2c80b87b9019a032c2278031003e128402a801d00164924191401f895e3524304401d8002102c17284a10be2046c12480ed00160c8c3f78671070a01dc17686c9134e01cc33c400b80020b9c92d85a70b010016298892306c2007400285cf0b7e07d401540058002007c00e8361079214c44918005258216d42e98023039a002c4678ad50f7246bc25081310002151435d8077039e1aa2005c5d325820f2429888c721ee078444f4005803e007401f83610792001404387b9019a1714298860d03ea0814435824507aa05cc3eb4005803e00741b083c90a62248c22186c70cce00bc002800b07de39d2005c0810c1a07d4102886b012a026c0058317008205ca002c0010c9e0f2404080390a62446c2b380250c5a014c01a80050b0500be01f85c4803f007c00e83610a62248c2e785bf03ee00ae0008549107619c200fc01f0ba60f1a00fc001091a007401f83c90a62007c221840b075617142ce864f00961b9c14d82f30c5a1a9c35582ed12221b2200fc043091a00fc1e48667087a1714000801f005e00ac1d6848680870004246801f005e00ac01f83c90a62225c443807f088a199c80b83ab0b8a193c2d78301090e0bcc1c5860c803b1b2c44b801d07921b2c22287b90a62123444c401d8d96033405d8ffd003a090c3068bf3121a21aa01fc3d306c222fa01ec1f5059223fc074818d1ef100ee0008e0e807318ac25d8053223500de51a8d2a806b0f5424287fc806301840a0848f095d00a60008670804b000462687b28007000429785d7000600a47f6809f0f9228f43cf81f9060900862e88908802703d42f6801314ed006e1be919c802716e45df80f4801b0b6c0c54003824a0006001866b0cda000431980d10c0a004c00d84eb0c1e18bc30a83ff09ca1d2424b800c8027000430983ff0c1e18bc31880030cd618142e285af107a004c00d84eb0cda1b2c226827b0c1a013c1db82fd0191006e001866b0c0a006c0018d0d0c5e011c6aa401b880e0002009c40500030004001866b0c09000600d800300261674010802500022e6c66f8cbb25624364866868f000618c43198d4100e2325c01a803922b204846024001804a0084009801b006e00c400192b10cd618c40fa87ef038e0074125915913461674319800106f200ec03880390242003201dc68f0d2e433438392a3056209fc65b40018c5e19ac001863103ea1fbc0e3801d22b2167401d868f219a4a8c1918000807718cc038803902424b4a018c0250076268a012c0210026006c012803d00622ec45c98b9f172e0a04072863103ea092c2ce862f25960c7c1bc82e51d2645ec38185ff056900c633580030c6207d43f781c7003a09dc01891590c664ac41118cd3196e00fc1568bff02aa31aa01fc27f04961674318862f0c6600fc663929d0d1e1a6433e90c30e2608d41ab8ccb07e20fec66b85ff0f1e205413e8b3b16e211f45ac403f8c6218cc1fb89b7178e332c667809f234a048c397804317fd00f6010866b000618c400d802503ea1fbc00e827700624564009859d0c6634245cd8cdf197633d4958803d19fa4acc20089b7178e3434682809f007e4694091872f180a010e34c8ab6807b1674001862f007a010c68083570e5a421c18f82e51d25010e00183fb1a1a115c01f806f115a1a3a01fc0030c6218cc0ac82ad1809008600186310c5e00840fa81d323f6092c554803500ba016401f8d0917362f4c67e8c05256227a421884c10ec234040ac83fb1a1900fe01f802103a62aa402e863103ea) (ReplayFast.packedGroup 6 0x11e7139e00140bd8b670b7e009c0128007000600042c88170800f000c0534005802e000e0028b6700522d9c00a8b67001e17440018665003a06fc01680070026002419d833702be0b6c1b1800c8013000c0098b67001e19942e8801d005a001c03181bf01ea16fc0008575045a3b8c004800d0c860d5405e82d705a2057c89340098006002c0098b67001e19942e8801d005a001c0df80f50b7e00042ba90130042057c00480108017000c33285d1003a018c07a81e301160eac1d190110bda0ce419d90130056187c77182528007002c00f8b6700060052005cb670ba200c400d827504f2022415d831d004603d42df80010016004c366802f013200641b5895702be001c008840f006500661ba86450c521a7424e839b24c1002e5b38015003e00c41a585bf01ea00042ba8019067a006c0db800a80330b4416d80188037008c0f280f50b7e0004009801b02be001c008847f09c5006e5b3801500620cf400d809912fd006e2df82e103f10066009801b003214ec4f740238cca008c0174031806a00c413080f5066616fc000802f033e066c299810d002600441278006806b0ccc3e4802e80631744302401f8ba2007c017cb67002900b600183790029000e001878d005100060008a8e8057000454a40298002224a013c001102100960008d148037000451a4019800205a200bc0011e390056000920080230004529400f80022902006c001142d001e0008a62800b273c0bd4001939e00042df806c8003001c00080051285001e07a86550512001c000800c800f001c000800500160044007902f2311003e5b38104800f00140038a7e801b00148b94007800e04740178184800f0a6400080050bda25ea000c08d000a0034410800d000a001c0008870801b001c297800b002e00141db8c7a800f003c00a8007020a0b0400981050caa07048db4007801e003400a801706e20b6c00987a9000a14f409a8bc50ca600640038b1b081e2d4200ccb37081e2c5a00ac00516de17b42dc8b6c801b003c5b3800c801f00144f6400d904200161b887a70ef2003401283710f4e1de4057800d03ca019c00a800f000a14cc01389bf0942079404282a101021d4c041862b00321744311861d001a00b4245827d06e21eb434487a70ef2006c07a8d51082218044f54027801e00540f28005003217443a983710f4e1e0c009801b0b12195407a8575198a08b438b85c502e60c5a00cc00f0c4626ec00a400f8ea60dc43d38779002a00341af8127001e033c7ef400f802a00341af81270052003c16d811712de0dc43d4801b01ea33c401381be801f0054006835f024e00a408b896f000a006400783710f5e1d1c08e8cf1037e00ac19f80f50bba27f44f5402b9432287c0de8b8480530054006835f024e0dc43d38779019e49ca00dc9cf001a006c015812706e207943d3877919c22bf400a800500521994006802b031e049c0f283710f4e1de46708b25149e00649248013163a46c4590402b8052006c00a800d000a00ac57f8109083900ae00a8005000e00a400d800d0ba2007c2dc8003146600c457d4029803600540068005005201b42dc800300562bea018c07d15f100ae2f68afc8007000c1a64029801a049c0f283710f4e1de46708ae10026063c1b887a70e1a00540028019001a29143e289388037006c1bc80288037005400286650036293c036401b801a0054002800704fa0dc43d7874700622c7c591801b005500c60068015000a001c01a90d7006217b42dc81da806b003400a800506f2001c08283710f4e1c341a5901302be00d42f686730b7229ac8228012806b2c7459091db002500c658e8e49164100ae58f8e491645005600a8752805300340514015801a0054014802b006203d42ee808f014500c61b887a70ef200c2015c02906e21e9c3bc802b00630ed41058607018900ae01583710f4e1de4006800500ce07940188ce104ce2fcc5704031801a0dc43d38779005600140f28ce115c22fcc1328563014900ae0148015001a003c31b802b00620cfc2ee8afe80630cfc57e402b876a0312014c015242d009609381e5015d00561af8005001a049c00785d10caa0054012832305ce1b2c53c901d04f50056006800f06e21ea42c480b705b606fc07a8015004f1c640094015948642ec009400f8892003600285d7001a2c14046400d801e1d4c1b887a70ef202bc0f2878301ea00142ba8d51075e053432a81bf0026450c31391b70c9e0d2c191800c801f0dc43d38779015e07943c180f5000a15d46a883af029a195429685dd02f6002c8a1400581ea00141b887a70ef233840f28d51075e00543c180670b9e00a40138ce500221abc01d800e8053495400ac9cf057a0dc43d38779109233844ff400f881608c44c740058f0a1a0c26c40038006199c002827b0d9600d4002c003000a000c000809f0d96098435386cb00521b0434986190c461a0400790f920f219dc33c814905ce23fc1c2880909d1003e34086c10396004c33284810a9a1b7c0568425089e1aec17686ab0722156c024828b018e288a002c6690cce1994182879f033d000e00186850cd219941c686cb03cd000e17383790006109c05880050cd209ac04b819e800b092c354828321a6001436f86bb089e17fc03240058cd2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41222 : (runProg 6 (evenMask 217) (s41222,get4 s41222 0) p41222).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h3 h15 h26 h28 h30 h55 h63 h64 h76 h80 h84 h90 h100 h104 h109 h116 h117 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s41222 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4170 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z919,(R (R Z5313 u26 26) u90 90),Z919,Z919⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6120,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6894,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4632 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5398 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2093 57),(R Z6322 u80 80),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3322,(R Z7058 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z424 65),(R Z4869 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1378,Z5618,Z1378,Z1378⟩,⟨(R Z2264 u36 36),Z6506,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3545,Z7266,Z3545,Z3545⟩⟩,⟨⟨Z653,(R Z5051 u117 117),Z653,Z653⟩,⟨(R u30 Z1620 30),Z5960,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u121 Z2542 121),Z6744,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3801,Z7543,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4278 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,(R (R (R Z5332 u26 26) u90 90) u109 109),Z973,Z973⟩,⟨(R Z1920 u117 117),(R Z6174 u80 80),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2958 121),Z6924,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z294,(R Z4741 u76 76),Z294,Z294⟩,⟨Z1182,Z5422,Z1182,Z1182⟩,⟨Z2166,Z6368,Z2166,Z2166⟩,⟨Z3376,Z7083,Z3376,Z3376⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4914 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5734 u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6550 u28 28) u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3635,Z7314,Z3635,Z3635⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1695 65),(R Z5992 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u55 Z2630 55),(R (R Z6783 u28 28) u80 80),(R u55 Z2630 55),(R u55 Z2630 55)⟩,⟨Z3840,Z7609,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4303 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1070,(R (R Z5350 u26 26) u90 90),Z1070,Z1070⟩,⟨Z1969,(R Z6214 u104 104),Z1969,Z1969⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6951,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4777 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1223,Z5462,Z1223,Z1223⟩,⟨Z2212,(R Z6412 u28 28),Z2212,Z2212⟩,⟨Z3427,Z7104,Z3427,Z3427⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4945 u26 26) u90 90),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5792 u109 109) u117 117),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u63 Z2413 63),(R Z6612 u104 104),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3689,(R Z7415 u80 80),Z3689,Z3689⟩⟩,⟨⟨(R Z780 u15 15),(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u100 Z1740 100),Z6040,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6814,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,⟨Z3885,(R Z7755 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4531,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,(R (R Z5379 u26 26) u90 90),Z1105,Z1105⟩,⟨(R u55 (R u7 Z1996 7) 55),(R Z6276 u104 104),(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨(R u116 Z3117 116),(R (R Z6996 u28 28) u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4796 u26 26) u76 76) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),(R Z5538 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2237,Z6452,Z2237,Z2237⟩,⟨Z3489,(R Z7205 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z605,Z4984,Z605,Z605⟩,⟨Z1581,(R Z5820 u109 109),Z1581,Z1581⟩,⟨(R (R Z2477 u46 46) u64 64),Z6717,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3729,(R Z7464 u80 80),Z3729,Z3729⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5203 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1788 u3 3) u36 36),Z6074,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨(R u55 Z2829 55),Z6866,(R u55 Z2829 55),(R u55 Z2829 55)⟩,(R (R Z4036 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4190 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z935,(R (R Z5318 u26 26) u90 90),Z935,Z935⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z6130 u28 28),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u57 Z2940 57),Z6898,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z247,Z4654,Z247,Z247⟩,⟨(R u7 Z1143 7),(R (R Z5403 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2102 57),(R (R Z6332 u80 80) u104 104),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3335,(R Z7063 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4876 u76 76) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1387,(R Z5629 u109 109),Z1387,Z1387⟩,⟨Z2269,(R Z6514 u104 104),Z2269,Z2269⟩,⟨Z3560,(R Z7278 u104 104),Z3560,Z3560⟩⟩,⟨⟨(R u30 Z658 30),(R Z5068 u84 84),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5968,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2560,Z6751,Z2560,Z2560⟩,⟨Z3808,(R Z7578 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4283 u26 26) u90 90) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R Z5336 u26 26) u90 90) u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1924,Z6182,Z1924,Z1924⟩,⟨(R u121 Z2962 121),Z6928,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z298,(R Z4749 u76 76),Z298,Z298⟩,⟨Z1193,(R Z5427 u117 117),Z1193,Z1193⟩,⟨Z2183,Z6378,Z2183,Z2183⟩,⟨Z3384,Z7088,Z3384,Z3384⟩⟩,⟨⟨Z497,Z4926,Z497,Z497⟩,⟨(R u30 Z1450 30),Z5750,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2321 u61 61),(R Z6558 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3645,Z7324,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z746 71),(R Z5095 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),Z6000,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2647 116),(R (R Z6788 u80 80) u104 104),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3860,(R Z7624 u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4334,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1075 u117 117),(R (R Z5366 u26 26) u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1974 u104 104),Z6224,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z3047 121),Z6956,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4782 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1230 u84 84),(R (R Z5484 u109 109) u117 117),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2220,Z6420,Z2220,Z2220⟩,⟨Z3441,(R Z7158 u104 104),Z3441,Z3441⟩⟩,⟨⟨Z547,(R (R Z4949 u26 26) u90 90),Z547,Z547⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5797,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6636 u104 104),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3696,(R Z7420 u80 80),Z3696,Z3696⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5183 u84 84) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1749 100),Z6048,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u55 Z2735 55),Z6832,(R u55 Z2735 55),(R u55 Z2735 55)⟩,⟨(R (R (R Z3986 u26 26) u76 76) u90 90),Z7812,(R (R (R Z3986 u26 26) u76 76) u90 90),(R (R (R Z3986 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨Z141,Z4566,Z141,Z141⟩,⟨Z1112,(R (R Z5384 u26 26) u90 90),Z1112,Z1112⟩,⟨(R u71 Z2021 71),(R Z6296 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3198 126),Z7024,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4834 u76 76) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1353,(R Z5561 u109 109),Z1353,Z1353⟩,⟨Z2241,Z6464,Z2241,Z2241⟩,⟨Z3503,Z7219,Z3503,Z3503⟩⟩,⟨⟨(R Z620 u15 15),Z5007,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1590,(R (R Z5832 u109 109) u117 117),Z1590,Z1590⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6726 u104 104),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3738,(R Z7476 u80 80),Z3738,Z3738⟩⟩,⟨⟨Z877,Z5222,Z877,Z877⟩,⟨(R u100 Z1793 100),(R Z6082 u104 104),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u63 (R u55 Z2833 55) 63),(R Z6875 u104 104),(R u63 (R u55 Z2833 55) 63),(R u63 (R u55 Z2833 55) 63)⟩,(R (R Z4059 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4258 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z943 u3 3),(R (R Z5322 u26 26) u90 90),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1885,Z6140,Z1885,Z1885⟩,⟨(R u121 Z2950 121),Z6911,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z270,(R Z4711 u117 117),Z270,Z270⟩,⟨(R u55 (R u7 Z1149 7) 55),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨(R u121 Z2123 121),Z6350,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3352,(R (R Z7072 u28 28) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z461 u26 26),(R Z4887 u76 76),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1391,(R Z5643 u117 117),Z1391,Z1391⟩,⟨Z2274,Z6524,Z2274,Z2274⟩,⟨Z3609,(R Z7294 u80 80),Z3609,Z3609⟩⟩,⟨⟨(R u30 Z666 30),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1659,Z5976,Z1659,Z1659⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6760,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3824,(R Z7589 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4290 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,(R (R Z5342 u26 26) u90 90),Z1032,Z1032⟩,⟨Z1937,(R Z6194 u28 28),Z1937,Z1937⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6936 u28 28) u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u15 15),(R (R Z4761 u76 76) u84 84),(R (R u7 (R Z317 u3 3) 7) u15 15),(R (R u7 (R Z317 u3 3) 7) u15 15)⟩,⟨Z1203,(R Z5435 u109 109),Z1203,Z1203⟩,⟨Z2188,Z6386,Z2188,Z2188⟩,⟨Z3390,Z7092,Z3390,Z3390⟩⟩,⟨⟨(R Z517 u3 3),Z4931,(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1485,(R Z5766 u109 109),Z1485,Z1485⟩,⟨(R u126 Z2391 126),Z6580,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3661,(R (R Z7401 u28 28) u80 80),Z3661,Z3661⟩⟩,⟨⟨(R Z754 u80 80),(R Z5112 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1718,(R Z6010 u104 104),Z1718,Z1718⟩,⟨(R u116 Z2693 116),Z6798,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3864,Z7715,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4402,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1079,(R (R Z5370 u26 26) u90 90),Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z6248,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3060 121),Z6973,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z334,(R (R (R Z4788 u26 26) u76 76) u90 90),Z334,Z334⟩,⟨Z1235,(R Z5499 u117 117),Z1235,Z1235⟩,⟨Z2225,Z6428,Z2225,Z2225⟩,⟨Z3447,(R Z7188 u80 80),Z3447,Z3447⟩⟩,⟨⟨Z553,Z4957,Z553,Z553⟩,⟨(R u63 Z1557 63),(R Z5803 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2452 u127 127),Z6660,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3712,(R (R Z7445 u28 28) u80 80),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5194 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1753 100),Z6056,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u126 Z2813 126),(R Z6844 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4006 u76 76),(R Z7834 u104 104),(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),(R Z4590 u109 109),(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨Z1121,(R (R Z5388 u26 26) u90 90),Z1121,Z1121⟩,⟨(R Z2052 u36 36),(R Z6306 u80 80),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7040,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4855 u76 76) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1364 u28 28),(R Z5577 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2246,Z6480,Z2246,Z2246⟩,⟨Z3512,Z7224,Z3512,Z3512⟩⟩,⟨⟨Z628,(R Z5031 u109 109),Z628,Z628⟩,⟨(R Z1602 u127 127),Z5860,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2507,Z6732,Z2507,Z2507⟩,⟨Z3760,Z7497,Z3760,Z3760⟩⟩,⟨⟨Z909,Z5278,Z909,Z909⟩,⟨(R u100 Z1799 100),Z6102,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u55 Z2838 55),(R Z6886 u80 80),(R u55 Z2838 55),(R u55 Z2838 55)⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4263 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R (R Z5327 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1895,(R Z6152 u104 104),Z1895,Z1895⟩,⟨(R u121 Z2954 121),Z6918,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z290,(R Z4734 u76 76),Z290,Z290⟩,⟨(R u71 Z1167 71),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,Z6360,Z2151,Z2151⟩,⟨Z3359,(R (R Z7077 u80 80) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z484,(R Z4901 u76 76),Z484,Z484⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5717 u109 109),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u100 Z2282 100),(R Z6542 u28 28),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3619,(R Z7300 u80 80),Z3619,Z3619⟩⟩,⟨⟨Z696,(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),Z696,Z696⟩,⟨(R u1 Z1675 1),Z5984,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2602 116),Z6771,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3830,(R Z7593 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4298 u26 26) u90 90) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1049,(R (R Z5346 u26 26) u90 90),Z1049,Z1049⟩,⟨Z1957,Z6202,Z1957,Z1957⟩,⟨(R u57 Z3020 57),(R Z6940 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4770 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1210,Z5440,Z1210,Z1210⟩,⟨Z2198,Z6404,Z2198,Z2198⟩,⟨Z3417,Z7099,Z3417,Z3417⟩⟩,⟨⟨Z532,(R (R Z4941 u26 26) u90 90),Z532,Z532⟩,⟨(R Z1496 u94 94),(R Z5784 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2402,Z6602,Z2402,Z2402⟩,⟨Z3670,(R (R Z7406 u80 80) u104 104),Z3670,Z3670⟩⟩,⟨⟨Z774,(R (R Z5123 u84 84) u117 117),Z774,Z774⟩,⟨Z1732,Z6020,Z1732,Z1732⟩,⟨(R u116 (R u100 Z2698 100) 116),(R Z6808 u28 28),(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,⟨Z3880,(R (R Z7743 u28 28) u104 104),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4514,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,(R (R Z5375 u26 26) u90 90),Z1088,Z1088⟩,⟨(R u7 Z1990 7),Z6260,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6987 u104 104),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1256 u26 26),(R Z5517 u117 117),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2232,Z6436,Z2232,Z2232⟩,⟨Z3471,(R Z7198 u80 80),Z3471,Z3471⟩⟩,⟨⟨Z561,Z4968,Z561,Z561⟩,⟨(R u63 Z1566 63),Z5814,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2461,Z6692,Z2461,Z2461⟩,⟨Z3722,(R (R Z7449 u28 28) u80 80),Z3722,Z3722⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5199 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1763,(R Z6064 u28 28),Z1763,Z1763⟩,⟨(R Z2821 u117 117),Z6857,(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4607 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1127 u94 94),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2056 u36 36),(R Z6314 u80 80),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z3318,Z7050,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z415 65),(R Z4861 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1373,Z5601,Z1373,Z1373⟩,⟨Z2254,Z6498,Z2254,Z2254⟩,⟨Z3522,(R Z7249 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R Z649 u109 109),Z5040,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1606,(R Z5869 u117 117),Z1606,Z1606⟩,⟨(R u57 Z2516 57),Z6736,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3776,Z7519,Z3776,Z3776⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5296,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 Z1848 100),(R Z6112 u80 80),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 (R u55 Z2843 55) 63),Z6890,(R u63 (R u55 Z2843 55) 63),(R u63 (R u55 Z2843 55) 63)⟩,(R Z4150 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4171 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,(R (R Z5314 u26 26) u90 90),Z922,Z922⟩,⟨(R u100 Z1859 100),Z6124,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u116 Z2917 116),Z6895,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4635 u109 109) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),(R Z6324 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3323,Z7059,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z427 65),(R Z4870 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,(R Z5625 u109 109),Z1379,Z1379⟩,⟨(R Z2266 u36 36),Z6508,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3547,(R Z7267 u104 104),Z3547,Z3547⟩⟩,⟨⟨Z654,(R Z5052 u117 117),Z654,Z654⟩,⟨(R (R Z1631 u28 28) u64 64),Z5962,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2547 121),Z6745,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3803,(R Z7557 u104 104),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4279 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z976,(R (R Z5333 u26 26) u90 90),Z976,Z976⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z6176 u80 80),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2959 121),Z6925,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z295,(R Z4744 u76 76),Z295,Z295⟩,⟨Z1187,(R Z5423 u109 109),Z1187,Z1187⟩,⟨Z2171,Z6372,Z2171,Z2171⟩,⟨Z3378,Z7084,Z3378,Z3378⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4917 u84 84) u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5735,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6552 u28 28) u104 104),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3641,(R Z7315 u104 104),Z3641,Z3641⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R (R Z5085 u26 26) u84 84) u90 90),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u65 Z1698 65),Z5994,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u55 Z2632 55),(R Z6785 u80 80),(R u55 Z2632 55),(R u55 Z2632 55)⟩,⟨Z3854,Z7614,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4306 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1072 u117 117),(R (R Z5363 u26 26) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1971 u104 104),(R Z6216 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6953,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4778 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1224,Z5474,Z1224,Z1224⟩,⟨Z2214,Z6414,Z2214,Z2214⟩,⟨Z3428,(R Z7133 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4946 u26 26) u90 90),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5793 u109 109),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u63 Z2418 63),Z6620,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3690,(R Z7417 u80 80),Z3690,Z3690⟩⟩,⟨⟨(R Z782 u15 15),(R (R Z5169 u84 84) u109 109),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R u100 Z1741 100),(R Z6042 u80 80),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6815,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,⟨Z3886,Z7800,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4539 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1106,(R (R Z5380 u26 26) u90 90),Z1106,Z1106⟩,⟨(R u55 (R u7 Z1997 7) 55),Z6280,(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨(R Z3120 u128 128),Z7003,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),(R Z5551 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2238,(R Z6454 u28 28),Z2238,Z2238⟩,⟨Z3498,Z7211,Z3498,Z3498⟩⟩,⟨⟨Z606,Z4985,Z606,Z606⟩,⟨Z1582,(R Z5821 u109 109),Z1582,Z1582⟩,⟨(R (R Z2480 u46 46) u64 64),Z6718,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3733,(R Z7465 u80 80),Z3733,Z3733⟩⟩,⟨⟨Z859,(R (R (R Z5204 u26 26) u90 90) u117 117),Z859,Z859⟩,⟨(R (R Z1789 u3 3) u36 36),Z6076,(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨(R u63 (R u55 Z2830 55) 63),(R Z6869 u104 104),(R u63 (R u55 Z2830 55) 63),(R u63 (R u55 Z2830 55) 63)⟩,(R Z4038 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4191 u26 26) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z938 u3 3),(R (R (R Z5319 u26 26) u90 90) u109 109),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1871,(R Z6132 u28 28),Z1871,Z1871⟩,⟨(R u57 Z2945 57),(R Z6902 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z267,(R Z4659 u117 117),Z267,Z267⟩,⟨(R u55 (R u7 Z1145 7) 55),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨(R u121 Z2112 121),(R Z6334 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3337,Z7064,Z3337,Z3337⟩⟩,⟨⟨Z436,(R (R Z4881 u76 76) u109 109),Z436,Z436⟩,⟨Z1388,Z5632,Z1388,Z1388⟩,⟨(R u100 Z2270 100),(R Z6516 u104 104),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3572,(R Z7283 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u30 Z660 30),(R (R Z5069 u84 84) u117 117),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5970 u80 80),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6753,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3809,Z7581,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4284 u26 26) u90 90) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5337 u26 26) u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1925,Z6184,Z1925,Z1925⟩,⟨(R u121 Z2963 121),(R Z6932 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4751 u76 76) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1195,Z5429,Z1195,Z1195⟩,⟨Z2185,Z6380,Z2185,Z2185⟩,⟨Z3385,Z7089,Z3385,Z3385⟩⟩,⟨⟨Z503,Z4927,Z503,Z503⟩,⟨(R u30 Z1455 30),Z5754,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u126 Z2386 126),(R Z6560 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3647,Z7328,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5107 u84 84) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),Z6002,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2648 116),(R Z6789 u80 80),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3861,Z7627,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4342,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,(R (R Z5367 u26 26) u90 90),Z1076,Z1076⟩,⟨Z1975,(R Z6236 u80 80),Z1975,Z1975⟩,⟨(R u121 Z3048 121),(R Z6961 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1231 u84 84),(R Z5485 u109 109),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2222,Z6422,Z2222,Z2222⟩,⟨Z3443,(R Z7163 u104 104),Z3443,Z3443⟩⟩,⟨⟨Z548,(R (R Z4950 u26 26) u90 90),Z548,Z548⟩,⟨Z1553,(R Z5798 u117 117),Z1553,Z1553⟩,⟨(R Z2449 u109 109),Z6644,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3707,(R Z7431 u80 80),Z3707,Z3707⟩⟩,⟨⟨(R u1 Z817 1),(R Z5184 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1750 100),Z6050,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6835,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R (R (R Z3988 u26 26) u76 76) u90 90),(R Z7818 u104 104),(R (R (R Z3988 u26 26) u76 76) u90 90),(R (R (R Z3988 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨Z158,Z4570,Z158,Z158⟩,⟨Z1114,(R (R Z5385 u26 26) u90 90),Z1114,Z1114⟩,⟨(R (R Z2024 u104 104) u119 119),(R Z6298 u80 80),(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨(R u126 Z3204 126),Z7031,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4835 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1358,(R (R Z5562 u109 109) u117 117),Z1358,Z1358⟩,⟨Z2242,Z6468,Z2242,Z2242⟩,⟨Z3505,Z7220,Z3505,Z3505⟩⟩,⟨⟨(R Z621 u15 15),(R Z5008 u117 117),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1591,(R (R Z5833 u109 109) u117 117),Z1591,Z1591⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6727,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3739,(R Z7483 u80 80),Z3739,Z3739⟩⟩,⟨⟨(R Z885 u26 26),(R Z5227 u109 109),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u100 Z1794 100),(R Z6084 u104 104),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u63 (R u55 Z2834 55) 63),Z6878,(R u63 (R u55 Z2834 55) 63),(R u63 (R u55 Z2834 55) 63)⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4259 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z958,(R (R (R Z5323 u26 26) u90 90) u117 117),Z958,Z958⟩,⟨Z1888,Z6144,Z1888,Z1888⟩,⟨(R u121 Z2951 121),(R Z6912 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z287,(R Z4714 u117 117),Z287,Z287⟩,⟨(R u71 Z1158 71),(R (R Z5409 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2125 121),Z6352,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3353,(R Z7073 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z462,(R Z4895 u76 76),Z462,Z462⟩,⟨Z1392,Z5644,Z1392,Z1392⟩,⟨(R u100 Z2276 100),(R Z6534 u28 28),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3610,(R (R Z7297 u28 28) u80 80),Z3610,Z3610⟩⟩,⟨⟨Z683,(R (R (R Z5077 u26 26) u84 84) u90 90),Z683,Z683⟩,⟨(R u1 Z1663 1),Z5978,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2587 116),Z6761,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3825,(R Z7590 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4291 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1044,(R (R Z5343 u26 26) u90 90),Z1044,Z1044⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6196 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6937 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1205,Z5436,Z1205,Z1205⟩,⟨Z2189,Z6390,Z2189,Z2189⟩,⟨Z3412,Z7096,Z3412,Z3412⟩⟩,⟨⟨(R (R Z518 u3 3) u15 15),(R (R Z4937 u26 26) u90 90),(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨Z1487,Z5771,Z1487,Z1487⟩,⟨(R u126 Z2393 126),(R Z6584 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3663,(R Z7402 u80 80),Z3663,Z3663⟩⟩,⟨⟨Z770,(R Z5118 u84 84),Z770,Z770⟩,⟨Z1720,(R Z6012 u104 104),Z1720,Z1720⟩,⟨(R u116 Z2694 116),Z6799,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3866,(R Z7724 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4404,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u30 Z1081 30),(R (R Z5371 u26 26) u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u7 Z1984 7),Z6252,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3069 u127 127),Z6976,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4789 u26 26) u76 76) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),Z5500,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2226,(R Z6430 u104 104),Z2226,Z2226⟩,⟨Z3449,(R Z7189 u80 80),Z3449,Z3449⟩⟩,⟨⟨Z555,Z4959,Z555,Z555⟩,⟨Z1558,(R Z5807 u117 117),Z1558,Z1558⟩,⟨(R (R Z2453 u109 109) u127 127),Z6664,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3713,(R (R Z7446 u28 28) u80 80),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5195 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1755,Z6058,Z1755,Z1755⟩,⟨(R u126 Z2815 126),(R Z6845 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4010 u76 76),Z7837,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u36 36),Z4595,(R (R Z166 u3 3) u36 36),(R (R Z166 u3 3) u36 36)⟩,⟨(R Z1123 u94 94),(R (R (R Z5390 u26 26) u90 90) u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2053 u36 36),(R Z6308 u80 80),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u63 (R u55 Z3231 55) 63),Z7042,(R u63 (R u55 Z3231 55) 63),(R u63 (R u55 Z3231 55) 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4856 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1369,Z5578,Z1369,Z1369⟩,⟨Z2248,Z6484,Z2248,Z2248⟩,⟨Z3517,Z7241,Z3517,Z3517⟩⟩,⟨⟨Z631,(R (R Z5032 u109 109) u117 117),Z631,Z631⟩,⟨(R Z1603 u127 127),(R Z5863 u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2509 57),(R Z6733 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3762,(R Z7512 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5283,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1817,Z6104,Z1817,Z1817⟩,⟨(R u63 (R u55 Z2839 55) 63),Z6887,(R u63 (R u55 Z2839 55) 63),(R u63 (R u55 Z2839 55) 63)⟩,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4271 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z968 u84 84),(R (R Z5329 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1897,Z6154,Z1897,Z1897⟩,⟨(R u121 Z2955 121),Z6919,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z291,(R (R (R Z4735 u26 26) u76 76) u90 90),Z291,Z291⟩,⟨(R u71 Z1169 71),(R (R Z5415 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6362 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3372,(R Z7078 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4904 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5719,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u100 Z2285 100),(R Z6544 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3620,(R (R Z7302 u80 80) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R Z5081 u26 26) u84 84) u90 90),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1689 65),Z5986,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,(R Z6779 u80 80),Z2611,Z2611⟩,⟨Z3833,(R Z7594 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4299 u26 26) u90 90) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1051,(R (R Z5347 u26 26) u90 90),Z1051,Z1051⟩,⟨Z1959,Z6206,Z1959,Z1959⟩,⟨(R u57 Z3021 57),(R (R Z6941 u80 80) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4771 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1212,Z5441,Z1212,Z1212⟩,⟨Z2204,Z6406,Z2204,Z2204⟩,⟨Z3422,Z7100,Z3422,Z3422⟩⟩,⟨⟨Z535,(R (R Z4942 u26 26) u90 90),Z535,Z535⟩,⟨(R Z1497 u94 94),Z5786,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2403,Z6604,Z2403,Z2403⟩,⟨Z3671,(R Z7407 u80 80),Z3671,Z3671⟩⟩,⟨⟨Z776,(R Z5124 u84 84),Z776,Z776⟩,⟨(R Z1734 u36 36),Z6030,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6811,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,⟨Z3881,(R (R Z7749 u28 28) u104 104),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4518,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 Z1093 30),(R (R Z5376 u26 26) u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u7 Z1992 7),Z6264,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6989,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4793 u26 26) u76 76) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1274 121),Z5518,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2233,Z6438,Z2233,Z2233⟩,⟨Z3472,(R Z7199 u80 80),Z3472,Z3472⟩⟩,⟨⟨Z564,(R Z4971 u109 109),Z564,Z564⟩,⟨(R u63 Z1571 63),(R Z5817 u109 109),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2463,Z6713,Z2463,Z2463⟩,⟨Z3725,(R (R Z7450 u28 28) u80 80),Z3725,Z3725⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5200 u26 26) u90 90) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z6068,Z1765,Z1765⟩,⟨(R u55 Z2826 55),(R Z6858 u104 104),(R u55 Z2826 55),(R u55 Z2826 55)⟩,(R Z4028 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4611,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1128 u94 94),(R (R (R Z5394 u26 26) u90 90) u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2083,(R Z6316 u80 80),Z2083,Z2083⟩,⟨Z3319,(R Z7053 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z418 65),(R Z4865 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1374,Z5603,Z1374,Z1374⟩,⟨Z2255,Z6500,Z2255,Z2255⟩,⟨Z3524,(R Z7250 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R Z650 u109 109),Z5042,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u30 Z1608 30),Z5954,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u57 Z2518 57),Z6737,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3778,(R Z7527 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R Z915 u90 90),(R Z5303 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6114,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u55 Z2848 55),(R Z6891 u28 28),(R u55 Z2848 55),(R u55 Z2848 55)⟩,(R Z4151 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4176 u84 84) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z924,(R (R Z5316 u26 26) u90 90),Z924,Z924⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6126,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R (R (R Z2928 u104 104) u119 119) u128 128),(R Z6896 u104 104),(R (R (R Z2928 u104 104) u119 119) u128 128),(R (R (R Z2928 u104 104) u119 119) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4639 u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u55 (R u7 Z1139 7) 55),(R (R Z5400 u26 26) u90 90),(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨(R u57 Z2099 57),(R Z6328 u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3326,Z7060,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z428 65),(R Z4873 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1381,(R Z5627 u109 109),Z1381,Z1381⟩,⟨(R Z2267 u36 36),Z6510,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3548,Z7269,Z3548,Z3548⟩⟩,⟨⟨(R u30 Z655 30),Z5054,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1637,Z5964,Z1637,Z1637⟩,⟨(R u121 Z2548 121),(R Z6749 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3805,Z7561,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4280 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z982,(R (R Z5334 u26 26) u90 90),Z982,Z982⟩,⟨(R (R Z1922 u109 109) u117 117),Z6178,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2960 121),Z6926,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z296,(R Z4745 u76 76),Z296,Z296⟩,⟨Z1189,Z5424,Z1189,Z1189⟩,⟨Z2177,Z6374,Z2177,Z2177⟩,⟨Z3380,Z7086,Z3380,Z3380⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4921 u26 26) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1447,(R Z5747 u117 117),Z1447,Z1447⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6554 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3642,Z7316,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),Z5996,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2642 116),(R Z6786 u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3858,Z7619,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4307 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1073 u117 117),(R (R Z5364 u26 26) u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1972 u104 104),Z6218,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z3034 57),(R Z6954 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4779 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1228,Z5479,Z1228,Z1228⟩,⟨Z2217,Z6416,Z2217,Z2217⟩,⟨Z3430,Z7146,Z3430,Z3430⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4947 u26 26) u90 90),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5794 u109 109),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2432,Z6632,Z2432,Z2432⟩,⟨Z3691,(R (R Z7418 u80 80) u104 104),Z3691,Z3691⟩⟩,⟨⟨(R Z783 u15 15),(R Z5173 u84 84),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1743,(R Z6044 u80 80),Z1743,Z1743⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6826,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨(R (R Z3978 u76 76) u84 84),(R Z7808 u104 104),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4543,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R (R (R Z5382 u26 26) u90 90) u109 109),Z1108,Z1108⟩,⟨(R u71 Z2016 71),Z6284,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7019,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4822 u76 76) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1341,(R Z5555 u117 117),Z1341,Z1341⟩,⟨Z2239,(R Z6456 u28 28),Z2239,Z2239⟩,⟨Z3500,Z7216,Z3500,Z3500⟩⟩,⟨⟨Z609,(R Z4987 u117 117),Z609,Z609⟩,⟨Z1584,(R (R Z5828 u109 109) u117 117),Z1584,Z1584⟩,⟨Z2481,Z6723,Z2481,Z2481⟩,⟨Z3735,(R Z7471 u80 80),Z3735,Z3735⟩⟩,⟨⟨Z864,(R (R Z5205 u26 26) u90 90),Z864,Z864⟩,⟨(R (R Z1790 u3 3) u36 36),Z6078,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨(R u55 Z2831 55),Z6870,(R u55 Z2831 55),(R u55 Z2831 55)⟩,(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4192 u26 26) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z940 u3 3),(R (R Z5320 u26 26) u90 90),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1876,Z6136,Z1876,Z1876⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6904,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z268,Z4663,Z268,Z268⟩,⟨(R u7 Z1146 7),(R (R Z5405 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),(R Z6336 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3339,(R Z7068 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z440,(R Z4883 u76 76),Z440,Z440⟩,⟨Z1389,(R Z5634 u117 117),Z1389,Z1389⟩,⟨Z2271,Z6518,Z2271,Z2271⟩,⟨Z3579,Z7287,Z3579,Z3579⟩⟩,⟨⟨Z663,(R (R (R Z5073 u26 26) u84 84) u90 90),Z663,Z663⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5972 u80 80),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6754 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3820,Z7584,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4286 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R (R Z5338 u26 26) u90 90),Z1023,Z1023⟩,⟨Z1928,Z6188,Z1928,Z1928⟩,⟨(R u121 Z2964 121),(R Z6933 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1197,Z5433,Z1197,Z1197⟩,⟨Z2186,(R Z6382 u104 104),Z2186,Z2186⟩,⟨Z3386,(R Z7090 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z4929 u109 109),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1461,Z5758,Z1461,Z1461⟩,⟨(R u126 Z2388 126),Z6572,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3649,(R Z7398 u80 80),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z749 71),(R Z5110 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,Z6004,Z1706,Z1706⟩,⟨(R u116 Z2649 116),(R Z6790 u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3862,(R Z7679 u104 104),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4358,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1077,(R (R Z5368 u26 26) u90 90),Z1077,Z1077⟩,⟨(R Z1976 u104 104),Z6240,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z3058 121),Z6967,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4785 u26 26) u76 76) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1233 u84 84),Z5488,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2223,Z6424,Z2223,Z2223⟩,⟨Z3445,(R Z7164 u104 104),Z3445,Z3445⟩⟩,⟨⟨Z550,Z4955,Z550,Z550⟩,⟨Z1554,Z5799,Z1554,Z1554⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6654 u104 104),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3708,(R (R Z7434 u28 28) u80 80),Z3708,Z3708⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5187 u84 84) u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u100 Z1751 100),Z6052,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u126 Z2809 126),(R Z6840 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z3990 u76 76),Z7820,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),(R Z4575 u117 117),(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1115,(R (R (R Z5386 u26 26) u90 90) u117 117),Z1115,Z1115⟩,⟨Z2038,(R Z6300 u80 80),Z2038,Z2038⟩,⟨(R u126 Z3205 126),(R Z7038 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z387,(R Z4836 u76 76),Z387,Z387⟩,⟨Z1359,(R Z5563 u109 109),Z1359,Z1359⟩,⟨Z2243,Z6472,Z2243,Z2243⟩,⟨Z3506,(R Z7222 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R Z623 u15 15),Z5022,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1600,Z5838,Z1600,Z1600⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6728,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3756,(R Z7491 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z887,Z5240,Z887,Z887⟩,⟨(R u100 Z1796 100),Z6090,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 (R u55 Z2836 55) 63),Z6884,(R u63 (R u55 Z2836 55) 63),(R u63 (R u55 Z2836 55) 63)⟩,(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z4260 u26 26) u90 90),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z964 u84 84),(R (R Z5324 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1893,Z6148,Z1893,Z1893⟩,⟨(R u121 Z2952 121),Z6913,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z288,(R Z4716 u117 117),Z288,Z288⟩,⟨(R u71 Z1161 71),(R (R Z5410 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,Z6356,Z2136,Z2136⟩,⟨Z3355,(R Z7074 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4898 u76 76) u117 117),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1393,(R Z5647 u117 117),Z1393,Z1393⟩,⟨(R u100 Z2279 100),(R Z6536 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3611,(R Z7298 u80 80),Z3611,Z3611⟩⟩,⟨⟨Z685,(R (R (R Z5078 u26 26) u84 84) u90 90),Z685,Z685⟩,⟨(R u1 Z1666 1),Z5980,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2590 116),(R Z6764 u80 80),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3827,(R Z7591 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4294 u26 26) u90 90),Z35,Z35⟩,⟨Z1046,(R (R (R Z5344 u26 26) u90 90) u109 109),Z1046,Z1046⟩,⟨(R (R Z1949 u46 46) u54 54),Z6198,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3018,(R Z6938 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4765 u76 76) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1206,Z5438,Z1206,Z1206⟩,⟨Z2194,Z6392,Z2194,Z2194⟩,⟨Z3413,(R Z7097 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R Z4938 u26 26) u90 90),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1490,Z5772,Z1490,Z1490⟩,⟨(R u126 Z2394 126),Z6588,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3665,(R Z7403 u80 80),Z3665,Z3665⟩⟩,⟨⟨Z771,(R (R Z5119 u84 84) u109 109),Z771,Z771⟩,⟨Z1729,Z6014,Z1729,Z1729⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6800,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,⟨Z3868,Z7727,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4411,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,(R (R Z5373 u26 26) u90 90),Z1082,Z1082⟩,⟨(R u7 Z1986 7),(R Z6254 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,(R Z6977 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4790 u26 26) u76 76) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1250 57),(R Z5513 u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2228,(R Z6432 u104 104),Z2228,Z2228⟩,⟨Z3469,(R (R Z7192 u28 28) u80 80),Z3469,Z3469⟩⟩,⟨⟨Z557,Z4960,Z557,Z557⟩,⟨(R u63 Z1560 63),Z5808,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2454,(R Z6674 u104 104),Z2454,Z2454⟩,⟨Z3716,(R (R Z7447 u28 28) u80 80),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5197 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1756,Z6060,Z1756,Z1756⟩,⟨(R u126 Z2816 126),Z6852,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4014 u76 76),(R Z7843 u104 104),(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4602,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1124 u94 94),(R (R (R Z5391 u26 26) u90 90) u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2054,(R (R Z6310 u28 28) u80 80),Z2054,Z2054⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7043 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4857 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1370,(R Z5581 u117 117),Z1370,Z1370⟩,⟨Z2249,(R Z6494 u28 28),Z2249,Z2249⟩,⟨Z3519,Z7244,Z3519,Z3519⟩⟩,⟨⟨Z646,Z5036,Z646,Z646⟩,⟨(R Z1604 u127 127),(R Z5864 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2512 57),Z6734,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3763,Z7515,Z3763,Z3763⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5287 u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z1846 100),Z6108,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u63 (R u55 Z2840 55) 63),Z6888,(R u63 (R u55 Z2840 55) 63),(R u63 (R u55 Z2840 55) 63)⟩,(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4274 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z969,(R (R Z5330 u26 26) u90 90),Z969,Z969⟩,⟨Z1898,Z6160,Z1898,Z1898⟩,⟨(R u121 Z2956 121),(R Z6922 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z292,(R Z4736 u76 76),Z292,Z292⟩,⟨(R u71 Z1172 71),Z5418,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6364 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3373,(R Z7079 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4905 u26 26) u84 84) u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5721 u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2291 u76 76),(R Z6546 u28 28),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3632,(R Z7303 u80 80),Z3632,Z3632⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R (R Z5082 u26 26) u84 84) u90 90),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u65 Z1692 65),Z5988,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,(R Z6780 u80 80),Z2613,Z2613⟩,⟨Z3835,Z7602,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4300 u26 26) u90 90) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1054,(R (R (R Z5348 u26 26) u90 90) u117 117),Z1054,Z1054⟩,⟨Z1960,Z6208,Z1960,Z1960⟩,⟨(R u57 Z3022 57),(R Z6942 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4774 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1217,Z5459,Z1217,Z1217⟩,⟨Z2207,Z6408,Z2207,Z2207⟩,⟨Z3424,(R Z7102 u104 104),Z3424,Z3424⟩⟩,⟨⟨Z538,(R (R Z4943 u26 26) u90 90),Z538,Z538⟩,⟨(R Z1498 u94 94),(R Z5790 u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u63 Z2404 63),Z6608,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3675,(R Z7412 u80 80),Z3675,Z3675⟩⟩,⟨⟨Z777,(R Z5146 u84 84),Z777,Z777⟩,⟨(R Z1735 u36 36),Z6032,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u116 Z2703 116),Z6812,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3882,(R Z7750 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4523 u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1099 u54 54),(R (R Z5377 u26 26) u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u55 (R u7 Z1993 7) 55),Z6268,(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6993 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),Z5519,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2234,Z6440,Z2234,Z2234⟩,⟨Z3475,Z7202,Z3475,Z3475⟩⟩,⟨⟨(R Z569 u28 28),(R Z4975 u117 117),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1574 u15 15),(R Z5818 u109 109),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2472,Z6715,Z2472,Z2472⟩,⟨Z3726,(R Z7458 u80 80),Z3726,Z3726⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5201 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1779,Z6070,Z1779,Z1779⟩,⟨(R u63 (R u55 Z2827 55) 63),Z6860,(R u63 (R u55 Z2827 55) 63),(R u63 (R u55 Z2827 55) 63)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4623 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R (R (R Z5395 u26 26) u90 90) u109 109),Z1129,Z1129⟩,⟨(R u57 Z2086 57),(R Z6318 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3320,Z7054,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z421 65),(R Z4866 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1375,(R Z5604 u117 117),Z1375,Z1375⟩,⟨Z2258,Z6502,Z2258,Z2258⟩,⟨Z3525,(R Z7253 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R Z651 u109 109),(R Z5047 u117 117),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u30 Z1609 30),Z5956,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u121 Z2535 121),(R Z6738 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3780,Z7536,Z3780,Z3780⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5304,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u100 Z1853 100),Z6116,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2878,Z6892,Z2878,Z2878⟩,(R Z4154 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4178 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z926,(R (R Z5317 u26 26) u90 90),Z926,Z926⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6128,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u57 Z2939 57),Z6897,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4640 u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5401 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2100 57),(R (R Z6330 u80 80) u104 104),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3328,Z7061,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z430 65),(R Z4874 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1384,(R (R Z5628 u109 109) u117 117),Z1384,Z1384⟩,⟨(R Z2268 u36 36),Z6512,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3550,Z7275,Z3550,Z3550⟩⟩,⟨⟨Z657,(R (R (R Z5057 u26 26) u84 84) u90 90),Z657,Z657⟩,⟨(R (R Z1653 u80 80) u94 94),Z5966,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R Z2556 u117 117),Z6750,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3806,(R Z7568 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4282 u26 26) u90 90) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5335 u26 26) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6180,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2961 121),(R Z6927 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z297,(R Z4746 u76 76),Z297,Z297⟩,⟨Z1191,Z5426,Z1191,Z1191⟩,⟨Z2180,Z6376,Z2180,Z2180⟩,⟨Z3382,Z7087,Z3382,Z3382⟩⟩,⟨⟨Z493,Z4924,Z493,Z493⟩,⟨(R u30 Z1449 30),(R Z5748 u117 117),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6556 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3644,(R Z7322 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z745 71),(R Z5088 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),Z5998,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2643 116),(R Z6787 u80 80),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3859,(R Z7623 u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4330,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1074 u117 117),(R (R (R Z5365 u26 26) u90 90) u109 109),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1973 u104 104),Z6220,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z3046 121),Z6955,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4781 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1229 u84 84),(R Z5483 u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2219,Z6418,Z2219,Z2219⟩,⟨Z3437,(R Z7147 u104 104),Z3437,Z3437⟩⟩,⟨⟨Z545,(R (R (R Z4948 u26 26) u90 90) u117 117),Z545,Z545⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5796,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2434,(R Z6634 u104 104),Z2434,Z2434⟩,⟨Z3692,(R Z7419 u80 80),Z3692,Z3692⟩⟩,⟨⟨Z811,(R Z5178 u84 84),Z811,Z811⟩,⟨Z1746,Z6046,Z1746,Z1746⟩,⟨(R u55 Z2731 55),(R Z6829 u28 28),(R u55 Z2731 55),(R u55 Z2731 55)⟩,⟨(R (R Z3979 u76 76) u84 84),(R Z7809 u104 104),(R (R Z3979 u76 76) u84 84),(R (R Z3979 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4554,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1109,(R (R Z5383 u26 26) u90 90),Z1109,Z1109⟩,⟨(R u71 Z2018 71),(R Z6294 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3197 126),Z7023,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4832 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1352,(R Z5559 u109 109),Z1352,Z1352⟩,⟨Z2240,Z6460,Z2240,Z2240⟩,⟨Z3501,(R Z7217 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z618,Z4989,Z618,Z618⟩,⟨Z1585,(R Z5829 u109 109),Z1585,Z1585⟩,⟨(R (R Z2501 u104 104) u128 128),Z6725,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3737,(R Z7475 u80 80),Z3737,Z3737⟩⟩,⟨⟨Z868,(R (R Z5206 u26 26) u90 90),Z868,Z868⟩,⟨(R Z1791 u3 3),Z6080,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u55 Z2832 55),(R Z6874 u104 104),(R u55 Z2832 55),(R u55 Z2832 55)⟩,(R (R Z4058 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4254 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z942 u3 3),(R (R Z5321 u26 26) u90 90),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1879,Z6138,Z1879,Z1879⟩,⟨(R u121 Z2949 121),Z6909,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z269,Z4683,Z269,Z269⟩,⟨(R u55 (R u7 Z1148 7) 55),(R (R Z5406 u26 26) u90 90),(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨(R u121 Z2119 121),(R Z6340 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3351,(R Z7069 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z453,(R Z4886 u76 76),Z453,Z453⟩,⟨Z1390,Z5636,Z1390,Z1390⟩,⟨(R u100 Z2273 100),Z6520,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3606,(R Z7293 u80 80),Z3606,Z3606⟩⟩,⟨⟨(R u30 Z664 30),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5974,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6757,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3823,(R Z7588 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4287 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1027,(R (R Z5341 u26 26) u90 90),Z1027,Z1027⟩,⟨Z1931,Z6192,Z1931,Z1931⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6934 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4755 u76 76) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1200,Z5434,Z1200,Z1200⟩,⟨Z2187,(R Z6384 u104 104),Z2187,Z2187⟩,⟨Z3388,Z7091,Z3388,Z3388⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z4930,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1484,Z5759,Z1484,Z1484⟩,⟨(R u126 Z2390 126),Z6576,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3651,(R Z7400 u80 80),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5111 u84 84) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,Z6008,Z1712,Z1712⟩,⟨(R Z2665 u119 119),(R Z6796 u28 28),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3863,Z7709,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4359,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u30 Z1078 30),(R (R (R Z5369 u26 26) u90 90) u117 117),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1977,Z6244,Z1977,Z1977⟩,⟨(R u121 Z3059 121),Z6968,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1234 u84 84),Z5489,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2224,Z6426,Z2224,Z2224⟩,⟨Z3446,Z7167,Z3446,Z3446⟩⟩,⟨⟨Z551,Z4956,Z551,Z551⟩,⟨Z1555,Z5800,Z1555,Z1555⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6656 u104 104),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3710,(R (R Z7444 u28 28) u80 80),Z3710,Z3710⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5193 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1752 100),Z6054,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u126 Z2812 126),(R Z6841 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z3999 u76 76),Z7827,(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z4582,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨Z1118,(R (R Z5387 u26 26) u90 90),Z1118,Z1118⟩,⟨Z2044,(R Z6304 u80 80),Z2044,Z2044⟩,⟨(R u126 Z3207 126),Z7039,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4854 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1363 u28 28),(R Z5568 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2245,(R Z6476 u104 104),Z2245,Z2245⟩,⟨Z3509,Z7223,Z3509,Z3509⟩⟩,⟨⟨(R Z625 u15 15),(R Z5029 u109 109),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R Z1601 u127 127),(R Z5839 u117 117),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6731,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3759,Z7494,Z3759,Z3759⟩⟩,⟨⟨Z897,Z5270,Z897,Z897⟩,⟨(R u100 Z1797 100),Z6092,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u55 Z2837 55),Z6885,(R u55 Z2837 55),(R u55 Z2837 55)⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4262 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R (R Z5325 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1894,(R Z6150 u104 104),Z1894,Z1894⟩,⟨(R u121 Z2953 121),Z6914,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z289,(R (R Z4733 u76 76) u84 84),Z289,Z289⟩,⟨(R u71 Z1163 71),(R (R (R Z5412 u26 26) u90 90) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2140,Z6358,Z2140,Z2140⟩,⟨Z3357,(R Z7075 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z473,(R (R Z4899 u76 76) u117 117),Z473,Z473⟩,⟨Z1427,Z5711,Z1427,Z1427⟩,⟨Z2280,(R Z6538 u28 28),Z2280,Z2280⟩,⟨Z3613,(R Z7299 u80 80),Z3613,Z3613⟩⟩,⟨⟨Z687,(R (R (R Z5079 u26 26) u84 84) u90 90),Z687,Z687⟩,⟨(R u1 Z1672 1),Z5982,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2599 116),Z6765,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3829,(R (R Z7592 u28 28) u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4295 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1047,(R (R Z5345 u26 26) u90 90),Z1047,Z1047⟩,⟨Z1955,Z6200,Z1955,Z1955⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6939 u80 80),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1207,(R Z5439 u117 117),Z1207,Z1207⟩,⟨Z2196,Z6402,Z2196,Z2196⟩,⟨Z3415,Z7098,Z3415,Z3415⟩⟩,⟨⟨Z531,(R (R Z4939 u26 26) u90 90),Z531,Z531⟩,⟨(R Z1495 u94 94),(R Z5775 u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2401,Z6592,Z2401,Z2401⟩,⟨Z3666,(R Z7405 u80 80),Z3666,Z3666⟩⟩,⟨⟨Z773,(R Z5120 u84 84),Z773,Z773⟩,⟨Z1731,Z6016,Z1731,Z1731⟩,⟨(R u116 Z2697 116),Z6802,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3875,(R Z7742 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4459,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 Z1084 30),(R (R (R Z5374 u26 26) u90 90) u109 109),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u55 (R u7 Z1987 7) 55),(R Z6256 u28 28),(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6979,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1251 57),Z5516,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2230,Z6434,Z2230,Z2230⟩,⟨Z3470,(R Z7195 u80 80),Z3470,Z3470⟩⟩,⟨⟨Z559,Z4966,Z559,Z559⟩,⟨Z1564,(R Z5812 u117 117),Z1564,Z1564⟩,⟨Z2459,(R Z6680 u104 104),Z2459,Z2459⟩,⟨Z3719,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3719,Z3719⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5198 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1757,(R Z6062 u28 28),Z1757,Z1757⟩,⟨(R u126 Z2818 126),Z6853,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4018 u76 76) u109 109)⟩⟩,⟨⟨⟨Z194,Z4603,Z194,Z194⟩,⟨(R Z1126 u94 94),(R (R (R Z5392 u26 26) u90 90) u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2055 u36 36),(R (R Z6312 u28 28) u80 80),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3317,Z7049,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z404 1),(R Z4859 u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1372,(R Z5582 u117 117),Z1372,Z1372⟩,⟨Z2252,(R Z6496 u28 28),Z2252,Z2252⟩,⟨Z3521,Z7245,Z3521,Z3521⟩⟩,⟨⟨(R Z647 u109 109),Z5037,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1605 u127 127),Z5866,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2515 57),Z6735,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3775,Z7518,Z3775,Z3775⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5288 u109 109) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z6110 u80 80),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u63 (R u55 Z2842 55) 63),Z6889,(R u63 (R u55 Z2842 55) 63),(R u63 (R u55 Z2842 55) 63)⟩,(R Z4138 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4275 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z971,(R (R Z5331 u26 26) u90 90),Z971,Z971⟩,⟨(R Z1919 u109 109),Z6172,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2957 121),Z6923,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z293,(R Z4737 u76 76),Z293,Z293⟩,⟨(R Z1177 u119 119),Z5420,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6366,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3375,Z7082,Z3375,Z3375⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4908 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5722,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2310,(R Z6548 u28 28),Z2310,Z2310⟩,⟨Z3633,Z7312,Z3633,Z3633⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R (R Z5083 u26 26) u84 84) u90 90),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u65 Z1694 65),(R Z5990 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u55 Z2625 55),(R Z6782 u80 80),(R u55 Z2625 55),(R u55 Z2625 55)⟩,⟨Z3837,Z7608,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4302 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1060,(R (R Z5349 u26 26) u90 90),Z1060,Z1060⟩,⟨Z1968,Z6212,Z1968,Z1968⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6943 u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4775 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1222,(R Z5460 u117 117),Z1222,Z1222⟩,⟨Z2210,(R Z6410 u28 28),Z2210,Z2210⟩,⟨Z3425,Z7103,Z3425,Z3425⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4944 u26 26) u90 90) u109 109),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5791 u109 109),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u63 Z2407 63),(R Z6610 u104 104),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3677,(R (R Z7413 u28 28) u80 80),Z3677,Z3677⟩⟩,⟨⟨(R Z779 u15 15),(R (R Z5167 u84 84) u109 109),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R Z1736 u36 36),Z6036,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u116 (R u100 Z2704 100) 116),(R Z6813 u104 104),(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,⟨Z3883,(R (R Z7754 u28 28) u104 104),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z87,Z4527,Z87,Z87⟩,⟨Z1103,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1103,Z1103⟩,⟨(R u7 Z1995 7),Z6272,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z3106 116),(R Z6995 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),Z5537,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2236,Z6450,Z2236,Z2236⟩,⟨Z3488,Z7204,Z3488,Z3488⟩⟩,⟨⟨Z599,(R Z4983 u109 109),Z599,Z599⟩,⟨Z1580,(R (R Z5819 u109 109) u117 117),Z1580,Z1580⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6716 u80 80),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3727,(R (R Z7463 u80 80) u104 104),Z3727,Z3727⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5202 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1787 u3 3) u36 36),Z6072,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R u55 Z2828 55),Z6865,(R u55 Z2828 55),(R u55 Z2828 55)⟩,(R (R Z4034 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4630 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5397 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),(R Z6320 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3321,Z7055,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4868 u76 76) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1376,Z5605,Z1376,Z1376⟩,⟨Z2261,Z6504,Z2261,Z2261⟩,⟨Z3534,(R Z7254 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z652,Z5048,Z652,Z652⟩,⟨Z1614,Z5958,Z1614,Z1614⟩,⟨(R u121 Z2541 121),Z6739,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3782,Z7542,Z3782,Z3782⟩⟩,⟨⟨Z917,(R Z5307 u117 117),Z917,Z917⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6118,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u55 Z2888 55),Z6893,(R u55 Z2888 55),(R u55 Z2888 55)⟩,(R Z4162 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41222 ok41222)
