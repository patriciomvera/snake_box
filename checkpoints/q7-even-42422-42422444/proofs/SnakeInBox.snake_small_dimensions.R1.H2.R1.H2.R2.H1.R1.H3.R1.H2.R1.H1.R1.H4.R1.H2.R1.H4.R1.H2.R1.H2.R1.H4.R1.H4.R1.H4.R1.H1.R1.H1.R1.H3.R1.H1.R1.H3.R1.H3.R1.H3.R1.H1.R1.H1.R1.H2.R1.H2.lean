import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s35452 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102263909990424) (lf 972886377069330494) (lf 90117)) (node (lf 10671579287) (lf 8043645193033766928412) (lf 10671579287) (lf 10671579287)) (node (lf 35738356162593) (lf 9372062994310682837068) (lf 35738356162593) (lf 35738356162593)) (node (lf 55531914428452) (lf 7305631311597431685142) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 9740205143287027277830) (lf 1116991672963498036) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10847144912193109417990) (lf 9150666019036560490540) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120437257) (lf 7674593206973476683784) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324303) (lf 7305703371390492999706) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288604689) (lf 1117012562409111563) (lf 3288604689) (lf 3288604689)) (node (lf 3288719403) (lf 1035927976699035702) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 6125012663782550487052) (lf 1712209) (lf 1712209)) (node (lf 17114783975) (lf 8781397866791225835556) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143619768329) (lf 1144016568389681176) (lf 18143619768329) (lf 18143619768329)) (node (lf 101716973740181) (lf 9150503900445091135552) (lf 101716973740181) (lf 101716973740181)) (node (lf 8120901705) (lf 8191264172823892541452) (lf 8120901705) (lf 8120901705)) (node (lf 3211553) (lf 1071950177185021994) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597573) (lf 774704900767711243) (lf 7969930297422576746566) (lf 1597573)) (node (lf 864779649745649808) (lf 8855419025868775440412) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13624713411) (lf 9371981942711529554020) (lf 13624713411) (lf 13624713411)) (node (lf 16040911047) (lf 7674638250666331865110) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000833945388945089052676) (lf 1144014370239397942) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879620745) (lf 981883680853655604) (lf 11879620745) (lf 11879620745)) (node (lf 129206509461699) (lf 936849886690279432) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411994831) (lf 8781559990880253329434) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1812111379) (lf 85766739034136) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 9371927874227233570870) (lf 1450033) (lf 1450033)) (node (lf 131955422773452) (lf 7231844329804901122060) (lf 131955422773452) (lf 131955422773452)) (node (lf 69826908110910) (lf 972867685371592740) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 85232590957989897477251082) (lf 981896874993221656) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 100617327796375) (lf 9150639008433912496192) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 7231817312605183361044) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309867) (lf 882802288551772208) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409392645) (lf 1035913683047514123) (lf 1409392645) (lf 1409392645)) (node (lf 12013854883) (lf 864785691287486508) (lf 12013854883) (lf 12013854883)) (node (lf 6778593349) (lf 5903588682303826657288) (lf 6778593349) (lf 6778593349)) (node (lf 1974503) (lf 7674737329858134196246) (lf 1974503) (lf 1974503))) (node (node (lf 253969) (lf 1144019866924613643) (lf 253969) (lf 253969)) (node (lf 90068884532267570048622602) (lf 8855419039062914973748) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912724082885) (lf 7969885227341442498568) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129789599792) (lf 7453277327278972731424) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 15944596496403) (lf 1080958476085461016) (lf 15944596496403) (lf 15944596496403)) (node (lf 12953460909) (lf 9150449853951027707962) (lf 12953460909) (lf 12953460909)) (node (lf 5906251844) (lf 7453250294686092181516) (lf 5906251844) (lf 5906251844)) (node (lf 3326211) (lf 101166210334758) (lf 3326211) (lf 3326211))) (node (node (lf 18143888187405) (lf 1144039658134208536) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711688377) (lf 1144034160575987784) (lf 16711688377) (lf 16711688377)) (node (lf 17114587343) (lf 7453250299084138692628) (lf 17114587343) (lf 17114587343)) (node (lf 3293511) (lf 114361557975102) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7231862348606289805445) (lf 918828887084204043) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229436579) (lf 8855355984270085161004) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630151012419) (lf 828747002958528520) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407411962027) (lf 7453205266386399789082) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695883) (lf 981896874993221643) (lf 1695883) (lf 1695883)) (node (lf 24741897609229) (lf 8043618185729653817398) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 666609714825691148) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 1071944679626883104) (lf 2023603) (lf 2023603))) (node (node (lf 810733704834072708) (lf 918834384642424856) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3959873587) (lf 9150620990736868098106) (lf 3959873587) (lf 3959873587)) (node (lf 14966907031) (lf 999900281742016524) (lf 14966907031) (lf 14966907031)) (node (lf 3260687) (lf 7453376409769309945894) (lf 3260687) (lf 3260687))) (node (node (lf 10537312397) (lf 8633886960198017777692) (lf 10537312397) (lf 10537312397)) (node (lf 102816283967642) (lf 8412697194487219961932) (lf 102816283967642) (lf 102816283967642)) (node (lf 6913024067) (lf 7453376399873705295892) (lf 6913024067) (lf 6913024067)) (node (lf 3309935) (lf 999910180299456586) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548871) (lf 112155286503435) (lf 999910174259494974) (lf 548871)) (node (lf 1318945) (lf 9150449837458353291292) (lf 1318945) (lf 1318945)) (node (lf 106115288670369) (lf 9150612001129799385178) (lf 106115288670369) (lf 106115288670369)) (node (lf 125909316706469) (lf 7453223278585886048278) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 106507) (lf 864791193341919286) (lf 106507) (lf 106507)) (node (lf 15503581351) (lf 8043600170231632674868) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 7305676339897124077576) (lf 1663051) (lf 1663051)) (node (lf 110620845065368920025317422) (lf 8781442897289941483546) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805715085) (lf 1080989263955099748) (lf 10805715085) (lf 10805715085)) (node (lf 3154468903) (lf 1144014369366540342) (lf 3154468903) (lf 3154468903)) (node (lf 5436465225) (lf 693631312589963276) (lf 5436465225) (lf 5436465225)) (node (lf 16577781943) (lf 7305703376888051138596) (lf 16577781943) (lf 16577781943))) (node (node (lf 48930482233365) (lf 1035933474257109016) (lf 48930482233365) (lf 48930482233365)) (node (lf 101167217918100) (lf 8634058116775067467840) (lf 101167217918100) (lf 101167217918100)) (node (lf 1794139) (lf 8781650055176219508748) (lf 1794139) (lf 1794139)) (node (lf 3227941) (lf 7674755355251759988778) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204363) (lf 819740903416971292) (lf 8781650089261079969866) (lf 1204363)) (node (lf 105563922088080) (lf 9150620974244193681436) (lf 105563922088080) (lf 105563922088080)) (node (lf 14161600707) (lf 9372026978707803340900) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526599) (lf 882806692101259286) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112710479126669) (lf 981886982677020730) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351817) (lf 1080962874132201524) (lf 1351817) (lf 1351817)) (node (lf 8634058124478226456714) (lf 882780298319216648) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 140203773452495) (lf 828752502127362080) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5570256915) (lf 1053928081825431576) (lf 5570256915) (lf 5570256915)) (node (lf 62126769446957) (lf 9371972910223507357750) (lf 62126769446957) (lf 62126769446957)) (node (lf 131955422773392) (lf 8781370831999322030092) (lf 131955422773392) (lf 131955422773392)) (node (lf 17114775790) (lf 7453376408669798318116) (lf 17114775790) (lf 17114775790))) (node (node (lf 120407060603027) (lf 1117004865827602456) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076626847213796245654) (lf 981896874993221704) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1679517) (lf 828750302298767380) (lf 1679517) (lf 1679517)) (node (lf 3260721) (lf 7674728336952530599984) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630683653) (lf 1080949681804935196) (lf 4630683653) (lf 4630683653)) (node (lf 8338730055520019054755) (lf 9150449846254446313516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 7969624018563054534664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2040037) (lf 7969903249436533407766) (lf 2040037) (lf 2040037))) (node (node (lf 385035) (lf 119856096297032) (lf 385035) (lf 385035)) (node (lf 129204227498147) (lf 8855464075059188760628) (lf 129204227498147) (lf 129204227498147)) (node (lf 112713566560397) (lf 7969903241739952013320) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507191877809) (lf 891813892027105312) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1946361877) (lf 98960878764056) (lf 1946361877) (lf 1946361877)) (node (lf 132504104607917) (lf 1035930175722291258) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967054547) (lf 792710504392294412) (lf 14967054547) (lf 14967054547)) (node (lf 3260681) (lf 936849888703545382) (lf 3260681) (lf 3260681))) (node (node (lf 17594132414476) (lf 1144042956669141016) (lf 17594132414476) (lf 17594132414476)) (node (lf 34638576050203) (lf 1117018059967332424) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376071201) (lf 101165002375188) (lf 6376071201) (lf 6376071201)) (node (lf 3244363) (lf 909834889216999492) (lf 3244363) (lf 3244363)))) (node (node (node (lf 319495) (lf 1053936880133685292) (lf 319495) (lf 319495)) (node (lf 12148056197) (lf 8486484153190006341676) (lf 12148056197) (lf 12148056197)) (node (lf 12027736546106405347334) (lf 828750301493461000) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 130857656139946) (lf 6493992588950267789338) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1433759) (lf 1117004867103031372) (lf 1433759) (lf 1433759)) (node (lf 24741830492172) (lf 9150422830154240180278) (lf 24741830492172) (lf 24741830492172)) (node (lf 7449731143) (lf 7674512144379207122956) (lf 7449731143) (lf 7449731143)) (node (lf 135255098540210) (lf 7969876233336327274528) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 30238650343447) (lf 1053942375476805656) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170899) (lf 918839882200711232) (lf 12148170899) (lf 12148170899)) (node (lf 999917878626533526) (lf 936825693676224524) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3162391) (lf 7674755353052736733222) (lf 3162391) (lf 3162391))) (node (node (lf 2214846487) (lf 6863008536317934354460) (lf 2214846487) (lf 2214846487)) (node (lf 35738356211759) (lf 9371927886321861476428) (lf 35738356211759) (lf 35738356211759)) (node (lf 15772459235) (lf 8191264177221939052564) (lf 15772459235) (lf 15772459235)) (node (lf 3219847) (lf 1071971072872398928) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286739) (lf 126450682494987) (lf 1071975465952673854) (lf 286739)) (node (lf 35736342732825) (lf 1035913683047874588) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953452704) (lf 8855491117547673960538) (lf 12953452704) (lf 12953452704)) (node (lf 65428391780423) (lf 7305658333195195957270) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1155211) (lf 100064886849590) (lf 1155211) (lf 1155211)) (node (lf 12416508069) (lf 8043618184630142189620) (lf 12416508069) (lf 12416508069)) (node (lf 99739700883462732043010058) (lf 7305703361494888349704) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192090855) (lf 909828290133966874) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 11879456905) (lf 1117024658043895920) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 8855355989767643299894) (lf 7449468967) (lf 7449468967)) (node (lf 62127843418185) (lf 7674539165976971395084) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121139288) (lf 882806693040783396) (lf 8121139288) (lf 8121139288))) (node (node (lf 396334361072533512) (lf 112155286896664) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 34638307680295) (lf 8486529200181396406336) (lf 34638307680295) (lf 34638307680295)) (node (lf 51683154083914) (lf 7453160227091591118868) (lf 51683154083914) (lf 51683154083914)) (node (lf 3227943) (lf 101166881423408) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597587) (lf 85771235688476) (lf 1597587) (lf 1597587)) (node (lf 2885984291) (lf 8043591158634331406380) (lf 2885984291) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 9150666050922397696102) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941351) (lf 972878684648833046) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112711552835717) (lf 1144016568389681163) (lf 112711552835717) (lf 112711552835717)) (node (lf 1515657) (lf 8412634130898297126964) (lf 1515657) (lf 1515657)) (node (lf 44535388921925) (lf 972852292208803848) (lf 44535388921925) (lf 44535388921925)) (node (lf 8855513644349823500462) (lf 7305658338692754096160) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161191059) (lf 810742494416699416) (lf 14161191059) (lf 14161191059)) (node (lf 91882494649641645491191824) (lf 9150639002936354357302) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 680003) (lf 7969732107153134878732) (lf 680003) (lf 680003)) (node (lf 3162371) (lf 6494019617145101828134) (lf 3162371) (lf 3162371))) (node (node (lf 8043492070650799079562) (lf 1053962166686400536) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416639157) (lf 1080976068271767624) (lf 12416639157) (lf 12416639157)) (node (lf 8523604059) (lf 7453205263087864905748) (lf 8523604059) (lf 8523604059)) (node (lf 3277119) (lf 7969885249331675054128) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074084997) (lf 1144000076588236828) (lf 11074084997) (lf 11074084997)) (node (lf 29140078338053) (lf 1026915279751938092) (lf 29140078338053) (lf 29140078338053)) (node (lf 112163408068740) (lf 7453151213295266594824) (lf 112163408068740) (lf 112163408068740)) (node (lf 61030076801099) (lf 8781623039076013375510) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 81605370723245044590002182) (lf 126452897726536) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 6862972516324592599178) (lf 9371981916323250487348) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027432077) (lf 5534689831825006821388) (lf 14027432077) (lf 14027432077)) (node (lf 974931) (lf 999900283084193824) (lf 974931) (lf 974931))) (node (node (lf 3556941829) (lf 1035926877187244056) (lf 3556941829) (lf 3556941829)) (node (lf 16174686353) (lf 1144016568389795898) (lf 16174686353) (lf 16174686353)) (node (lf 14967054487) (lf 7969786150348663422988) (lf 14967054487) (lf 14967054487)) (node (lf 3195149) (lf 882796790993633318) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397517) (lf 774704902646890524) (lf 88521223397517) (lf 88521223397517)) (node (lf 34088820228122) (lf 1117019159478976584) (lf 34088820228122) (lf 34088820228122)) (node (lf 6308954144) (lf 936849887495585812) (lf 6308954144) (lf 6308954144)) (node (lf 3293521) (lf 1071964475802632260) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1368199) (lf 819754097556504628) (lf 1368199) (lf 1368199)) (node (lf 125905692565637) (lf 9371927868729675431980) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035941177349128326) (lf 7969714090555602108424) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856929895) (lf 828753601236353050) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187857) (lf 1026940571136852058) (lf 1187857) (lf 1187857)) (node (lf 95119232770189) (lf 8412580088802280210486) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 5682272791614206427148) (lf 14966989007) (lf 14966989007)) (node (lf 8121147447) (lf 7969903254934091546656) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256632915856673923078) (lf 864793387331960856) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12550824099) (lf 1053947873035092032) (lf 12550824099) (lf 12550824099)) (node (lf 1108007568218308758) (lf 7453367388276404027404) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3293463) (lf 792726997066711082) (lf 3293463) (lf 3293463))) (node (node (lf 4228112411) (lf 9150404801462079504412) (lf 4228112411) (lf 4228112411)) (node (lf 69823350956063) (lf 9150611993433217990732) (lf 69823350956063) (lf 69823350956063)) (node (lf 15504007363) (lf 5903651740395191353366) (lf 15504007363) (lf 15504007363)) (node (lf 85763786211339) (lf 891820483057057854) (lf 85763786211339) (lf 85763786211339))))) (node (node (node (node (lf 1106053) (lf 136348502523928) (lf 7674755370644922777670) (lf 1106053)) (node (lf 4362346513) (lf 1144000075715379228) (lf 4362346513) (lf 4362346513)) (node (lf 5033730115) (lf 9372063002007264231514) (lf 5033730115) (lf 5033730115)) (node (lf 16040911075) (lf 7305676347593705472022) (lf 16040911075) (lf 16040911075))) (node (node (lf 1155085) (lf 1035927979182309430) (lf 1155085) (lf 1155085)) (node (lf 12416508041) (lf 8486367063997741006900) (lf 12416508041) (lf 12416508041)) (node (lf 120410416455883) (lf 101164197068808) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507192058031) (lf 7453376403172240179226) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14027202705) (lf 1144050653250650123) (lf 14027202705) (lf 14027202705)) (node (lf 16040468655) (lf 8486484158687564480566) (lf 16040468655) (lf 16040468655)) (node (lf 7583965201) (lf 6272613637970259607564) (lf 7583965201) (lf 7583965201)) (node (lf 136905708208312) (lf 972878685588357156) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 32437673615379) (lf 128649974579224) (lf 32437673615379) (lf 32437673615379)) (node (lf 531458844581576726) (lf 8634112159970596012096) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 14967070923) (lf 6125012668180596998164) (lf 14967070923) (lf 14967070923)) (node (lf 3162411) (lf 936849889374634032) (lf 3162411) (lf 3162411)))) (node (node (node (lf 872488965) (lf 981870490002604060) (lf 872488965) (lf 872488965)) (node (lf 11476967587) (lf 8043600165833586163756) (lf 11476967587) (lf 11476967587)) (node (lf 55530505150531) (lf 9372063010803357253738) (lf 55530505150531) (lf 55530505150531)) (node (lf 16175128805) (lf 972859988790198294) (lf 16175128805) (lf 16175128805))) (node (node (lf 7527046280383705464964) (lf 918839882200645643) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 58826892337187) (lf 9371864822732938641460) (lf 58826892337187) (lf 58826892337187)) (node (lf 43985633099844) (lf 7969876220142187741192) (lf 43985633099844) (lf 43985633099844)) (node (lf 1974385) (lf 7969759139746015428640) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 918828887084204056) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849709) (lf 864793387868880954) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728707) (lf 7453232280287582666764) (lf 1728707) (lf 1728707)) (node (lf 3252619) (lf 7305703377987562766374) (lf 3252619) (lf 3252619))) (node (node (lf 1286173) (lf 1035953265466703896) (lf 1286173) (lf 1286173)) (node (lf 16711622839) (lf 1035947767908483144) (lf 16711622839) (lf 16711622839)) (node (lf 69825364451407) (lf 7969732111551181389844) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162439) (lf 8191327243009885143088) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 837764092583575563) (lf 13221601413) (lf 13221601413)) (node (lf 11611185315) (lf 1144008871808401452) (lf 11611185315) (lf 11611185315)) (node (lf 1630279) (lf 7305586267904576503816) (lf 1630279) (lf 1630279)) (node (lf 60480320782378) (lf 828750302701420570) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1433745) (lf 136348502523976) (lf 1433745) (lf 1433745)) (node (lf 8633913991695749628042) (lf 9150666023434607001652) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465227) (lf 6124985642184786214924) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 909815090625626144) (lf 679987) (lf 679987))) (node (node (lf 810733704834072708) (lf 1144013269854748696) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3691421747) (lf 9150566947541339553850) (lf 3691421747) (lf 3691421747)) (node (lf 14967005383) (lf 891813890684928012) (lf 14967005383) (lf 14967005383)) (node (lf 3326221) (lf 7305793449980110340134) (lf 3326221) (lf 3326221))) (node (node (lf 10537361549) (lf 810733699665920028) (lf 10537361549) (lf 10537361549)) (node (lf 12550815914) (lf 1144042956669141064) (lf 12550815914) (lf 12550815914)) (node (lf 6913040483) (lf 909808493555859476) (lf 6913040483) (lf 6913040483)) (node (lf 3318163) (lf 999907981276201030) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9739988966106397196292) (lf 981883680853491723) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628540137507) (lf 8634112148975479734316) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933703852103) (lf 828753600028393480) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129856897071) (lf 7453250302382673575962) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5435957261) (lf 1080983764853276683) (lf 5435957261) (lf 5435957261)) (node (lf 96768634470540) (lf 9371810780636921724982) (lf 96768634470540) (lf 96768634470540)) (node (lf 16040714443) (lf 7453160222693544607756) (lf 16040714443) (lf 16040714443)) (node (lf 17114800375) (lf 8191327234213792120864) (lf 17114800375) (lf 17114800375))) (node (node (lf 819742003734659206) (lf 1035930175722176536) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3557179428) (lf 8043699256020504772672) (lf 3557179428) (lf 3557179428)) (node (lf 729113) (lf 7969885229540465754124) (lf 729113) (lf 729113)) (node (lf 3244315) (lf 909828291207708714) (lf 3244315) (lf 3244315))) (node (node (lf 6375858207) (lf 8043618171436002656284) (lf 6375858207) (lf 6375858207)) (node (lf 96114251527134608856825886) (lf 9150639015030982262860) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 8634112179769926238370) (lf 828747003898052630) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 98965375057944) (lf 999906875724562494) (lf 98965375057944) (lf 98965375057944)))))) (node (node (node (node (node (lf 155653) (lf 105562176487448) (lf 1071965570347876414) (lf 155653)) (node (lf 14966579355) (lf 8412580074508629049372) (lf 14966579355) (lf 14966579355)) (node (lf 4362584112) (lf 8486529214475047567450) (lf 4362584112) (lf 4362584112)) (node (lf 6778552356) (lf 7453205264187376533526) (lf 6778552356) (lf 6778552356))) (node (node (lf 9731907717) (lf 837769590141796363) (lf 9731907717) (lf 9731907717)) (node (lf 88859811120685952352403462) (lf 9372062976718496792620) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 7969741112153366380552) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438324271) (lf 7453277323980437848090) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5436088337) (lf 1117012563684425818) (lf 5436088337) (lf 5436088337)) (node (lf 3288719399) (lf 1053942375476953142) (lf 3288719399) (lf 3288719399)) (node (lf 44535523156041) (lf 6272586616372495335436) (lf 44535523156041) (lf 44535523156041)) (node (lf 2089207) (lf 7453250307880231714852) (lf 2089207) (lf 2089207))) (node (node (lf 48930482233367) (lf 105557948629016) (lf 48930482233367) (lf 48930482233367)) (node (lf 99517816152213) (lf 9371864829330008408128) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973286937) (lf 8781559983183671934988) (lf 5973286937) (lf 5973286937)) (node (lf 3244321) (lf 7453367404769078444074) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1204359) (lf 774704907143184412) (lf 7969930299621600002122) (lf 1204359)) (node (lf 88521290514576) (lf 9150566931048665137180) (lf 88521290514576) (lf 88521290514576)) (node (lf 14161584323) (lf 8855491123045232099428) (lf 14161584323) (lf 14161584323)) (node (lf 16040911015) (lf 7969786155846221561878) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017446539126980612) (lf 864793387331960843) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450149) (lf 1026919677798449204) (lf 1450149) (lf 1450149)) (node (lf 129207314768067) (lf 972878683709308936) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411994799) (lf 7969930273233320935450) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5570207763) (lf 981870486713761816) (lf 5570207763) (lf 5570207763)) (node (lf 35737416622125) (lf 8486529194683838267446) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912791199888) (lf 7305631306099873546252) (lf 114912791199888) (lf 114912791199888)) (node (lf 69826907979838) (lf 7453367401470543560740) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 85232590957989897410068490) (lf 1026932871938015256) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 828762948696850582) (lf 9371999937318829768768) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 999919527894007962) (lf 7305604288900155785236) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178801) (lf 891809487940730928) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483134469) (lf 1053928081825431563) (lf 2483134469) (lf 2483134469)) (node (lf 15235080355) (lf 7527136367765052981292) (lf 15235080355) (lf 15235080355)) (node (lf 6778626117) (lf 828739306377019400) (lf 6778626117) (lf 6778626117)) (node (lf 2040039) (lf 7969885235038023893014) (lf 2040039) (lf 2040039))) (node (node (lf 385041) (lf 1144019867797536832) (lf 385041) (lf 385041)) (node (lf 90068884532267569981440010) (lf 9150566944242804670516) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027432139) (lf 8191246156226359771144) (lf 14027432139) (lf 14027432139)) (node (lf 7583957040) (lf 7969786161343779700768) (lf 7583957040) (lf 7583957040))) (node (node (lf 29139004465171) (lf 1116987273641295896) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879686289) (lf 918836583665827898) (lf 11879686289) (lf 11879686289)) (node (lf 5906251796) (lf 7674611223571009454092) (lf 5906251796) (lf 5906251796)) (node (lf 3178761) (lf 882806693175001126) (lf 3178761) (lf 3178761))) (node (node (lf 144131132739452940) (lf 1117019159478976536) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 1116998273120780468) (lf 1035953265466703944) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 17114587295) (lf 828759098391920660) (lf 17114587295) (lf 17114587295)) (node (lf 3342663) (lf 118759604551742) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 918828891312324652) (lf 1105927) (lf 1105927)) (node (lf 12148121765) (lf 9150503889449974857772) (lf 12148121765) (lf 12148121765)) (node (lf 12027628456416746422278) (lf 7305604282303086018568) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407411765419) (lf 7674566195271317061658) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1302663) (lf 981896878281670732) (lf 1302663) (lf 1302663)) (node (lf 26941055082509) (lf 8412553067204515938358) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 7231790286609372577804) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 7305793446681575456800) (lf 1859795) (lf 1859795))) (node (node (lf 98966516703364) (lf 981884780365135896) (lf 98966516703364) (lf 98966516703364)) (node (lf 12282405043) (lf 9371981919621785370682) (lf 12282405043) (lf 12282405043)) (node (lf 16577716375) (lf 1071957875780075532) (lf 16577716375) (lf 16577716375)) (node (lf 3293455) (lf 7674737338654227218470) (lf 3293455) (lf 3293455))) (node (node (lf 720662262378037388) (lf 8855247889082935050268) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356244535) (lf 8634058123372137234508) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181459523) (lf 7969885233938512265236) (lf 7181459523) (lf 7181459523)) (node (lf 3342703) (lf 1071967774337515594) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 155659) (lf 119852807421963) (lf 972891874627551294) (lf 155659)) (node (lf 35736342749213) (lf 9371810766343270563868) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115221553312) (lf 9371972930014716657754) (lf 106115221553312) (lf 106115221553312)) (node (lf 15369543845) (lf 7969732112650693017622) (lf 15369543845) (lf 15369543845))) (node (node (lf 221195) (lf 100060390408199) (lf 221195) (lf 221195)) (node (lf 15503646887) (lf 8633895980591412068404) (lf 15503646887) (lf 15503646887)) (node (lf 58829174317131) (lf 7453250292487068925960) (lf 58829174317131) (lf 58829174317131)) (node (lf 110621361578709332567638062) (lf 101165405028378) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 11879456909) (lf 1080989262411497483) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 8043699250522946633782) (lf 4228243499) (lf 4228243499)) (node (lf 62127843434569) (lf 7231817308207136849932) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023607) (lf 7453277329477995986980) (lf 2023607) (lf 2023607))) (node (node (lf 48929945329673) (lf 1080969471201902616) (lf 48929945329673) (lf 48929945329673)) (node (lf 99517749035156) (lf 8855419045659984740416) (lf 99517749035156) (lf 99517749035156)) (node (lf 52232909905947) (lf 5682272796012252938260) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309861) (lf 7969903260431649685546) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335435) (lf 837755296490422283) (lf 8781623070961850581072) (lf 1335435)) (node (lf 105563922071696) (lf 9150666010240467468316) (lf 105563922071696) (lf 105563922071696)) (node (lf 15235342531) (lf 9372063007504822370404) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526567) (lf 891813891356016662) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552868493) (lf 1080966172666970123) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416589961) (lf 1116991671688036404) (lf 12416589961) (lf 12416589961)) (node (lf 8634058123378647646346) (lf 891787497708175368) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140203773452463) (lf 7453223284083444187168) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10134659219) (lf 1080949679992307736) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446929) (lf 9150620988537844842550) (lf 62126769446929) (lf 62126769446929)) (node (lf 131955422757008) (lf 6272631652368769122316) (lf 131955422757008) (lf 131955422757008)) (node (lf 17114775774) (lf 7674737337554715590692) (lf 17114775774) (lf 17114775774))) (node (node (lf 120409073885339) (lf 1144026463994478616) (lf 120409073885339) (lf 120409073885339)) (node (lf 1107986675685179542) (lf 1026932871938015304) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14631403676) (lf 720657308400746516) (lf 14631403676) (lf 14631403676)) (node (lf 3309873) (lf 7969876242132420296752) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630814725) (lf 1116978477548142603) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 9371810775139363586092) (lf 1351717) (lf 1351717)) (node (lf 125907840311491) (lf 5682263782215928414216) (lf 125907840311491) (lf 125907840311491)) (node (lf 2040049) (lf 8191264178321450680342) (lf 2040049) (lf 2040049))) (node (node (lf 385031) (lf 125351037042695) (lf 385031) (lf 385031)) (node (lf 129205167038635) (lf 9150611980239078457396) (lf 129205167038635) (lf 129205167038635)) (node (lf 13758980237) (lf 8191264170624869285896) (lf 13758980237) (lf 13758980237)) (node (lf 16174948529) (lf 909828290536620064) (lf 16174948529) (lf 16174948529))) (node (node (lf 3556974613) (lf 918833285130780696) (lf 3556974613) (lf 3556974613)) (node (lf 132503030833297) (lf 1053944574500208698) (lf 132503030833297) (lf 132503030833297)) (node (lf 14564352199) (lf 7305703363693911605260) (lf 14564352199) (lf 14564352199)) (node (lf 3293449) (lf 972878685722574886) (lf 3293449) (lf 3293449))) (node (node (lf 15944663597068) (lf 1117024657037197336) (lf 15944663597068) (lf 15944663597068)) (node (lf 32439015923739) (lf 1144039658134208584) (lf 32439015923739) (lf 32439015923739)) (node (lf 6376005665) (lf 882806691967041556) (lf 6376005665) (lf 6376005665)) (node (lf 3342667) (lf 936856486981271620) (lf 3342667) (lf 3342667)))) (node (node (node (lf 581639) (lf 1080958477897957420) (lf 581639) (lf 581639)) (node (lf 15369412773) (lf 8634058105779951190060) (lf 15369412773) (lf 15369412773)) (node (lf 12027736546106338197510) (lf 7305631303900850290696) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130857655943338) (lf 828752501724708890) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1695903) (lf 1144026463994478603) (lf 1695903) (lf 1695903)) (node (lf 26391299260428) (lf 9371783759039157452854) (lf 26391299260428) (lf 26391299260428)) (node (lf 7449862223) (lf 7969660049559096819724) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 7453376406470775062560) (lf 2023543) (lf 2023543))) (node (node (lf 84022336846697872777953286) (lf 1080963973643681816) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550856883) (lf 981890277923422272) (lf 12550856883) (lf 12550856883)) (node (lf 1108007568621060246) (lf 972854491232059404) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3211543) (lf 8191264187117543702566) (lf 3211543) (lf 3211543))) (node (node (lf 4228128799) (lf 7084369465202851627036) (lf 4228128799) (lf 4228128799)) (node (lf 35738356211743) (lf 8486529206778466173004) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369789635) (lf 8781559987581718446100) (lf 15369789635) (lf 15369789635)) (node (lf 9059893259) (lf 999917876880851032) (lf 9059893259) (lf 9059893259))))) (node (node (node (node (lf 548883) (lf 128649974185995) (lf 7674737355146901635140) (lf 548883)) (node (lf 2214830105) (lf 1053928081825792028) (lf 2214830105) (lf 2214830105)) (node (lf 106115221553312) (lf 9150639022727563657306) (lf 106115221553312) (lf 106115221553312)) (node (lf 61029808136231) (lf 7453232285785140805654) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1269899) (lf 918834388870463542) (lf 1269899) (lf 1269899)) (node (lf 1368229) (lf 864790089333997620) (lf 1368229) (lf 1368229)) (node (lf 99740291179273090748661770) (lf 7453277314084833198088) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203907735787) (lf 936849887898239002) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14026940553) (lf 1117024658312331376) (lf 14026940553) (lf 14026940553)) (node (lf 7449600047) (lf 9150503894947532996662) (lf 7449600047) (lf 7449600047)) (node (lf 7583965261) (lf 7969687071156861091852) (lf 7583965261) (lf 7583965261)) (node (lf 991320) (lf 891813892295540772) (lf 991320) (lf 991320))) (node (node (lf 1269787) (lf 119852807815192) (lf 1269787) (lf 1269787)) (node (lf 34638307581975) (lf 8855464081656258527296) (lf 34638307581975) (lf 34638307581975)) (node (lf 51683154083866) (lf 7969669061156398088212) (lf 51683154083866) (lf 51683154083866)) (node (lf 3260711) (lf 882806693846089776) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597603) (lf 918820090991050763) (lf 1597603) (lf 1597603)) (node (lf 3422855203) (lf 9150395803058917769260) (lf 3422855203) (lf 3422855203)) (node (lf 1613893) (lf 9372063008604333998182) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 999900282413105174) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552966797) (lf 1144016569262653498) (lf 112711552966797) (lf 112711552966797)) (node (lf 828759099600830600) (lf 8633995059783214399540) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388921869) (lf 1071931485487349768) (lf 44535388921869) (lf 44535388921869)) (node (lf 9372026984762365821102) (lf 7453232291282698944544) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10403111059) (lf 819749693805658136) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333678096) (lf 9371999931821271629878) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 679955) (lf 6272640659568023879692) (lf 679955) (lf 679955)) (node (lf 3187075) (lf 828755801064947750) (lf 3187075) (lf 3187075))) (node (node (lf 8043618172539944263818) (lf 1080983764853276696) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 136901614297269) (lf 1117004865827602504) (lf 136901614297269) (lf 136901614297269)) (node (lf 6376087583) (lf 7969714097152671875092) (lf 6376087583) (lf 6376087583)) (node (lf 3309887) (lf 7969903263730184568880) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221568645) (lf 810742494416699403) (lf 13221568645) (lf 13221568645)) (node (lf 55528894341157) (lf 1035922479140896812) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878448541828) (lf 7969660047360073564168) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61030076604459) (lf 6051252716781923729434) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187979) (lf 128651921014856) (lf 1187979) (lf 1187979)) (node (lf 8633859947400709554314) (lf 8855491096656953032756) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758931085) (lf 5682263784414951669772) (lf 13758931085) (lf 13758931085)) (node (lf 974899) (lf 1071957877122252832) (lf 974899) (lf 974899))) (node (node (lf 83417800140907063963435012) (lf 1053941275965161496) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132504104607889) (lf 9150503897146556252218) (lf 132504104607889) (lf 132504104607889)) (node (lf 16577667271) (lf 8191147079233580695564) (lf 16577667271) (lf 16577667271)) (node (lf 3244301) (lf 891803990382592038) (lf 3244301) (lf 3244301))) (node (node (lf 10805813403) (lf 8043555121041219354652) (lf 10805813403) (lf 10805813403)) (node (lf 32438948806682) (lf 1144040757645852744) (lf 32438948806682) (lf 32438948806682)) (node (lf 6308888608) (lf 972878684514615316) (lf 6308888608) (lf 6308888608)) (node (lf 3342673) (lf 909835988728627270) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1630343) (lf 864790088797028363) (lf 1630343) (lf 1630343)) (node (lf 125906229436549) (lf 8634103141776224976940) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453701) (lf 828752500516749320) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826572574827) (lf 7453232287984164061210) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1140957193) (lf 1035947767908483083) (lf 1140957193) (lf 1140957193)) (node (lf 97318390243469) (lf 8486367065097252634678) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 6272568601973985820684) (lf 16040730831) (lf 16040730831)) (node (lf 8523800679) (lf 8191264183819008819232) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256632915856606773254) (lf 102259413696536) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550824083) (lf 1080969471201968192) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 7969876222341210996748) (lf 1777753) (lf 1777753)) (node (lf 3326231) (lf 7453277332776530870314) (lf 3326231) (lf 3326231))) (node (node (lf 6375596059) (lf 9371765730346996776988) (lf 6375596059) (lf 6375596059)) (node (lf 34638576148511) (lf 9371972922318135263308) (lf 34638576148511) (lf 34638576148511)) (node (lf 15504007331) (lf 6051225692985136201750) (lf 15504007331) (lf 15504007331)) (node (lf 85771235328024) (lf 909834881834975294) (lf 85771235328024) (lf 85771235328024))))) (node (node (node (node (lf 1138821) (lf 136347495104523) (lf 7969903275824812474438) (lf 1138821)) (node (lf 87045020344130017658339344) (lf 8412634117704157593628) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5033746499) (lf 8634112179761805312100) (lf 5033746499) (lf 5033746499)) (node (lf 15504007367) (lf 7453250300183650320406) (lf 15504007367) (lf 15504007367))) (node (node (lf 42334217707533) (lf 1053942377691824182) (lf 42334217707533) (lf 42334217707533)) (node (lf 1515687) (lf 8633941016587685855284) (lf 1515687) (lf 1515687)) (node (lf 120410282221763) (lf 882806691161735176) (lf 120410282221763) (lf 120410282221763)) (node (lf 140203907735759) (lf 7674755346455666966554) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7674638256168252833928) (lf 774704900767711256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11745452199) (lf 8634058111277509328950) (lf 11745452199) (lf 11745452199)) (node (lf 101553901283135817486237712) (lf 6493974566855176880140) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2089087) (lf 1071957877390688292) (lf 2089087) (lf 2089087))) (node (node (lf 50031738740763) (lf 131948912115736) (lf 50031738740763) (lf 50031738740763)) (node (lf 101717107957927) (lf 8855473088855513284672) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967070875) (lf 6272586620770541846548) (lf 14967070875) (lf 14967070875)) (node (lf 3195179) (lf 972878686393663536) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409359877) (lf 1026906486007955484) (lf 1409359877) (lf 1409359877)) (node (lf 12013838499) (lf 9150404810258172526636) (lf 12013838499) (lf 12013838499)) (node (lf 6778560579) (lf 9372063014101892137072) (lf 6778560579) (lf 6778560579)) (node (lf 16711999717) (lf 7305793441184017317910) (lf 16711999717) (lf 16711999717))) (node (node (lf 7527046286980976582794) (lf 981890277923356683) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 58827831877675) (lf 8412697181293080428596) (lf 58827831877675) (lf 58827831877675)) (node (lf 43985633099788) (lf 8781532959386884407304) (lf 43985633099788) (lf 43985633099788)) (node (lf 62129856716849) (lf 828759099197227040) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161240211) (lf 981879282806915096) (lf 14161240211) (lf 14161240211)) (node (lf 12953460911) (lf 8043645209526441345082) (lf 12953460911) (lf 12953460911)) (node (lf 1728659) (lf 8191102043237306908684) (lf 1728659) (lf 1728659)) (node (lf 3260675) (lf 7453277330577507614758) (lf 3260675) (lf 3260675))) (node (node (lf 18143888236565) (lf 1053967664244621336) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526453) (lf 1053962166686400584) (lf 12953526453) (lf 12953526453)) (node (lf 12913288357382577569822) (lf 828753600833699860) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211591) (lf 107764488110142) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074183301) (lf 837764098019508268) (lf 11074183301) (lf 11074183301)) (node (lf 12148056227) (lf 8043699245025388494892) (lf 12148056227) (lf 12148056227)) (node (lf 43435608825923) (lf 7453160220494521352200) (lf 43435608825923) (lf 43435608825923)) (node (lf 58830449360938) (lf 720660606935629850) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1695889) (lf 136347495497739) (lf 1695889) (lf 1695889)) (node (lf 1417261) (lf 9372062981116543303732) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 6272559594774731063308) (lf 5436465223) (lf 5436465223)) (node (lf 64877763379250) (lf 936836688792502304) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 85771907383428) (lf 837769590141796376) (lf 85771907383428) (lf 85771907383428)) (node (lf 3959857203) (lf 8855464078357723643962) (lf 3959857203) (lf 3959857203)) (node (lf 14967005335) (lf 909828289194442764) (lf 14967005335) (lf 14967005335)) (node (lf 3162383) (lf 7674728331454972461094) (lf 3162383) (lf 3162383))) (node (node (lf 88521223348365) (lf 8043591149838238384156) (lf 88521223348365) (lf 88521223348365)) (node (lf 12550815898) (lf 1117024657037197384) (lf 12550815898) (lf 12550815898)) (node (lf 7181475939) (lf 972858889278570516) (lf 7181475939) (lf 7181475939)) (node (lf 3342687) (lf 1071965575314260038) (lf 3342687) (lf 3342687)))) (node (node (node (lf 79791760533807327459983364) (lf 1053941278180196404) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540203047) (lf 9150620983040286703660) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453641) (lf 7231871349203642138632) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826572574799) (lf 7674611231267590848538) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2214731785) (lf 1080983766665396314) (lf 2214731785) (lf 2214731785)) (node (lf 95119165653132) (lf 918834384642572342) (lf 95119165653132) (lf 95119165653132)) (node (lf 14966972615) (lf 7969669056758351577100) (lf 14966972615) (lf 14966972615)) (node (lf 16712130791) (lf 828753601907441700) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619768341) (lf 1053944574500093976) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557179412) (lf 8412634137495366893632) (lf 3557179412) (lf 3557179412)) (node (lf 8120901705) (lf 8191246158425383026700) (lf 8120901705) (lf 8120901705)) (node (lf 3277083) (lf 936849888971980842) (lf 3277083) (lf 3277083))) (node (node (lf 10805829787) (lf 9150422815860589019164) (lf 10805829787) (lf 10805829787)) (node (lf 96114251527134608588390430) (lf 9371999943915899535436) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1876069) (lf 7305604289999667413014) (lf 1876069) (lf 1876069)) (node (lf 100064618266648) (lf 1071964470836232254) (lf 100064618266648) (lf 100064618266648)))))) (node (node (node (node (node (lf 286725) (lf 9060286488) (lf 936859778536783934) (lf 286725)) (node (lf 14966579351) (lf 8486367050803601473564) (lf 14966579351) (lf 14966579351)) (node (lf 4362584096) (lf 8634103167064992415834) (lf 4362584096) (lf 4362584096)) (node (lf 15369789637) (lf 7969714098252183502870) (lf 15369789637) (lf 15369789637))) (node (node (lf 79174032212100) (lf 837769595577647158) (lf 79174032212100) (lf 79174032212100)) (node (lf 12282290339) (lf 819754093060210740) (lf 12282290339) (lf 12282290339)) (node (lf 48933703852041) (lf 8781397851398063046664) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438291535) (lf 7969786158045244817434) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5436219409) (lf 1144034160575987723) (lf 5436219409) (lf 5436219409)) (node (lf 4228259887) (lf 1080963973643829302) (lf 4228259887) (lf 4228259887)) (node (lf 5436465229) (lf 6493947545257412608012) (lf 5436465229) (lf 5436465229)) (node (lf 17114783927) (lf 7969759141945038684196) (lf 17114783927) (lf 17114783927))) (node (node (lf 48929945346057) (lf 981890277923356696) (lf 48929945346057) (lf 48929945346057)) (node (lf 101716973625493) (lf 8412697187890150195264) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120901657) (lf 8191291194421656813580) (lf 8120901657) (lf 8120901657)) (node (lf 3277089) (lf 7969876238833885413418) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335431) (lf 810733698323546123) (lf 8191291228506517274698) (lf 1335431)) (node (lf 105563922088092) (lf 8855464061865049227292) (lf 105563922088092) (lf 105563922088092)) (node (lf 15235326147) (lf 9150639028225121796196) (lf 15235326147) (lf 15235326147)) (node (lf 16577781959) (lf 8781442895090918227990) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000834017453136196747268) (lf 102263910105146) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12416491657) (lf 1035926877187407924) (lf 12416491657) (lf 12416491657)) (node (lf 8043708269824413548682) (lf 999900281473581064) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140203773485263) (lf 8191291202118238208026) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1812127763) (lf 1026906483658555416) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446959) (lf 8855464076158700388406) (lf 62126769446959) (lf 62126769446959)) (node (lf 1080978823360118928) (lf 7453205258689818394636) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 140204310388959) (lf 7969876235535350530084) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 102815008792731) (lf 1053954470104891416) (lf 102815008792731) (lf 102815008792731)) (node (lf 1107986675685277862) (lf 9150666030031676768320) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1794253) (lf 7453178241490100633620) (lf 1794253) (lf 1794253)) (node (lf 3211569) (lf 909823886718648368) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630618117) (lf 1053928084040663068) (lf 4630618117) (lf 4630618117)) (node (lf 12013887651) (lf 8043645201829859950636) (lf 12013887651) (lf 12013887651)) (node (lf 5167947781) (lf 7305541231908302716936) (lf 5167947781) (lf 5167947781)) (node (lf 16712081637) (lf 8191246163922941165590) (lf 16712081637) (lf 16712081637))) (node (node (lf 647185) (lf 112155286896651) (lf 647185) (lf 647185)) (node (lf 102816082665643) (lf 9371927873127721943092) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082829) (lf 8781541966586139164680) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194321) (lf 101165807681568) (lf 16175194321) (lf 16175194321))) (node (node (lf 3556941843) (lf 1144008871808172056) (lf 3556941843) (lf 3556941843)) (node (lf 16174686381) (lf 981886979388538938) (lf 16174686381) (lf 16174686381)) (node (lf 5503483924) (lf 7969759128750899150860) (lf 5503483924) (lf 5503483924)) (node (lf 3211529) (lf 891813892429758502) (lf 3211529) (lf 3211529))) (node (node (lf 144131132739452940) (lf 1144040757645852696) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 1531963) (lf 1053967664244621384) (lf 1531963) (lf 1531963)) (node (lf 1144036915530023070) (lf 7453277320681902964756) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3162443) (lf 130854232637502) (lf 3162443) (lf 3162443)))) (node (node (node (lf 73735) (lf 981879282806915083) (lf 73735) (lf 73735)) (node (lf 11611185285) (lf 9371864818334892130348) (lf 11611185285) (lf 11611185285)) (node (lf 98531217785703672605851654) (lf 7453178234893030866952) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129207851638955) (lf 7969714100451206758426) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1433735) (lf 1026932871938015243) (lf 1433735) (lf 1433735)) (node (lf 26391299309604) (lf 8486340043499488362550) (lf 26391299309604) (lf 26391299309604)) (node (lf 7449731147) (lf 7305577262904345001996) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 7453367399271520305184) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 1026920777309929496) (lf 1237015) (lf 1237015)) (node (lf 12550840499) (lf 9150666026733141884986) (lf 12550840499) (lf 12550840499)) (node (lf 16577519767) (lf 882782497342472204) (lf 16577519767) (lf 16577519767)) (node (lf 3326223) (lf 7969885243834116915238) (lf 3326223) (lf 3326223))) (node (node (lf 1302559) (lf 9150395794262824747036) (lf 1302559) (lf 1302559)) (node (lf 35738356244527) (lf 8855419052257054507084) (lf 35738356244527) (lf 35738356244527)) (node (lf 7181459491) (lf 7674755343157132083220) (lf 7181459491) (lf 7181459491)) (node (lf 3252619) (lf 972891881070067792) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286731) (lf 119856096296984) (lf 1071971067906097214) (lf 286731)) (node (lf 2214846489) (lf 981870486714122268) (lf 2214846489) (lf 2214846489)) (node (lf 12953518256) (lf 8855473103149164445786) (lf 12953518256) (lf 12953518256)) (node (lf 125909249589412) (lf 6494001593950499291158) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 352267) (lf 100064618414134) (lf 352267) (lf 352267)) (node (lf 8486322024707295297670) (lf 8855256909476329340980) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979623499) (lf 828759097586614280) (lf 58829979623499) (lf 58829979623499)) (node (lf 110621361578709332299202606) (lf 882806692369694746) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14026940557) (lf 1117019160754192486) (lf 14026940557) (lf 14026940557)) (node (lf 7449468971) (lf 8412634131997808754742) (lf 7449468971) (lf 7449468971)) (node (lf 7583965263) (lf 7305604284502109274124) (lf 7583965263) (lf 7583965263)) (node (lf 8121139288) (lf 7969786163542802956324) (lf 8121139288) (lf 8121139288))) (node (node (lf 48930482233353) (lf 1116998268757737496) (lf 48930482233353) (lf 48930482233353)) (node (lf 101167217803412) (lf 9150566950839874437184) (lf 101167217803412) (lf 101167217803412)) (node (lf 52232909840411) (lf 828744804740546580) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162407) (lf 8191264189316566958122) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 864776894657298443) (lf 1597579) (lf 1597579)) (node (lf 1335331) (lf 6862999537914772619308) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 8855491124144743727206) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 909828289865531414) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 95118293049477) (lf 1080966174479351866) (lf 95118293049477) (lf 95118293049477)) (node (lf 1515697) (lf 1144013269854912564) (lf 1515697) (lf 1515697)) (node (lf 8634058124478159274122) (lf 909801896486092808) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9372026984762366017742) (lf 7969732118148251156512) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10403094675) (lf 1116978477548142616) (lf 10403094675) (lf 10403094675)) (node (lf 11215908654132681342992) (lf 9371981917422762115126) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728595) (lf 738667308863750156) (lf 1728595) (lf 1728595)) (node (lf 17114710238) (lf 7969885242734605287460) (lf 17114710238) (lf 17114710238))) (node (node (lf 120409073868947) (lf 1026940568519524376) (lf 120409073868947) (lf 120409073868947)) (node (lf 1107986125593821334) (lf 1035940071326974024) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826911) (lf 7231844334202947633172) (lf 1826911) (lf 1826911)) (node (lf 3211583) (lf 7453376415266868084784) (lf 3211583) (lf 3211583)))) (node (node (node (lf 9463472261) (lf 1116978478823964700) (lf 9463472261) (lf 9463472261)) (node (lf 29140078338083) (lf 918828887084433452) (lf 29140078338083) (lf 29140078338083)) (node (lf 125907840311429) (lf 5903624711100845686792) (lf 125907840311429) (lf 125907840311429)) (node (lf 136355549855972) (lf 8781559988681230073878) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 647199) (lf 125353386082376) (lf 647199) (lf 647199)) (node (lf 129205167055019) (lf 8634112153373526245428) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027432133) (lf 8781559980984648679432) (lf 14027432133) (lf 14027432133)) (node (lf 132507124760752) (lf 936849888300892192) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 29139004465157) (lf 981883680853491736) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953460881) (lf 1080966172667084858) (lf 12953460881) (lf 12953460881)) (node (lf 14564352151) (lf 7453277316283856453644) (lf 14564352151) (lf 14564352151)) (node (lf 3326217) (lf 999900283486847014) (lf 3326217) (lf 3326217))) (node (node (lf 17594132365324) (lf 1144050653250650136) (lf 17594132365324) (lf 17594132365324)) (node (lf 34088820293674) (lf 1053968763756265544) (lf 34088820293674) (lf 34088820293674)) (node (lf 5973352481) (lf 891813891221798932) (lf 5973352481) (lf 5973352481)) (node (lf 3178833) (lf 972885284000301124) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122439) (lf 1116987274916986924) (lf 1122439) (lf 1122439)) (node (lf 15369281669) (lf 8855419034664868462636) (lf 15369281669) (lf 15369281669)) (node (lf 15503777987) (lf 7453205256490795139080) (lf 15503777987) (lf 15503777987)) (node (lf 129207784521898) (lf 7453223280784909303834) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1695919) (lf 1026940568519524359) (lf 1695919) (lf 1695919)) (node (lf 97318390292645) (lf 864791188845625398) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 8191020978444014092300) (lf 14027448523) (lf 14027448523)) (node (lf 8523817079) (lf 7969885240535582031904) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256524826167014998022) (lf 1116992771199516696) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12282388643) (lf 1026926274868215872) (lf 12282388643) (lf 12282388643)) (node (lf 1108004269683425430) (lf 999876089398935564) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3227927) (lf 8781559997477323096102) (lf 3227927) (lf 3227927))) (node (node (lf 6375612447) (lf 819740898920677404) (lf 6375612447) (lf 6375612447)) (node (lf 69823350956087) (lf 8634103159368411021388) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789603) (lf 7969930269934786052116) (lf 15369789603) (lf 15369789603)) (node (lf 9060286475) (lf 1071975470918910040) (lf 9060286475) (lf 9060286475))))) (node (node (node (node (lf 548899) (lf 131950455947288) (lf 7969885260326791331908) (lf 548899)) (node (lf 4362346525) (lf 1080949679992668188) (lf 4362346525) (lf 4362346525)) (node (lf 1597507) (lf 9371999951612480929882) (lf 1597507) (lf 1597507)) (node (lf 531485236082262086) (lf 7969741119849947774998) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 1400971) (lf 981884780365135883) (lf 1400971) (lf 1400971)) (node (lf 12416589991) (lf 8043645206227906461748) (lf 12416589991) (lf 12416589991)) (node (lf 99740291233317385855918090) (lf 7674638242969750470664) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507192090799) (lf 909811792090742810) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11879587985) (lf 1144046255204073483) (lf 11879587985) (lf 11879587985)) (node (lf 11879702699) (lf 9371864823832450269238) (lf 11879702699) (lf 11879702699)) (node (lf 5436448785) (lf 8191048000041778364428) (lf 5436448785) (lf 5436448785)) (node (lf 16712130777) (lf 909828290805055524) (lf 16712130777) (lf 16712130777))) (node (node (lf 32437673631771) (lf 125351037042712) (lf 32437673631771) (lf 32437673631771)) (node (lf 65425170161703) (lf 9150611986836148224064) (lf 65425170161703) (lf 65425170161703)) (node (lf 51683154018330) (lf 5903651739295679725588) (lf 51683154018330) (lf 51683154018330)) (node (lf 3309863) (lf 891813893100847152) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7158066364012550996100) (lf 918820095219302428) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 7084369473998944649260) (lf 2886000675) (lf 2886000675)) (node (lf 42336097181763) (lf 9150666053121420951658) (lf 42336097181763) (lf 42336097181763)) (node (lf 135805189808295) (lf 891795194289569814) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 6346382602072256233604) (lf 105562176553024) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1400875) (lf 8855355988668131672116) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 7305793433487435923464) (lf 42336231399437) (lf 42336231399437)) (node (lf 9372026984762097385646) (lf 7969741125347505913888) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12013723795) (lf 837764092583575576) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 9150666024534118629430) (lf 11879702701) (lf 11879702701)) (node (lf 6107586627) (lf 828753600296828940) (lf 6107586627) (lf 6107586627)) (node (lf 3195139) (lf 7453250308979743342630) (lf 3195139) (lf 3195139))) (node (node (lf 8043618171440365453450) (lf 1117012562409111576) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526455) (lf 1144026463994478664) (lf 12953526455) (lf 12953526455)) (node (lf 8523604047) (lf 828752501322055700) (lf 8523604047) (lf 8523604047)) (node (lf 3350935) (lf 8191264192615101841456) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 810742500255236140) (lf 10000375941) (lf 10000375941)) (node (lf 10773132750418740527108) (lf 1053936877918814252) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125357547602052) (lf 6493929528659879837704) (lf 125357547602052) (lf 125357547602052)) (node (lf 60480320979018) (lf 6125039693076896153626) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1187975) (lf 131950455947336) (lf 1187975) (lf 1187975)) (node (lf 8633913991695816810634) (lf 9150639001836842729524) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 936861435992506508) (lf 5903624713299868942348) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 811091) (lf 882793492458749984) (lf 811091) (lf 811091))) (node (node (lf 99516339626131) (lf 1080962874132037656) (lf 99516339626131) (lf 99516339626131)) (node (lf 8855301943827497320592) (lf 8412697184591615311930) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14564253847) (lf 101164465504268) (lf 14564253847) (lf 14564253847)) (node (lf 3260685) (lf 909818389160509478) (lf 3260685) (lf 3260685))) (node (node (lf 86322065875085) (lf 9150359765465805717532) (lf 86322065875085) (lf 86322065875085)) (node (lf 102816351084699) (lf 1080992560946430024) (lf 102816351084699) (lf 102816351084699)) (node (lf 5906235424) (lf 999900282278887444) (lf 5906235424) (lf 5906235424)) (node (lf 3244383) (lf 936857586492899398) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1122313) (lf 98965106786356) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 8855464070661142249516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 7969732104954111623176) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826572574823) (lf 6494019610548032061466) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214731789) (lf 1053962166686400523) (lf 2214731789) (lf 2214731789)) (node (lf 792728653582860428) (lf 8633941017687197483062) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893198023) (lf 828744804203675660) (lf 13893198023) (lf 13893198023)) (node (lf 8523800631) (lf 7969930276531855818784) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282159251) (lf 981886979388424216) (lf 12282159251) (lf 12282159251)) (node (lf 6863008549520194945170) (lf 1116998268757803072) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 729161) (lf 7453376395475658784780) (lf 729161) (lf 729161)) (node (lf 3162395) (lf 7969786166841337839658) (lf 3162395) (lf 3162395))) (node (node (lf 4228112407) (lf 7084387479601361141788) (lf 4228112407) (lf 4228112407)) (node (lf 69823216705591) (lf 9150621000632472748108) (lf 69823216705591) (lf 69823216705591)) (node (lf 15772442819) (lf 6272586621870053474326) (lf 15772442819) (lf 15772442819)) (node (lf 94560952975371) (lf 936856480001851454) (lf 94560952975371) (lf 94560952975371))))) (node (node (node (node (lf 1204357) (lf 136348770959384) (lf 8191264204709729747014) (lf 1204357)) (node (lf 106113677910173) (lf 8412697168098940895260) (lf 106113677910173) (lf 106113677910173)) (node (lf 3615931174303144902723) (lf 8855473108646722584676) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 15504007335) (lf 7305703369191469744150) (lf 15504007335) (lf 15504007335))) (node (node (lf 42334217805837) (lf 1116992772475125814) (lf 42334217805837) (lf 42334217805837)) (node (lf 1368201) (lf 8855301945472603127860) (lf 1368201) (lf 1368201)) (node (lf 129206375243971) (lf 891813890416492552) (lf 129206375243971) (lf 129206375243971)) (node (lf 140203907735727) (lf 7969903251635556663322) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1204243) (lf 819740897712504856) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 8855419040162426601526) (lf 16040452267) (lf 16040452267)) (node (lf 132505178595533) (lf 828750301761896460) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826438225983) (lf 891802890870964260) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85231410240267290920763402) (lf 136347495497752) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 101717107957911) (lf 9150620994035402981440) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066907) (lf 828747003763834900) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244331) (lf 999900284157935664) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483101701) (lf 1026906483658555403) (lf 2483101701) (lf 2483101701)) (node (lf 15235063971) (lf 837764093523214380) (lf 15235063971) (lf 15235063971)) (node (lf 5167980613) (lf 5460866824533992112136) (lf 5167980613) (lf 5167980613)) (node (lf 1892581) (lf 7969876227838769135638) (lf 1892581) (lf 1892581))) (node (node (lf 7527046286980775231620) (lf 1026926274868150283) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90067113590792198824411146) (lf 8486484157588052852788) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336164282380) (lf 7453376393276635529224) (lf 42336164282380) (lf 42336164282380)) (node (lf 7584202832) (lf 792721499508572192) (lf 7584202832) (lf 7584202832))) (node (node (lf 7748434236364146507923) (lf 1026915279751708696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686383) (lf 8412580091001303466042) (lf 16174686383) (lf 16174686383)) (node (lf 5570600981) (lf 828755799320117260) (lf 5570600981) (lf 5570600981)) (node (lf 3293443) (lf 7969786164642314584102) (lf 3293443) (lf 3293443))) (node (node (lf 18143888236557) (lf 1080989262411497496) (lf 18143888236557) (lf 18143888236557)) (node (lf 136902151184565) (lf 1080983764853276744) (lf 136902151184565) (lf 136902151184565)) (node (lf 17114587355) (lf 7453232284685629177876) (lf 17114587355) (lf 17114587355)) (node (lf 3227975) (lf 108863999754302) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221666949) (lf 864785690750451723) (lf 13221666949) (lf 13221666949)) (node (lf 15369281699) (lf 8486421102795223040044) (lf 15369281699) (lf 15369281699)) (node (lf 56629748359235) (lf 7969669054559328321544) (lf 56629748359235) (lf 56629748359235)) (node (lf 495454789460115498) (lf 7231844337501482516506) (lf 495454789460115498) (lf 495454789460115498))) (node (node (lf 1302667) (lf 136348770959432) (lf 1302667) (lf 1302667)) (node (lf 26941055131685) (lf 7084387493895012302902) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 6493920523659648335884) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 972865486348337184) (lf 2023651) (lf 2023651))) (node (node (lf 98966516703378) (lf 864791188308672536) (lf 98966516703378) (lf 98966516703378)) (node (lf 3557187619) (lf 9150611983537613340730) (lf 3557187619) (lf 3557187619)) (node (lf 14161600663) (lf 936849886958714892) (lf 14161600663) (lf 14161600663)) (node (lf 3211535) (lf 7969876236634862157862) (lf 3211535) (lf 3211535))) (node (node (lf 10805813397) (lf 8412526031313100505116) (lf 10805813397) (lf 10805813397)) (node (lf 12550750362) (lf 1144046255204073544) (lf 12550750362) (lf 12550750362)) (node (lf 6778806339) (lf 7305793440084505690132) (lf 6778806339) (lf 6778806339)) (node (lf 3162479) (lf 936859785516154954) (lf 3162479) (lf 3162479)))) (node (node (node (lf 9740205138888510980100) (lf 1080962874132037643) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10846928735012479320070) (lf 9150638997438796218412) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166964745) (lf 7305658325498614562824) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438324327) (lf 8191120065332397817882) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288473609) (lf 1117012562409111559) (lf 3288473609) (lf 3288473609)) (node (lf 96768634421388) (lf 981884780365283382) (lf 96768634421388) (lf 96768634421388)) (node (lf 16040714439) (lf 5903651734897633214476) (lf 16040714439) (lf 16040714439)) (node (lf 2040055) (lf 7305658340891777351716) (lf 2040055) (lf 2040055))) (node (node (lf 13745439023113) (lf 1080966172666970136) (lf 13745439023113) (lf 13745439023113)) (node (lf 29140413874196) (lf 8633995066380284166208) (lf 29140413874196) (lf 29140413874196)) (node (lf 5973286937) (lf 7674755338759085572108) (lf 5973286937) (lf 5973286937)) (node (lf 3293467) (lf 882798990016888874) (lf 3293467) (lf 3293467))) (node (node (lf 10805829783) (lf 9371783744745506291740) (lf 10805829783) (lf 10805829783)) (node (lf 96114251522628260181950494) (lf 9150666036628746534988) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6778798148) (lf 7453178242589612261398) (lf 6778798148) (lf 6778798148)) (node (lf 100064886702104) (lf 909835981346619454) (lf 100064886702104) (lf 100064886702104)))))) (node (node (node (node (node (lf 548869) (lf 112159246352408) (lf 972888576092618814) (lf 548869)) (node (lf 999887088878043286) (lf 8855301932278463594524) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 4362469408) (lf 8855464095949909688410) (lf 4362469408) (lf 4362469408)) (node (lf 15369789605) (lf 7305649325995941199894) (lf 15369789605) (lf 15369789605))) (node (node (lf 1138699) (lf 864791188308672523) (lf 1138699) (lf 1138699)) (node (lf 12282355879) (lf 7527091336166825705524) (lf 12282355879) (lf 12282355879)) (node (lf 396360752573235268) (lf 828755799051681800) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 69826438291503) (lf 8191147086930162090010) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9731940489) (lf 1053967664244621323) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 1116992771199664182) (lf 7449485359) (lf 7449485359)) (node (lf 62127843434573) (lf 828747003226963980) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023655) (lf 792723698531827748) (lf 2023655) (lf 2023655))) (node (node (lf 18143619751945) (lf 1026926274868150296) (lf 18143619751945) (lf 18143619751945)) (node (lf 101167217918116) (lf 8486484164185122619456) (lf 101167217918116) (lf 101167217918116)) (node (lf 2031833) (lf 8781623033578455236620) (lf 2031833) (lf 2031833)) (node (lf 3195173) (lf 7453376411968333201450) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597575) (lf 810733704162213916) (lf 8191327257303536304202) (lf 1597575)) (node (lf 864779649745649808) (lf 9150611967044938924060) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13624729795) (lf 9371999957110039068772) (lf 13624729795) (lf 13624729795)) (node (lf 15503777959) (lf 101165136592918) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293082253) (lf 981886979388424203) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515685) (lf 1053941275965325364) (lf 1515685) (lf 1515685)) (node (lf 8634004080183119200394) (lf 1071957875511640072) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203773485231) (lf 8781650062872800903194) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5570224147) (lf 1035913683047514136) (lf 5570224147) (lf 5570224147)) (node (lf 35737416605713) (lf 9150611981338590085174) (lf 35737416605713) (lf 35737416605713)) (node (lf 1080978823360118928) (lf 7969714092754625363980) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 140204243271902) (lf 8781532974780047196196) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 102814874558611) (lf 1080976068271767576) (lf 102814874558611) (lf 102814874558611)) (node (lf 1107986675685277846) (lf 9372062987713613070400) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1794205) (lf 6272613642368306118676) (lf 1794205) (lf 1794205)) (node (lf 3244337) (lf 972874282441359408) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483200005) (lf 1080949679992307723) (lf 2483200005) (lf 2483200005)) (node (lf 15235113123) (lf 8633941012189639344172) (lf 15235113123) (lf 15235113123)) (node (lf 6778560517) (lf 7453115184498247565320) (lf 6778560517) (lf 6778560517)) (node (lf 1974501) (lf 7674755344256643710998) (lf 1974501) (lf 1974501))) (node (node (lf 253963) (lf 119852807815179) (lf 253963) (lf 253963)) (node (lf 129204361732267) (lf 8634103146174271488052) (lf 129204361732267) (lf 129204361732267)) (node (lf 13758980293) (lf 7674755336560062316552) (lf 13758980293) (lf 13758980293)) (node (lf 16175194289) (lf 882806692772347936) (lf 16175194289) (lf 16175194289))) (node (node (lf 29139004497941) (lf 819754091852234776) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751766673) (lf 1026922976333332538) (lf 106114751766673) (lf 106114751766673)) (node (lf 5906137108) (lf 828759097855049740) (lf 5906137108) (lf 5906137108)) (node (lf 3227913) (lf 909828290939273254) (lf 3227913) (lf 3227913))) (node (node (lf 17594132414484) (lf 1117021358502264856) (lf 17594132414484) (lf 17594132414484)) (node (lf 34638576115739) (lf 1080989262411497544) (lf 34638576115739) (lf 34638576115739)) (node (lf 6376071249) (lf 7969786154746709934100) (lf 6376071249) (lf 6376071249)) (node (lf 3195211) (lf 891820490707484740) (lf 3195211) (lf 3195211)))) (node (node (node (lf 188423) (lf 981879286095626284) (lf 188423) (lf 188423)) (node (lf 15369347237) (lf 8412697176895033917484) (lf 15369347237) (lf 15369347237)) (node (lf 12027736542807803314182) (lf 7969687068957837836296) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 130857656139978) (lf 6272631660065350516762) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1695879) (lf 1053954470104891403) (lf 1695879) (lf 1695879)) (node (lf 26391299309580) (lf 8633913996089433210934) (lf 26391299309580) (lf 26391299309580)) (node (lf 6375989319) (lf 7453151215494289850380) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 7674728328156437577760) (lf 1728691) (lf 1728691))) (node (node (lf 30238247673875) (lf 1035927976698888216) (lf 30238247673875) (lf 30238247673875)) (node (lf 12148170915) (lf 9372062984415078187066) (lf 12148170915) (lf 12148170915)) (node (lf 1108007568621060294) (lf 909804095509348364) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3195157) (lf 8781541983078813581350) (lf 3195157) (lf 3195157))) (node (node (lf 2214846491) (lf 9371756723147742019612) (lf 2214846491) (lf 2214846491)) (node (lf 69823350956091) (lf 9150566957436944203852) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504023779) (lf 7969903248337021779988) (lf 15504023779) (lf 15504023779)) (node (lf 3187075) (lf 999913478834339920) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548875) (lf 126452897726488) (lf 999917870841004094) (lf 548875)) (node (lf 4362346527) (lf 1026906483658915868) (lf 4362346527) (lf 4362346527)) (node (lf 12953518240) (lf 9150621008329054142554) (lf 12953518240) (lf 12953518240)) (node (lf 1892455) (lf 828753600967917590) (lf 1892455) (lf 1892455))) (node (node (lf 614411) (lf 100060390408203) (lf 614411) (lf 614411)) (node (lf 11879637157) (lf 837768491569725492) (lf 11879637157) (lf 11879637157)) (node (lf 58829979639883) (lf 7231916385199915925512) (lf 58829979639883) (lf 58829979639883)) (node (lf 110621361574202983892762670) (lf 891813891624452122) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10805715081) (lf 1117021359777448042) (lf 10805715081) (lf 10805715081)) (node (lf 4228243495) (lf 8486421108292781178934) (lf 4228243495) (lf 4228243495)) (node (lf 5436448841) (lf 7453178237092054122508) (lf 5436448841) (lf 5436448841)) (node (lf 991350) (lf 101166076117028) (lf 991350) (lf 991350))) (node (node (lf 396334361072549908) (lf 1144019866924613656) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 1499191) (lf 9371927879724791709760) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 7231799298206673846292) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211559) (lf 7969930282029413957674) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335443) (lf 85766739034123) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 810742495758942252) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 9150639029324633423974) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 936849887629803542) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112710479093893) (lf 1116994971498381370) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450121) (lf 8043699249423435006004) (lf 1450121) (lf 1450121)) (node (lf 1679437) (lf 936823494652968968) (lf 1679437) (lf 1679437)) (node (lf 9372026984762366017710) (lf 828753601639006240) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12013707411) (lf 1144000075715018776) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 8855491097756464660534) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 745555) (lf 7453223273088327909388) (lf 745555) (lf 745555)) (node (lf 140204243271902) (lf 7969930278730879074340) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 6862900449933387776138) (lf 1035947767908483096) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115288719541) (lf 1053954470104891464) (lf 106115288719541) (lf 106115288719541)) (node (lf 6376087631) (lf 7305631310497920057364) (lf 6376087631) (lf 6376087631)) (node (lf 3244351) (lf 7674737344151785357360) (lf 3244351) (lf 3244351)))) (node (node (node (lf 10000343173) (lf 1144000075715018763) (lf 10000343173) (lf 10000343173)) (node (lf 55528894275619) (lf 981879282807144492) (lf 55528894275619) (lf 55528894275619)) (node (lf 125358017388738) (lf 828743704423596040) (lf 125358017388738) (lf 125358017388738)) (node (lf 1925227) (lf 7969930271034297679894) (lf 1925227) (lf 1925227))) (node (node (lf 647215) (lf 125351037042699) (lf 647215) (lf 647215)) (node (lf 129205167022243) (lf 9150620987438333214772) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912724033677) (lf 7969930263337716285448) (lf 114912724033677) (lf 114912724033677)) (node (lf 974947) (lf 972878685319921696) (lf 974947) (lf 974947))) (node (node (lf 3557007381) (lf 1026919677798285336) (lf 3557007381) (lf 3557007381)) (node (lf 16174817457) (lf 1116994970222919738) (lf 16174817457) (lf 16174817457)) (node (lf 14967054535) (lf 7674638245168773726220) (lf 14967054535) (lf 14967054535)) (node (lf 3178765) (lf 1071957877524906022) (lf 3178765) (lf 3178765))) (node (node (lf 88521223397525) (lf 6641602571436743295004) (lf 88521223397525) (lf 88521223397525)) (node (lf 34088820293658) (lf 1080990361923141704) (lf 34088820293658) (lf 34088820293658)) (node (lf 6308954192) (lf 909828289731313684) (lf 6308954192) (lf 6308954192)) (node (lf 3244369) (lf 999906881764573252) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1237127) (lf 1144008871808172043) (lf 1237127) (lf 1237127)) (node (lf 125906229502117) (lf 9150566939844758159404) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503843527) (lf 7674566185375712411656) (lf 15503843527) (lf 15503843527)) (node (lf 1957999) (lf 6494001596149522546714) (lf 1957999) (lf 1957999))) (node (node (lf 7600842271574581133446) (lf 1026940568519524363) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390292621) (lf 8043645207327418089526) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448519) (lf 8781316788803793485836) (lf 14027448519) (lf 14027448519)) (node (lf 8121147495) (lf 7674755349754201849888) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256632912558071889926) (lf 1144014369366392856) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12282388627) (lf 1035933474257174592) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568620961942) (lf 7305793435686459179020) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3277079) (lf 7969930279830390702118) (lf 3277079) (lf 3277079))) (node (node (lf 2080595991) (lf 8043600157037493141532) (lf 2080595991) (lf 2080595991)) (node (lf 69823350956079) (lf 8855464088253328293964) (lf 69823350956079) (lf 69823350956079)) (node (lf 15772475619) (lf 8781623037976501747732) (lf 15772475619) (lf 15772475619)) (node (lf 112159246352395) (lf 1071978769453793374) (lf 112159246352395) (lf 112159246352395))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347495104519) (lf 7969930296323065118788) (lf 77978150488493595035746308)) (node (lf 4362346521) (lf 1116978477548503068) (lf 4362346521) (lf 4362346521)) (node (lf 4765294659) (lf 9150666044325327929434) (lf 4765294659) (lf 4765294659)) (node (lf 531485236082262054) (lf 6494019608349008805910) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 1663115) (lf 981884783653765174) (lf 1663115) (lf 1663115)) (node (lf 1450151) (lf 8412580087702768582708) (lf 1450151) (lf 1450151)) (node (lf 99740291233317385788735498) (lf 7969786148149640167432) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203907735783) (lf 7305793443383040573466) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14027071633) (lf 1144050653250650119) (lf 14027071633) (lf 14027071633)) (node (lf 11879702695) (lf 8412697182392592056374) (lf 11879702695) (lf 11879702695)) (node (lf 7583965257) (lf 8781343810401557757964) (lf 7583965257) (lf 7583965257)) (node (lf 16711884985) (lf 936849888569327652) (lf 16711884985) (lf 16711884985))) (node (node (lf 50031738724379) (lf 126450682888216) (lf 50031738724379) (lf 50031738724379)) (node (lf 531458844581576742) (lf 9371972915721065496640) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 50033282596890) (lf 6051225691885624573972) (lf 50033282596890) (lf 50033282596890)) (node (lf 3326247) (lf 909828291610361904) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1089541) (lf 981870486713761803) (lf 1089541) (lf 1089541)) (node (lf 11208532131) (lf 819749695013699628) (lf 11208532131) (lf 11208532131)) (node (lf 5167947843) (lf 9372026982006338224234) (lf 5167947843) (lf 5167947843)) (node (lf 9076870067985174806694) (lf 909809593067487254) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7526974222789667537028) (lf 105557948629003) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 25841543503907) (lf 9150503893848021368884) (lf 25841543503907) (lf 25841543503907)) (node (lf 44535388872717) (lf 7674728314962298044424) (lf 44535388872717) (lf 44535388872717)) (node (lf 9372022478413690945710) (lf 7453250305681208459296) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14161207443) (lf 94562832187416) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783085) (lf 9372062982216054931510) (lf 106114751783085) (lf 106114751783085)) (node (lf 1794259) (lf 7305658327697637818380) (lf 1794259) (lf 1794259)) (node (lf 3227907) (lf 828759099599880230) (lf 3227907) (lf 3227907))) (node (node (lf 8043618172539877081226) (lf 1144034160575987736) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 136902151184567) (lf 1026940568519524424) (lf 136902151184567) (lf 136902151184567)) (node (lf 8523603999) (lf 7453223277486374420500) (lf 8523603999) (lf 8523603999)) (node (lf 3195205) (lf 7969930285327948841008) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074117765) (lf 819749699509993516) (lf 11074117765) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 1116987273641525292) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125358017388676) (lf 828744803935240200) (lf 125358017388676) (lf 125358017388676)) (node (lf 60480320978986) (lf 6272613645666841002010) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1302673) (lf 136347495497735) (lf 1302673) (lf 1302673)) (node (lf 8633913990596238000266) (lf 9371999930721760002100) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1695823) (lf 6051198665889813790732) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 891800691847708704) (lf 811059) (lf 811059))) (node (node (lf 99516339626117) (lf 1116991671687872536) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466419) (lf 8855419042361449857082) (lf 1466419) (lf 1466419)) (node (lf 16577667223) (lf 882806691430170636) (lf 16577667223) (lf 16577667223)) (node (lf 3293453) (lf 972868784883220518) (lf 3293453) (lf 3293453))) (node (node (lf 10537361557) (lf 6715425576528734748700) (lf 10537361557) (lf 10537361557)) (node (lf 102816283967642) (lf 1117021358502264904) (lf 102816283967642) (lf 102816283967642)) (node (lf 1859683) (lf 1071957876316946452) (lf 1859683) (lf 1859683)) (node (lf 3277151) (lf 972886383511928902) (lf 3277151) (lf 3277151)))) (node (node (node (lf 40133852274697) (lf 918833289358835764) (lf 40133852274697) (lf 40133852274697)) (node (lf 1368103) (lf 9150611975841031946284) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 8781388844198808289288) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856897103) (lf 828755800259641370) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 3288473613) (lf 1053962168901124186) (lf 3288473613) (lf 3288473613)) (node (lf 96768634470564) (lf 9150449851752004452406) (lf 96768634470564) (lf 96768634470564)) (node (lf 14966972619) (lf 7305586270103599759372) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 8781587015776552484896) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282224791) (lf 1026922976333217816) (lf 12282224791) (lf 12282224791)) (node (lf 1482805) (lf 1144019866924679232) (lf 1482805) (lf 1482805)) (node (lf 991321) (lf 7674737324360576057356) (lf 991321) (lf 991321)) (node (lf 3195163) (lf 882806693443436586) (lf 3195163) (lf 3195163))) (node (node (lf 6375596055) (lf 837755297430192156) (lf 6375596055) (lf 6375596055)) (node (lf 96111964126363120197550110) (lf 8855491109851092566092) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15772442787) (lf 6493947550754970746902) (lf 15772442787) (lf 15772442787)) (node (lf 94567328481304) (lf 972885277557686334) (lf 94567328481304) (lf 94567328481304))))) (node (node (node (node (lf 1335429) (lf 139647305891864) (lf 8781560015069509140550) (lf 1335429)) (node (lf 106113677893777) (lf 8486484144393913319452) (lf 106113677893777) (lf 106113677893777)) (node (lf 13356277955) (lf 9150621013826612281444) (lf 13356277955) (lf 13356277955)) (node (lf 16577847527) (lf 7453277321781414592534) (lf 16577847527) (lf 16577847527))) (node (node (lf 80999653353768227677749252) (lf 1144014369366392843) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416589989) (lf 918833285130944564) (lf 12416589989) (lf 12416589989)) (node (lf 129207314784459) (lf 909828288926007304) (lf 129207314784459) (lf 129207314784459)) (node (lf 140203773485287) (lf 8191264180520473935898) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1543675923) (lf 837755296490422296) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 9150566945342316298294) (lf 16040452263) (lf 16040452263)) (node (lf 132505178579089) (lf 720652910354235404) (lf 132505178579089) (lf 132505178579089)) (node (lf 69826908110942) (lf 909817289648881700) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 85232590831888008332066826) (lf 139646433034264) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 101717107859607) (lf 9371981922920320254016) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245001371) (lf 693635710636474388) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260715) (lf 1071957878195994672) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630585349) (lf 1026906486276390940) (lf 4630585349) (lf 4630585349)) (node (lf 11476983971) (lf 9150422824656682041388) (lf 11476983971) (lf 11476983971)) (node (lf 55530505183301) (lf 5682227753418909384712) (lf 55530505183301) (lf 55530505183301)) (node (lf 16712081639) (lf 7453376400973216923670) (lf 16712081639) (lf 16712081639))) (node (node (lf 139275) (lf 1080969471201902603) (lf 139275) (lf 139275)) (node (lf 90068884478223274941366282) (lf 8634058110177997701172) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 43985633050636) (lf 7674737322161552801800) (lf 43985633050636) (lf 43985633050636)) (node (lf 7584202800) (lf 7305703374689027883040) (lf 7584202800) (lf 7584202800))) (node (node (lf 1220629) (lf 1053936877918584856) (lf 1220629) (lf 1220629)) (node (lf 132504104607919) (lf 8486367067296275890234) (lf 132504104607919) (lf 132504104607919)) (node (lf 5973254165) (lf 765688906628022284) (lf 5973254165) (lf 5973254165)) (node (lf 3318163) (lf 8781442903887011250214) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 1117018059967332376) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622837) (lf 1117012562409111624) (lf 16711622837) (lf 16711622837)) (node (lf 14967070879) (lf 7969741118750436147220) (lf 14967070879) (lf 14967070879)) (node (lf 3260743) (lf 111063023042622) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221798021) (lf 94562832187399) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565667) (lf 8633995055385167888428) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630151028807) (lf 5903651732698609958920) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411962059) (lf 7305631313796454940698) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433739) (lf 139647037456456) (lf 1433739) (lf 1433739)) (node (lf 26941055131661) (lf 837769591081353270) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 828743704692031500) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 999887084515213344) (lf 2023635) (lf 2023635))) (node (node (lf 98966046916740) (lf 100060390408216) (lf 98966046916740) (lf 98966046916740)) (node (lf 3557187603) (lf 9371972912422530613306) (lf 3557187603) (lf 3557187603)) (node (lf 16577716423) (lf 972878683977744396) (lf 16577716423) (lf 16577716423)) (node (lf 3244303) (lf 8781532975879558823974) (lf 3244303) (lf 3244303))) (node (node (lf 10805813389) (lf 8486313007608072929308) (lf 10805813389) (lf 10805813389)) (node (lf 102816283967642) (lf 1144050653250650184) (lf 102816283967642) (lf 102816283967642)) (node (lf 7181492323) (lf 7969876226739257507860) (lf 7181492323) (lf 7181492323)) (node (lf 3285391) (lf 972888582535184458) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205143286557491204) (lf 1116991671687872523) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10847144907794593103878) (lf 9371999926323713490988) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852101) (lf 7453232278088559411208) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076833839) (lf 828759098794573850) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5435957257) (lf 1117012563415990362) (lf 5435957257) (lf 5435957257)) (node (lf 1433647) (lf 1026920777310076982) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 6051225687487578062860) (lf 16040845519) (lf 16040845519)) (node (lf 16712130743) (lf 7453232293481722200100) (lf 16712130743) (lf 16712130743))) (node (node (lf 48929945346069) (lf 1116994970222805016) (lf 48929945346069) (lf 48929945346069)) (node (lf 3557064724) (lf 8855355995265201438784) (lf 3557064724) (lf 3557064724)) (node (lf 8120901657) (lf 7969903243938975268876) (lf 8120901657) (lf 8120901657)) (node (lf 3178785) (lf 909820588183765034) (lf 3178785) (lf 3178785))) (node (node (lf 14966595743) (lf 864776895194464284) (lf 14966595743) (lf 14966595743)) (node (lf 1581121) (lf 9372026965513663807564) (lf 1581121) (lf 1581121)) (node (lf 6778798116) (lf 828750302432985110) (lf 6778798116) (lf 6778798116)) (node (lf 102258473893899) (lf 936857579513495614) (lf 102258473893899) (lf 102258473893899)))))))
set_option maxRecDepth 524288 in
private def p35452 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x410604a9040a3cb014c82450bf81a21aec85f51e38b1e1b6a8f0c06904fd477e08284dd01a14776379871ea3b70a9417b51d98ec203428ebc1b9033945c60349170a3ab046427780eea3a704644fac4f101dd27a64f483ed13e94746117827ca39f0cec077433d867a03ba8e6c2ad081d472e23d91c98d76146a8e3c401043547160469124a38705f403c51c18f721d0a8dfc1b9044146f616d832ca3771d0c04051b9800a01e287bd0f701a146de18490c4a36b1eec3e3c7e90f8d46ce04a831501dd12a604b84a8a3630194068875b0fce1d0c03e8005218d0d2e1a580eea35f045411147bd81a21d6c3af87e70fca1d0c3de807b000e118a8d5c0d10eb61d7c3f387e50e861ef48d58462895b025c25651ad80e20c5c07751a783e2022c8d351ab800e01f28d4c39321a5469e0928393224946961618011033946668cc84aca34700e405151a1872a1b6a8cfd1290f39466e26c80650836466a8cec065233711ec23247cd8f9a146a8ccc02701dd1d963b280d0a32f1e743f291958eda463a8c9c71d0b754646068875b0fce1d0c03e518f80ca06040b6517f81ae03748bf518d87961b6a8c5c75b01a142fe85f8332a18f431c13f51898f2a1f643b88172a29f453c3ca5187883e11428bdc06522f546161e483f6a1af435c3ce5183a2521e9a8c0c7430fce1da40b6517f899e02da8bec065010145ee01e8078a2f3060407d830321a545de03290eaa2eb100419950d380ca440c3ec879504fa004400290d2a20701943a58771220543de87b8280a2e701940c081708f631f7c3d85171824a07bc04683c9072606748ae916fa1f21de286ec01701a2437439a516d8fb21e828b5c0ed0a5145a60f8808b22d11f0e3da87c2a2d30fdc0ce91678f6645963ec877ca21f443c06851638eba034286fc3c901a2437c0ce512ba256086a8b0c06501e6027c03d915fa2521d4a8aec12502d50af604682bca2b70f9c20151598fbe1e7a8abc7d30f6a1d628aac2bf22a7027c8a8c7a1229f1f643ab514d8122042c179911ca29714bc2bf85428ec71d8c068514982f60dea8a3c35b06f542063cc90810659446611a91192189451614783a4a2870d841fa83cea2830424878513f8a5e1b6a89ec4f301dd44ee27f85c4a273041c39f50b981ae037485c513786b60de289ac0d121ba1e6a899c7e70f3144c60c08078a25f034487b90c4a25b1f943c8512b8f0644a63f28746a24301a4890512580ce4492893c11704514496068875f0e731ce43b68172a247013c8305121807601e23a8c7e90ea14306860832ea23f043488ec0570169446e0468069046a441c88cc2bf222f1e3c88ac7e90f3543de87b8790a22701a4883511181a20284887c75b0fce1d3a879c0f705c60cba39fc091009a02d2399c78d0f2a1ccc39f87430f8243ca886c75f01a143ce879807ca2171f943de51098f2a1f643e05107846a09fa882c41b08d5440e03c800302d5440604f832d21ff1d4487ec7e90f4943ee04b84ed01dd43d687a80d0a1f31f943b650f78fca1d7a87ac76120ee05aa3d5c73f0f5543ce0038464a1e302440ed90b8a1df1f9c3b450db80ce436a876c067007a03ec0c090eb80f242f606890bd0e8543a63ef877aa19f433c3c650e783de05aa872c7e70f19438e3f487768f731f9c3dc50e181a21d7c39c87bd08c5437e3bb90dd8fd21d720d9c0930365436e09290d981a21d7c86bc7390eda05b286ac12b02f11dbe3b787df0f25434e0b5807921a31da4867c7e70e8543363f48766a0e3025c83850cb8e7e1e52864c5db0ca9431e3ca80d10e7e1d8a862c23504f9430e19690c181a242fe3d190bd8fce1d6a85dc2a3082542e602a80b4a16f1bcc39050b584d642220dbc093036d42ce376870e84871a5c39442418482090c37450b18a2e173a857c6ef0e1942b60cb81c6a1570d8c1c450a98dfe0edc38c50a7847600d2852c52f0b25428e37a8722a143085c202509f842a101284ec3c10e31426e37c872886a70f6c1ee837105a50cfe1a9833f01dd426601780310bf1425e123831d05a514ae18d82d28a43148406d852aa12b1bd41f68396a127007401884509ae735cc1718faaa12315842ac813ca11f1034112508d870604bc0ac456f884e15ba845c09709ea109c256508987760e1a843c12b02b1421630d86e8a1070cbc3c690818fce1e8a83fc0d701b61714381856ca0fb036c0758222a0e741cc2b6507b80e61c1c2384085821e021283cc7bf20ef1f7c3b7462588e2186c31286e8a0eb0d941c3507383fe1c0c2e2423d81c2039c01a423b847608f4374507189ee12b2837c7170b0d41b60368117010941ae087906983fa0882833c6dd0dc615aa832c5b10ba5418e08781fd04454186087905f80da0212115c12b02b5089611580d70449417637c8718a0b713c4294505981d2089a82bc3190d6915be04b84f5094915a62b786df0ad14156278852901ae1712829c1ff0445411e04b8421208d4146277904f80e6107c238504d89de14a2825c1ff09e21712824c06d02260212823c4c109da1292822c5390a761b9c1c3826184e6098401a47118de216143885043891a1642820c31d05a940fe11f82d08cb3123432c503d891a165a81dc633205d40e609d81b0a06f1bc438850358e221b4c1bc503386521b0a818c36107c60f32817c23f06360a32816c32905c9) (ReplayFast.packedGroup 6 0x3a42284c235011a0c141e482c30f3a1f943c88069060a43141588ae687af07c4034839322b90cc61588f4681030cc41eb8f551f4a3a547bf8cad1c6e0c0c045823501fa02040c0817d1db237640848ae0810304940f780fd046a022c1818069222e376404085090ebe3b62284c10921e20b6c3bd4081a22e376402a81ef01fa08d4045830300d2076c76c876922f601e404085091e3e00fc08680a91fe6401423d8ffd083e182c2294769824a07bc3a187e70ed2463a284c0fd0102446415f879b0fd21d743d280d1065e135c28486b90a52401288cc0fd00f200fc7f9808101220b6c05c84cf200a172c23d848520123ff42a79006a22f04940f780fd00d24604890475f8ebe446c15f860f0f3a1e6c3f287e90e8e1d743d2807901020344197803f08be45923afc18101fa0c0c034809105b60b7478f8057016a043480285cb201246543f2875f01a2136c7fe854f02da401c3b484850fce46ea86bc03102c12b860ed90f105b60afc3cd87e90f4a4614196477ba1ae0afa396c08b222d0f5e19883d71e763cd463f8e731c2602341e481f1024a10d4573872d034606743bd8eb3232e023418282c304620a9c77f477b8372023418281090eda1dec8298f6a8ef71e6c3f487ad0eba47da3b6c08d01220b0c160823105b6447477f472d81fa01941e4808d060a1de43bd87e50fbe1d1c3cf82c30582001416d872d22623aca396c0652282470c6de4435824a07c407e8065079202341828435034606740dc86df1ed61cb40c08eb30212414a396c1f101fa01941e4830522ba1da43f3874300ca023488187d90f4246e416146dfa24a05cc2dc87710f660ff221ac065011a1de43bd87e50fbe1db43cf915d058206040be82db1d6645046de43d7866201a418783d715ce0e4c6fe8e1f18b6386c04581f101fa0f2411a82c30f3a1e6c3d087e50fd21f643c487910eba1e943d6877d04fe034430784d7086a162436f8e4b0e5a380c200917507f21ae433d871b1c9a1ad407485c48e5b07c408481ff0e5a0ffc1108739811606e40ed819d02423642396c1ff061e0fe438d85c48dbf03f406884d723be13ac7238e4d021a141e3628528886b022c0d181a1023a000c09081b91b2201540ac8377070a382416e825487af0c3c03483d718ca3a0c73c8dfd01fa023411a81f522f243148698e610f2205f43f28da50f3a450416d82be87af0c3c034808b23ea07c41878f731c36322c8bc80fd1d6e434c0848f79030a05f47c58dc103b6414c1eb91f904490f5e57083d70dbe1cac58d86dd0cd90cc621a872d0b121ce488c8f3b1e6a31fc7398d39060a02341e4806501fa07c401c82df05821e6c3d087e90fb21d743d287ad0eae03448d1809f037206f475991f71ed6461418283f906621c6c283904b1ed147de07e8065060a03442dc83f9230b0ffc1125119872647dc6fe4739886a446421a872d011607c48c28f3b1e6a31fc7098d39060a0f24032812505be1ce4160518583e2022c034830f230a3dcc70f83c9046a04948fec2c30e731ce43ce5185861e01a4045918523eb0f2411a82c30f3a1f943c890c4a30b0c3c0f88e1b191645e407e8eb721a606140be8f8b1b8247e48fa81ff230a08a28fad1f51f1947ee08b8528a3eb03f48fa51f987fe47e48fe8f8ca3f30494187806903e247fc18785b9234d47d618785af234d10d67aa8fa51d2a3dfc6568e371ace01a4181808b046a03f40f7812500720b7c15f911b0f3a1e6c3d0860f0fca1fa43ec87370e8e1d743d28757002e01f4068832f014610d422d91658a163fcc7fe905120091cb68fd872d223339cc7418d0f1cf201a4187808905be4462396d1fb22ca022c0f891f903e2022c187872d1ee6387c1e48235024a445e0d18795a2b20b0a396c30f03e21cb41ff879501fa47d488b917921a63adc0c2817d1f1637048fe8ae0a3ff0fec39c87aea3fb0c3c0ee9053230b045c7c4854f234e136c7c35167861e171426b91a695c30f7456e8ae10776451c5444add8a6e168a3cac1f10116322c62d83c9230a04948b381a28e5b0c3c0f8872d0f2a2b7407e91f5222e45e48698eb702fa37040ee822495bb322c1e483dd15b91e56187806903e2022c2009117024a1e546458d411d6e03f401c81ff044a08a40dc8117033e3e243bc87770eea1f943f487e70e8e1d743a7807d01a2140c0504795861e01a40f8808b07921e5288bc30f00d2022c70d8cf90792431416f911705811cb61eb86df16362bbc3968b1d06520be451c472d8d261cb28fdd1fb1ce60e4c6fe51fb811607c48fb91f99e763cd47098d39060a0f2409282df03460b048acd1590ef547de0f8808b00d20c3c1c98e1f18b6386c67c80fd079208d401c82df05861e743cd87a10fca1fa43ec87470eba1e943ab807900fa0344197832d013e028c10884d70d72142c2578e031c8e045c29251659d223efc57391651e8d1ece3ec87b2a3eb0c3c03481f1230a2bd48625165861e01a40f8808b1ef238b41e481250f2b43140d191650f292bd63c887e50f5d1b7e2d186df0e550f5e1eb866d07ba1b8c2d18ae115de0f9c5904ae7a3e63d1a1ebcb1b16662bd42d183e70dce0f5c57351f3872638b23e5c7b50f9547c63f38774a3df022407b82e30086027a8f6c11f02f605aa8f5c0930406474a8f4c07103fa0e7c0bc51e783fa03ba89ad1350585)) (q (ReplayFast.packedGroup 6 0x7c4018811d0f2a45fc07e80d1220e135c3078de1037e00ec00b846108e235d26f0c60f09ae339c01c801708c211c46f0517f98a206fc62350d5811a34e46de82df024206fc160915903393ed60fe876180de43521f0c08501020f847418c931e763dcc04581f107920194187823505861e6c3d087e90fb21d743be8f970ec23b0407d80d10ece3714095808b00de05e41028ee51f6a06e42d781a08ecf022c09081bb03391d8603781fd02f204748dc43e1810a02041f08e791e6a322c04581f100d21d9c75b8401223e1d846e04f6b8bea00d23b0c12b00aa1004182806f02f2035c3b0818d1ef23e2c7b5803d1e063e0e1c2815e8ec308147c680eb01ae100407e83050ec2086c2e585c903723e247c5917f1ed600fc7c1476181fa0c143c187850fca1f7c3a387610f5201e48ef9175007e3e2435c8f83099e149288fc0fd030e06ec89591208ecf07f40848f35230a46540fe806f02f204ac6e0803b0372047400e810900d207c404583051ed63e2c0c587669ed703f404885550aa23e1c7c684e701a2430c3ad82db0fce02e43a1807d08f611dc7c484cf1f051d9e01d80fd03e2022c18291210e861d143f387e90e621dd43c68767033a067c0a983c70a5e09fc117913684ff01a400b827d04fe17848d043e1810a02048c483e08eef16d438f43e180de1ddc1f08c651cc21e646d2812b02f23a4409581e11dcb01540ac90b9070a0bda3ccc40103d603f411a8069011a0c14048818722421d0c3a387e70fca1d6c3cc87830f4e034415f821b22ea0b6c16e850d037239b488f8e9a87c308d4034808d060a01bc0f883c905861e743cd87a10fca1fa43ec87470f221d743d287ad0efa19dc1f0812b02f208147b580fd01a2441c30791bd08023bcc8ef84e71dde3bac2aa90511de23b948e1c03f090601f28dec60f01d603a40f8830507f20cb4199871b0d0a0b6c35c90b90d6a06e481485b903413dae102812b00aa07c41828c6d1996040420080d107f216e40d08deb8372056a33bc305011a08d41e482c30f361fa43ae879d0fca1e443a3873703e201a40908795037631b407e803b01a2441c00b807d09ae183c20a845d08e23baa1f0c305011a08d41e482c30f361fa43d687a50eba1e743f2879103e201a40378c511b6203f420080d1220e45d41fc84d70c1e1ae433b871b1bd61ad406c80e907c205e23bbc08d060a01bc63f8e731d6603f40f883c908021e046de812b02f2035c1028f6b237a1fa43bb879b05861db400891d6a37b01943ae87ad01a216d41fc4781830e06ec3c0821aa313021404091bd231146fe07e9120a37b08d40fe830500de05e4018811d025646e46328da501fa00ec1f991bd1d210fce11a8069011a07e474f85610aa23a6474e847d00fa1d0c3f3878d0f3243141f982c2a37b319401d80fd046a0234182806f23760afc16e82a71cd946ee11a8069011a1e743cd87e50fd21cdc3a387910eba005c03e910701a2117430784d708e23a628dcc1090f2a46960dc8222a31302140408c7f1ce607f4084806f02f204ac6de9189232f07f48cac3ff0451462601d811d079207c407e8065021202341829185037206743bc87770fca1fa43a3875d0f4a01f4068833309ae1ae428585291ed14616084822287c3047400e83c9011a0c1404882c30f2a1e6c0dc87e9016a1e948de4085810a0f828c0c06f03fa05e28b2c08b023a04ac0ce81bf1b890f861588f96810b020404283e10e7d445e1528f028e7f0ac47bc43e1860a023411a83e10e7e445c6878e6105be457615f879b0fd21e945165117846a0c1488b8d5b1d96454e07b82df037a4462840d08105be356a898c11d02561e5488ed11d037a06ec673511d9a4a06fc6d85117846a445c16f82dd054a34ba88bc305011a0f24161879b0fd21e943ce87e50f1228b469280f7223206fc88b804f1b61446604683c905861e843ec87570f2a000c04f4a2d860a28b288bc1b91a4a06fc6d8812b02b20ddc1c28eab0086095239fd117046a0234034830503e20f24161879b0f421fa43ec875d0efa1cfc3ca81a1023a0ac4182806f1d9604040bc80d1040a16bc7f0473f820e06e439f82db056242063cd87e90f4a0c147658a2d8202100419643e1846a0234182806f021e07f40bc811d026a04ac1f09081145a343c6d280f705be010415f879b0f421fa43ec87a50eae0cb404f83ff237d28b611a808d060a0f243ca82c303721e6c83587e90f4a28b46ad81bf1b9d28b61ff82a507760bd451682df05ba34ba516c32d126a28b407b814719cd420603781fd02f2047411a8305210206e43ca911785623a423cac08d03e20f243ca819ca103043c835873f23b61032042cf351ce60214759840102020f2418290811e8d1e0604687850f021f7c3f4879f0eee4692840c08d054a3bfc11882dd21020b0a87ed0fd0f35021603781fd02f200740424509a2a60b02042c06f01090206040850915c143c678f82a51f7d2b861588fbe8a1314247418f3b1ee6387c04581f107920494034830f046a0e4c8fe477b9e060a947bc4769860a3cd47398e131a7202340f883c9024a0b7c16087a10fb21df40ce81bd037e3acc8918dbc8a130c1419885091cf2386c0f883931ef20494034918900d20a948e88f028a130c142848dfd072608d40468069218a1e443f2879d057e0b743afce6d054a) (q (ReplayFast.packedGroup 6 0x8d4046830300d20e3c1f98cad1d2a03f43d0878f219644b488a874b057e0b6c8a08dd9024200ec8df873500fa05f40c58e37200e0f8488681f30aa240221f0c45b07c10fce1c787a503fa08d4046830300d21e843c790cb21ca44b488a874b0f460b0c15f83c905b631948a080fd1b4a00ec03e8ae107e64432570c10915c246541994ae189ae1ae428585291d351e9611a83030f421e3c865911505860afc1e482db18ca37f48a080fd03ea440c0be8da48f0304843ca4331858200dc1c783310edb3e947418f730ebf0c2c1e482350e7f0b0c1d5c79d225a09f21d1c3a30dc20eaa198c3310e7d10d6884846486630b041818037071e08d43d0878f222a0b0c15f82dd15c20f243af42c1806e0e3c7398f551e6a3cec1e4830b03e20cc469c82df01ee0b043ce879f222a45b489490f90f621e943ab8de107fe10047598f47086a31fc01c87e3013e06e43b48e1303fa088408b8f69065e144403e4769824a05ca21acd3901ee3cd416f8e730ed20a948358eff037208c486b43319ce63d540f88f3506160f2479d8037071e02441988c7f01fa10d4709806f0eda3acc20083f70f021eb46de911500aa04ac161822d002208c401a91691dfe06e486a83851e8d1db673984351c2607f40f883c90eda439c0ed8dbca1cf39cc1e481f1086a384c0fe90e70edb042418582210eda0ffc3cf87b107ed439e7398121021210d4709830b079206e48cb91688dbf07e436f478183ce1e0286bc30b2231435601090d6a18f022488050c580d2431a84bc06921ed18960398624a11f04148e5473380d61cca846c1e921d91e561858794a1030c148ba503f89d6464a81dc30f234d40e62719104a05f02248b04f978b52423a785c1e923d93b0603991d48fd307a48c747e783d245e23f2c4db23391f8e04491a28fc30c2488d407d80ca01f203cc06500f101fe032807e80f7019403d419d8116067213ec06904f9028e04480a2814b022405242bf811a0afa0cfc08b033d068e04581a288cf01ac233446580d6119204fc089013d124e047849288c701ac231446b80d611aa234c06b08d1068604581a0850701a4141428180d20a020b9c06702e505b6033816c82df019c0b7417180ce05c20b5c06702d512460478490892b023c24a40a1811202823efc51309710b0e04682c2892f023c24b42c1811a0b0239bc7e50e6d1e263f287888fbb1f9c8c547318fce1cc23edc7e70fb91f163f387c48f6b1ed43f147d98f6a1f6a3e9c7b50fa51f5e3ec87e08f171f643c547b78fbe1f5a3c2c7df0f091cd63f487348f0f1fa43db47418fd21e1a00bc741002d1cf639e80168e771cec00b47378e6e005a39ac735002d1cc6398801687d703ec03283ea9bc30f240f8830b07ed324e03281e701fa061c01d81bb07d51e8603491b68f37049403390e68f230e143c6c05b02b11d9e0f387668eeb025484b452b812a14aa3aec05b21191d6e089904c894b025c25240bd812202f205cc09101711d1e038903a894f025c25344ab812e12aa146c07105190b6604a82d885a3025416842d3812a0b4a16ac09505a919de04a903e85af025416b447180e611c20bcc06f02f102de04880b6816b024405a40bb812202ea13fc093207106c604981b0835f024c0d741b5812606d2068c05320c10206038902e806f020401b8f551f4a09fc76c8e9503ce3dfc0458ae1195a05046ec812b020201bc0bc82052012034416e8f1f0a123efa068c235060601a415f911b0f3a1e6c30787e50fd21d1c3ae80d123be139c8028ffd20a215547f991c3200d050608081e7046a022c18180690242061c0dd803b22421d0c3f387310eea1e3400b81410ecd0f862aa8ffc84ff3dfc11a8e9501163e941818fb51bb209fc6b380f705be01040df915484ff07f40ef91848283067c88390c50bc214d41e580858dee1b6a01bc081010a0f8401b8e8319263cec7b98d4d011607c418783c9046a03cc16187a10fb21df48b28f9723023b040de87672232371417085091e1500de1828141006e39cc6878e791cc2022416f823522b900de182808b03e209fc01b8c8b1a823adc07e8039080206f488f91011b820b8c7818f790a130e1402d812b02bd0fae8958078806f01a40f8808b060a01bc1e482350cee44c416181790f3a1e6c3d080d701d608143f287e90fb21d1c3ae87a50eae142407e80d121021d6c01b8795000601e41f58790806f03f4034808b037200dc3c8803905be06f403e91a3065e12bc28186b90a4a3bba3c8cd251b0206342738d7f0aaa35d201bc06922f601e401b803902b20e14697475b9b62339c16f8a2c8a130c146369153188d0fae16f911884ff022c1828f3518fe3acc69c83c901fa06f401c82df0a1105060a08e791a823cd46458fb51b8209fc1e3c22f1e060a9c7bc427f81fa01a40f8808b00760484182827f03163e2c2aa85511f0e3e3427380d1218e1d6c3ae87e70fd21d0c39a807d08ba005a13fc1bf01fa01a40f8808b0076048418291210e861f9c39887750f1a005c0ce819f0a6a0f1c13f41419f6a07f4182806f011a37846d28e7318ca343c01d8069046a03f416f82bf0f3a1e6c3d087e50fd21f643a387910f4a1d5c8df90c5065a027c0a083eb02f200c48dd4de19f6a07f4182806f03e20f2486a8179060a02341e4823505861e6c3f4875d0f3a1f943c8873700d2) (ReplayFast.packedGroup 6 0x316a02bc309230a434c1c98fbf024a015c632c29f1e3d316e8a68cf88f5b0b6c17987ad1e3d314635c8688988f3d54777497b8d2619aa3d2d153061208d40468069006e1e94088810b022a04646328cad18da311c8bc8cc7079206f47c182c322b2000c88a874f22c6141405047a5806e1e9463282ab1d211e968a98309046a0234034803712f631448bc8c5b199632b41e48795058604a43cf911521d2458c3d281a099970c243cc82a105563c5262dc099061208d40dc81bd223a31b476c804f07920b0c3ce90f90f120f5c701913105420564755837700860b8412a4c51861208d482c8ccb195a0f240a091710586314462d879d23163ed2665c3090f3243c4184823507921e54161811d0f3a44b466591192301416604c8309046a06e40df9059195a45fc1e482c30f3a1e7c87c87b107ae45848348c5aa0b34654184823507920b0c3ce879f225a1ec4665906b081245846e74ccb85562b9c3d0497ba2a60c2411a808d00d200dc4bd905922f2464c6568c47079245c404882c318b61e7c88a806f21d2458c0d084d70b5e332c102856101de32f418c84e91999464e1578036a0b325ec8a98309046a00dc82c8cad188e0f243ca91710586048462d879f18a207f43d881db22c2088282cc97b22a60c2411a90591ace0f243ca91710586047467c879d2302462e8969118a0b325ec8a98037055641648c9918aa0b300dc155897b22a641648c9c1db1f7e08d43ca81211b9d25ee01b9153061208d40468069037225ec8c99179055e32b46238c6d079202440dd82c318a21e7488a805521f2458c05b83d709ae316c03780ef040a332c26e84d1198d46561558fbea32725ec0dc9153061208d40468069231632b462383c903e20244161879d222a43e48b183d709ae316c8c7c06f23cd462e8a98309046a0234034803700da462c6b383c903e20b0c3ce911521f2458c1eb84d719f207f407783dd1001462e184823522720b6c15f879d21f20d0483582ab1f7e0f5c716518583e207bc71b497b837200dc18c9059230a32b41e483dd0cd625ea8c2d185223a4626027905ea30b06e48c2517983e2079c76c5059806e45e482c5185866a44e28bcc3370812356c89c8c9ea2eb12bc050516f8bb218028b4c0f3007201e28b2c0ed0a4545861ff84091bc20e3c7da8ae6a2bb45643a18079000600143ca515987920c2c8f8913322aa00441615155879207c40ce51539e8e45461568036a257056c0b1812f070d448635a86b30bde19b288fc41708c5446e02f8450a2330e3c3d0511788b61152883c5e90cd944160838f3a8f330b843cc5103896e0282880c16d20ee1cea87bc4ef0a45015e02b917aa1db0d6c1e650e7821a078426880b6a1af0d841e747cd8fba1f32863c15504b600d27d2c16d22de067a7c6c7d70d153e1e0dc82249f0706748ac82c29ee70f140ce4f6989fa413a160c0fd090a0b027aac4db1dd53cee026905e9dff105c2324ee58e061c9a75bc1ef024a05b2759d07702d939ce0178135071209d2709c60b08a936f689480789a73043426780b89927182c645c41f08a931fe03c8ae18e8643bc3f447ad846200f415f919f00f11e962d785908f33010c118809f22a20afa3bdd0f902d91426868807888b7109421186e885831aec26f851a80af1d0c877816c806f00dc16080571d063dcc7d2823506160cc61e4838f0e7d05060df878080af015c1608037066205047bf8f791a823adc2008e79037a0f1c781838f08b6322c3f38c931c3614246e0445b9a823adc2008e79037a445c1e3c303075703dc02182e3218d0cc601b82c1028239e402b8d4107563dfc1c783c719163de401c80f703e2022c181806908b61e3c86587510e961d8c03e84d70ef63c0c19880a1095e140c7c48791822e148a3bdc03901ee432c3a5807d21ca1e8c3c787410ea20c0c11782e304ae1f8c197843f0edb144425c445b86060e3c22d43e18a5e10f42a04331837206fc1988dc0878f1dec07b8303008608bc171827d0f1e43943a887a3013e0cb40dc83ff20d50eae7bf83a31c360e3c18181f1024a0f8413e83858f2641dc0b9433182561e420a0c2c1046a0c0c02b8037071e050468782df057e1e7489687a0828308d418183ab05860afc1e482df1acd015e1608037071e1db419882c1006e050473c8f7f1916022c0f883851d6e10046498dc1071e1f9c70d8f7f01fa0c0c0348057031a3e2c7bc85511f1a0f1c22dc27d07c308bc1538f02878f10043c990cb0f621d8c2da83fa80af0e3c3f38e1b1efe100418183c704fa0014117805707d50f1e1c787e71c363dfc20080fd0f26432c3c2874b043645ec02bc1b900ae3c0a1c2c30301fa0e140fe8f7f03e2022c1c783e11b8204841e381fd07c2370401d80fd060601a413e878f21961d2c3b18799031601f439a8f8b08b615547c34799a37e37041f0c1db23090e167bf81f1071e0e8c70d90d302fa37040ed91851dca0dbc38583ac82830b041818331006e0e3c11a83e1070a32b474a8ed90fce05043d08e371bb21e3c88a82bf05ba3c7c02a8fbf02563e0a3aec2c3222a1eb21c2c235011a0c0c034838f0f421e3c3c990cb222a1e143d882c3057e0f2416e8c651cc239b407e879908021f9c0f58da507f637f43b180570372086c0c685b51d3a154474f40578256015c3ae8159070a0fce38583a487c3)))) (q (q (ReplayFast.packedGroup 6 0x359a1e5c125044a06e43ca8d66840f076c63641a1846a36c411281b91e2a36443c08e368283076c1124129a2a60c2411a8069011a015c01b8c5b028204a47308187031a06046d28e9d1bfa154474a8e9f03d6081c74d81a10aaa3a642738763219645b43eb82c30f420fd42ab86df1d42184c34741a18aa23a7c1848069011a155474c84e70ec6432c0d04207830237f40c68e9d0aa2172c74f41a1825644640bc4129806e015c8a98c5b0282068409482ad1f7d04a6094841d0b72081c8bc8309046a01a41e48cc705861e7489683cb0aaa155c36f872d09d6139c80f472da03a13a481446df8d921cac07590570c1e47822dcd179061201a4046872d025605e41c786df031a44bc26b85b9200e40242aa84e71ff916e6184823507920b0c3ce879f225a1ec41418de107fa183c108871b0b721b2482b472da2f20464184823500d237641e48cc70586135c8b687570e5a060472584eb09ce393471f83190d923b04048852519f212bc01c81bd01411cb61e48309046a01a40468e031c123bca0d0c14122f200dc02b915318b604a408c823500d213c439682051bb2331c0d0818d030239242a78e3f09d2393439cc6c90a5117de2fb8f6a8e5b1cb42a883cb855a0f2a36fc309046a1b7c76c472da2f2376439c823506120f24161879f0f62380c09283930e5a0ff42c4871b22cd1ce60c082ad1c590f2e765818d1fbd04a620e8309046a01a4046917902521cfc0b282050e72401480484dd0ec6432c8b683ca8e7308d40348cc70e7206343af855515ce1374273901895cf409426d901c8ebf408c26e90268e7f10740949179046a01a46ec8207198e06840c681811c92391c26d8ae68c5f18a431786e8834308d418483c905861e7487c8e03024a0e4c0b94129846a01a4094812b02f20e3c0d0875f200a3b642e590088dbf0f2439f41a1a2f215442b081a1198e3b640c690068343311c0c6902309b6406a094d179061208d4034808d1bb20f2466381291e3e04940c083930e5a1b7c7794129846a0c246ec83c905861e7c874917900d2331c2d68dcf1bca08443ca81a1025216426f2ceef1c06136c0c28eeb0a9e3bc26ecced9030238da6e7c309046a01a41e48cc705861e7c3d88de10726380c723818d09b63924573c54f1c7d1076156841c8e733bbc26e8ef2883b373c0c38eca828300dc20e803700ae454c62d81410e720ab483481e503fa07fc7df8309046a01a404683c915ce3f846f28e2c8b730c2411a8069079207c466382c30f3a1e7c89690e90f620a0c0d083fd0b721a148144739861208d439c475d83ba088239cc4090eba3efa179c4092282076c02a82f3225505066ec8f5503fa3c8c08a8309046a01a47df83c903e2331c16184d70f3e43a46f490590e7205026f4c2351e5205026ecc40920d208d40f281fd03fe3764090817d1c6e3e1c3ca4dd9861208d4034808d1bb236447558de89bcb04946f25069822a08a282cc1151f0703a41144f559e4638b2794c23506120f24161879f0f6207c41ff83f723e6373c0fe812123713c8e0be8dce9e3f391c26e8e4a8e73024411080ef00de1ce278ac12502fa1e546ec4eab8792382609283931bcb1b7c396475d87921d748b04429885610a43744db183fa08a26bac08d0616331c3b280151ae31f0c2314ccb811a0c2c86f4cc7811a0c2c1e4913480af00dc02b8cad855a3de20cac4d103be02da02bc037083a015c62d80f3006e06541568d5a832b065402b8c5b01f6454c061803718ca08d48a081db05b60afc3ce912d0f420e3c7da8c6d15ce3efa636c409044931961568eca88bb116c228419580ae316c07f80fb22a608d405f80c300d2065476c8db11dde0f24090803b05861e74894912d0e6e105403f911308ba183c1eb8eea832b015c62d80ff017e030c0789153006e06541568dcf024200ec7df823500d20f24161879d225244b439b807f2226105422e860f1fa60f5e2778470832b08d48028de50792048416187950f3a06e487c83d71c8e06547ee4c5b806e0abc1568c9e8f5b1a6c39347a58a5e164202bc05722a23de23ccc22f22f6433c13e45e186c60e1a02bc057006e10761568e9080af1e948a9803700ae042c08a841d1ace3b640de83090f323c7c14f8fbe8a6b00e424084b700f611868af80a0883b45e418482350792178416141418282356a0cac1fd032906661028178832b102411040578f4a454c1848235011a01a401b805702ca10740f884611ace00e403c87430e8a44cc3a882c3057e06540cc82e101421cc478f84af082a10dc88d8ff288c307c48bc8309046a1eb48a08dd9007614d403c441d806e454c3d28057061208d4046806908c2178416183c91ace00e403c87430e8a43943ee87510f42444c26b838f083a37647da8ed9037a02842578505200a1b2c293441da3e210722f0c309011a01a43ce9115225244b48b1807922fa444c26b803f0072117c3078d71209e35d2230c03722a61e9402b84611f7e11840b28c65061208d48bd85358e86439489983cb8f42444c16186f707960e62230c309046a023403483c922ba0b0c0dc879d222a4534894912d22c645ec03c917d2226135c01f845f0c1e3c8c8278f28883b04840df8731033e02842f084610a6a10dc20e41418282373a02bc309046a015c71b83c922ba0b0c0dc879d225245ec03c8e090072) (ReplayFast.packedGroup 6 0x1fe406e80d30b4e088c20743cf879e20a407080d3005a006c44885a9112633fe291845119e7143c21e8fca879f037406980290036024c0dc81970ffa088c0ad821302923652147c3611cee341c6fc82df05c239fc73583cf07260a3c73848c3888617f242bc5770e2521563fc884d869e10323fbc8230fee037406980930446084c72c47f98ff221348fc8857077621543fb836102960dea44dc13f1d3d22163378728910322846d583c9118521361e087111099209e1ac882690e30d641bd47f9878221343fc87118e222212413c14706f51c4638888008ff30f0442692010776209c3fc88710ffa052c8a347f9877637c42048881012202543fc889b053633fc1718cf3072634ca67fce1707263cc244dc091012a3dc41718d3e91331a343eb87628ff30eec89b87110ff1220616d80970122006c04a802b057622641e48d49110234b244cc2bb05b6025c00d80950056341467f888184ea441c89b887a904f209c06e80d30445209e1dd8899104d21161299136904f209c4409146907f025c04a8093107e441c42282bb1bea366c0bd8e56907f209c16d801b0056024c13a883f04a6365c729817b1be522661e0884d077600a400d815911420aec04b8095113619b42f788990e1d230e0488093118636aa44cc6f10dde226244dd1df1135352617082dd1a913416048809305c20b746824d2d9a5a0b7c7834d19907223dc15d88a1812a228468c81bd037e369a68cc8a10122025466d81bb1a313a7e2bb8e9e9eff15e48eb4881910205240a787f891031fcc0a58826909b22bc44e8881109a480c1b08f35829e0dea70dc2bb091a3dfc70d83931e6922061dd881d1102169c4818e698a5e15e4733c14b0a8537c604880290036024c0af81e299ff024404a809319fe399c16f8e689b17024404a82f899e3024404a82fa9187230c1c98d8b1be20704678520387762202900c0dd005205e272ac5ad0b25366630c86e8918702440498e551b32070468048a1812202540498d031cae07046cd4889918622841f3888891870f8c1fa88c2a3ff179c37451f9812a02448fc51fd86c2470a4bdc097012a25ea8fcc34105f147de2ed85fea3a3098c17d4dab8122024c684cdab1a11396e29785b1208536ae8e88dab037e347a684cd091cb5367604880931cb2341c0e08d9ca3eb0d840cb83cea3e716c42c951ed807201ec8af87e2a3cf0f8c20251df8aee40da8edc57723af14bc2a151d58a5e15026cfc6930d9934266cf81c11a1147460dd81bd19c1163e2c785d70db522a62d888a8a397016405c51c385760f328dec245048e1ba28ddc08d06021d8a398c069045e1cc28dcc4e50836184c23551b7894e169425651a7811e138c3ee51a3861e07e488651a181ee0404620519f845e09528cec10b05de02e28cbc64f05a5465608a81ff01dd464e7e684811fc9462e18a82ed04720b428c2c4091f4545fe028905ea2f319d45ed515980de45628bac5db0c0145c619484028dbf1b7c231516799d60614668516182fa062c711515d8c8611c28acc0730ad1454e27e8726a2a3045c0848ce88c53153c21587270c5211c28a0c0390966028289ac485090238f2899c05b02bd44c63a7809e833718cc146400989ca194c18680f9096602843a791330f8a124c24a8009002a31940cd82c29b7b36f43a9512fa2be027a573c0f300722b9c29181b922e94476334908aa233047c0928cd2a1fb04e40db50f18e6a1d1286cc06721b1437e02f8034a19f17c438486e8857b0c0419690fd057941ae180823105ba0afa80fc4f5203d416637f83b30e31415e32b9039856a0f62814c6cf0e3d409e0ee840e91e70dac1ec48418bb217fa0b1c263070d05760b1801d02b920463398720839323cc420808b011220440e4502587660e9a408c2131021407e213847088af1bf438c444f889e008422b501d8652145c361501b877e0e3280cc10d0171402602c84c9200f1084228500586b20de27fec6e50c193f862d885d09f7f110c25e4f8786ca0f7a1e8c3e707a13dae044808d05cd3d56137838a9e530d941c54f238e1615c278fc70b074d3c562bb870c9de709ac1c64eef86b20fb41cc4eeb8bd2199a76cc5b10b293b2e045808f19593aae36c83d29d431bb43864e9f8a863a76368870c9d37085c2ea434b8bda17ac01a433986720d2a74cc69d01dd0b9e19482e68397053c0e54e4d8e061caa725c26b070d392616586689c8f16f43954e3785960f62479c08b011e169c65688f29c5b0d6c1e94e0984720b4a701c08f011237626fec3bb20e937a6047808d1b2137961a0840c9bb3144c25d4dcf811602246d2c215039136462ed865a995b14bc2cb4c6d80d21f0488590cb221a00348f04c65811e13943ee4c5b812204240774c4780b202da1fec3c907f92b9e08b822693eb1d443dd479f88ca1e568e0807c8f0307fc08b89f48ebf019c81c907902e51cfe0e0809e8e5b17bc33346dfa38201ea347c04d016d16e60999180883b080409981ae8797167413f43318e061ca2103c20102f106860fa839302d504a609681fb039e06ba02bc0f9008a12dc0514037806e32b402b803722a604a40788c5b01f603cc63281a11d2206841038d5b02830bcc0a0420783423d540fe8fbf1bd208a20d0c4090342343c1038da502fa36c46fe41a188120c2411a81a1040e0f2c67c8fb50662)) (q (ReplayFast.packedGroup 6 0x244424281671896378c86d85872419436e07180d503ba088a74bcff120763a5a6f1cc4b122212143dd816700e601bc6f1817d0b0e390a6f1c7bb122212140b380730b0e378a7b8c07300de38040be8dae8fdf16943f74c5f8dda1c7a626c49f0ccd312e488848502ce31063898818922315d403687bb00e6059c2c38cc08f77145c3dd847902ce1c4c4884c3f845e3dc23ddc1670f7601b4239847b08f2161c65c49098836124240ac1ef21b51fbe07180230b5206c23ddc0270032191c22a479f8f3e313461e81bd18951e7e3cf8c41037e317a3cfc1c1037630fa363c2530c0514660368089011e1fbc62184c9193d14363f590d888bf0c441818ca70d8e3232223d203193909ee00a80050f3d059e22f816704f510ee2408e3a84f7192c40a880482cf481c38b91c302cd09e60368c9a841b01bc036921882cf1eec1069207004e006422f864908aa1c5c037806d00c6190c22387ed111a2334468864b04f609e446a85190a1a315c64d816902ce10ea223c5170c9601b44848441193510ee223843b21b9083622f80ff0f76192490387170ae601bc013801908aa488c3f6888d0c86192c46888d504f614349148063007e01f43a187dd041a1742914ce2903021742911c073240711ec2408fc68f77481c38b845f24461eec03880270032480c7a147bb81fe038c06a807300e201bc240803f1c1e3d140c0817d09b6105c7578dbb08c6088c0ed87bb037234d43a89102a44f1d0c3dc8462a44701c40368c7893eb27d405052218296151a903d22508be481c22b83c101c60354114807300da009c00c864b0c9220549068cc108e6115465c520d80e601bc23d8e4303023bb240ac5171029481e91280e301aa01bc03680230032201422b83c1077e08a49068e0518e205f40af8db29e5f01cc038806d08f2121463e480fa3060cba22fd2072446488407380e301aa01cc038806f00da08a415682a70c86192c2949225199e393c7b790211e5e3bd47db8181241a0c0c3f5880f08be4232912c5790aea201263ace0b18ea06047564eb580e201bc0368c831c2a060475a5223878248869038456a43f1bcc33a871ea43b328c0c18c56a433485c90c8c4f00de01b490dc17b18ad4866037921700da31a290bd2170302061c6c652179b5205f46ff5215870a0a0a909c17d1c5d48460c08ed0a41f035407385290a461b2c7cb50a387da428a906c805042e22d2905c5a908a14826039806f00da38ac64e81811d91481e2b985cea40b09bc7fecffd070d480e3248454a3f3039c06a8506a38701c403783a2a1771d243df847b08c6001c03d4fa5a1a205c27bcc30318d93dc618190c48e671ccc8f04f0786d60f6a73fc22f1cd70c448f04e53847a11c26fcc4fd08e137d62648df3884212926f8c121037e067a6d5c7050e51369e18380f7221916762ce81b69b3b16340d1476983de1da26cdc06703ee1d8a6cbc539085e1ba268cc59f0add33fe184828299e707d40b949dd83de04940dd817b1f49253e27c865f085e129a489c913029e052c4924913929e05244ee490d9266027448e48fb8d2e1c0439348f78e161ba2478c6ff07721c62471c4411193176c2fe48ad8e0a1caa452c43f0bf92286367870e912f1b4c387488190ce1b5432a453d8daa14f4300486b8bb217f2434c09d097d219e2d8859090c719c42ef865490b702cc17c485587da1012428c40d06421afa424cfd1194e11dc7ed483f98f23d0c23b8f44906b3ccc7a386531e9d1fde3fb80369063024404a826f05f51fde04880950682098c17a471184c60e32147c6e7070d00de01b828f0e2222ba1e7c5ad0ba50a3e01b87f90c96216c45680e101a622942948517012202546ae8f7b05be0b847cc82a31e2d00de42b803710da0f3c1b087f9051e20c442a8835121e244c07080d30a5202543fb851711b920e637b85df0db520d604b80950cda175c2f786db0dee2432121c70104851bae3758728906314bc2d2890290530d841fa91c2851f215c01b87f9051d1fde15d8f7a851f23a407080d3005a006c67f88dc806f1fe401b828f005a006c22b85a908a2038406985230ae620a44188cf30fee238a418c8c90fef14bc3fb48238a1e173a3fbc0910126174410481e307a704fc2a1428f806e1fe407080dd01a60a3c22b82230ae60f4c29486cb08250f4e2e78831012e0244016801b0a2e143c42488350c8a115426a428f912e0f3c90080dd01a600a400d822302b6220201bc8290ff2480406e80d3012e00b4014801b012a0a3c1e98037107223dc883822302b62034464845511e2084c0a484411b5900de44b80970126025401b80dd01a600a400d858d0446056c6ce88230fe620fc85d838c87a71bf432783d310a2208c0cb87f690a30aec2d680dd01a600a400d822302b622842d8872b10a10f4e06e80d30052006c433822302b63462147c7f9112e0f3c90080e101a602542d48d970c96149c14783d310ce23ec47182bb0a263dea1e9c0e101a6149c04b83d310d6218c289848d1fb90f4e1b08097012a0aec7bc82bb0b1a0f4a147c09701220254049886911ee00dc2c6828e9b2f1fe49008097012a19ac3368d970d8e10326cbc6fd0b5a038406f8097012a448437187190c5215c26cac4430c0534ce28886bc9a0b145c35e489781be00ac449c6430519224628985ce879f1fe41e788971053) (q (ReplayFast.packedGroup 6 0x1bc70e80711e720a9c7848c590f320e4c7d141a180ee10ec41d8d8f188a0684401c4d30ff7009c00c84508efb009c00c850b898211420d0c1a102fa03f401d8073247a3cb48df87430e8a43bc3a88741054e3cac2858d77090a35e2285c22f004e006428582e3095e095c2fd84528a173a5c40141a181fa00ec039806f1c8612140c58e4100f21d143a587510f56065467b81a1095e028c17182a71c0d0686037807300e2384418180e701aa009c00c852508a61ae4305832f05c6381a0cac0d50032065203bc43b1b1e311441d82ad00e601bc9048717054e06840be80771c8238747038e350efa33dc6ee850b03a204846fd477d80de01cc038817d1c2200ec06a806301120b8c3be81b9028e414c8cf8e450f1213748d1477d85c608bc18183ab0a060ffc3a98789225a467c13e8377071e0f0a285c06f00e601c470883032412390406a8063003237740e887fb1bf61df4874808b03e21eac8ec850b09b20cbc71f82db099202e23fdc06f00e601c4708830301ce03940318025037207446fd808b03e245540cf819d1c3216241e28df505a238fc16d84d921860ffc915450385c6027a0d0cc451b1e20ec156807308761c5c2b9803b00de310407f80790e8643bc28187fb1c3a047c0d09185245505ae0fb816a8a0701cc15382ad007601c479c806f00e601c470880ff0fd6018c03c87431ea60c140fa87dd0a0613644038efd09923d823fdc0ff1032082418191bf0e8643bc87282a7206e1fea401c07300de381c78e811f03411fee039806f0ff61e6413e83b51c0e004440181a10809310621d85730866121a21dcc4500e6363c41d920919221c5c21d817d188135be2b987129a6f0ca4203443b80e601bc21d8e40997b3de42914c9199221214241901299234054240902098fb038c06a85a9044d20ee039883b1d9231f41568ebe991307d49184c7d9b1e01cc037883b1c02047c0388eb1027e31147b891bf0e8643bc0d08ed6907731f441d8c451b1e01bc0398e4118ff047c0c380fb007631fa631c11f15c131660398303061e3e8a41dcc451b1e061c01d80e701c6035403980230a4614a42578c5918c616a42d284cd0362348c64484410c8e20ea644c07300de35bc71d8cc3023e1d4c7f890f90341318e07380d509a2148a62cc0e701aa148c62280731b1e01c462c84d11a6d3166037807300e2384408f80e701aa148c257803b19861d4c87c87e8988b01b4039806f18b2363c64e8c6318d607a408f817b02da1dc43d5876b188a32fc63ec5cb12213116036807318d6039c06a85230a521ae42d48c7d0082012462284cf196931f6257875100da01cc0378c59023e01c463e8063198631142678cb5098a324465e8c8908323d62648c0d5003202d416d807100e601b463e82ef19220c0c080832e998707046614f59811a08d439a4cc381ea0282631c07300da01bc62c811f01ce03546ee8c63197e16a42914c63a4560ffc036807300de316465581f500e231f42048c9106060e4c0b987710f660fec38d8ddd020a330c892903b0112318c0e88c44998701b403980e701c6137426c8cc3197a16642e24ddd81c603541114d8fa49641bc07380d51eb214a46c78f63245e01cc038806f00da018c00c8c4f193a31e462b8c9b09ce07dc20b91f90d962124646861308d61f0c6ee90e718853d666c78f6300e601b492c8c9d193611cc6504ddd81120c0c07b87649b1f3d649258ddd20de363a904c0e701aa148c0718f798b52088a6c7cd8f00e6483c7644ddd81ce3d6406a85290d72148c6ee8d8f249601cc104906f241247e4365920d1fb53d666ee84811b1e492c039906f1fa93b8e1c987e69d2f0b8c0514ddd9b1e3d8c91780731bba3de4039901309ba03fc74b85cb1dc53a5e03980711eb201bc71d80e301aa088c0e78e969ef3363c92585010ae6121a6c7cd8f08f611dc7b1924b20de01cc03792071c52483c90c4d8fa4b611ec23b922f09ce3d8c07380d500e601c403680631b1e07dc92c92071e8614a48fc86cb10923e4c30980fd1ef2491a6c7c06f246a363a92dc47b08ee3d8c925925b20de3f2a92dc0e701aa148a7b1cf6324b341bc9255257845e09f292ac2bb2061494e33a83ed216d3d8e039925524a63d8c6e6525580da3d8c6275253804e006422885a9099a48bc2d6807300de008c23d8dd102c2384c1c392518dce493e3708570a49b08542ea524ba45e49262d69158a48f03f418187dd21b21d0c0018078a48b11ec7f25243890a3f52920c235218948fe129837e86130c248894efd81fa01cc0388efd1a6e00f41718dbd0fc53d8e01380191ec5312e29280270032312a91ec027003213342284f6583563c1a773cecd08f63b22771cee308f63b9a7b1d23508a13cbe369837a9e5b01cc0388f651e5e3d8a795cf2d090a3caa91dc6ef0e1d48e63df910b20ee4434005816ca46f1b8c36e856ca46b008c00c92338b52056a918c30f235148be488922d8aea173a915c0e301aa08a2914c03921d5488e714921983023b1a620c57318814836257807300e201bc0318477007e3d147158ec91f2a0c4407d81e900f21d0c3a2874b18ca1d443d58fd30666131410a80a11ab1481e7ea90db88ee3f2a709c0270032384a7bccf79001e11aa72fc4d11aad378e6de80a09a47378c72f81bf1a45378e0e081bb1a19312e32384529223) (ReplayFast.packedGroup 6 0x3d868c98ca28cbb177c33e865c9eb30d0417e47318e622f527a9c14f0a853cb60a788709baf0ab417e4dc99b92375c38e8dd49e571b5c1bd4f1d8cea42da785c1fb01dd3c262eb865a9dfb053c1bf4ef384ce183276bc01910e93b462ba8577142d3afe2ba857717913ac62ba857717ad3a5e13382fc9ce7084c4c34e6b9ba236a42e58dd49ca3145c2ea4e45842a071a721c23f06360b62720c6f90e5538fe0fd82269c77150c71ac6d906f5386618e86b29c2b15dc2bc89569c27161438946298aa618a2708c269218d332e0f88cca998f07c46634e0b825639ca13cc10104f1352607f90ba9a5b35246964da78112369a703c43f10d51d7e0fb875e87fb0c2c1fe4e0189be423a21dc1fb087537ee0218e96910319cc4404d9d83e636726eec0f922051cfe020873e8a6b03e429a4d8f820242026bcc1f9207d35de01c902e8923136424845038406140a0b6c20302d9330e0208cc29a9703f48d0419b863e066a103c133040d351e1dd8ef299ff019c78547e381e61f8a67bc36507b11676101859c8797080c1e54cc980aa439a3bac6610ee919de18d8676992319042384c7d8c2609ea633c6d50b2d318e045808d1c59316601984a6989713fc18e80ee988b177c32d4c418dc20f62573c25305d121a61b583a48f7b1ef4000800f0dbd20663ee800f08c5201e0c09230900703f413d47fb86ca0f6a399c2dd145909ee13d87328fdf08d467f47eb888645d23ddc44310d11df63988bd30ce22f62398c6750ce62f3228cc0390a31167609d859c8d5f08bc187827c8d1f041c34745f38be600d2248c41909621242356c6211bf114ae11f852a8a3303cc89780788a1b04ec2d081b68a0713dc2cf85c488bf17d424e86668877074c1114237846e0a32204c6ad01da1aba176c2cb05ed083620b84db00ae1d4c88584628343014c82f407786b21b6a012c6131cd5006607380d500e201bc6c78077004a006410682ed08fa00ec23b847b1c2a38f472781a1055a33ec71180f30a4647e42578e510c260a9c7058e97229e39fa176c06f00da15d462e42798382140a00cc019041b41bc012419583a202da0b6c59f0361018e2618522804f07a40314019a492009c00c8d8f02fa059c40c4027803201dc23e8712803315d46c7811f00ee01b400c802718e207a40ca84db09c2333c0b68cc90ed61df43a88cb9087a01244038cc3098a31220cac01900da363c01387eb18e200940f4807100da320c08f82ad192e0c0c031c10121b1009e0128077241206546c7811f003201b466784db004e038c06a822700c6083486c80e300da363c012811f003201dc9048ccf09b6009c06a822703de074c633419580e201b46418303032908360368105032b0ab464b40638112022c62481d118cd009e038806d1906018c2048c9719620c0c082839303ea1fac87a401980da01dc6c7817b18e2006465c84732412333a00cc06d1b1e05ec63880e301aa009c00c920b044500966c7802500da01dc037819518ae11dc23d8e29247a484a0cacd8f004a05f40ca806d1b1e04fc012820d00ee09e4239920f19410656013801908a200946c7813f041a038c06a8f78804b01dc6c7806f00da065462b811f004a328426d845f03ee143464682ed0e62146403681951b1e01bc62b811f004a328403b8473193610ec3b5807118f2018c7098c73045e1cd420d84c7193d1cc60368195004a328403b84730ff6326a28cc19500da01dc0128ca108e6326c28c84af0ff51436036806f18ae01c463c8303020a143222fc19500da01dc01287bb194110ee0ca806d00ee00946508d8f00de315c08f87db0f750bb602382a318e5009607380d50a4601b40ca84d11886130c03b806d032a327c270808f095e363c91e8c9b0092105c0378c57023e01c463c80e701aa018c012852908be1b2c3f78c8d18c203dc0f79162804b0224038806d18f2039403180250f8e1d4439a8f59092608bc643864f18e60b4c16d82ed014603dc64641a181ce03542678c4a832b068407d80fd01e601dc23d843b1f32351c0ca8eba8877039c06a843b0d9614a221dc1a101e601dc23d8073240e200c6ae41a19b1e00ec03c81a108761cc40138019098e1142398cd8f00ee11ec0378e2f023e01c47a4874300763f74047841b0e62384c78b443b8342483c21d8d8f00de1d0c877807708f63b34717891183d220ee08f816c8877363c03787450ea201dc23d803b08fa039c06a8523095e133c41d843b109316b42e7483b9bfe330c67a443b9b1e1d0c877811f08763b443edc1f702d910ee6318d8e834301dc23b80711e8611ec7e5874b0f561d0c3ed90e501ce039406a807300da009429491f90d721b2c4248f9309d2184c183832f22261a2416d91971eed01de6c780e701aa01cc038806f188a20ec03b8f451c5605f40d092031faa148c29491f90d721b2c7ed8f95060e03f48df874b0f560ccc1ff8c7c834301dc6228d8f00de01cc715817d023e10ec7ec81f702da311403b80731b1e00ec41d806f1c5605f40d08fd501fe41dc3a4917b1c263c4a21dcc451b1e01bc03980771c5605f401d883b03423f542d68910834301cc07380e301aa065429491f91ab21ae43658fdb01e601e47ca83070e8a1d2c3a887ab06660ffc5734077907631146c7807300de0ab403b81a122c23ec42428faf00e606546a580f300e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2f6a992c01911a9452e09f914aa6470ec41c45321a3fe4c5a5ddc5791775392e1b28e4aa63f13dc2544e4b877e392a98cc5390dd14a3627684a8a45b47cc8ffc1930ff540d609f83889ee30d941de8e9d8712075c1ed4e5b86521b025ddc2170ba12c864118bba961f143c9744595891a40f42ca86d50b5a4a32543c673234528de33892ca91b716b4720488f86d64af447988ad21361dd42ad922e864f0c9c19191d88fab192404d4737865219cc35f409b8b4e026a299c66f0e4d0f86802804706b201dc2f283e08917085c20343e1a0861b6c81e81f30bc60484916409b8b52026c70a848b156e2aac1f08ac28917026c2d491ff1c2a122c81b8a888917122c1f090371509122e81b8a86888b0c5420841518b223dc42cb409ba3fe16a40dc809b0e3611144478bbf163e304c47e890114de2f9c2ba843d0a1e15042a385d50b9e12e4298853302a207b424585bb0e6e1f52447c1b90a5e223c46d8eb10e06219c82148db8a5e0f142a191d5028a054421e8437160e236c46b8a5717ae410c81e85b3033a1de439bc737049a4012447c52f17f22ecc589857506b220e45fa86390e022c845fe44458aee2c3c22290370aee2bf421e888b9d3a1502222cb0f0a5e15dc1e291d5206e111421e8437111e222c5818a370a8640f482181450b6606743bc9035049a1cda587c577206e2bec8578b0f0e0218e45888b218a2e173c433c5ad0e551946380872a81372c843288bbf163e304c47e890114de2f9c60c8575087a143c1ac85410a8e12fc2e784b90daa14c429981510136138c2db8379049a0b8439b86570d064432328d3190ca24a9c5ef8e5b17ad19465fc8c011626219c37a85b106b2478c328871e964315dc81b931f1d422c8298fc577206e475498f843d1612396c581531f9d422c52916c19d21d21cea8ffc5a9245a38541b5931f1e0e064c45685ad214a47fa98fd22d1c2a16a41b5931f23ff47fc561531fa1764c7a8ffcaaf154210f4857854123fe2af298fd1f3195a2ae42468ad6a45b16a442b922ca63b052c4ce522da63a3c1c0c988ad0b5a42945f38bbf0a1e48b298ecf0703262bd498c8be7177e26d498dc43d24414c668f98cad1802123461c53178a5e40f298ac01f00661142989c55b0dd147fe29691fea61f160438951f38a5e47ca44bc89706f12bd62bc930e87ef2bd41fb53118aea2c1a987c57513394c3600c880486e30dc41ec530b81260f6a376c6ed0de21bbc59653098a26145c54f530795ae16c455f530589524c0e27b84f925254c06135838a9ee3064c7b852ff8bbe19c432b52fd87b60f7404a83709ee316b47b852fb812602541ee437186e20dcc01a51cda39a104297ac3dd07b6025437092f4a41f422c254920f0ae14be600f80b8a5ef0c5416952f586a60f74979c31d0e514af61b58705257a0eb2978c3d90eea1ba2977c421094d4bb62468866a5d7123444052e98b063a6a82bc5df0cfa415a973c5130d794b963248c16a4d71b4432b8593056a49aa971c21f08214b863858868a5bf42ec2c952dd86ae0de296dc6730d794b661b986e8a57719d435e48679db2219c0c986d525754b5e0c98f06a5ab0ad447952d386524b4628986c2a59f19bc35f52cd8cea4b2e19486bea593108425552c78b621c8a962c213038d4b0e5379287163d4b062d890a2a57f015408580b4a57b14ac1ec52bb87ba0ad432d52b98dca0f6295bc05d08a5063e10b818ea56b1c1c37452b387da100a958c36b0dfe1ba2957c37307b14ab62218441175d4aae2ba84410a814aa602f8454a3bb19f48ee52a7887a4a962ba91d4a5070a2c94152a3805e0b4a950c8e304a6296294fc14912b14a760bc8570a5370dac47986ff076e14ac1d252998dfe0edc1d251ff8e1647fa94bc2531df94a563258ad4867b0d4419e52938df21c9a948c44322df094c8b7528f90e22c4a946c6f90e4e4a2e3378654a513094c8fb528784a6401225ec4431b2212f417087ea94bb18fc52e52858bbe19f432a4d9584a63652941c70910d14a062d389e0a4ff027425e527d88a2183293dc019111949e61ac9266a4ef08542035275849649ce19082f6a4e3176c461526f888649b60a79260a4d7064c1ee5269821a02da74fc14f1d3d3c26784860ca4cf092c1bc526589da129a931c09905f9498671a8544a4bf143c25c525d842a143c2ea525b887a151a92cc42709ea129a925c26705ed49262108ef298833104395524783f60f7291ec08b0112072a91ac4010e3a2302917c7030dd11bee37d8636a457084c2ea4e739ce6280a90cc01911bd484e00c88d8916b006445a520f81d605e2906c02f00620b6407684aca29f03a4075914ea41300c4010815ea40f19f460151f9805e06da8dfc5390069468e37a83ed0e414686383863696af28848c98b56a33f1c143975197832e38b28c9c14f228d461627c831d229d319e633865aa2c31c0431b514f85b200cc256512f874e444e10081330361440e2b985429e5f3cbc38750e789f2365c25650c78866151285dc19307b5423e10a81cca10308542ba8e50a07f0d5c1ed502f8e2e31a274bc3411d2d02161ac80849f3b1bf43744ebb9f323aec2e58f9c979f19cc33e8bce9f5f053c0a5892e9f4710b401886fd0ae2365c1b581789ef314ec3744f778a7605d47914f718e561b841ed4f63842a17423e6c1050f99) (ReplayFast.packedGroup 6 0x64c00b85a70e062214609852f1caa1caa442c703110a16ea44dc5a914c521ee2e08726907347dc35f82dd0b751f665d08405042e271a39bc5a91351165634e833f25c603ba222c44308822ec21f0c57d23a90d4e04b9198802f026c2ca8f7106a6005c56389bb0b4e39a4602401786a6026c2ca8f712536005c2d387d907c2111497685a91135111658b933b13590f866058e6913810d4e2ca929b0b4e1cdc1a984452536233c73483e0888b176c22292ed0a5e39a48f98193127216a44b04445888a094c51c933b127511161bc837f06b2052c4b143538e6e005c2d385951ee220e455f930710f6254c8f98579032617441ee83530412111241cc5db0e6e169c2ca8f71253620e4464852f23e611040c98a8512731bd481f86da9073238c5504737802e169c2ca8f7125361cdc41c8a7f250e2cca41cc83912720d649508378927339a44b7483994e220e44db47378e6e2b5a467cb1b250e29aa3ecc5a90fb1208e2ba90b08e6f238c5564595802e026c2d385a90b2a1cdc41188cf12724bb453992d30c96308a49cc5b117da428c8ee8b0d17d60dac1ec82b5127219cc31f8bee927340a432b48cf97e64a9c5e5482397c22edc28788ce8e6f2dec5c245958b52165439b8823127e24e44d292ed0c9616c485186fd165e0dac1ec852b077221a24d2c9a50c962fda4d2c5b123ba269452e8a60934b4a2499f8a9e9273005c2ca8939002e16a439b8823134a26ac9538a589357208c00b85a90e6e12f44d2cab917f62994129917508822ed249fc5a9266e208a49cc64b186d208e2d385951392169c2d4859524e224fa39bc5950b52005c39b8823127216c44d292a525da4a9c4cc49a5977614bc9558990927326949988938934b192c5ff48238e6e16542d480170b4e208c49f89a50b4e16544d589c98c9630424d5c5a70b52165449f83651356258c1d98e9d0fd526ae22185790a8e1fac09f824b0715269693889b112d3085c42a493f8c962f92411cbe9136e4cac2878bc08e6f16542d48737127e208c999493f8c962dfa39bc5a70b522de45c48443155e45d22cac09b0b52005c2d389690b2a1cdc4d285b124d626ac52f85130ba6085c49f49ab9356094c81682b525ba0f62368c6d10b2526ae19492d1156526964d28a6514fe123422187de934b0ca44d292d117f5269694484bd15711cde04d80170b4e16a44b48595134a1cdc52d8a6b0a264b6a39bc3290e6e4b445f149a5802e169c4b48a5514e116564d28595148649ac5be8d95153516565c48595152926965c18a4b171e2e8c25ec48d097925a62d480170b4e291c4d58c1512d2269452f893f0a26085c83249a58ce62204682848d149925a62d8836524d6428c69b8217134a25a42978443076640d42a249ab961626ac5329331128926ae69b821713564c844e44b218a261752523d335267a2c82521ca4325d6291a99ed3410ce62204682848d16d14cd65c18b8f131e4cc62bc9332a5d3172c20352a58b622eea935c5b10bb619cc935871ea51715e491fc14b1c753a761258386982b305453586731a0a293a60acd37042e26c4471899296432e243398d0516d5295652a8ac4961729c44db832909152abe125933094ab4a2460a4a458ce616ea476c8930565005e2d48016919f4ba44d648cb84a60de436b85fe911f0ca4967909a904715d42bc89828b77176c32b4595948a4a245c24531a13613fc7204017911e1be404d801725ea1cac0c981ab0b5a14c42ca85bb266a429459045bb97da2f8c4d2852f0af24ab42a045958b761f642ca85751046226e99e8be08b2b2eac2ca8bb68fb32ac455192a7157516ee2dd8575214a1f644118b0b250e296a3ecc57510462aba2ddc5bb0fb24c5c4c98a4f1073052c91f47d9a14a2ea22ddca9f262e2a82298c365077a33dc44d8239070d0f8649f928712d1094624684b8802f3a7404d8a55002e2fb45e2843d0aea47542d38c04802f2954952888f0e3606e41e283e11072232c2d3857511de2c5c53388ed17c20d64802850f087a0dec128824d0baa173c2a084b9028a083c27185bb0a621f6400b48cb8b4e2aea41cc5a7176d0f8629783e1254e2ac458683591072190c5f543e195462eac46788cb15fe12341ac904306f616b41f092930d9e4a2a952cb7b0b4e2e1252ac88f14aa4a949a185a7255a1b1c53553438b4e2afa952c88f11c649c49a14a55a68e4ab49528b0314aa4a1c5535347a67e14bc9a18443091a410c8ea93458b8e12e29a1ca4d15f64a1c54f5337a66e4d0695692a516e14cde99b8b69267f15d422091d4a67b39a44d14b7b96f64a9c5b6533b829621c299cc579126d4cde953848d097a290299ac5750af2266274ec365077e3a72999c44323a94cc61df9074a20704fc881532f8ad615b427d85c4a18f01540af493993564a9c4cf409b8b4e16a404d47d58a5e0e2c306813f218d026e49c809b0c8a1f52980c0eb0a4524e61b283db03ae4c0244dccf712720b4a3eac89b0fa9392e33785ad252524e618e8330913724e41b2826b11360e2a49cc365216a24e47258be714de305c9698b8ca65715e474d493986ca42d449c53279cb619bc84d4939a6564c9c49c92a7126d4c9e99593271c964cb64d492d313194cae9938e4b0af24cb45d9932b17014cb62bc92a70a263a6c5ba532b8a2e3a6a994c539245d4c9e7258bfd254e)) (q (ReplayFast.packedGroup 6 0x13dc252535b8dce1b842b55359875e42aa9abc3af0bc1430e08284dd21854c062ed93010bfd4d5602f8d5090070c0c40142cd859a0b1400b51c9820a47229a9c1d5036146460329190a6a3189c827534f807604840dd80fb033e492403d534d83ee20ea9a5c4e10836118a9a4c12103ce067a123c2d505a2091c3335347826605b29a1c1f702e54d063318e18a67f043427684c5016e0084252533d8bd219a299bc5130ba54cd67a583931f854cc607e807ca64717bc72452118b4e1712719ce332422329221ac4e9045e10d2990c4890ccd4c6633184a6a62f094c4204127824e047c2a15311829e151a985c6e50dba0ea2878d0f100f94c1e1b083e3072d4c062dd824b056a0bda979ce4905964ae213cc04104f1352626d8d4887fb07c41fe491182f624428c2c663230937ee07b8dfa8e7f03d439f477b82fe1dea6bac1f11ae943d603390f4a473019c91c51098c2646e48848280886b184c21a8024a5db120401f807aa5bb1e4c3a48079000a478236fc1811a9211ec83b87e90026000c36f43478116205219bc347066e03ba96dc05d2126056a969c26305f94b4602e8450910b1ca418e888507ba04e40d84e998d363a62961c52f258305242a152bd881a4aae18c91948d67036406d86b2a54b03a407586b2a54305d42b690290ad54a6e0ba83a89a732fa469c528981262c3604880d301ba2c32942c6e71e3d49f608380b8a4d70f9c5475249a1c61d12318c6310dd1256e1f3895aa45b13b42914e859d0a4c427c1c0d91f05486e0fd81b6a42f01740af500fa01e2e9a81fc5ed207d483e29c843084e71c2c98c426184e609828fcc2bb05c9419690b8c692436313a7bcc48d25093dd634886689e1b1c1c7bc4f05a3f20b426a8c09720c9351628183da9a6334c47ba8d5105c23c32698cd3105ba0b8c6a24d319a620b7c78251dd97d223de29b88f6a3330c5418c8668a2230c5416850cf81ae4c026eed1d5183101160228ddca1630d941c45065884200d281fc01f006649f2702ce051b66314c0c08d929def172438e85c71ded40d61a482fc9c0b40d462e81871c0940d60bd817d18e13a7621684a49d0b160474e4e659d0a1004732502989f611c26b9cd7315053bbe37a8eeea01f2d9c1f18b369fd70f9c2024fb986c623da77ccef9201e10047dc4ee79dce31a27b8cfc31fd61c747f64e9d8aee2c1a130c261186e3a725f1d1d5177d2ba65748be29d3b05541c44e5587ce2b7a6fec41f186d35ce61c82bb16cd34e63858f788d2b19b434a82d0998f055401a4c3786ce0da401a4be986da2fa260ac0591a7130061ce86e897ff15d452b4bfb81d611c25f9c5570a9a1ba25f6c0d901b61ada5f4c36f00692f96278852297c72d041fa8af697770f9c3914bb18a1e12fa5d1c70b0a760dbc3744b8f8aee29725c4c5770aea2dd25c1cfc31f3610047674b7d87c626023dec06b0f792ba61f683e715d12dee1f383cc96f32f742878bfe966704bc09886e8965f036c0758228961b08a40f14b0b826a15b256dc7171f952ae611a8cc6956b0f9c78e4a7f8a1e29fa557cab50a1e2aa253fc43d0aea405a539c5a70b520b2c2f4866d0cd213e492484a494e306941ee4a6b814e0d1c17c4a65936e15f45e04a5f85460e1a2bfc57b0afe24da52ec9cd0afa2f7a52dc56d0332159a52ac2e30a31292e7da856c948f29ec1298ace94871bb43864a338a72365c21849178886245a4e4cd731e4926ae14983a8934b0ef4207493f8782104a49cc3ed22e124660d283da922f11045d9489b8886226a47fc69d0e51226e2208ba8910b4bcc1ec47d98bbe195a341d037151517ce98f920e8b2b1c1c37484bd8be217ca247c3b51099063e2d6853282cb16b42e8409b84b609a401a401790ae026c00b81650b4e063c5418a7d14de4bb444d418f802e123c2d3818f15aa1654609418f802e059424785a7097a063c97687eb04a62b0a25ed28915b5123e4428165002e12f4247922d1825123e00b8165110a12f41b28683091d16ce0c991f2891f005c24788851bfa092c3f585a917cd12f660c89cd266216a4600448f82ca123c1b28017110a12f42d98ba118264a944e345b386ca4c2c00b90570b661a0e85d91f28b6723fc60783b1070e0e247088539219d12f660c89a52645123e0b280170b4e123c5418a6f14924b0451d448f802e05942d3848f16622c7c25e85a91625123e2478c3917420fb43ec448f8b4e06e43fd8cf703260ad424786f50b660fb46c88723127247cc04785b70b6a092c47e91a305d20b948ba87eb0d0626aa2d9d1f31719123e1b281b9122e24645d38c19097a319c24790a50b6624fc1f489a50716092c17482e522ea26ae07b80452221269609f8f7f139924fe49c824b23ed24e61b2838b027e24e437a893f080a1c8c10b85b1136924fe4c68f7f171924e64e690a1174d233e37a92c6835706ac1ed488583561fea0b2c85702ca026e04d8017110a2b2c2d38c091cd226fa442c09b002e30942d38c090ff6064c98b85a917e1059642b88850b4e005c0b28a3314de39a44a14165802e22140b288cf097a063e944818e919f2b542cace69138d063e2d48ab682cb005c2d38885158616545c688cf257a26d40b2814b0af2063a2cac5a71826240c47f870325ea1cac19881a50b8219bc2ca8839182d233e9618ac2910b215c67b82b50ff6) (q (ReplayFast.packedGroup 6 0x3f4a15479b83fa07ec668879b19a550ae5cb8c3c8f6f1edc3df53b1a76233ac8b3818d03fa33529d8d431276233540fe81fb19a2334c67093e319be3364156942b20754ec666f93b1053633629d8d431030233442aa8ce501f607940328ce106260804669808b221a44b4885942d276211aaa16c613285950c6275942f19da08148b3542f89d213ac672854f19d950b62aa8ce4a85703f466e5429a2f6335a14ac29519bd509e07f9190a84b00f4a085423860a0c4c66e8cef023213cc8d6518f822a463aa10c4d90832124aa0fc31f09fa1ac2a0eccdd16c70ab466f468d885211c2344c3c90345166667786bb09be041430782ff16c6334403381f5242a336418d862d19b646ec3eb86890d1a194c38e8ce719da166488e521583ea019c1c9908b221a449489680110505422e005800d24293ac617f831719b2338411a839305061dbc3b447cd8d761f32340ccef01b2137c27484eb09ca33a46728ced19ce153c675939f211616f482d863f171e1a0475853eb823233a426d84dd27d63392a0dc4db09ba33942af8ceca8330604a0bc17919a150560c6917ca8271aec197541199be0a4466b540f8a9e33aaa06c01123c1502e036811101dd50260f583050fb9501e046830b2219437e22d90dea80b337c1cf8cd0a807154467545b9845e0c0c26d806b020a036c27f84f919da339c04785b919aa07b4886910b269611cc0d08ce28b73023c26d806b27f24d2c3e0910b2196443413e81f703e60e3c66885b919a550069fc8cdd020a00f403e87430f724f9c67784f92696339a9ffc2dd19b54ff60879151187a4fe401e93fa96bf2d7c30987c1219639fa9fdc0ff00f90aae66e82ab19bd4fe623d8473187a034467153f785ba0cba9fac39f19bd49060469240a7e7154466842a5a7e20a92232c61309d2442c8968465002a00929f8c105062211ec63e52ef89824bba9f7c4c119c50a9661e82a519bd4fb666893eb8ac233b28d4ccd122ce46a29f4c29119bd4f9e66e8307020a11ec63e93e599b24f8e14d8cdea7bf04cc9ef53e1840e4f7e66981f119c136660128ce4972f0ac466f4b638ac2155467685c719d52d7e309841709d211aa30fc61f1b312cfe59f8cb908f6405a59fc47308ee333a57ac57715e92cf61c390ab00b6056a50dc9a314364b0c5f04b2d868a4f12594cb3f16c60f8c5964af196522e5c1f18b5e95c72b8c57883f516792b8e1f683e715c52b9659f83ed07ce2b925bec5530a961ba22afc5590abe09024c7c95b16fa263a4adc95b12dd403e7678c69030a37fa5ffcae9201d15fe2bf8bfea7bb159437449cf97d23c7a498c9310292052c4e749319236053c4984b9f9a124f745cf8da8a7bb10045cf8dc2a7b7076c0b053d989d61f728f6c0f323d9058602a8160a53f01740b04eb383de3aca8abd1570a35277e86c92390026118a493c9270296277a4adc95b12b93ebe7d7929f13cd4f5e12582ec8df717bc37d53d58226462272ac3ed1ca94dde263859926ed4f4e00f803308a94746048809523a13b16014801b0b4e056a3fbcf870fed389e12582f49b473b140c08e269a47348c6d153d1812e025433647f9812a024c1da83dd0ff13e1e04a80931f0d0dd6019803106e94f3e2f4803105960dcc724910707be13e40d684a4a79b025404b9106a7970b2c17693c985f6042c05b53c787aa1ba29e2c26305ed4f0e2de8ee486bf0d7c0a1837aa783144c4d453bfa2be1f8a9dec10f22fd43468688078928f251c0a7891ca1a3047c868816ea77706e44fa53b9823e05ba9dbc07f238347049a553b5898a04342768524a7670a5c20653b1802a47829d7c4cf188d27d607c934b096627d29d6c28d05654eae0fa883aa5db03fc97653a9829e285a3d6c5c10f594e9e4ab8253137d4e960a589e4a747270c0a58acea17f041485f43f7861e0e4c1fb8280a7431bd41fa8720a73f17bc334539d8776213295ec5311c824af484d52f187aa0f2c978539b8782379295ed2bd081d4e5e9cb90eca7330f8c818939788060ad49395395814e0bf2980c32126012b6e56d9016a72703f48bd539180aa02f29c7c10f04454e362408faa9a7334e401a52ab89fe4aaa9c5c7030b861caa9c4c20307b53a7629b8e9c8757100418283aaa307460c8bd527d809a49f29c3c3f506c20f329bfc6730cad3dd616583dd07b21b9409c816d0cd939662f78f74973f2e7c72c937e8bbb0b8c00a80070f1e1d443a08dfb04ae177421c85fc8bc30ec42f053858d221cb25cfc1c126fd2cfe5cf8b3f07ea2bca63ec4e918f92d0e15d8b43091a2d129c1c0f300f9397620486b109fe1caa690c31d05b11b462d886d10e3d342e68581bf03763482685cd0b038239726d1cda319c94e0615784129b4736bc0de8da2a6ff34740dd8d069cb306fc72c521da43a06340c08e3098ab31540c681811c45315662a8183192d4df601c809ea6f704940cf5379a37a0b429bbc4f71be5460e8c1832ca6eb0c3c3ee5373807201ea977c4ed25dd4dc6046808b1a0542fe18390be857b08c416e82bca6df00cc018837508b54db60bd8cde940b249c10b8a049b63043c6d8536b943216c45065369809e057a9b3c10f04514d9600790c5802a43129b1d363131e084c5055363842e0854497536189d6137c2e7535fa20a0aca3bbd0f9107519ee33d8776901f03f4407807ca6bb) (ReplayFast.packedGroup 6 0x1872344d43f006211c4307853b026a3344a1e811d03ee1374892808b2116334c66c81390c591876a16917c861300a40818391062e46b476087af061233a226cc4d900f9163e99884d9800a09f224bc13519a204742a7916702dd0e4609a8cd1023a00c41c88317062a33646708cdb08e2183c67984658ede1fba1c8c13519a250f408e8031004600a408180ef281603c408a8c3d19aa06040f490f50116334c09c813b0c490d4614a8cd8861313646778ce70c66503c1a842bd851a0e3c3b442898ef244b411a8221872609f209ac391026a33bc18e8cdb01b20c6466e8ce119be04cc66983c9285a040c1538cd7057a0ffc200822919a904d61c8813519ba0c5418b8cdb19b208843c782890c1e0c22144c2210f1e0e4409a8cdd062e336418a8cdb046a51046cc42218266334c1c8813519ba338418a8cdb07920c5c66c823527be03b4a1e811d0062445487182c30346193c3298589095a339a09ac22119ca04d466c839101da00c41448470844304d466c8b97187a01940998cd30722338418d8cdb079250b406c811d020613a466581b908ca0ffc200822119a91196a1682bd282104d6a16846519da13ac9ef80690266334c045943d221a442c3b190cb026a33943098137892e009209ac39101da04dc09a80310c4915968d891910c1e00fca1c4465a12250b4a1593df00d204cc669808b287a44342b08ce508ca11f4a014497802a11aa1fed3f918fa30f21cad10b26950e46670861d19b201a40998cd3011604d4a1e811d005e07c43db90c50f5243a41c884d709fa13fc27c876519ca33b467387cb0b1a367420d83c91af2125a1c8c7a921d21edc862813319a6187466c8137026a00bc1c8860f0c5e33941fe839519b50ff60f8943d023a00c411a83c924820c240d184e10f1e16246739115095a193c1614395a846198495a43918052008c08180ef0f5243a43db90c50266334c0f8861d19b204dc09a811d006200bc8dc85650722339c91c942320e2336c2c48688872300c43db8565218a04cc66981f10c3a336409a81370052008c08180ef23721ea43d890e9023a00bc55c94230d6e336c38d872507920ff437481a3072a0e442c74ab980d2193c2b186e90cc22ae22b2c7b7218a04cc669808b287a07c430e8cd900d200c409a81370052008c08180ef23721d943e587a921d204740178ced27ba339c2c68d9d0792336ca1186610c9e1ba424b841b0aca33929eeccd3236e48e6034864f0cc62ae655c8cdaa37346e467684e709c63394673923927b946e62b08ce509b633a48dc84e119cd46e6a22851f129e158c37447a98f6e43140998cd303e2187466c8069011604dc09a943d00624764a148ced0f52136c2b08ce48f5300c409a81370f6e04cc66981f1011650f430e8cd900d243148ec80290046040c26b80ef285233b43d48793005e33a48a891d319aa337420083330d7246e467284e119ce5114307830919b6198ca1154458d621ad432f87250dd150a62738ce5237318bc6fc50c5804600a408180f1287e03bc2798ce88f6f04cc669861d19b2008c014810319de4314078943f01de33a427784f109da33946768ce70b1a1eda6bcc64f2846336a3dbd1b90f6e35e2862ccef0266334c0f8861d19b201a4045943d28524244886910b2882339430990c508d5510601885610aaa33b467585c707ae33a2a14c7070c1e33bc0998cd303e2187466c8137026a50f401786e90bde508c66d9241212304d409984eb09d233b48488ce4a8470f6c16c461da7ea187231ac29727cd18b631686350dd1187609b8135005e0a34383861d0dd1503e017819b0cbe2e8a318c47b28550d461a886b08c5718ac318523989f2197c8db47af89be13a42728ce919ca339c04b8ec087f71c6c66a81e9071e03c40698cdd020601d40c0811b19be3384a11840107f61ebc8948291285144f626f83132219201e18c913c8a0f03ec0c6807a855748e42314205a1961fba081d42b040a141c674943f020633949f18cd901d612142408ceb19c6413c2a7860f0c4215546768cef19a24ec41889436840b141c674820509ba33b40818ce5281e141c674820509ba33b40ff85cd19a908164038c3d0a0e33a4a1f820528824f8c66c81e501ae45fc66b8c3f0555510e010905ea883141c674943f27c6336404580c919a608046689437a42a3382403d44119aa141c674943f100e50daa20c50719d250fc10293e319b207945cb81fb187a334c670808b061e46c2a1fc0ff28550816a15860f020633940f280eb287a11c480f841f19ce338c0478204a87b4f8c66c943b861e3382a1cd04f19c5081601f91908207141c674810319a207f466a8205286f172c676543588e6447aa19c2b126d9040e2838ce92866335426d81030dbe50aaa19c50719d2136c9f18cd9172e07ec61e8cd319c203fc81d543187261aba9d8c4e727623392283d42b0a0e33829ecd0770fd14ec627584e319de4ec467345078a0e50729d8c4270d59141e2838cd103fa335407d820119a6022c1028ced01d6035c29493e319b20c3c03481e50d721b146c78cef27b21e8a3cdc6bd1b1d141e07580d70f364ec42838cee8f374f8c66c8393061e50cc3cd8cd501f63b8c3cc9430a8671dc486593e319b20e4c0f292310d5e03f4a18ccd705463372403d3e319b2079410281ff19a233844038cd4a85b)))) (q (q (ReplayFast.packedGroup 6 0x33948288ce2846f407c33342058bd2183209bc5010cde13cc5b18cdd285a337c0d68cd50352044c61e829b19b20a9c1028ceb031a04dc8be874b0f561e6c6704205822630f466b80d9035a335436284f30e2e081414c823719c90a66310904f0d5a1934215860c846f1c5c181942d000a040c11b860f0d6219342f4828319a20604846917b00162b82141c1790a9a155c6004237860650b467081eb051108169d88ced00464fca0d6c11703531b140b4c4f30a5104de241847d19c63394310904e826b107c35640cf80ca020411b8cdb19ae0234185803d21d5031620d846a805b07b48d3402399aa30f40c0802319c20314066807124623362011c02d0206008c18c91d2805b0014015801b005a025c67384e119ca1884729402399aa30f466e813509ae040c077802319b2338406783fb026d04ee31186b4826f0e3c66a8401187a04d406684d70206171409b870b0b1214dc88c8cd322e609043b5877121c61ecc0d18de1078a336c16c866111ee0e6c66f40cf99c2100461e8181018a033c9f48cd70c46460c04093fe826f135c2818ce709c23394319854f0d6a33ac3258af4826b0c7c66c80239dc63382002c031000a339409b8cd3027204ec01184d709d2139c2708cef19da339c2cf84ad0cbe1ba43928502804704dc669813519a250f408e80230052040c1418ced040a0a6467781ad09fe03bc0b48ce922a247ac0898cd519ba30f40c0802682d308141418ced053233bc0d68309000a339409a8cd1287a04740b48cd503d21b7c86c9433187905a6102829919de06b41418ced061206a466c800519ca04d46688067287a008c0148b9725564fe461e8cdd23560c5c3e087c321961d342c7816922f90c5e0028ce527f20a64677828319da13fc09b8cd300624d2c2318ce7082e167c25284c719c50a66102828319da008c09b8cd3053233748f58ce9000a33940d48cd90c260c2409a8cd1287a0a240f48cd5172e0ff214cc00519ca06a466c8613050633b41028309026a3344a1e802300520a240f48cd5172e1e0461e93f119d108160d48cd9000a339409a8cd1287a081418b829919dd081607681a919b20014672813519a20474060943f285a33a466e839106320c540b98cef19b61dc43098204862f06a466c813519a250f408e831d19c2336c0fa839323890a66309943683530d1c18d8cdb011a50f418b8cdd285a04d4668806719c207d488690f9023a06a466a90d90fd24db414c8c3c83532e5c61e8347062e0c7c67780d9050633b409b8cd3000a339482993e7035233a4198904a868f0a0c676813719a604ec09c813519a250f408e802f06120d1c677862b035a0a341c79125079307d46704347868e0a7461e80050c6a33921a3c28319da0c2409a8cd1004600a40818ce90f0213c466a80ef03d2044c61e8181050633b409b8cd3000a339409a8cd1287a047486c87bd011e11dc6738ce30b3e411a184c0230052040c078943f01de13c46744283a7ca0f2466e800519ca0a0c6778613061204d4668811d062a336c670839308ca4d0a184c13519a20d1c18442838792337409a8cd103ee50f408e8319218a0a0c0d6c13719a600c4017808d011e336c0d68ce68c5b198c69044978c260a221e4d42d061304d466881f7000a339409b8cd3287a00c401782890c2633bc184808d011e336c673831d035b13e433182d9035a12b2184c13519a250f40fb811d05070a0c892428998da4d94235413799c204dc1448cdc826f04dc677813519a2022c0028ce5287a008c01481030632431418480ef2816045408c8c3d19aa33a40c084db10290c2609b8cef026a33440f7808b000a3394033943d09ae13e4279876519ce33a43e1841b0c62118a144c289285a4f8c66c813519a240ec0028ce5026a334401180290206135c26d80ef19d2044c8a88c3d1dc63352144d42d026e33bc9f18cd9026a33440f7800519ca50f408e8031020603b418e8ce119b60e4c1e482890612068c27384e10b1233b467384ad0d4e44ea09bd3e319b204d4668813719ba50b41418496826f04dc0028ce527c63364309813519a20c547588cda826f001467293e319b2184c09a8cd1026e0d1e1418346826f001467284e927c63364309813519a207bc0458067287a1d8c3b290cb0f8604da24bc00519ca13a409a8cd103de50f404593e319b2184c84b4347800a339409a8cd1023a008c014810301e250fc0778ce909e213b4676875f19cd0c2609a8cd1011607bc08e943d224900161a38309026a33441418004872304d4668802902060e4203fd0770e9201fa1c8c11919c246b41c98cd8868f00c42388005071e04d4668802f01da0a3466c828387263382002c13519a250f408e800509ae13ec27a84ef19da339c67481f7011e50fc8924005a8560a0c66e800519d200c429d8471026a334408e81030722153c67681f702e641dc1a3818119aa454465e4347a85a183c09a8cd1287a4b7466c862d0c6604e46778cd309d60d1a1c8c28319ba50b401884710c1e14ec83d8135287a15ac8b3849720ee4b74184c62719b10a0e0028ce9006211c4011802902060e4408c8ec1100e46cc3404005806211c43078135287a50fc3448ced0a9e33ac5cb8c3d0ed2125c8b3848519ba1dc483b830921961d2466c807b000a0a0a3b4c68919da153c6758135092e41dc8b384850e92) (ReplayFast.packedGroup 6 0x33543f38cdc819f0e3c066817119a204dc0788b97187a4fa466b802322a233540c08fa522f5008e0088ce5172e30f426e84df19da33bc31980ce802305c46688137172e136c27484e719d24544005ccef004633b2002c13701e22e5c61e806502e2334467081f50016443489690f9000a33641c98221002233ca002cb97187a509411a817119a233840fa8b97187a019409b80f100161f743a1828119c6001408190eb2832335466f829104f6335a140cb97187a00fc140400b846a33840b88cd1026e0354002808d011e00040068cdb19ce002c66b823926aa338c140874321ca08849f48cd8850304dc0788b97187a0014081830900f245441fe400b801605c46688ce127c633641c986af0f2641dc6794235846a4f9213dc13701b64ff49a88ce4846b04dc0b88cd104ee3384078800502061c2c81d83ad19a60dac0d785a7036d05c609b80f1172e30f40328005020608d408c811519d2335413d87b9054a0a04a0c818d02e233ac66c855519c233940f5830f08f62062140c28119b250ec1408cd905120e3c09b8235052a1c2c0788b97187a1e6466b829f10d10a9609b93eb04690a561408cd904f64394144838f0f42336c11a918b19ae1abc6704289820600140bc427b846a0d443a18137046a045466a811919d203c45cb8c3d051233ac2aa855119ca33b426d81ed287609ea144c485282908d611a8ce50ac233b42aa8ceb0512171c6744289846a33942b08ced0aaa33ac09b81170b92335211accdd0502336418182890e861ee48728235052a125c8f0801508cd0a5614487430f7208d466e828119b20c0c5cb813721ca0014674811b09b6118c00a827d071e460211ac2890e8633741408cd906062e5c61e847b08fa33a467584970aa208d46764289800a040c0bc8b97187a33741408cd9026e03c406a80d3000a0e3c385828919da156c2a88ceb08fa0e6c03e8cd7007e0a9411d90df19c50a261818b97187a04dc273827b03da33548a893f908ca163c0038d710f2d09ee09b80f1172e30f40328289092e33a423d827a8503001408193f502f109ee8d5800108c908d627387b9026e03c45cb8c3d00ca11a4235847b001e454414a87dc826f338409b827b0792339209bc13719d20a04a0e93e319b20c0c5cb8c3d285a0014081823519c600fc240830923221d0c00690e504fa0e3c2ae8ce0846b09ec672841f046a336c04a813719d209ec6728073283a040c161847101de338418e859885873384a0e93e319b20c0ca168b97187a019413d8ce509ea339c27d8ced234e1e8c09b8ce909fa33bc35d833307fe363c5978cd4846b04dc674828104f63394a0e93e319b20c0c5cb8c3d285a01940468235248246ec886860f22da1f5c894830919c6107c80f8df919ce33bc32986bb217e0b0c34583e719c10c2601f848127f504de09b827b19ca12b418d8ce7011e0c2430e8ce0861350749f18cd9060650b418d8ce7011e2e5c61e806505021d943e58cef18ca1e8c13d8ce509de1594081860f20a211c41848ce3082a33ac01f855521d633440c085b919a91876140941d27c63364181942d000a040c84b838f0abb0e4ca0b44ad99c20f260fa81f927d90c6e13d8ce5203e183c670827b19ca0a04a0e942d27c63364181921519a2157421384ef0c4a0a96002810302f20e7466f4281a83a4f8c66c8303285a2e5c61e8281054a0c5e18b8ce0854b135c13d8ce500e6040ca178cef054a33b426e84e319d2339c87d901f0d3214a2152c27b06350a0613d8ce50ac24ec4676427b8c560f2413d861d19c109ee1528ce9172e30f4a0e942d27c633641818497026e33bc13d847719c60a043cb87b52212339c27692ef095a193c62844978c26125a315c4e109ce339c67682a519d213c45cb8c3d0c5611dc9f785228c570a94674941d27c633641818b97187a50b463e8497826e33ba1e4d41d27c63364181942d079233bc274849687930a9409b8ce8854b1164a0e93e319b20c0c5cb8c3d285a040c9f882a508f6136c677862b19b6025418e80ef00de33441e487ed0c6118ae3158ce08b37166c0d8463180ca46aa315d3e319b208d404684db172e30f423d941d060650b403291ab09b62e5c61e847b283a4f8c66c83030c3a09f43cb90e50e864cc40038d708c3b07d4668838f27c116e6183912707fe0ccc35c86710a4212bc249455f85b60cba26cc30127ed12b6260852488cb11ec9fd43fda83233521fdc22f007a4fec12b878b0e950d1e183910c8637153c67242bd89b611cc77f42a599ca33641528cd7057a33bc9f8942a854b0c0c035943f09ae0a9467784f909fe339c676808f083618c48708005020607dc6688b97187a4d2c3e087c321961d341a384d8857b0c0c19084f919ce13fc6768631011e50fc26b85b9187a00f4a009191052b07b466a40cf852a153c675848509f601c4032810319ba15842af8cd122ce18743a1912921de0c6c15e8cd30126033c077431ba87e0c6c18f8ce119b633bc0fa808d227905c60c09404819f0fec2b980050206337466f80cf22ce0e7c0bc40cf8522335c3a587ab000a33840b88cd1073e47a406781eb19a905c63a18ce10522335c3a587ab21de07d4067838f02e1033e07880d9019e0a34040941b19b645443998cd487f750441cdc03d072303c403e4347871e05e218bccd103ea46a2184c47d0906)) (q (ReplayFast.packedGroup 6 0x33ce1d890aa99df13e46f94ced893e1cb2675d043091a4d12674c5792585339e2bc85751291339610181b299c715e42ba892099c31c0c20f8c3508e1337e04c8e2699bb37ec87f90f299b739545a84cd9842e219a649c5e70c19219e43385d0941705d409e49f3a05248da4f4c05f192509964f589e884b30964132803493d727cc50583f513d5335e66b81492749335e496814f12ad335610a91e693e70f9c1f189f299a710f428785750a8e17540e084be99a3051c71a92c099833f047c886bb1f8932fe2209310997b190c80f42f5852e390c17a4cb7861e0c2c7994cb59d8e3b246348ea91d9a3b9c20b804b0d9131b64c5821512552bc6490821713fd2b8e5718af098cb1a4c9e14c358b82454a0dac13903691ed60f387b4980307a48b94b3f89be4722484c4e112112b5625894208bbb04642ee4ad389b650d2319c633283d008e08c8022959b0ed46f24ac781e64dca55fc34905ed2ace01c9382954f13e49a04a9b83764d2231ac1db0c69197e0e7865e8f5b1c0c3d64a8b81124dc24f0c10d275d0836239820c8ef7047c3bd495380d635d23f2c4271f451e5e00e8e0a8abf13bc3c843118212311a0cac10903290af602d90a680870b7c9be4025804a0af46af4025845e0094872874300861194651835f055e3e6a15ec22f004a1e5c3e18613057a3f3489687a70622092c13b89531fbe13243f28f9b0566041435d855f24f9254e11780250f2e1f0c309919b220a328a3f2c6131cfe43943a187e5000e11944a947e58c2639fc3cb87c30fca254e1578ca28b37080c09681d70b35226618e86631c1111d60fc871d11310b0e1618b3f08fa11e423a8cb685870b0c4a9848308fe32fa4a9d013090a32d2161c2c32029111e2238fd48e4b107c22946798aee14bc8ea87250b210c9619286790d7d1a0e4a986831c262b52341c9e115661a0c2878aa68d072a9c4f08ab30d062b1c2908a7f0c92113a341c683186a2a6a4f0c5a913c11b562a086d50bf927863258ad313c21a0c54d8c6515164932424c3b50f511a0e3418c6d0d0615cc34bc6fd21391a0e56689e10b521a5c5698ab30d062b5455f884915af31f4949484995661a5c569851310912afe56b8ab30d2e2b4c2898c01157e32662d885ce98032b34940468398021a5c56985130b9e16b4456868298fb19bc9734acd92a6084c34b8ad30baa2a2e28b8aa68d2f4a546328ea10e1a42bc56b86f1159a2a2c34b8daa98cb31945534c6d8aee2b52632c58312a5317e38b8ecc98a319bc62f4c498e0a30f6783836b225d164e0cb8592958f191431f8ac71c0e2b3261ac5730baa085c4a947e1a60e1f848184c019d422b5a161c2c320412e5e1a0924a96ef053c0e34b6396c630c433e8c3496c719cc33a8c2e95c330cc61d867118712ae66d18c988e73022403280f324511776279873886bf08bc03482e3008602243c785dd0ea21d0439a91ef06be09524f1c7070ad9263e1f9817892e31a7c396495b8cda199c18e86b4924f017422a481986ea10a240ac56d0256296a124c2cf0491201e1ad837c8fdf41742a88e408fdb3abc707818118f11fa610890ac8fcf0e1c37087188faf176446147a98f521caa3e5d25314751f0633786bb079e1cba3dec4410a8d1ede0c0818318911b7e26d86de8f6b061c9a747b1a1aa17e484c801f02b11ebe9c58e988f53103c20692ab0e511e860398dfc8f37017490484548f33007c017815a8f272a8c3c5c443153d12f60ab815509791e0602e91168edf249c0a4814f12a11da63498daa8ecb4e2c0bc475f87c60fd45bb473389da1292392c4b10b9d1b2623284db244d1a6615d92fe8d2304c48df468b877e058a344c12d03611a0602a92688cbf04b40fd81b08c6b042405bc055016d18c61d990aa8c574d8c1128ece8c3b30dc37445b98d260cc22ccc66d05f613e46fa458f80660b4416b831d08bd159616582fa8abb42c438c813f0ae6151a256cc0b240e301224bc1571e51119e349872887fb1a4499143cda6ae016c9ac43c9856a0f321d7c2630bc10e6e1b19357075e451420643518292052c4f143479c5e37440be8ca086674a14791431b83f64e3a18bc1f921850b0e59f848119810a969d99298853f07ec11142958232416a148d21d201d0a261b481551ea90a0633886bc84f70b2c3364235893e19b2110c387071a04bc02a81e102b505c626e81f90fb904de0ae9064823704b49a9410382020d1a067c95b131e0fb41fa897080470c6436483548023131480c802124c9002e20486b509f219b2002caf51ba5000e9f28cdf00060c0c1568cdc800705c409b80f1172e30f4002801119ca000c8a884dd004633b466c854f062d000e0028b97020604dc08d800b19ce33540088ce502e2334461e822119b2000c3a190ef21ca407c307940d0fd1002e0b88cd1172e1394271800a800733541108cd902e233445cb8c3d0302040c09b811b019e00140088ce501e201e4140800319c6414430793d925b90886a08817119a22e5c61e81810206337409b80f122f61d2c3d5822119b61ccc6704221819e00140088ce50c4e0202081c005019a05c4668813701e22e5c61e8119022a33a466a8023030233649188ce0819f00141c780cf19b2040c26e8ced00223394066817119a204dc0788b97187a434c2a79166820705c46688137172e30f467491510232) (q (ReplayFast.packedGroup 6 0x17dc5df886b0fbe2f44244848d12e22f5a34fc0850b4e2f2475f8bab176e14bc34f8bc5206e40f496b8afe91bf098c794914b13291a7e5db90af0cf22f0c2d690370d3e467c57f48d1978e2db45078bab042a2c820cbcbdb176617dc0cb4891a2e2295a447c4890b450216042888d8e06391a41cc32924ed1c3694583bf1551164638285908de31c3436786f111862bea403caf524991bae5b488a116e91b6e81b8afe8c630ebc528459391be22420cbc513202d02160cb864b01090f4e3708466876740dc4f6439b9a421ca21bec243142102162c98085032e0ecc36d839b0dd60f4c5508a4f13260d6c0a5825306f90f4e04281970766164c36d839b0a5e20e482e85730b520f4c961863087a724dc4a4892107a6053c4034839832e0f041d946eb976e26542d48ce9141d0e6e0cb83b30b2600641de86f9073600dc3d445938766065c04285a90db620e42c986ea8c6327646718630907302140cb8839076521262a883a690730ef42d482630e223d64058912a8db716a45a289f70a5e1b6c547814f1e6a150c1ac857321522b7a36dc973077a41742b985a913ee4b0c5a243b3832e021441c83b30b521b6c375caa12326283236dc3b30b2716a429786db0b26276499d89208db714bc36d852f0b251b6e2d489d9157e23c42b986319cce24821d9c6eb07662ef45b5888f149d0ece424863116e60ecc58283e30b5247d450a43b3a0b215cc1d9852f0a8604fc85546318a5e164c318852f0b520d844e889ff2596234436d90310cde122450982b50cd518c629785930a5e18c455f4849978e2db44478a508dd71bac5b58ad7075e335457e46eb8a5e1baa2c9c8db0b2520e65a28b4d167214bc41c8a8f1092053c2d489f6909321c42a18adf0ae60ee482e48398a5e1bac4478a3c8dd7098c4464631a0b2440c3184591803221220cbc0850b22215c0cb8bbe8db7176c41c86db0cde1baa0cbc5a9142e065c85285ad1c992b5e2d48a0c957f16a44f648d981660bea46ad3010d7d234e5e48ebf0e2522d65c48712911716a450b459190ae2d3a042c5910c9602122c8c0850b2219045d9923b175921d61258abe8b2316445db8bbf113619462bb888a8b23021432085910886230c43586cf1e2a2f422c8c651010a2f242978591178a123481e90430b5a23ec5e186ef0bbe46346224591979214bc91d8bc311f64e142d684890b2119465a38b4f168a110c2bb91d4810b22d43288ba90c860212328c65124e2194443a88b5255a21ac3218bcc8ca321d45e28bb7091a14bc5e390430b5a218c3288bc2916b22d442b8bb2916b21d445a88d3088623244508bd691a72f145e48bc7176e1234297903d0326065c507857723b62c846ec813f041202640f148b5969649c45a348a19142230a43ac8d50c86235443a8ba9010b14bc5d58bad0bb22104125888d153e021457d88f10ae6399c4c8488d877e0e3488187e690eb236422188d311aa236443a888d116a110c4358b6f23aa180c2b9824b11e24e6458048b5916a15cc9994875888621d246cc8d911a9278e00c86f907821ea246fc5ad15ad23665e38c7d2135235632687018e021a7c39448d390d62ee2468d2cb1c961642446c443111922d637c909c911b22344358a530d8e2a92446d1d50ae60efc82e487590d62d22402c2cb257209ea37dd19902160d522fbc91717910f4e4a4825313290dce1b9836502b1059e00c85f681cb1a7c99140738b7a3902037c5bd0ad501b600c8157198d006603686fb07821bec0b385ad00324894039806f0dfa15c4072852d07a60e2200cd2250df601cc03786fd02ce16b42b8852d003220147338874900742d43264435882e10d228ac2090ba90d4e13782fc81cf31a465285cb19410396039806f24a1038e28a90dc81ab43943a1933080e3136c231406d80da006444688d080db00640388d6f00322234468806d00e3190c46c406d80e2006444682ad01ce039407180d500e601bc40189e3116a14dc46f8ef306a601b498648b580e601bc8ac92370b5a3142401c01911a101b607180d50452223400c88b5042e15e4039806d1d6a31c47768ef11d861384401488da47601c400c9213077e0ee44468ed726764c32466c0b305f90306060807a8e4f4cd4718407180e21bee9098e13261901c68e1864b24f622d4393801911aa468c03980710cde19d433988d10df6234a393d2190c861924325807100da006499288d1119a3bfc15983210df24b3c39385ad02cd3bfe12588409de701cc0388ee78bde1a7c8b04c5180e601c462891a09dc71ba41ea93789d9f4bec3d44eb18cce19b418e93788cab195435e4ea98e0a3aa23d7c7af06613aa623380169d3312cc3f14e7f81263c2a558c793087a2ac24efc09d00050aae4ef800f0555343e044808f1a1d34e61398d389c6b02340478f8a8f1b1e3494f860c988f134c6234e2784f613e47244e0b8bd23bca6feca9b249235e26fac2cb05f1374e33b83a49b4713e498c4c4b812a312a5f5c0fd00ca0c1c27490ea93fb2eb42208bea93d7035c075852884cb09944f589fc8cab12c432a49f393e6419a6cec5370ad5366678e8a7a86a30d44495814f12a91f3626f87cc9b1f1ca4955872a836b16940da4d79807603ec0c380789aeb0234180910c96c7046429440259fda3c647f28fd7004a3d2a570cb6315c135c648491b52695) (ReplayFast.packedGroup 6 0xd24121473d8f561cf25d4c15d00052d6e4148b5a97472ccc0ad4b6b8a762daa34ec69d1b552e2613585e084db0dac82b425d84da097401a452781b203b42934abf88962afa5b9c5e917452dae38592a0969b0854502451f8bd627ca28ec51f0a3a03ba5a2c3d709a924f684c8b32813b24944d1809d12792cf61b18b3d21322e8a123c2470cd510762d3841d15b92ce606b80db0b892bf602a82fc93ef08544fb4aed9c5e060465046ab915a13fc6d546a98d561aa40774adf876a4a0a56bc30502e12afe4248a12897b0eec85883652112096c1348abf097a27fa55fc6912569165629c859493ff0d9484483bb119f09a41ed90b1113704b40ad485584222152447c3f5119d21d644d88ff010a2f7c5e48b07169e293c4ff8a1707ea233c5df86f510ea295c39185ad0b4a14dc8a189171766064c447927e90eb169448b9387056a21d43014a8f97ae20a452b4a4f91fe2d3c583808517be2dd44ff8a1707ea427a4ffc8ff010a2f7c5a78b0707ea1bd4963837c93c70d049af8f589137021444d88ffa16602148ef8b08914319cc864489b97be2f6c5838b4f270e0ad49d0866f0cea19cc5e8939f17ad1a8e2d48bb28d431a8435180ee8ebf226c576889b0ebe2ce244dccdb07c6395458447afa37a0b5a1d6d1130759126645690590aa21262312c4290c491a7e1e08a148c5f39743944619866a0d0c0774337834a0cda2c8c5c101dd15762c68d708a6714cc2ae84b30962355a2aecfc9096e356a299cd5d1fba12d47e5449fa71606da1d9cc551d8507365fd876081cb1ac43974085810a039497d89e303990cfe44d8bb6839b021407281cd0766161c97d85910f5e4e2c3d6833f0822042472685bd0e06285419885b9054e40d497a8207079606c42b680310d59126e3cc838a87670d3c121d2fb25c61eba0e6caf50486021497d85870b521c0c7268331271617042de888501de127c0e6899d142e334455541cd810a039412185a90e0628542c38e4d06624e2c2de85c125f62214077849f02ba0ffc1e28591039a10441d9855d093646042ad864d0c324b6224fc36519ee1fec88981b107964bc483f802f00621ba47ba862f0bf1126e6ed8d930c9a0a6c0fa860f07ee36fa121c69f0b25073697d834d11fd042e08580ba81cb127c0728b8916ea2db44508b690b5216945b5852f13fe4b044c140e581ca192c07280850a66073470a8577048616a450b93a91c8a126c79a40198032312a51ec0191cfd285600c8ece9427006469c42bd80320af2506c0191b1d096600c825893db006495e47a980321ea219ec01906791a4600c86908b2b00642ca44bd803212f230ec0190c391ebe00c87ae93a3006487d49cf8032437a4c9c01926a9246600c89ce869700641a548ff8032473a1b8c01906e10cde00c833691f7006495548df80323542468c01923b9098600c826090cf006461b484980322fa204dc01901351e4e00c92fc8e1b00648d946f18032465219cc01906711b6e00c8c5a867f006419f467980324112077c01901dd00d600c8034848715dc2fb82430c6349b450b424397661c0c2d38bbf0a5e33ac2338bd6839b14cc1218aab0c6216a450b93a9042a49342808871039918c62fb854723aa4ea41bec5a7177d090e07286db010a0df42d39037215e18c42d686791e0e090c0c990a5177119e657d8afd206e42bc33c85ad0c6114ce57a85330b521c0c3788a17042a219a378c0e50a661b6e2d4837da06e42bc31885ad1ec60df2299caf50a66164a318c8fb115a2c022c9c7031c8e16aa299c5a70a6617dc5f145338a66021407285931d521bc22c9c01901ca02141b289190f5a3e1c19c870311fe03bc05392d28a6703940428bc90a663aa436d4533810a169c5db88df1791127e32580e489370d5c85d449986ca1be481240e58a6603945b9849913fe260c2bc859316d24b0429785a516d512660728b730a6616a45b489830af2164a072c0e50c621c3429941cd839a02642e8854723ae16b421988ad09aa2bf424f8499093646da386c6f9010a08940ae870d0f2625240a7887112be0dac45688f1077221223c9c21102921e4c9458f7f100f16945504793889e36b494587928e1b276494589208c6303943188bc7142a266c0a485790e1a15e4960852f0b4a2ef2386c4450a8d18c629980850e1a18c44038839126d201e108814923fe071a386c0e50a66021457886311a6e2742375c36527123902363c643132d15760a781491291039629980850b521bac07284450aba2aa4945899a8abb1be44cd870d0ab9039629980850b521bac46880e5100e264c22186c72672164a4c9c94926124caa403ca9f149a094c943902d25aa2bea072c8d10b521bac0728a9f25162642072c0850fae03944c9928b100d264e938868281cb0b2c07288f31602265c99d8aa491a314cc04283650c62005c45a80191f0e0efc83a8e11216122d62fa9328900f49c44cc46eb8b522f1c5d5851326562652345c443132118c61b2868a8a6714cc45a8b748a6718c4375869f010a215c5ed8af5142e085438185d10b5a14cc4038aab2752475c2d28bbe900f08541b28d3714ae0f6416582b50b762f5a318cb6d17921a7c5078e9f1546085475f8bc7206e34dc3188afe8dd71a7c46886eb0d3e215c5ed8bb3142e144c40348d19d7e234234fc5a70b521a7c42b8bdb1766)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x88619d864b053216941dd8221077a19e4628422184c608847ac43bd87760cec1e68299077a27fc3fb86fd17d239cc4d28ec30d6a10341a682a30de2463c111838d070e0d2485c86e70dca444426a911d0ae10f36321833b86760d8c1e6935926ae0eec64a434f8122025c06980e117f50cee1dd833b08263e5c14c433b869e0cec3be833b0c4e200c1dd846d097a0e341c483690135189e04a80911f0e0be401b44bd90060cec1dd846f00b60e0c12d861b0b2911be31382b28677200c14c83bb1d6a12f419d838d071245341b487a109aa109c04d433b8532200c75a84bd08de0cea25ec01b0122025c7c3803709aa20c4645433ba03e0cec1a092bf097a09ac1348c8b09aa27ac76044bda03e0eec1c38a4b0f422d12237c80308de2d8c1dd833b06824afc52f84bd0532200c38383bb0dce1b943d0937909aa18842d2911c90074e743fb89ab10061b9c6a34a4b87763afc32649ab8e0e0eec525825b04d22c144d58388960b1c1c34885871029292e38383bb070e26ae3738d0a85330eec64b82988b7f39544d54299853216fc52583bb071a44ac0108be922b92bee58286c3160a144c57d45bf8b7e292e1dd8679854610322dfc3bb05324e741c6912b0042006c1c386e50dce0d2483a8643081a0cec1a6834105a20ef437e8be901de002c25385ab0b7e15c410385a28ad7161c8958021205211c47b1856a8533292c15182990cf21fdc9ce83bb070e1b943d0860d0c9919e614c8a4b0fee4e741dd82a30c9a0e1c33c8d478dc2342e1b48d6e8533292c9ce83bb1a160cec25e870706821484151863d0c360a641c3844f10ea1b9c9bc858715ea19a442b925914fe40ac80b8f8f2046194c7784d0ba73a12f429083bb0c7a113c7f64a4ba73a292c3bec77d04d619323bec3bb070e0acc1b3877c94971fdc9ce8521077612f4525838d0712351c134844f10ea219c236844694971fdc525805b0706096c34885871a15292e38383bb070e0acc37386270826161c5254dada0fa104a3bec77d05192fa683e89a48f432fa43d04c83a4b2396480f4bfd97fa320a6d0c03f0d91325e9ab9359079a0d8c64ac22b0e1626aa647c3bb081911fe64b847f090612147d4447f992a11fc6474c979e2a325a2f9c5f3006212aa691d00b09023fda685c707210a2052654cca9195732ac23b84811ffd32a67fa8ca908f63fc23cfc5ef0b2917ae691879f08ee342c00185eb037a36822cacf0d0b2a00d2371d01f1bf23baa2f5cdad08ee36ba0e6c6e30dca1b742f5851f0716073440a4f6381d61d82733c03108a9349e28f860c99f74ef47b14c5d9c9e44d462e4a7d9cce29f23dbccfb0f6e349a0cbc521032d403e5ed851317653e462d4844e995f266c2898990995732ac2398cae9d673acc7c84f8b9f1631e27fec17d1c553fb622388749fbf111c042477d9d86102a398c77d0e61269e2878517134d3f5e4cf8ea113393f367a581851c1d3ede22784550842117c01885f50cda0c74168815b21613e96a13919101e635727d1c8ff13393d6e4f585dd13a21cb2640c99b132e267c33a8f9a98f7237c3364bfd97fa32042418f5a97fb121423f8c7a94ff145c53f8bfc9f3725cc4af93a1133d3e467eb924519453e2e7a2847b1e91002e00586689eff0c741684f6f8cd219ac04b81669ec7448c1c64f23889e111a78ad38d1f6d3bfe261922c99073bfc6414f0b81e603ec68e4eff9eba12047b74ef39df634d41708f329de310f45fc4ed7806200840ad4ecfa2560e32761c0d901d2088a75fc44b1ff93ad62778b629ccf238c53b4bcf807600e4001477d8efa2f3a223c4471cce436c6504eb39d66328423c8c9c9d6711f49214ea98a420b0a1dec3bd134a3904206811520a52f763728430979f2f3c5ee4e7f8a1e2ff2739cb6323f6104a733d20308e6326a72ac3870712016c1154e4b86321ac2723c05d124e00c40ad4e45a0fa47ea137d20504de3146628838c831f34140c788229c63145c9154e1188821b52398c73117b131c68178c7099ff100467f8e0c8ddb18f421cc6ed0e1d0c7e18f872880df14dc381806e81c710e40714dfd86ce364a678ccf106724e540774d938dc20e6a19ec33d0d99363e15a93869ae311b46b7c58714b535464898da89a734264917493d927a056a687c6e1175916462e1859099d70d146164ce3849630b617b82fd01024d7a53ccc2d065229e266dc217140d280e50182151ce518a661a86288a3f179c28f44bd9f0e12f2021c0f30085031e06480c68dbf03ec36f4c358e0630d25e5c085179533560458d0e8b3307740ae43b78b3219a2152c3b70549334603290f0853313f414c4cc7824a3aca3e6c3070f992216074888498fb10f492f46c988f61b22063c0c721152586080940887ef07d41fb4371a5f60dc2130c26112c1280e50182171249316e288903298ab1e5c1d44c5180ba44aa17ac055009e0bd415948d984c61c440b1836711b244ac0588c4b85fa312c17d48d991b22334625c33505b1311622d92b6986f116c9684bfb8a5213525f4c26900ba0e323c0c365222e1e041348f2897c719cc42848cf919e41d25dec67318410b363fd8cf7034a0b340774b298b1a37f2572cae5165124364b0826904b624325d6c6e706d2296a4b0c387071a055c433490d80da219c1c4449b921a258223ac4eb08e90d261b3849a8487) (ReplayFast.packedGroup 6 0x3f023fec85715c230cc5ce91a316551fce220884122ea30ba3cbc43d08822fc2315cb0717be2a3c5a74625905230922fec517201d17ae10a898c8b7f1cc47e245538f2e05e2237c8ff16ea2c1c1f68bde85eb155422342c78a96154c31241b58bb211042fe413ba01632c423d9000813b0884112809d01a63e1c1dd813b1d8a480407080dd044a17140da8ab91c66222445488b2836b1ff440f8801111e203209dd2010122024c83280cf1a121fca04ec22110ae02740b186e106ca04ec38c846e8277027438882632256058c1b2879f10f604ec46c852104de314411082250ae6161c32181b513560bd419088ed019e269c76d86c318d906d62aa84090a42111c499409d813a0d94467409d827602740da83890dc2088438c885708dd06d6163822110ae06d4325846f95ea3f0c574862a836b088442b8225036a0a44067846f0c92190c2df826902b6426437e8b328b7f0e1c89586e70dc20da40108a4a88df250c4bf896d23fa271a0dac799044239543b086e107062eb406b8814813b04ec04e838d07120aa4134836904960f342c38649044215cc112846f036a16942df80b5229a035c359810d02f241944d580cf1c22224a2dfc3cd044a16fc832817913d617aa2dfc225019e16fc684892f1252247c414891c8bd70f342c3855502f24a944ff86430bd624ce398875f1f8917ae11285eb126a10cc3018893940624cc14c446f8b0e19241e68221089e02f42378a5f135511be2908221044a081c2aa81790bd64a943af86431a121cc45788ee0813b0274163c04f055244aa04ec13b013a09a42c3864902b61bf45d186432131027611083cd0b0e192416389ab0f321bf41c38c5122561b9c0108055013a2574449857107ae3ad42374893852a416c15980d9112526ae112875f15723e6c4cd89990ce6267a4aec64313ed02761e68573044a14844d5809d135623b655c8e1115c5205607489ff08de2512163c799044239543b0838301d2035c4764237842a260a09dc221044a04ec0b182630e221b9c37086e506d20d943cf887b22563144137802100aa0bec17e82c7068608dc40a829112ba21d43218c8092bb089414880cf0dc21b9c4ae8a4b94b640a49ad495d8c863d6c57a8434902b1d8440a80eb13d611c43218af51ec2293a21acd23196108de11082250b0e10d411b8643149627dc4ae4a4ba0b60f5c2b849f789aa407c22342378b0e14844d584470c861ab411b49ab8a421d7c55c8991195e26542218ff4886b0c8411085550ec227ac4d584d50cc60a5c223875f1e1e3eec7a08fbd086a3f124d5c76113d6155415a82251356111c57d8a4b206227dc65a4a4b96da2da43eb8b6e90f7098c3208cea8f3f0eec882811105f914ce236895a827704ec325887a879b192c2c3413b827609a429988030712056c0968e5504d6096c7db82210f3e0f341ed864304d2056c0988031048e286e37e88148f3f056c098812d0b4a00c411285870dfa1e7c1ed82470ae2415459c917f088e25763af8ab91901200e1b288670b1e200a299c87b0c9614ca3ddc75f1f8514ce43d8457027609ac290822110f609a405e825b1f6e092c37e8a4b0f76219c01a83890f3e04b459985d707b614cc3af8a1b1d1610144ae8d5494372db45b484430c0114ce1358269017a092c15485730a42111c2a7901f15ba17fc2998a1a848f11c46fc901f01da091a3ddc22104d209ac112803102b629d41549065195e24dc4ca89910f76248253ac22104d200c40ad90b1017a09ac12d8fb70552297e290822520ca027606789a71fea35a4220809c949708941038e550f2e15442aa86e506ca0e0c4338179241e035c251917f0bd61d7c684936b15e23b7a4aec1bd15e121ee09d82690b0e21ec57a8221044a0aa414882a30526257243dce550dce1b84372836510ce21ec5d6419791fe065a1e6c13b04d609a412d864d079a219c3cf43cd8a720f3432646958d2a199a4aecb830e4e25724ffc0e901ae0d524d2c20707b524d62f584330c062b8a2f5c5eb04ca32a22b5cb4d131104ee1c6838720ea04bc37386e106ce04ec325912b009e35bc2b5846f2222396209dcc51071a44ac0278021044241d41c383670dca1b84373812f044a04ec06c80d701b60b440bc89350b4a14844ff8471134a033c52549a58a4226924ffc221040a41d41128a5f019e190c4ff4a5f852226ae3218586926b4cbc33485870c861ad209dc205044a24d42d28521027626ac06789ff0c8625140768471149732a464049ff8a42293c2c38af5134e402a4d5c5210522161c321894501da11c44d2c4470ebe2ae24a2c355275904ee09d8178926b04ec0bc932f0b0e24d407688ed86aa23b249ac5c501de15c48cc846f08e104ee07480eb05a20d54334813b056524ce75e8ee10d763b6a43dc4271d6120c638186a510f5200e372849d10cd1fde57086be867705e419d400b85a2002a336c5f51ede08f435a449d893a19b23d0c67117791df62bc89c28cf328a44e192c3181d189e5158c1719d2272a2dfc933126a24ec4478944877745fc82f804f071908861dd8221055208841c69123270112f65e68bd51e3a2f621e6c0310e0e35c21dec1dd216108861108c8e86771b8437392110ae108861518220853329d414c8b2484430eec110902707190a666148b5b184508861dd833b0dfa08849ab83630b7d)) (q (ReplayFast.packedGroup 6 0x391c4d283c50b0e2bd423783db113604b42cd81b100aa07944f5847f17fa31741818d4b07260fdc063909708023be426e8ef4813b2bd42c38377149e16a4112809d1eae3e9c76e8f2119620c0c117803d23c21e3c872835f0e821d0c6b582551af24e4c16d8ddb030242e43b08e38832f002c1df852115ea161c22781970e26099653f8797202d08f680f824700661c9a0eec68b13290276132809d0af506d65ae82bb14ed038657a8e10813b05240674083847a2d4a015c9c30cea2732005c00b06ca02747c3890d134a058c00b85f50056020c3338d45084e0f342b44083801602741b28163002e3e1c48685f5010614e47ce4083801641d41358f8706ca027412d8269121a058c00b85f50b2a1932015c09d0b520274005802b0c9641d4135844f0c861acc7c3890d06ca058c00b85f507b20b3455384fd241d00ae04e800b06ca2bd42c389a520ea09ac7c3890d055200ac36285a9077a113c1488f611fad00ae32686210c3e16a42118ea9032d002e04e800b121a08842d385a923a2025400d802901063dbc42b82990c920384069852308a2037c04b802b0c96190c0da835508e20a3419f81dd077632aa14cc90311d24a9c315423d97022c4c531925517f1002e005887b0442020c11e86470c96293c32088570b1e0a3e220886b119230ba11ec021006200cc22f87271ede1284168911101b2148c36641dd9ff63fc47be8ff31f423d44329861314f22e62005c09d0b520274041800b0c4a107c2368221047a10b432481dd036a0a3c131879f0e2219243f385210ae6169c14c8bcb178a2eac5e392eb176d0a6609f881523ae12b2147c221013a002c041862508da08f4216864903ba098c3f381b50ae638442df41dd813a020c0058625083e11b411e81dd0442020c2168649036a14843f3824b0552203444785750869077604e80830016189420f846d044208f4216864900660b5c290854f0b4e06d419f81dd04960a8c29081b5097a330414c41dd871a0774147880105310a3e2208ff51ff2172c76a423d8856199a005c00b0106027411e842d0c923e440058083047a10b43248521067608842998163070e0a3c12582a905861d7c21745338dce2f72147c09d0106002c11e842d0e2a19242908221006200cc16b85a7036a0cfc65482a9051e14ca19fc5210e620cfc8068ffb1f02223c95684b116862932216c22110ae2ffc570858715ea404211ec6430be208f431e844e867f1d7c35b433b813a002c19d81630dc210b42d385f286771484041833b0c861924210842d0912002c11086370d2a1adc19f8ca88d6f1cc444790c91ff6110c5d7469584421d7c161833f85520cfa31bc33b0c92002c01985210c860274210842d044200c438a85a7095206d429980ed01b632a44a2824b085f12f4447433b884210bc041800b0442215c5ff8521047a2b84801900d1ff611cc807400b810617d4333833b0c861084336842d001618dc15487e68c6f148411082c3067e092c444433f94360e32005c33b0a42190c210866d094610b411080310ae61c54299800b0e2204fc0da8ca9067d14ce1dd80d716724a72005c33b0e2a365c321800a8677108433680830a661932005c4a10bea00c4019809d001603a419d4533884217d411ec521044218f452787070c6e0a742c382c2810702742d4809d01061894299890d0056025400d80292402066c2d391d10d2a215c11e8643121e240c474886d115e386c44e4695812a037c27e9121270a11c2299c09d01061894019842b0a661a5432580331a422cb4110885717fe00cc690841f004213f43238a4f0f2e3fcc7be846d17da1adc87b80b906323fd46b28fa109660b7c5314695a70a1a541318cea8a67020c04e85330c421022299c42b0c4a13f4299466d84d60812312c097084e24322c7cb5d18562c9c3128a768a7b151c29e85408aa717d424ec58f0939020e04185a90139020e041864b0aa508f6486823d01be1ada2a9c0830c92113c04186430aa619b404e46b381b2036c35a466d88121acc1c3838904b609a40aa866d27a2207c486466d8812059c33080df0cd91ace37386e508624f4448640838b0e020c6878162810702742c386b301051c9e2fa86948d670884362864715ea113c52782c311b20eec1c6838701b2035c0aa86e70dc24de40bc87268107088404e85870aa62bd429087bb119e0aa41dd838d070e034c06c80830d66055437386e506ce24341688c7b0861233e110813b1153215c5ff45538aa6027404b890d006618b4596871104c62a9c17dc1e105f5154e4a7809d012e24344548d97070e09ac2108221119e1c1c2c385530d8a236652782a90585154e27c86b5081203a42518553227615a2467c421103d22a637088a917591c9e39388b38d8a1482393c2210586441467d82af053a0aa45c187271a6228d2454c8a90dc2027404b890d085a00c427c8d6f079a190c35a840901d2128c89d48a98dc2027404b890d085a00c401984f9129e15c42d38179095203a46b783cd0c86002a449c59b07b52226444888f97862f1c5e58aff24a62db219fc5f50a86151c8eb852d0862128c19f48898c06210422189fc903f1bf45194197889e065a40accb31ff6120480647bda7920bda2bdcae30af61ef225ed1f70c06110425e480da3ee4ab4301457b8af62ffa0dac75f15c606d457248018a2e) (q (ReplayFast.packedGroup 6 0xec404e83bf050e0ecc32643d3941226346748b8c87671a4c366933f0ccd0a1e153838b06d21b941d942498492169c1d88287049202741df83bb18ca19321ddd2db0cd90d86232836087671b8437383b2850f0a9c79483b1013a0e2c1e986e1050d092614d82a7076202741dd8f8706ca3ca42d5849702aa059c124806c86c345c41b0840487670ec41df866d076635ba1ddc3b1013a0eec2338287877e0a1c326446588de119221cca2b16ca272c21c8ba488df085c1cc446da30a1ca2143c66d0bd20ecc1438381186d0a1e2f482a70cda0ec404e83bf07160d9c1b4828688cb101469b8a3f07c628ea21cc7e9182d10b6334866b0bea12921f0c55b0e550ef60d982030e550eee1d8870301390e664bf83e312d90d861dd8942867f128435286668677269c6574299807a1192143c2870e0619a433382d11ade03b474e4287a1264c5438186a70d4a0b448838e9d1add09862f493cd04c20e1c21084230dc23ac212ac29306c60fca11ec167093a00d210cc705050e0e92107c27703ab176430b413b882e3682067c56f12e101b645a806c813b0274323800b077e07540678857013a04ec107823d056a2cb46b9420f8276088400583bf03aa215c5ff809d041e086459682b5214240c44b642198276088400583bf03aa215c5ff90a100160efc0678857041e271c4a1882912d9083e09d822100160efc0ea885717fe0ef209dc22100160efc0ea80cf10ae02745d08af7174e2d0409d8a491b1e2cb209dcbff15ee47f45a040cf80160efc11081d51152002c1df81d5027602740678b2d056a088410c823d041e0ef4818896d0b06293a11ecb6720622cda107c3bd2142083c4b6421995ee2e9c9c38b408277002c1df822103aa04ec2c08a4e82773a8481b8e1312dd033e00583bf0442075414c813b17fe033c2c28ea1043208f41f18b15161e293a11ec0cf17fe1614750903715d5086681b8af88277002c1df8af500160efc12a822103aa04ec19f823d077a0cec107c3610dea10143908403042e08641079361060e206c40b91d90732331c86b43bda14225fa19fcaf7174e1bd496385a717190cee85089cc853316a409d423d95ee42844b6413b86760754110809d00160efc527823d04aa2ffc57a829b056204ea148c217085d04ee2c3829120023d5c09d86130d8a4042148c9c3085a30ca12ac00b077e0cec57a8a4283ab09541488263013a0d141b282fd1e5207541ed429184aa098c794809d068a0bf402a84bc84ab02743238291002e0952148c00b077e2bd414c800b077e09542d482210676161c148866f067e245c2a3813f1e52092c29e433f983e30ac19f90b685330cec521429184aa002c153833b06ca26947c38f29092e05540b383bc84ab002c1df858704aa0d944d282a71e52224c76b86ad0ad1095600583bf0442027419d8647055a0a9c15883e1044a215c7948365134a391c57a858707b6226c02a829104aa0a6449b435387b60d4c34443e19e520d941f0442f931a084c50443e1934a3b5c2c389f3077b199c6a2901f0ad10d4e07482d307b10cee320809c8533272414c819713390a264c68299149102761a9800b077e08841448857013a2e9461d8b3515c2468a04ec22100160efc1448857067602741358353077a11bc110833b00160efc144885717fe10ba1dec85717fe0f841de433b8512215c00583bf06a60cec6198c3919ee10d615a92fe87932f5c5d9848d177d0cee144822110ae002c1df835315c20f241b2843506760fb41ec8b2b056a1f6221ac00b051208841df842f86a60f8678e87fc87930884144885700160efc5d08353173a177c5d3836507b20ad49bf43538c7a0272144c09d04d6088400583bf0cda0ab41f08289086a2e9459a8c3b17fe2d941b0835315024f1415a8b7a86a70d4c15a8d2d2012441a1a9c36116f50a2611083e100160ab41df843517fe0a245b38ba7166e0d848b88a8307924f12144c22100160efc1f08435013a18f4336826b055a10e45ff85e9076611b425683530512233480480ad08a23bac4ad842301d613fc0bc81e1085d12b68b88d9888db10e45ff846d06a6402477586b3188d11b68b88a7b095a275221ccbff1e3a2e72217d24f1ea90f8604e866d0866088400583bf085e10d45ed89cb174a2cd461d88551456169c1f08c16886b1bb404e442f813a19b41358f2900ba0d942178433279a18f400583bf087210d427e80351dae169c23644fd8866424c2d2846d94ba377221ac00b077e027431e8435087213f423692cb00160efc04e863d086a10e427e87cb14f511b633a846c89fb088400583bf013a18f4336826b0bd20d9421c84fd0b4e1f545c644fd9e52017425ec36511360f6a256d25312da28ec23fc2111a6d11be5b38ba727322cda236cb2b127229ea21ac3651c6d10be16783d8885b2e74514885516550fde3be8678877b215c5b38ba7166e35cc81843bb842227521d9d01f1ed2199a19fcb95164e0fb4615433b97420fb459842cd937e30249618a2685331edc63a82e307650a4653e8255032e272212acc750f6e0ecc1718a3b13aa292442a8a82832f11044df409d80160efc04e864c818f17ac496409d80160ac400583bf04420ab4153829b032e183c04e85a9044a3ca472383650b0e2bd42d280c7134a0f6c6588e391dba04b40d8818113d610d47d140c7844a) (ReplayFast.packedGroup 6 0x92c1318269055224f45d185a5048e175c82e8573213619bc22385010d7a17fc14440e980da0efc04d8ed70c92391c04280e9185a0cc415785dd0d5a111a074c06d077e026c3cc86fd0c9619240748353127903a603683bf01361e6437e806f1dae192472380850c96091c074804f05661cac14a844681d301b41df8ece813701b41df822120ba15cc32480850dfa192c0b1824b0552026c72085bd0a9e18bc06c905b088e10cc074853d051103a63018a031ca1026e0b1826904b601b41df871120ba1bf432586490016154c2d28fb7077a0d3c04d88030a7603a20b1d01b00db058c00585a900da02740e6800b033201b415390b0839b002c0368f29033316943fd812d271606c2036c00b0b5201b409e809d07621c2c1dd41638762095209ec5e1013901b6005806d027a06641318163165a0d142d286e10dca0d9c1cd83b305f90666005813d00da06641b1821927161eb40e68b3d0c8e04f20e6c69312f6147419e4199827a08842dc88570c8e0a341478084827b01b4137800b0b4a073442b813d0496066209ec5e1027903860708084839b2e2409e4199810621041fb4083937e15e4166406d80161694110806d04c60ec442b8199010609240a4849c8333125c0cc84a102ab0c84931406d854e002c2d2822110ae0f4c11088570762098403685870e060734124821715ea08940aa8ead05ba3ae20e6c467050d05560e6815480db15fc0364261876204f600588570442169409e8a09168210bc5c680832159055e2c18e3082ab28244c692c31719020e5048149131901b64ea8943258629ba005c39900da020c83a826904b60d940b18f87121a05540058a130bea005a0aac39900da020c1b281631f0e243445a8016810701b4041800b06c617840aa86ff05260e920aac06d0106002c679813f1712215c1c08af50a8d020e130839900da020c13181630e220d9c6c982fa81070e6403680830c92192c82e86f9010a14847c8815506c6178414982a905ea0ea20aac0830c920e643258f9100da4174290808502aa0aa40ab8383088e18a45be4157810619241cc82611f22169c982806d20ba08841c48369093e055c586890c82af14cc2a78e4082ab020c324839904c2192c7c885a7260a01b482e838d070e055c0aa86e70dca0d9c18f8349036b034c82f408381061784125885719e6098403683630e0a374c5c48c4507022bd42c38f8506c206d2041c22110ae0984041824b04d602143f9828c8107098442b82210592020c04242c980da0e1c372838d027e2bd4164426180da0984005825584aa1782130c5b9073201b413083af04c6058c37291d1121a0cfc616938b0c310986036839904c20214227852107c205540ab843104b60e0c15488b51ca6111a218c43107320f840aa85a700da41742b98261010a055c38183870dce1b94758846d1ede19bc7088d0517de4a9c603443190ae01b41cc826104c90f86036839904c21c0c1c4838d0dce1b942d38eb1106212946f98427055214847ef4265889e02142908af50b0e0992130c26b04c219b2015c02b13950eee149800b06c639541d4439980da164c00582550b2601b42f0800a87172ecc7bc8bbe87031e5c2fb426f84de19321b0c7f301090d4e027831e86931c0c01a84310a9e1caa164c2c90c190c7e381806f05661cac2e08e4b0e51020e041828c859310cc2a3428d972a30945ae8b2724aa29da0dac1b518490a265128c07258626f20e6c48b0491066624e82490426101a09ec3610c4d03a609e85510e5503964e180a78fae26fa037c31f051901b6053806d03c201bc1538dd680db029c036806f054e0ec404e8703055a039457e893c81cb029c15383b1077e4b6c3068587039901be03682ad054e0ec404e83bf10ae01bc32380850e06039422787970b0e2bd400b8f251f5629f414382dd1f09039603783b1013a191c04280a710ae01b41df8381027e0a9c3cb83491dae17e4917852d0a89020e04188a51c0e176c617406f814e01b41d8809d0e0601bc3b0812b033203a407580e480df0efc32683b1013a1c0c0538381054e01bc0ab845d0b0e349a037c85700da0efc0538381027e0ac415682a7076202741109391069214842c38af5044a01bc144835307160b2421c8517199e393c0c085d48717272c996894285932f6c50b847f14ad029e03682a70762027479480a705922cb46fe838a85930ec404e80a70c8e01b41df82c90732161c0374399876202741538f2910ae0efc1588647010a1e5c38182870f5a113c35c829b055a12a41c5858715ea2eb46ef8cb91eba3c947d58f851c6a38f4648804700ca08bc07e84d9023e105439e42c98e060f8416483691a710b260cc872a850f41043944249925a0e6484f40a787620a9c053838b013a3ca403682ad06ce364c9e240a7854e3ca403683b1013a0efc42b822107160da43b280a7056209242c38af51c0909261538b2f0c9a1b9437086e71ade413c30640a792fe250c4b6898d24aa271a036c2ad076202741248d8b278a0b241dd80a7070201b2053c249055a0a9c17e83bb014e0ec404e838b0dca0a1c34986671dfe1b32143c3bf050e19321ddc2ad054e092417e83b1013a11943408d9f08ca0eec1df864c8943423c24ec9fb273227c224bca0916822e3421790ac88cb11941d8846f911a0272232c2a704920e2c37282ad05fa)))) (q (q (ReplayFast.packedGroup 6 0x4adc6dd42f783d203c48bb42e5822e3abc7a585c91e990b1663c8f491f1612048278f4281d33abc63c87ed030e1d846dd406d88da31b2012c46f0ad500162d486470c7a002c32480250dba17a442b8005172e01b4162862f15ea161c0ae8cd7076d001642b80250dba1b9432485a9001603a42d2815d19ae001414d815b078503a642b80250bda17a436e864904ce16a4323863d0016057466b8af50b0e00141db82ad07360bda036c5ed0bd20d045cb806d05b10096133860d004a03a210cc6bd048d03a626982fc804b19242c382670c1a0d042d486470c92151410c80eb0686089c0748eeb055a0c84225863d099a0094670844310ae0b945708f711fde3bdc7e2429790920fca012c2670c92009210cc63d04ce1834225847101d20d0c32486470a52161c012caf5004903a6133860d08961ab414b82ad055e0cd432486470c7a0b6c2fd80e9077a161c57a821881d30d0c19a86470c7a4e2c07487031cb9086675982188a8b099c263860c804b0ab414b802485cb1fdc61d42598a8a2e741728b610aa628a410a800b159e09642be4155842a101c0aa908e8afb21c45bb92d716550ece38e85d2876349841d98efc85cb15f42a28b9d05ca2cac0058acf226e092c9cc42e585ca002c1d88ace85cb16a42a28b9d0afa002c567913704964e5c1728c330b1e2fd42a28b9d18621c14289872b0e5216b433785d308021b022c7c57d05ca30cc0058acf0d3a44dc1258dab0d364e2c678457fa26e092c9cb457d80162b3c2be8c1f148e44da2beca7b0afa191c618457d8a8a2e7480e8bd085cb0b9489b8545173a0f9c876824b0afa0c8415a82dd05ee29ea2bec54522b62e722bdc57d0acb1104910454580162b3c2a98a290a8a2cac41389c28aa70b942d38c0f1cd2270a2a2c2e50a8a14ec8a38b608a8b04fc9ac93a287630d6c514837b028e270a1b6c24b06820bda193cf2b0cad0b960058ace856f182c22742858b3e4d72056c75509c6023c07a873f23b2086c12682b7064e0b9204dc09b0c8e4f341da800b10ae02b204dc649279a0ed429d8b730c8e0a141d8809a850b0ed4385836d050a0e9204dc8570b0e2bd404d40058b0e0012234d11f08d23f443098f428a7b3c6c7cf82e31ac514ee1da840d052e4b8229cd32317ad14ce671884084ab092c44b42479336002c9458aa8846b17a453982cb040a095411a824685f308946d4426f84de1ca439585331c96036418e841105f2077c829453384de18ba296c57919b114768bc8bd084df29cc13744fd87724a0a0dac01b036912f638790b3097913665ef8b7507ce2d3a25ec6ef17a512b69358a9282d7047c0b544a1979e01ea24fc8d102f11276374823b0272264a24cc06b011e138488644978606495a23fc10105c647bc108832c88eb085c5b6446f84262812236c21319b50b5600b82d488cb327c652858d18c109d611c800b04e9117633888d48577250c15d897e889b03dc6ba44438c7a40a221cc649010910c60ff8e40885f02145e5844317690fee00e8e6687ef365c25243e181b245921ddc30307750f4e2ee909a877f07d48c843bd89e61ad204dc38701350eee1af925687434e9c4a143499e8a139c7a6428d86a23ebc95d876e843b0d447d786750edd06669e089ca81631af4361866f06420662056c0b10682099c3248e9704b618f4290838713c60a141dd821d015a169c2c3828d06920d2c1d08a128777192457a8cd70b0e05746f640b19d2e02c41338341119a192412d863d13c60a1457a8cd72256161c1db85e9157e382a199c70b06650d4e1b78352817702ec4a143b795c210246f743b38866092c10240bb9352057466b80bb13be24b21d8c553006a09742268204875f112c2268848875b19d46134259829e28a20b3c5f5034e059c12c80ad0ac90ea698e8aaa87332bd42c38381089e0e1c290901686670dbc94d417782ee07fc19942a586d60a921c6d21f12f10e262be9220870f17f473f8bda86d30dac71b43618a2e4aea1a9c53b14150d26385828d265e14e401a4317861e0c5a19fc05308a90cf68af8ab2866f37d41518564863f1acc0b442fb86ae38da17ac03103610b363e086bc816f02dc62542c98bae098a14ac5d90cea185a147c9a3087a26520eec44103b90a360188b6a85130c4c23a426f85963dd4620426b85da159404882cb100a0f7497984f9066d09a6339865484cb19d469942639a661db43379320816f015405b421d843a102a130c70b26263c7a12dc7050f51095616583b684934efc8b44247a79601642b242199e323d2c7f283fb194507363818b0b245d058e244816283333bac80482fc82c719bc77540b78f7a02dc06c82d882b70eb41ed413da67a3bac16880ed1be503a69e6809c81c326d424689a8813b1a9c35280ee813714847f240838af226a2036cec30821002e005864300161c1c03683b106c60a2c1d2406d88de027400588570c8218f4036863d01c2020a036c5a904c9002e00585a900da026c07484990dfa0efc1dd907481d3026c03686fd06ca3e1c1df907504b642c413486910dd2192404e905d0dd6021415487810ae618a43b085710b5a111c28085ce813703a404d806d0dfa0efc1dd40e9827a026e03686fd077e192404d80e9075e0d8c0b18269052631540ad41638bc203a603683bf01363b5c3248e47010a1bf4325800b01d2) (ReplayFast.packedGroup 6 0x3cdc18283011e96153c2a88f451c1e0aac0bd8dbb001604bc90b4219808608647a4428980863d24083810918f23abc10cc21904eb17347a542198a9e0cb47a2411780863d2408b8f4b04ea34d4084821884eb045c7a5857904ea3d0c1a180d301b60b1c06c83351d5e1bc479b828918f2045c7a5820b00863d2456391ed0e861d3416d82e305be1f143e98efb1e660b047048f4f0c9e198c56a8f4684eb0d0c06980db058e036419a8eaf0de23cdc1448c7904160af413a91ec857b0d0c06980db058e036419a8eaf0de20a2463c81171e96010c7a48fcd031636ec09585630ac2156c22d82bd05323d121a1c2c700863d242598f47096e4ddc7a14335822e3d2c180c0430b9a3d22144c1171e96010c1448f4882cb1584707411786023d1419a8d3502ca045c0748f42867b442c56940e980d6010c7a484db096e3d040878eaf02223cdc04489610e9e03a208bc1650602045c7a2416586023d14163833d0ae6059214ccf371df60a648af8dfa867b31e4021832d1e910cd60218f49058e0c047a2810718f20424757832d8aa21b7c70743018a9e0b1e0218f4901b63d342e38f4b057e0b1c7a242bf81ae036406d80431e923d342e58eaf0db634d40878c790072045479b820b06023d1c1968513057e3d3c183880f1e9212dc7a18f3704eb0b6c17182df1df63ccc02f8274865b0c047a380d701b2036c0218f490b963abc36d8d350112043c63c8065022a3cdc26e820b065a0b6c17182df1df63ccc44c8e091e9e193c18386bb0f9a38042db8f8d0fa10cb606b80d901b6010c7a485cb1d5e1b6c69a810f18f2082c19e87e28603010c7a485cb1d5e045479b80d701b2036c36d8d35021e31e426e820b08360c0474c83950ea50c060218f490966082c06c82db05c60b7c77d8f331c12193c24982c50f910afe08a8f37021e31e4044806b00863d2426e820b01e2036c06b80d3095e12dc196894f1e863ccc2108df30602129c32782bf0f3a44548b6912922c6366c14c81f31c1e017c7388133093d0afe16f830100d60afc835822d1df6264c162844d03e607dc73881331c1d0cb625784b71b4610847a142758c1609d214ccc7905323bea162d1291565082e0218f4904163d2c2428c790513043c10cc5cd1d5d082e10c80431e92036c14486210a9e0b141058f4c851308640218f4901b60cb47a683351e86413c30785551c1e0a2479b811502d90a260338f4d1e9e010c7a480f106421aec1a18d3502123abc2058f411dca48d4144434380863d247a786bb1e9a019c078808905123d0219ac32d1e9a010c7a48481041631e2196c54f0433010c7a48f8b1e8a11cc7a1811782223cdc03580431e92136c0878eaf020e34d4044811706861d3a105c10f02db172c757411780a603a425784b3200e3d1a074cdfb05523bea021c10d022634d463c816d22d205b40748f4f022631e408b8eaf021a34d408c8f370a0203c406d80d90e861d143e287510416086417280431b760cb47a68335026a3d0c36286210d5a407c35884151e8e193c25a84e309250cd663c806501120d241a1432d98f200e4196883f00ba1b1429084af1bf6028c77d82db05be182c13a8f32865b0b942a78f4a85cb120c23e8f4304f304d47a2421983da07a419a8f4d1c1e3d2c23e85611e89082e0748f4f0a021b1410c40438e921e143a287510e8601940e082790e7e086c0218efb05b60c8c79988990b9e00b47a3416d822631e4032810d1a6a00e404481171d5e046479b818d0fda3d2c2aa8551069205b41cd839082db044c63c81171d5e06347a587ed030e36ec2aa812b107e002c90b40e9822631e40868d350072045c07880e904163d2c1728f4d065a20fc0b6807b076f15443f6416d865a3d1427482e51e9a046479b8307022631e4032810d1a6a022408b8eaf01e21d0c0b687dd03ce39c2196c20b1e960b942a78f4c85cb082c7a580e902323cdc183866f022631e4032810d1a6a00e404481171d5e03c427581ed1b4e442c89482e5107e45dc08981170aaa1fb2172cc79158e1fb42aa84691e89082e0748f4302323cdc183811318f201940868d350072022408b8eaf01e2120c283874304163d3427581ed0fb9082e07881190226043469a81171d5e03a47a18c790072120c28387490f0a063479b816d1ce206f40f3821b08023d020b6c74302323cdc0898c7900ca043469a8089022e3abc1a180f10232044c0868d35022e3abc0748f4302da1d143a880db01a613a42728f451e8e109c68c84af1986407c83d8dbb0ab2186c59982bc82db1d2c3d587450ea244a479b830718f2019477d82791bf647bc1718dbb096a06e40de832d1e8e39c4105812d1b4e05b42758f4c81d3046479b811318f201940868d350072022408b8eaf05ca3d1427480e91e9611f4283839b8e860d0e4b08f4081d3045c75780e9066b07b40f48f4d05ef154470740e985ca3d1427481191e6e0c1c0898c7900ca043469a80390112045c75780f101ae034c6d391630fba44a43a887a322ee35e43f680e908fe36ec2a6855702ea3bec11d89cf0706485a172c1191e6e0c1c0898c79021a34d401c8089022e3abc07882e50a9e15547a687ed09d607b48bb42e5883e414408c8f37060e044c63c810d1a6a00e404481171d5e3d2c0c682e50ac2383c17b84e51e8e130482382850b1239c429089dd0c72)) (q (ReplayFast.packedGroup 6 0x1c47578043044600c4004804f80e23abc0fe8e0f044a05f420682f31b7500c6004807103be3aba004c0511e860024707803101ba03ac0848c791f9a05f46dd805d009e107c493907b08e2152c2f3861d1666485a027c0511e8600240848c791c1e05f46dd818500e23abc01881fb1ce23d040ff8f4d01a6037404f80eb1a6a03e42808f451f16013c7a3842125a216948db864f12a63ccc3318f4f1dca1c745e0858b0a81042602881079e86025602181a0809f12cc2ae403180a23d0c0048e0f00e23abc02181a118f205f46dd875d00e23abc0048e0f008601447a181a118f205f46dd9027044500260388eaf03fa010c00481790ec200746dd80310aaa3d2c0c5905f18f100c669a80711d5e07f400487611b7601041038e71037e034c0bc8029013e007407c850100863d1403580311e8e27d482f8f8a806301c475781fd0ec236ec02082071ce206fc0bc811d006200740178f4103e2332c79983150f26013a004cd3500a23d0c0698009012a06e46dd804101f202242808043034231e4032818b1e9615542a685511e8a3e2c7a6834913ea3d1c04b8421020e3d0414b81f9196e017c3ee8ef32261041e0dc8d351b7601043858315237a3d0443481f9009d02560388eaf03fa46ba004c33300e23abc0fe80511e8634d4021805d034204240838093012a025c7388f331e8e00240dc815906c6263a004cc79007203e4280914100121d4c7a7910b026a3d147c5934a821331e401c805d0a02108c2128421083e3ee47a38f451f164eec843410780ba0a5a078c12b242d034e0288f430086068406940d781f2455c05040d380a23d0c159860b00be31e4069800b1a6a01c475780430f3636ec0be8e0f03fa035c25784b3020e114a06bc03927f61d143a880f9234a0282069c501008606847c589e90565014669a80f9008612dc028847309023d1463c82a920be0abc77d80211e6e0b8c6fd86ad0eae3d3c3d583072825014669a84b70866140402880d301ae025c26a800b0052006c43b815f029636ea06bc32118f2019425b80f9011201c4757809f06121d143a691290ea21f4c022851b037246bc0f28f41227a1afa069c05118f23cdc69a82c5096e1d4c3e487cf0fc637ec59f82db05be3bec7a78f330472226418e82d31e8e193ca1040519a6a028c01080511df612dc1578f371bf61d4c3ac910b0fa62cfc7a786ad15a63d12051c04320bd027e26f84dd1e9e23ec7a64071808601c463c809f1c1e05ec8c48dba813f01c463c80a30266034c7a480d71e96062404f8dba81af010c0d08f430aaa0aa41578f45220a3bec79b8d3505c60832069c07118f20aa49ea9105055e3bec6dd8d351e6e070406940a380e231e405180d681d3007482f40d79b76010c73881bb22fe441477d8d35055e3cdc069c3ab1e81028e0388c790256027e005936880e3082403a818d0fda3d2c2aa8075041206347a583b706923d140c38dbb0fda04ac07d800b242e3d0c41f803f0f2a447a027c08905a218b416d8f4f013e0c4c887404380e23d340278eaf0086015e2e58f48809f01c47a6811701b6035c06c86db022a34d479b80d31b7604243bc804f05b60b7c0748f331ce207cc12282d1037e04847b9404f82121d4c06b80d901b61b6c69a810f18f200e402780431e9203c402b8e9901463d0c7a384af1be504260698dbb01ae036406d86db1a6a043c63c8071041644a4563817d0316383c7a58555057e3d12069c04f00e23d3432f8e7103e6035c06c80db0db634d4044810f18f200e408a8f3700863d240388f4d09ba082c7d280b7860a3d02027c5890252013c73880b71a6a06f40df8eaf1b76043c08a80d300b60aca069c1170b1204a40278e71016e34d40df8dbb025e37aa05bc071022e1b9c2c4804f0b4a168c73881290372034c0848eaf037636ec0978055272205841c1836510ce0d9c25180b6809f010c7a480711e9a013c0888d34809f045c09481b90272035c0d783d51e6602347a08cb700e23d340fc816d18f2043c75781c11b76013c1b9416d80863d240388f4d09ba082c01c94268253010c7a480711e9a082c07881291a6a02240b68eaf021e045463c8f3700ca00e42e382bf1e963d140c185551c1e08649bd8e7101d2027c7a08ad70e9d08661628778830701c415f8f451e9a010c7a485c71e9607dc2aa8e0e82db010c7a480710277172c7a6412980863d240388f4d022304240b6410788423d1a074c1170dca1b8437380d905b60b7c088407180863d240388f43020e03a463c92ed0e861ee487787c515a63d142a785611e96383c75b8f411ce24eac6dd85cd1d5e197c2c4859f09223d1a074c0431e92043c0748eaf1e8a153c13a41078252043c75780e91e8a153c2b08f4b0306383a074c0711e86041c0748d34825301c47a180431e9231e4094813b1e8904a62a785611f9901c60218f4900e2137c26d82791e9d04467718f3280e3045c37286e10dce082c0218f4901b603640698f41051234d40888eaf021e1bc463c8f37060a08647a582ab03e207d47388e0f0ac23d140948ac70e861ee4038934b082a3d1c142849d095e0a62094c18b040e36ec1b58128855731e401c8089041603c48c842199e82034c06d80d902223abc3788f37060a0a2469a810f18f200e4044820b01e215441df8e0e82233d0408b820b01e207ac10c8c790222) (q (ReplayFast.packedGroup 6 0x70408a809482233d2c0038dbb0012014c63c816d1e8a11f456381411ce206fc29f8121012a04447a141419e9612240a08f4d000e36ec2cf817101bb411c06e4171891205047a6859f02da07fc27b8095037209fc9a3907280a73d2c0038dbb0086417c02980dc82db3d2c80f864315e9058607d810102bf31e40acc2af1e6d05067a3813d9e9604bc2e38f48825f010c77f40f9a38201ea06bc0f31bc502560038dbb008200247a4813d01f23d2c0a0812f012a31e401880d70a26091a097c479025e3d120a0c0f91e9615d409e8009000e36ec0208f491e963d1c259814118f2014c2e38f4d13ea3d1420f902908a2190c2d48ed08283121401840f99e9203e40038dbb0082002404a8c7902823d1c6de91408283004c09e4095812a04f67a48f43001214d463c80071b7614fc7a5813d02b23d1209ec045067a1d4a06bc0071b7604f47a580dd027a3d2c7a480d7083e19042e390291e99035e7a4813d1e96035c2e38f4c81af1ae47a58f4509b6001c6dd804108f2035c25993771e8d04f635c8f49000e36ec0208043027a05647a2814103423d0a0a0c4db0281056607c80071b7601042a78f4d013e1dac3a8804501423d0c2578053230d050625b847301ad04f67a480071b7601040048c790a6a3d0c09e80310966004c7a3413d9e92002463c85351e8603e47c5812f0a9e3d1c7a6914102631d4c87c809f800e36ec0048555013d025e63c8efb0012295479b4013825e004c7a484c1022d004e009809518f1004e07c81311e8a136c0038dbb008200246a4807b21d21d0c3a287b90ea2118c00981411c1e15447a680971ce207cc0df8df1014235dc0ce8589095e0b6c1e292c9262a113c677813c812f3d1409880f90012001c6dd804100f61d0c0a08e0f040215447a6806b0112025c021815909f203bc17f81711e8105667a28009000e36ec02080f900f61d0c03580891e9e3d041898170828300246a49077000e36ec09cd3ab1e8104c6280804303423e2a097c4c7203e010c87b844f1e9218ec42b8639070d04860038dbb037e04843a191f1033e07c47a040ad83d2001c6dd811f00ce0704020808f0012010c488876b21f241dc3a890cd0f06330c0a984af096a3d0c029845117ca10547a680ad0e7504b64888e0e8253001c6bc8dba822f13b40218522822b001c6dd81bb1e96045429f8c791e861084029850a822b001c6dd85cd1e9204542e4853f1e9a3d0c2b090471e8a162423e87b4822b079c0038dbb0242383c3bd853f0ef23d0c0cf81118b12411a06ec53f1e85034e08091c6813f4d347074063895e12cc22880591a690176277852520a218e4392404f9e9e0c1c79b4031958e03cc23040078012010c0038f43005e462463c805d1d5e00c47a492ed0e861ee48778ad31e8a15547078eb71ce2073c14f4031806200bc02e8eaf000e3d0c021918918f200fc04f8f45009e1d0c3dc911f2696135c0318f46809f0024027409f89de0f34294403180ba3abc0219189000e3d0c04f883f00623d243658f9721ed0176021918900ba001c7a180d301ba027c41f80311e9218fc76b83d681bb002406980dd044208dc49040dd82ba034e021918918f2001c7a180090372034c7a481e10a6a34d2069d3d518f203ec0f080071e864f5463c803f037200240218d35014602843a99129158e20fc2d490f68147010c25784b5219e0f844e88f4680bb161c0174031800e3d0c021809f107e41347a4402f88ae2bd47a54007800e00bc22780090b0e1914290833b1e9100be06e805d2465001e06e802f1e8a00240218f4b014631e423e8115022241dc0188f4909b6173407f8eaf000e1f0c3a68ac70b8e34d47a681db27b607fc1108226800f12bc06e802f1e8a017400480432696118c7a38415000e402446f892700f634d42f6874501a61d4473880a11d6e06e41158e0e8063002426784c11a6a00c47a34115805e3d14004804325a210847a380311a6a18d475785c91e9a17345f28f488147017405140dd805e3d140048131025604b484983fb1c1e39c40f783331d6e43e483b878301ba3d2c28f8569039a15b42d686fd1d0a2e3c0888c7922463abc2e68f49099e34d40de80f52146086a088c749001211f46a48ac71e92133c69a40dd87f6161c37e8605166500be02e8c8b083e114425780dd1ce2044408a802f023a04bc0958e0f022e179c786411783de107c004901f08e240a47b486e31e8e03b426b8f4d1d6e16343b590e30f8e068c24a83c505b220d208ac00b253d044602e841f2415042641a899881bb01746458093025a0d2c20f84510b520174645800b0f19034e09681cf1c7e08843c6409f808612048c48c7880e33bec0048c790d963cdc1718248809f2b1c03d8d3501fa050479b403188fa106c2709227158d002602180711d5e00c463c80091e963f340c581fd1b763ed411490a915e900260188c7900e23abc0218009044607f4707817d1b7608941108598801300240418f48806300247a480711d5e010c018804f0107161c32580518b521482027c223079a27aa018c0091e9200c49ea8dba80633d2c0048f4923ca3d0c0388eaf008605fc70790630b5200c477f8f4680633d2c0188d35096a161422b8082806301c475781df00e23abc0218223220a013c63c400980e23abc004803100a231e434791391f2e0d0411240518062) (ReplayFast.packedGroup 6 0x11e7a280131e8e106c2708e0f0062015c235805d0ed61f1c24985df12121dc43d98049000e36ec08f806b011e3d3c33f86110cfa0aa477d80470e6a08cc05191e31ce102b60118eaf03fe010c11340a380d6004c7a3808f000e36ec08f841b008e1cd40118eaf03fe1f1c484858900863d040fa80a3044e001c6dd8047219a1d440118eaf001206e40e881531a6a093405240a387fe0fe41e280e92435017670780071b76002409c4057800e36ec00487bf20ee04e2024ce0f1e8a004c7a380071b76002463c803b0092028c9a540498092001c6dd8c79007600c4707811f00263d1c7a2841b09c201ac0118eaf011e00247c581ad1e9e015c7a681f70fb644043b58773045a1f1c3e1849308d6193c41a867f21b203f40798f371a6a0bbc97b4057808613345f24049800e36ec63c8e0f00263d1c7a284e1001201247a14031800e36ec70780131e8e3d14270800900623d2402b8f43096a34d402e8c79009320fc024911f01471efc3e190770e9a030441d405d80463abc026906c80af383c0188f49095e3d140118eaf00ba34d402b80f3000e36ec08f80131e8e13840478009008614845f28f4d03ee013c86c405d9c1e00c47a480231d5e077c4f04031895e004c7a380231d5e010c25984b11a6a3d0c02c8311239606540dc8e71006203fc02bc0d118f100c60f780071b76047c7a280231d5e004c7a380310ed643e48718499033e0bfc2c68f4d03fe1b6c27f8f4f060e0c3479b82ef1e6500c60f780071b76002441d40238046015c02e80311e86008c0098f47000e36ec0518d35096a330c3a9875121f202b404f8f44814700c40518f45016a441441f40a380ba028c0098f470046138c0f6808f0086155404f8e0f20ee019c8ec80fb1e7631e205ac0a3004607b40098f4702c20e5424c40ad8146004c7a3802309c607b4047806b02c2458a02ec05d1e95028e06180071b7600c47a1804900263d1c00480a31c1e02b463c81210aaa3d1441f80f8815b02dc0ac40a381960bfc0098f4700623d0c20c80071b76012401184e303da023c004811f122244043b587c7014631e40568d3501a63cdc02780b481a7013411680131e8e0a8477d82311e660bbc8ce82d3095e193c24940b580860c1c0b48f4e814741dc3a48128809f1b2c362804e8063001c6dd80311c1e244483b8749014635e463c40a38062383c05180131e8e010c0568d35099e30542908523068a13cc02740a3804600c470780071b76047c0098f4709c607b4047800921b2009c07d815e8063004c7a3802309c607b404780071b7600248f28c79007603ec0188e71040245dc049804305fe03bc2798f4f06263d0202ec5c9004500c663c80071b76004c7a38b290047004c7a380071b763d340188f4b004613842728f451e9e01740838c790076141c3a190ef0ac204b2048d1e5024101767a5804305ca31e4a2186ac804700c47a5805d1e9e008c172809118f1008e02e8f4f1e8207ac0188f4b00263d1c04780071b76024463c803b01f6141c08a87450e920c1465b87510f0a3cdc0118d350b9a0bbc7a4853f182a3d0a048cf41014602d4048830502b102d67a6806b1e8a019c0b240919e9a01747a784ff1e8207ac0098f47011e001c6dd804322c61d8c3ee87510f561dfc0118d350122013406981b9037602d473882db040603bc18c8a2d1e6d034e0f580131e8e023c3ee877f0012034c0ac402383d6001c6dd80090382045c39f80d304360b6c79b83ff004501767a081eb00623d2c0098f47011e001c6dd831301ba3d0c02e8d35008203d408b812f022a479463c411580ca0452097c0071b76017469a80f51e820c4c0f580311e963d340098f47011e041c63c806508fa44347a2877b02c9041e06e810680bb03747a180311e9604bc02e910518f1017602c8043090a11f47a48f45099e0172097cf41062607ac0188f4b00263d1c04780071b76441463c8065007603ec08ad0bd0a0d03760188114814704040ac40319e9a153c01880dd022e028c7c540dd9e9a004c7a3854f1e8a1384035808f000e36ec02184f10a4614a425780dd0d961b1479b8f4f02020c1c8b187511986134469a403180623d3208bc0071b76070404a40dd83d20bda018c54f1e8a004c7a380071b7615449a581311c1d004e0098d3500623abc0038dbb038204bc04a40138996004a066c6632081004e08b8f4900623abc0098f4301ba001c6dd80cd0a9e15447a28e0f09b611cc88f8131a0f22442066c0311d5e045c09d8f48806300c469a80cd09da13143c840cd9e92004c7a1800902621d0c97680cd18f104c60098f4301ba1ee48778ad31e8a153c04f8f4c819b00c4051d1051a6900c606e80071b7600c40518095037206fc18d8e70814713b41e691fa8063026404480dd000e36ec004804318f203cc01881bf1ce2028c27a84270a9e155451e8f4d1c1e0bfc08f81f721b213ac3568f4e814731e40098f4301ba001c6dd80091e8a20fc25087430f7243bc88f80cd069220ec17b403198f203cc0038dbb00263d0c0248009012a04c441f80a3006104c604a80071b76004c7a1804901ba157c2a784af1e9a04c4050401381ba40240098d3481bb0374090cf43022b001c6dd81118a7e3d2a06ec0dd201234d206ecf4b000e36ec0888eaf038204f404a8f4d022a39c42cf80dc822b044475780071b76))))) (q (q (q (ReplayFast.packedGroup 6 0x3de89b80c281e703648b540ef80d24dd2074c9470292052c4eb40e388624d9a070cc350d1903760a59260819707b42758102818703744bb80c30ae6384405b40c381821bf40658981018616b42d889751b3a14dc2b38cbd0839030e061897d0196260406086430719037632480c08197030c4be80c10df2063c05b40c38c96030642b897e816f02dc0618246816f01ac065899d016e032c4ce825501822664065899d040a10cc32840cb819603744af82a512e6088400c91370c9202b41298acd126d03761c780cb0782190c4cb80dd126e19241a08533015903760658643132e088400c80d5a62e034e32480ac8197260c0658439133e190c92989968197034c49b800b003210e400282530195034e21c895f1306002c4cf80d312e60f9c2bf801881a703041b489988183030432480c1010a267c06983c10c962f8c12340d3810a267c06080d30de61b1a069c085133e02b44c180c3048e2a1c4af86730e4216ec1f382b511e625ca065c8410d8d030e32580c190ae267205bc0852166267a05ac3ed2566101419580c08163088400c407d8aea4972011d3cd004500fe42b8ad8807b14140714031828e4b1200ad33d056a40b2002c0b5015a19240028015086618c48598f2f029e286200ac649016216a400a885717be2f5c5d9863d04b23de41be40158866215c3184005815a02d40588649000a005401886470c7a091c25e8bdf17ae09645d98a170bbe09a49364031815a0dac31e81ab10ae2f7c5eb838b04b100560568647015a02d405880b70bce12bc12387310812181c35f8015053a0a6c6538fd11e3603f4025807d0e8a1e1c224841708323f6c80f8fe2802b02b42f38015007a0ac40188f1b092e0d7c8828d62807b31dc65d8c85092e012c3c787870892105c20c8cc5203e333200ac0fd002a3d7c780804b00fa1d143c38449082e10647b3901f1ed90056181803d1e4e00fc00a9330807b00f406a8496816f02b425786470c1a18f415182a705260aa43988409000e329c7cf8fd1007e4cc418180158e861d14872878704fa005422440b1800a192431e8b73279a14ec2f4836b04e609743238235048e215c5ef8b7514ae147496540058c9202c45a7835b000a3cd450b40058c8e091c00280b117ae2f7c33986bd0b520e1a002c005016318f425e40058c8e026c1238b7509b222442f4824704ce00143068387016102d60568b090c9242cc58340ad91a6192c0568b6d04422a8c05b8aff016a2f241528b4706b60dec0568b6d04422a8c0a58994816f02b45b6822115464cec4ca40ad816e2f2c57f8247018602dc47f80ac8187494c5e140b79796030c1b580b7042a283c7b283db0b662eda05bcbcb048e0dac69b8a5107b238dc15a8bc521664bfc05b8bc881872d1c5e583e707fe101423a899481830d648d190a3200a425427581ed187d02de27e8bc2816b42cc5e540ad8c862f22052c8a5087e0b22051c8110d05027e2d3842c812f4b8c20881ff0d5102561da828b13c5024e129832905d60dfc0e08d3681230dd445a408387964f1a011c023046901fe6e887171bd901ee9eb837880e32b0c5118827163d01ae00580198032004e4a4885712ae2564038894b00d6255428892bb002501c64a4806b12aa256441185b10b4a2532035c06b0c96255a00cc8570032255a035c6412476254200cc9490032018e37c818e80bb337c6d2405781c2271a029c00b1555013e1b5815a8093002c54640478d424c8a021ccd7175100be1338234804717a413d825f04e24f3c25180348033192c4aa40138c862542004c79b0c92161a003c03118f200640098f47011e001c6dd80090086008c7a180471e9a138c017848309023d2c7a4855509de383c294811f03ee013c36590d901fa3cda017c0471e9a001c6dd803118f200ec00c8009005e01fc04f404780463d0c00c80071b76153c0884023800e36ec0188c790076006400480471e9203fc02480471e9200c463c8f4b090a008c00c841f00263d1c00480631321008e0188c79008e3d2407f8013003204d47a7841f000e36ec01d80231d5e002402184af00a63d2c242807b0e9a1f4c59f8f370b8e3d340ff84fb20521c34396810880a700c463c8f4901fe001c6dd803b00320024024c54f1e9a142404f40478032010c87b80430032011c69a84ef095e27a4294803100e1011e26790f6806300c40118eaf000e36ec02191051a6a02540df843b1ce100c600c8091079a1d6a00cc0190062011c0418052808f00c463c8047107e13340118eaf003200c463c8047107e077c69a81b90a421b2c15b8096808f001c6dd803b00263d1c7a28009276d00c600c80231d5e06e404a81df1a6900660118eaf003207f402182228033012401880071b76383c08f80131e8e3d1420d84e100d6008c757808f00ba1dac3e387511212124c2c4864f00323d342c68e71008e06e40e88d350082028407b80a50e6a3cdc16d822d05724bdc799404780463abc0fd81b1003a418200ccf4500263d1c20d84e11c1e00c402b846b00ba1dac3e384930bbe24242c487710f661d4487180231d5e010c0ff804700323ccc04980ad1e82028c73881b1255e3392051c3ff0cde378437b86168127008c75781ff0086006479980071b76047c0dc80931ce245547a040938372008c75780071b76024c0e888fb1a6a3cdc02080f70141) (ReplayFast.packedGroup 6 0x1ccc1dc800f0002022c6308e8f0d923a4a054c0550022069c1a940558022169c02a83b90116023c0448e911ab6069408d4055801a004400b809f059e0dac37f85a7010e022c0448d970cca2ccc01a80550772341c32f8261022234746b085c91abd027e00883b906d60f7c044808d03b234f2019cecb013d004601980110772022c04780891ab60764748407387723a42019c01100e6022c0478089006602a4458888307da02ca054c073002200cc045808f011202a444f83e301673a540ec8d66815301cc019808b011a0f42019c08b114600cc460409f8b4e22ea019d143110d0046006800b0066004442c8c6310a500ce4518c6310e5004604f80110b5a192c01988ab0652122c3ff409f801a01cc460886f01120234325809d85ce2452019cbbb0de602ca008c01103b20044019809d0112023469f80bf013e02a205fc3ed07ea228a054c88707ce220a04fc089011a032204ec07303b222c44608089011a34fc1f180c9113d00ce008800d006605842d086fd0f5d00ce00881d9001a01cc0668033013a192c00880891ada36246c280bf0a2e144c35d8d53062a27fc78285a5118902760198665001a033433b8011011213b4054809d0c7e072480f8164813b00344f58521013a14a2019c00d002200cc32589eb0a1a1994066809f189a43f47ce409f8a1a199429386fd1dc500ce325809f00661994006801102ce44444ff82450a1a3e720b3c00d00e602240b385cb02da14340b886bb03a6346a0b8c089017e1bf468f8f8326f105b604481fb02e21aec68d41678112353c6b4871d017e2304194886e813f07640084033802207640088089001a033401981d31a5100ce06680890b9200cc6c3409d81b23134782403381121c5c6b14011801a0044066800d0022027416a82d701da00cc8db409d802201cc006808b0112199404e8d151d4e02a4752864b0df63a1c35d8170813b00440068677013a022c044809f015233f40b385c91a25059e04580890e2e341a054c4ed098a0434291409f8116022404f863f03be072480f8d011a2e184c686409f89da47ea04ec08b01120274688809f03be398a04fc08b0b923a8c38b8e92813b0044332800d00e602743258170813b144c04e8f6b118222e42d88c4d11750276430886f189a16c44324011811602345458e7d0152004404f809d1cf5027e26284ed013d0276545808b011a0272059c64303910046045808d15160034008809d1cf502a6045808d1cfa2a2c045808d03be395c2e58e7b0d8a4ed204ec5cb03be395a039ce412136059c00680b302da2a2c98186f90016021c039938b02fe0274873837520e1027604e8091015212920bfc08d01160ee473b416d8df20a1c331909a82cf02cc98186f91c82167c10190fd0b520fda064c3b91a7902ce00680b30df2002c045808f011a426c0648e791d2a0a1c7bf877508ce08e40ef86fb1cda3984741840110ba21cc12980eb8c9222f2064c00d03b202ce37c808f011202346a08cd5050e390484d859d0eea3ac2006c5a7016616a42d3800d02ce03ac064930481d700342d3816702da032425584a901d61f92064c0871bea0b2c9798a8b09f203220b6c08b0112023498f85030596340a0b3c00d0112059c00185a70116023c0468d410596359c0c2816d165e34940bf81891b02060c852880a8313023c044871d1b0613cc2e58d7c82db0034044808f19aa02346a08d67034a0b2c2d380870b8a05b46c0833902fe074c6a68d25080216c445d418599aa023c044808d1c82426c33781d31a4a060c40588090cb2204a0c1c08f011205ec0c48cf90aa235fa0b3c00d02ce075c66a416d8112023c0468d411c3217146c18d810e3a062c48a41698772356a0b3c5a7001a05b407584f702d2021c1658e2702ce2a2a0b6c087095237d41658a8b0193069430c40bf917e24541f388aa801b169c00680b38016022c0468ecb114e38b443c400d82da076405982db017e003400080c90116023c04681850b4e4c1473c82f105de060c736863b1d0617ec0e482570f121e9c19792ff1c06239a0c1c1d90b4e0614045808f011a060c4778c67120d060e0c2808b011e02346c88cad11e905b6059808b011e05b42d3817f0c8a060c76c88e08307060c0c7c08f01123efa0c1c08b23e623ba0bfc08b011e32b4482416d8166169c0bf818b030605b20c5ce0311d5060e0ec85a702fe02cc0c1818585960f720c1c08f1c06238444088e682ff022c04789151db223e20b8c08b011a22fc48a83d1115505b6045808d02da22ec48283d1114d05b6045808f011a3b642cb8eab116105a63f284aa82cb34ec6c486131af505868a7920d036d057e325887c8293192c324890a828305040a4815b9d9624020acc08b011e3b620a4c00b1d961a5c2b988791016231c0a58c63114e0a9444a925b104e23842d48836828304f40a0800b0292169c3f84149a47a00620a0c00b0d2e15cc04580890b4e16940a08213029207120a0c825105e4c6c419413d827a169c425413da47a002c43f413b8cea214209cc019228e030a09ac005155504c628e8bde8123002c048412f86e20bd41ee412d8d96148207ec0fd0606420c24b4129a26e0062063c291018d04861d786091425045e7ca8fbd08023b2208accd706fd04465f98f1e8213335c43841078ae61a5c57a40f98e061cac19886a70b21)) (q (ReplayFast.packedGroup 6 0x1f402b808d01123cf4711852b073e198c0408fb30c1e0312044c2db0eea0224257804311663882046c09903c637dc737839f093501f6045807d0aaa37da045cf3d1c4608fc1cf819a80fb1dd403e808999fe021e1008133050501f63ba867707aa2df202bcf391c3a3a04021c39f040d00ae00081ed038235e402083eb2252019427580cb0e720c4c20140238b923f946bc874323e243bc0e0851903da01041f582db0b5a082401583231d76008c201402b800217247f28d790e8643bc07a804103da45dc2738fd5122215547174023861e0fa41f2830b0626001c0b587671ef63fa4295823f1c5e3a4c888866107aa2fca00fc3d70226510a007c1b303620074097400d801e002c0068cd715ea475c2d289b4801f003449689a919a62672006c00d001e16a42d38056801b003415a800f138e007c4e586470085007e00682b5001e271c6c892ff002226fa006c00d131a007c1b6801f004600345cb898c804700344c6801f137e0d0400789c7001600643f589a906fe216c66b401f801e271c00580191286007c01582bb05c2008a015c00f138e002c01583a10cb6177c008402b8016006401580f6808736444df401f9286003c4e3801f0496010c15d82e88087092c015c00f00160064011c0170229007e00f85a9001e007c011802b0086169c2554043801e008405c80db0b4e12a2015c00f0056271c00b82bb001634ac1d080430b4e4a32021c6470332350a015c01705aa0b5c0768c588047003c4e3801f002e0aec00580231a5e35041d0903f05ad008e00789c7003e005c15d80231e06003c00f80231352271c00b82bb00160e840158501097500ae7c486470331008e00b82d505ae036497c401f9286003c0058cd702ba010c00f8023017602f408580db0042129c6db82dd1b89008e2658022803f002c0218943003e008c26482e9001e271c0058f090741008e005815d19ae161c57a8de6803f002c0ae8cd7001e02ec05e80d901b6007c01082d3094e3702007c00f125a00ac04380c2801f1cdc00789cb004626fc00580190056030c023c35b24ce00d6289820508661f7c0b186bc8057003c4e5800d131a00ac4d491cd0412041c590402b801a263400580190a7625b42d481088047008c4e6870104b2002c00c8023139a00344c6881d262e21044a1824b1eb203e405587d71351008e0058019008e045400585fb0742092c006898d06820bb40618023001e00d49d0809512d9008e023892d004626a4007871b0bf6002c00c866f005633b42f789b50cd20ad403e83a10596465c061407d8016045400c404780461cda01ac0011396002c00c871b001a205c12c802b1e3a176437992bb0c2e487c98b83170d7d00be1658a71008d008e007808b1395003e007800b003202dc57a8023262216a449640238c8e065a007c647137e26a432082591c0e02da006c02f006a00342d483ff001600640178035125a003c0638407060a0034257802319ae01ce77e8cdd211d00d601a8023805e271c005801900e626fc03e802312860e84194809323f224b400b80c080fb01cc017800c8047008c0058088804701cc4df80230016006401789c7027221c44b6845d04b21c2414585a9009d01ce005801900e601f42d4892d01120dfc1258154811316a466b407d805e271c0118057009901ce4a1802f138e18f451b8258809b218c008402f80e6096402689a9014e01344d48089139601f4060802f1286316c05b407380e6013404489cb1352022e05280b68113190412c807d018201344d48089005e029a044c04d0c8e250c005801913524a444df407d8112002c00c807d0046013489b83a104964e642bf896d07ce0a2c4e680cf1dcd022602689a901ca01f602689a90bd201f412582050866191c4e582631339013602680c30b5224b4043c00b2326006203ec00b025101362d4804c80e718f44df404d925a002c00c804d137e4a5c4a1805585f63cd2026c00b0032053c1d840358c8e272a019cf350db23d4a011c5a51352169c496807d1339004631e8258801f26340638404801b26a44df9271138d000600087130aee00060a08001001e21740068089011a002c4398ae701d5000600780110002002c429400180220004007808b01121fd4108814703850046008800d011202347b58ae702910046005800d1ed6057a000c141000220b40078821001a3dac3258846801f002c0078001011602247658837039621e2007c00f0002050400588251b9e21ca007c08b0112072c0a08001105a003c427800d0df214b43f8400f8b4a003c0a08011117e380c45c40118282003c00685a51172063c32288bc801f373c000808f011200442d28833001e3764423400f8002003c2d28833004620f41fe81c91c0e20ba008c0010282022c046882b07a220b2007c00f0b4a00040088dcf10850046006808f011a37a432e81c90c76239463e80ac801f16940a0808f011222e445b850f0975003609e815a800300042d3815a8003050401985a700021be4765852d1015000600085a70066003444a890512d2202a006c033001a192c044808d02b20274437400180220dac37f8001001a005c04f86650772044438c4001811e02240b481d90116023c039805500220dac37f85a70002078c2d48b2f07ed0006054801106d61bfc6cb85a7001a005c04f82cf010e00d402680af0ade) (q (ReplayFast.packedGroup 6 0x1c7c0fc81d50d7e0c3c05e406581aa00ba02bca41006a02b400593171525015621c802e80a7176433a86f30c2a139c90f404d806a02b201fc643005d00f6325802e806b1924017c85700a600f40178b75048e00d40428bdf00aa00fc0008b0706d22d3c26c857e8003494c000403f807a091c01f8057006a02145ef80ad17ae0f244504035807e2ecc01e8247006a285c0268b4f226e092c1c380470b4e2f5c5d9803d048e2efc1e4825110c610cc6498258809b00f41238035142e015401f8a730099015e01a85a7142d01560178b75007a091c52b803f01c901365eb8035142e169c1e4804c807f222c01ad193007a091c0dc8b4f007e02147968b07006a295c783870511e60da45eb8055056a053c19340558cde19c439782590bce020a01fcb4f006a295c01e824717be00fc33786730a7204c201fcb4f006a295c01f805517ad00fe5a7803f015a3cb4583836b207216ea01fcf2d06ee17ec09a4035805e2dd401e8839048d00be1108aab005e285c0a78035228e2d3a01ac221155614ec4388b06805f16a4017803f17ad00be02b80ad006a2d3c1108aab11ba14ec583802f250e295a017c2cb04d629ac125802f0169015e01e824704422aac032805717ad01962d4803f8b4e2ecc3278035169e00f41238bbf07924bac5ef852f02a100d601e824704422aac01a8a57007e01945eb80958d320042032c221155600d401f803d048e015e04d8b07013e1a8a01fc05714ad00d61108aab007a091c89b803f04962f5c2d48f5917660e1c04c8035070212fa01fc3c5007a091c2d4803f10ea0ed4055403f8c7a2e5c21a8258807b025c247809716ea02541b5803f177e235c06f8a17042a00f4323808517be16c471b8bd71e0e427c2e9819307e21b4476c8407091a030201ec06514ae2dd406f8a17007e2efc04b800b15560e3c46b8bdf0b6204d410a8253213e174c1bf837907e20fbc0a681430dae1b4c1ae84070c021c7c01e80c081bf00fc5df809700162aac04a836b01be295c00b876917be191c2d880ad04a60de436c92de81bf025c04a8369007e2efc323808517be16c406f85a90791037e01f87a5177d025e0298097160e191c0428bdf0dea00fc5df8359227d025e04b8647015a02542ed85d917ae0ff412c4097960e191c0568a5700164a1c555409580162aac5a783a9228d015e42280ac807f014c2d286471766169c056926f142d00de2fd80810109003e44685ab1c9a00fc19892fb0e062834075800f006e215c121809704de0e6201bc6f90d3e0f046f2803f0c86192c1e08057006e27b202bc6ab1b56096c06f86b0807f1c0404a83c110ae00343fc83b50412002c38180f90b720cc4395821f0cde16b4077803f251e215c02b8b35104e28aa01fc03f266e2ada077c8570016335a04ac0ef012a2134326409581de192c37c8a15010a1484418844f012a111c08781b501f1025634b800b012a153c23888ad06e903be077834d081903be9e680f881d71cac27f872881cb0ca435c83870d8503861d986bc8177468c85184eb07da0d642018405200a425408081ed0175033e1e0884c819b041426e80b281971bcc33a85d91082125c30b400f8e06393497a888d002e22142e181b12546003a064c66f1a0902d642082588003000405a403d800200f2063c00117d503160008102818300043e640bf8002437205ec001218502ee0008c3e804f000401340b980021cd2059c0010ec502be00090c081571484227838707023f2a054ca19028e0dec8a383571c6e2d42053d309155d00562898e5b006a19bc1258014813f49e401a409d88821e2a04ac6f901c1024e1018e40811f1c6c3258062811b192455d408b8c9226b2044c063010f1924603406380c6002c560802d08820e244d940818aea384203ec6431579018e0168063005501c693b8b8c80d714b44d640658c8e021202bc5130ba6082436083210821010e038800c808349cc35f402d805610e45df8085247618f45dc402b978200ac60c8a650e2500ae4db86491816002c5628a650ac9008e0c38d790e8a1d4466180b70046138c63e4023800200b401581ed038203d46bc85cb0e8a1d4466184af0a3201041f587430e720c8c201807d18fe03bc0218023025a3e7a021c2ad1d1238940218f3e805b00040f681c101ea35e42e587450ea2330c86687430a3201041f5806500ae0b8c191802d18fa12e421b806b02a633441ae837880d7051403540579af2172c3a28751198612bc02b88b30045015e02081c103da0fac20182ad00fa07b40e080f51af2172c3a28751198612bc2e4874321de01041f591290412015c04084e709c624440438df701123992043c0871f62388c7d9894f0ade081c1ce88f6810f022c043894f0aaa3eb2045ce211c3e387464185208103000487780650e7203bca0383e91e6239d40b580431c2d01f600081ed038203d46bc874323e201041f5876715360f942d7917680af00040e0851905b61dd46bc87450ea2330c25785c903da03d43a1806500ae0c3c0778c89005a139c040807d010e02262aa8e8080fb3ec403e8fb28103387c70e807d884e368a02bc1ed038235e42e4874321de146416d804107d60204273891100ae022c03e838f0e8e1554706408183da07046bc85cb0e8a1d4466184af0b921d0c87787b90a320b6c02083eb041204fc39c83e902d6) (ReplayFast.packedGroup 6 0x2e34027801517cd00463238c170056013c0088be6809f16a4016404d88820012021c101015d00c604b80ba805b00c4325802c8063010c0058031152a280474f8b8c806300b4323885700162b0c5118043005a1ae46048071213e0c140a7926f00e500b60058031005a2d5c560402d808600c4005802d1676280454a8077228d00b6005804d13b60854027802b005a014c561800b011e0232027c00b009a276c10a80311fd62a42026c031009a27e402e83e700ca288c321804e80cb42cc02ec031009a00b402e930f14450176015803101060136026805d210200b202ec21500ba3fac74f8b5880bb08547f5864916a9013610a804d00c61014002851701c1013610a804d1fd6215c5ac404d842a00ac016851710ae2d648f3804d0e0a2c7a026c215059a1b0a018c04d00620194021800b00f6017454a407b808601744388077828e261202ec215213e0fb4015802d0112390428b83ce8063019402680310086002c5448aef163a085403b8b1b1072101c51c832100ba0ad497f8643163101761ec83dd06ae064c02e837880ef002c544804315de2c7410a8839147238dc2038357064201ea032c00b009a00c442b8b1f1e5a2b0a029c5170b021752026c03113de01348ef8a22809b00c44f7800b13b6010c5008a210002018c026403190ae00c451186ff00ee30f2027cf1d143d00c602188570062027c5c640318152215c027806500a600ac021836b042a00c40428e37213e0fc41f783db07b2064c15a809f11fa304c3398657038e01c436785e30bca05340a1832b0cf602fa042ca6f0bf60212018c02b006229bc53386ff077213f44348a6904ee1bcc14a403180560dac1b480ab07b60f640c982b5006229144d840ab9812301413684fd180502a600588571586027e37f836b07b6444c1dc83a680a7010c005805310722a52029c043013e232c41c8052813f20e45c6409b8ae638ea032c00b15820194536809b1196301a04dc85725c9019642b8c1707724a0c42b8c170772010c5c58a21042a013c0158c0d06d23044204867d044a3b4a027c8570e36013c0448c16809f215c0278064810b19245334083811e0132027c71b005a145c0278083042a288c99389d281071c6c01685171a6e174c46d8a6e809f1c6c01685170e0a3c1c1b4804f1892444c03b82150baa174c2b985ad233e18cc2b440778772288a032c043171a023c029c6491709010e02988570085014e34b857300ca192c3248005010601dc0294083944232fc60340778d2e001432485731c22055c50e40658016276c34b85730032084c0028e510c962b02029c9ad197e248a021c053159a010a029c04300a6123c60b405380a600ac0168043019236aa029ca6f00162b0c02180531812026c609863d04b21a641368b5880a7094c420913704b22b7c5ac40438016014c42b804280230014132801080af191c60b40538d2e00142b9800b00a6015c4ed82131ca2033c5604057800a015c2bd804c80af001402a80cf02ae021a02ac57b0009014e0298697000a190c1e689af06c226ca029c02b011e022c015808f00160234015808f009a19244138b16809b192450e403f8226416a01ec113035100ce019867d0ce230a201acc1b0f423072019c3ad1845001601f8005016d00be1f3857e800b00d40028bb9001639a4552400580aa00f401783b9005e00cc31d80330bf600f4005838f006a00145524033807a002c01a802f015a01340dc8033007e2f4c5528b6f252e053c10a8a531fd62d2429b836925621ec417c4033809a002c01786970ae600d432180331549013601a803f0b4e284201ec03f006a2c0401e8b6f00aa2f4c00580bb154900f601a8b01006a0884552803d1e5a284201ec03504422a942d38bb91cd202da01ac053006a4e6c0174035806a0154307803d048e1cc403282b50fb2015c02680351606494c5b8406580a6015401a860f0e62091c0178649015a210493a86be80af013401a803d048e015c0328b71156a2d2c1b58055006a183c398802f0dfe0e3c02686f30772001410783a480cb015c02a80350c1e00f43988247071e013437985df0cae1c7c390830b03f200140ea91f725761afc03486af2196033202bc055006a183c01e873100160134379868304da12b4390404d80aa013458486f700ae00d45ec85df00162ab403b852f0b4e00b202bc05500ae002c556405780aa01345848a1910e2051c05b404d80aa0e3c0058aad000a015401a8bd900a600bc325845d048d00d60268055006a02b4029886b00ae16a4217405780162ab405480b6809b00f4123802f00ae1a5c1108573009a01942d385a91542029c64c4065844200bc34b857313b202c41098b211fc2201c54f405780ae4a2c05b4057807a091c33a86f300a6002c54992530e422a141b484ac809b00f402682470cea1bcc02982db10824aec390871f049e07e40ea86bf00d20c3c04180cd0002432c13e4053806a02b402a806500a64c5c52c4053815a021442f806500ae00bc04b864b048e014c33a86bf1e3a0c9419580cb07e2432c05940978de6176403b91a310e20fb477784052566048c343868502f6009a042c0ad262e019602b800b00aa2ab4517802f0c964b34123405780aa00bc02b822100ca2ab41e0864b0276091a032c057005e033c069824700ca217c02a8a59010719d437987210d7a)))) (q (q (ReplayFast.packedGroup 6 0x3c406740ef804e002c0728ca1044a057476681871ba103960778ecd220a084c10b8d5d053a0aa415780e5000d03de095936881df03bc07ac29d000d03be0138db11c5e4d9c7e08b2f021e3e0c51e8e93024a0794077917f1e2d03be1c98385286103b604a8b7881ab00342b98717010e31c404f8ec6819b009c17c409b87720032036c02706a201b2029c0152145009e00683c1001a026c34b8573001605741e6864900a60d440138a25009a372c2a0844f0a5e0042013c00d00a6192434b83cd004e15cc06a89bd042603b4066809726210356006800b01361a5c1e6805306a215cc06a40ed801a1a5c2b9922a81c34dbc19f40df814a373205ec5310019026e04d80bc80a7103c1048052817b103c10480bd0b52003434b85730676175204dc00d004e052c04d40d5809a151a029c00d0d2e15cc02940cf8aaa00ba05ec0cf0019027604e8ab080ff19240064027801a002c03f80950c92192c564804d001a1a5c2b9800b0a8e475401383508163313c04c8dcc80ff003400586970ae603542aa86490c960f0406f80bd01da057405889eb01ea01fa058c00d00161a5c05880d50aaa192432583c101be03b40ae80bd0aa215cc07080ef01ea01fc6ea8da90a42084c00a89e681eb003400586430c960a32077d1af01db16a47c88521015d038600686970ae6145407040eb8a4216a472240e1927e003205ec00d0d2e15442aa88ad27163b940bc83fb015e02f40d6841281bf003405883c1053a001c34b82a9055e44142b983ff01be35747cc8f1724560f1a06fc00d055e0f0432581130a4214a42d48dac81ab003406a80b10d2e192c1e080e108260abc02880de81cb3c5c1e38f9881c3003410486970ae6175206fc00d18be1c5c57640d5801a02c41e0800b02ba037c06a906481bf0034005815d0d2e03541a383cd1c890356157840c81a702542e740bd87a60032023c0bd008d026e04d869680db002c112806d02ba36a2066c14b032102f6232809f0179032e321800c8193192c00640c1809a1b5201ac703006a1caa05fc0991ffa3732051cc7118de028c63540a98152119404c80bd9fb23a3c2c68fd2817714842578b63023203b41aa82db049102de05b8c9b01323f1a05bc0a5012e327205ac0ab1b9502ce04a86bc815f3f2c650809f1fa9014e04a85d4801b002c029928b001902a60548fdc815b3f4404f8fda80e301c414740ab989e027c6e640a99fce163474940638e16018a002c487000902962398004814711e4002409f88ee001204cc47b0009025e2408004812b145c002408f890a0012046c575000901de2c481b280e716240db400f8a6e003a038c5fb03b9014e02985a51c2a003c297807100ee150a038c5a900a701cc029800f0b4e01c4669800481170134435408982ba089450189131b65021e76487171dd9020e0058082810b20642384083a6de1152040c24100dd019640c8df8809f192c02785b900c9013e002864711c6013a03ec50f000901ee7918004809f215c027400d90ae003203bc85719ad01ce42b8ab680e3215c4f2406b86c20012032c85700161a0c945800c806b16f40074033806600d2031c36b0dd10176040800480af10f40024053a54e0012027c9bf00164a2c56540479f9e3f242c68e8c80830b0c002402d922603a49438930805716c4013c5a7001d00562d880118b4a003e0078649001e00b400a8027000a145c0168015005600445c5402b805a00545c2800f0056190c5c3402b8d7200aa016c02d000a10f4008800f005a12bc1e08649089e00b425780050a42143c7e5402d809e00b2017c447000900b600786970ae60014708864917c100ae00792bb00c5009e3258b8a802b002c00a802700822aea013c00b002a003c047802b0c962b04013867500f9009e00a800f00fa003c047802b0de6083c00a80271512003c3258ac10772023c0158f1d001e1bfc00a83e710d22a42013c00b002a0044560800f011e00ac01389391461009e005801500222b04007808f00560fb437a80a3001600540138a9100222b0416d800f011e00ac37a864f24a61f82013c00f011e00ac0138e370dca392433791a2804f002c00a80111582003c047802b150e1a0a00ad28b0029005e2c18004802b003c0458015119624ea00ac02d05b600542d489a0802b24ec2578017002a26c200bc027002e003a00ac9a1001e005400bc02b011e022a00ac01712c649c400a4027802e258c1b4802f0185005e1ac83ed12d23bbc84a8403080a428c18185b50b92049c01340158082005400786ff00d50056015801514ce005c0178b54802f00ac1b4836b180a011c82b8c02802b00540158017065201040238c030de619d472d92e90e3d011e321800e8083192400740178022021c0074015801e1924008871b01120ca424589ac8023192c007c857002a0014008800f1812305c0278be7087e23240528c128023092c008834505fa02640278be7001e302421f8bb0802b005458f800b200a2b0a00ac00b158644dc5ac80151826003c604804f0fd62f9a00ac3690023002c561804f17ce003c6048d9514dd003e007804f17ce004460985e91c16191c002843304c6305a008c057001e18f412c82670ce21f6415a8040801f002c5618a6f001e2d643238c17009e2f9c04a80471825003e0278011002a003c8e64015805a005c5378647182e) (ReplayFast.packedGroup 6 0x407c2a78555019200141c7800b209e033c2388415001a326c62b8ca5189e012c03381f7023e05cc3b580b9045e08c40038c8712b6390a006c11b08e2008400580cf209e407c2a780c9220a417c00f84d50d6602bc19d80ed014e052c6e440058192000408c800d023600741eb842906d6002c90484ef0a02155422c80750ae63ad4075852101e614a483284af077a043400c80c308be01fc89b824b000a00cc00d401d823600342aa800b015e025c0118e29003a032419d922302fa049c0678dca803b032400e80ae8047046c057800d0aaa413c093802701920cec00ec5a900b1003603a811b0016003401d801d015e00bc00480b0803b032401c803b0a42133403a80b519920092006c0750016003404c80af003a008c0c38047016a0574015c5a9006d009e03a811b001600248324023805601d408d804701a9007608d800d013202bc015809f00ea002c064852101e612bc1de802d00f21d0c3a290ef0ea2008c01a801d01aa3b4c26780f11a3a36a405081b90439007608d800d013e0264057802b0192148401680790e8a1d443a190ef004600d42a880f3077a01ac0568fcf03da007406380271f2501ae0068099015e011e06484cd0a4100d6257811b001637fc7148009099e36346618cf4805b01d408d8f0b01f6133c06a402380ea046c000838f00164ee4600816f01aa36a408e9216801b00041c7811b001a1544715802300563b2407d8c0103021422011c0011c5601d408d838f001602bc01780ff0012373405f90d0801b01fc0008f771fb201d4005800d00563b240168fc7006e008c01290c7006a02d2011c0750016008c08780aa806f032429040359f8e008c0c3802509a201c2016c02b1d92002c3cd844f099e37340118d58805700040bb8124801b3f6403a80af005e113c2d48109001900966ab809f1ab1007604f8e5e8037358c29e8248802b01f4051401190d60424005876f00490006064811b00fe000410385510aaa005400d817907f600bc29080110986011a00dc11b00fe000410385510aaa00544f5802f089e01cc00840158002081c00580f7220a04a40f1806d002a0254057401593d6412400e8178801f04bc6a8400180fe003c064801b01960004077806b02090006007811b0ae6006c0648015000201b401590a28003046c007800b0032006c2b98001002b03044b2400f802a006c065811b0ae6085c016800f0ba100b600a8217005a006c08d8573001603a401585d0805b0054064801b0196002c37a83ed0e4600ac007806d00d61dba00ac01b0192032c00a814b001e00b401a80d70216176446185a9022100d608d857301a500b608d857301a601b2012c0251b51003e00581150b5a00ac2d8810902ba003c09b8e6b003e15c200ac11b0ae6002c05d8101002a034a00dc1070226013c07c80e5003600b404a806d0b5214b419d402d8236002c0278573015e148401f80eb0b5201b409b8281005a134419b8037137500b63618329249a246a00dc107009e01dc05781130196046c005801b026a038c9c581270e5604cc31780850a92024405b808125520aca00dc0e5020e01dc057800b0226032c00d82af01c200b401a8065986a11c202cc09500d900d608b80a5011d00b6089804f0042024482f80d90c5d006e0838077015e00d408980cb00160cc403280b70f36113c8328019015e044c005833100ca02dc05893d307f6020c037801b00be0164159802d0126170c039c4c7015100b6089872b00e617040f18619005901de01a81070226013c07c80e50196046c005852113d600fc05e872b16c647ec2948549021a0204159824b021e41942d48077173e2104492410f8b52057201ac035020d00fe027803f007a3b9203dc52100f5041e06480ed01ca041c10b85a9001605747d780cc81db148407680ae820f046c4e08573018103e6065811b01f215cc06089b881f3032c08d8573001603e46108ad10207013491040f981ca044c29640e58196002c06480f90206039402a80ee81f3041c005808b021603e404a814b015e14842d4815d025e0332083c08b020d01b6005806c8177002c29080a7015d028e04a8a60811f3eec7c984011d8d021e02693110b52043a006c5cb0146023c04c800c804f009c05d400d810e0032051c0a3001902260138088804b009c01240938126003209ac0271f05038e01380e3001904ce01390688263009c944412f804e280a096c7ef001904ae56d800c8253009c6d84127804e2cba092c027224d048e478800c8237115c00641198dfe003208ac6fd0019044e37c800c8223009c5bf410f804e281a085c027172504260138224820f009c4c34105804e262a081c027153104060138a9c81f3009c54b40ef804e2622072c0271721035e0138b9a81a3009c5794033809a00ca057c00d08ae009c07c8225001a192406880af01ca3f2a068c0f901de37440688ca1007600340688ca1037202bc324844f095e077c06b8d5c81f3003476680ef1ba2002c07c81011f9601343248912820310cc00680270c92190c501886b004903e607c8fcb001a02bc2d4864900e103be006800b00123f2c057864902ba03962d4807081b700348c4864301b6033e9048470815f002c0678ecd015e03942cc8346815f02bc00b8fe4815f03bc0728555015e03e603f8f90819f002c0728ca1031a061c5768fe51ba2)) (q (ReplayFast.packedGroup 5 0x2542278521013a04aa009c005002619d40648049251625aa009c00b0026006433a80c90201004e00c800b0e36004c064801700a6029c74d401b80fe032456440198d0a19d4343801f003a0fb400c80690035007600e8675009a008c00b80208047151c0a580218192041200fd287003b01fc00f86750039007e1f684030d0a007c0348eef06b221c41f6840503d245243bb80c4803f0d6484a401d8192042a00dceef080a100c0f4804280330d641f686f3072d0006158800080230ab4000400f854e0002006d06f0001002614d8000800f37d416592470db5001604d8000800700048378040800301fc00080cb00161e6c22784330b5200440044001800a013c001813f001a003c017852101e6001c5b18529021a0d3c00c8005009e000408c811b1c9a0cc42a885490c460a4c1d382410d6201841b7836b05fa08f200cc005000204b41d1400f8236003c002400d82360004006829d0aaa0e8a006c2a9055e441407a8005007e02bc00c80a500190066002803f015e013c02c8f111f2606e400e400d80020e3c7ca8f1307763562001c0050002002c006803f015e000c00c9369053a0cca00cc0df1b95000e15482af220a002c06d829d0005003608d8005001a02d4007c54f1c9900360059209001e01fc006400f800a046c03286210a9e3b92006c00b02ba0014027801e800f17042798ee48007000c003400980160574084800e800b032c00482a901920014005800d189e00840028001001a313c064811b071e00642aa854f203e315c6528c9f00ce047c0fb817309c643e400d8eb501d603cc1de8c8d18d20314653401b800a000408d8009001a04c400c81190a9608ec00d8c9b071e313c2aa8c57023e153c65281f702e61dac3a887c7203e327c0dc80af092201142328c4303a2039a00dc41f00be446c09092a880330024015802f0b520ada006c0010012002c904913300b600a40ba89188013006c00680c90236002c00c815d00120144017402180da087404a8ca7063e02ba00cc0050036313c00680c900fe006400fc5a900f5006e0058001053a0ccc9b48007220a0abc03f80030036113c2d480188037000414e800700160ccc9b482af00fe0034064801b00423e5400f8f92804306e400e8f131e22007e0528051015d0076181910500020e3c92b878f0ea247bc6ac8d57014a2d7c057803d1ac5000e000838f1b86000c1dd8db4803700640668dcb009a04ba00cc0c900da002c10e80b2801b003408d855500024c2c14e811b08560f5c23881270a9e006a006c005003a003400c8c72803b046c2a78555000213bc09383a3053a006e00280e68033046c2a5800100c6) (q (ReplayFast.packedGroup 3 0x2c942ec814b009a230c8b78b110b5205746e38db918a603f46df40038032006c04680c9022a01fc00b8003000e021c0854007800e040c2968c288007005c00c801b011a032403f800317de052c02b85468007006c06485d90006230c0884003802e4a1c00140078026468a001c00d00fe113c04680c90036111400c800100220454002860f0a42085c09580031dd223243eb8015026a049c5fb80070109006600d808d001e0044064800d00fe005c4de804d22de4c444a0892b119a0cec00c401b811a0324006808b002e01fc044923f012a16a400cc07f089e14840389016802f0324673807f001a0174044801b0b52) (ReplayFast.packedGroup 2 0x5807f0196000c00080050226017429689b8800b001400b8001000e26e499d8b22800f005c000804d000e03744b34007800e000c0188016800f005c0008c2100aa2712001c0cb001a000400b812301a24cec077400180fe001400b800d019200040088009001e023400d80190006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35452 : (runProg 6 (evenMask 217) (s35452,get4 s35452 0) p35452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h48 h54 h58 h61 h64 h76 h84 h94 h95 h100 h106 h107 h110 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s35452 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3996 u76 76),(R Z7778 u95 95),(R u1 Z4 1)⟩,⟨(R u71 Z742 71),Z4983,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1614,Z5752,Z1614,Z1614⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7195,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R Z166 u20 20),Z4308,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z942 u20 20),Z5310,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1831,Z6813,Z1831,Z1831⟩,⟨Z2839,Z7346,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z342 7),Z4643,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),(R Z5449 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,Z6919,Z2030,Z2030⟩,⟨(R u121 Z3055 121),Z7500,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z551,(R Z4825 u76 76),Z551,Z551⟩,⟨Z1317,Z5606,Z1317,Z1317⟩,⟨(R u48 Z2259 48),Z7024,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3470,(R Z7659 u95 95),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4055,Z7823,(R u65 Z23 65)⟩,⟨(R Z805 u76 76),Z5033,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1692 65),Z5856,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2645 116),Z7243,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z269,Z4368,Z269,Z269⟩,⟨(R u84 Z1008 84),(R Z5355 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1909,(R Z6843 u28 28),Z1909,Z1909⟩,⟨Z2863,Z7387,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4739 u76 76) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,Z5487,Z1182,Z1182⟩,⟨(R (R Z2077 u100 100) u112 112),Z6938,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7535 u95 95),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z623,(R Z4851 u76 76),Z623,Z623⟩,⟨Z1381,Z5648,Z1381,Z1381⟩,⟨Z2339,Z7060,Z2339,Z2339⟩,⟨Z3524,(R Z7697 u95 95),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4103,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z851 65),(R Z5235 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u42 Z1726 42),Z6716,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7273,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4467,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1047,Z5394,Z1047,Z1047⟩,⟨Z1951,Z6865,Z1951,Z1951⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7438,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z441,(R Z4781 u76 76),Z441,Z441⟩,⟨(R u84 Z1219 84),Z5519,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R (R u42 Z2157 42) u46 46) u58 58) u170 170),Z6976,(R (R (R (R u42 Z2157 42) u46 46) u58 58) u170 170),(R (R (R (R u42 Z2157 42) u46 46) u58 58) u170 170)⟩,⟨Z3327,(R (R Z7588 u28 28) u95 95),Z3327,Z3327⟩⟩,⟨⟨Z663,(R Z4893 u76 76),Z663,Z663⟩,⟨(R u84 Z1438 84),(R Z5686 u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u107 Z2444 107),Z7112,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3649,(R (R Z7736 u28 28) u95 95),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z87,Z4211,Z87,Z87⟩,⟨Z899,Z5265,Z899,Z899⟩,⟨Z1777,(R Z6769 u28 28),Z1777,Z1777⟩,⟨Z2758,Z7301,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z326 71),Z4523,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1082,Z5423,Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R Z6892 u95 95),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),(R Z7460 u95 95),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z491 u106 106),(R Z4802 u76 76),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u57 Z1248 57),Z5579,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2233 107),(R Z6998 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3386,Z7612,Z3386,Z3386⟩⟩,⟨⟨(R u110 Z696 110),Z4948,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R (R Z1499 u95 95) u125 125),Z5726,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u57 Z2521 57),Z7152,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3824,(R Z7756 u28 28),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4007 u76 76),(R Z7784 u95 95),(R u1 Z11 1)⟩,⟨Z758,Z4989,Z758,Z758⟩,⟨Z1649,Z5826,Z1649,Z1649⟩,⟨Z2596,Z7209,Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4320,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z950 84),Z5319,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1871,Z6822,Z1871,Z1871⟩,⟨Z2848,Z7352,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z362 71),Z4682,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),(R Z5453 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u48 Z2035 48),(R Z6923 u95 95),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u121 Z3059 121),Z7515,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z559,(R Z4833 u76 76),Z559,Z559⟩,⟨(R (R Z1337 u94 94) u122 122),Z5628,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2295,Z7035,Z2295,Z2295⟩,⟨Z3491,Z7673,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4064,Z7841,(R u65 Z28 65)⟩,⟨(R (R Z809 u76 76) u112 112),Z5049,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R u65 Z1700 65),Z5861,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2651,(R Z7249 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z288,Z4392,Z288,Z288⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5360 u100 100),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1921,(R Z6848 u95 95),Z1921,Z1921⟩,⟨Z2868,(R Z7401 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u1 Z405 1),(R Z4747 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1197,Z5498,Z1197,Z1197⟩,⟨(R (R Z2081 u100 100) u112 112),Z6945,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),Z7546,(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z632,(R Z4857 u76 76),Z632,Z632⟩,⟨Z1391,(R Z5655 u100 100),Z1391,Z1391⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z7072 u28 28),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3548,Z7707,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4112,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z859,Z5245,Z859,Z859⟩,⟨Z1735,Z6727,Z1735,Z1735⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7279,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4484 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1056,Z5405,Z1056,Z1056⟩,⟨Z1957,Z6870,Z1957,Z1957⟩,⟨Z2914,(R Z7446 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u42 Z453 42),(R (R Z4787 u76 76) u100 100),(R u42 Z453 42),(R u42 Z453 42)⟩,⟨Z1223,(R Z5527 u100 100),Z1223,Z1223⟩,⟨(R u107 Z2216 107),(R Z6983 u95 95),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3355,(R Z7592 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z4900 u76 76),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1461,(R Z5696 u100 100),Z1461,Z1461⟩,⟨(R u48 Z2461 48),(R (R Z7128 u28 28) u95 95),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3665,(R Z7742 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4240,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z904 84),Z5287,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1790 u43 43),(R Z6783 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7309,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4548,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5429,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1996 7),Z6896,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7464,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z499,(R Z4809 u76 76),Z499,Z499⟩,⟨(R u121 Z1271 121),(R Z5587 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2237 107),(R Z7004 u95 95),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3422,Z7618,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z710 7),Z4952,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1558,Z5731,Z1558,Z1558⟩,⟨(R u121 Z2538 121),Z7160,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3868,(R Z7762 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4031 u76 76),(R Z7793 u95 95),(R u1 Z15 1)⟩,⟨Z770,(R Z4997 u100 100),Z770,Z770⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5832,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨Z2630,Z7220,Z2630,Z2630⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4324 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z998 84),Z5332,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1893,Z6832,Z1893,Z1893⟩,⟨Z2852,(R Z7356 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z366 71),Z4722,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),Z5461,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2042,Z6927,Z2042,Z2042⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7523 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R (R Z4838 u76 76) u100 100),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨Z1352,Z5638,Z1352,Z1352⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7047,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3501,(R (R Z7688 u28 28) u95 95),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4076 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),Z5200,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1706,Z5866,Z1706,Z1706⟩,⟨Z2657,(R Z7253 u28 28),Z2657,Z2657⟩⟩,⟨⟨Z292,Z4419,Z292,Z292⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5367,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1925,(R Z6852 u95 95),Z1925,Z1925⟩,⟨Z2874,Z7416,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z422 65),(R Z4768 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1206,Z5504,Z1206,Z1206⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6955,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨Z3317,Z7567,Z3317,Z3317⟩⟩,⟨⟨Z647,(R Z4879 u76 76),Z647,Z647⟩,⟨(R u84 Z1422 84),(R Z5660 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u48 Z2404 48),Z7076,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3610,Z7714,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4120,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z881,(R Z5252 u100 100),Z881,Z881⟩,⟨(R (R Z1760 u100 100) u106 106),Z6742,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2731,Z7289,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z317 7),(R Z4494 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1070,Z5411,Z1070,Z1070⟩,⟨(R u110 Z1965 110),Z6884,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u57 Z2940 57),(R Z7450 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u42 Z460 42),(R Z4794 u76 76),(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R u84 Z1227 84),(R Z5531 u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u107 Z2222 107),Z6988,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3373,(R Z7597 u95 95),Z3373,Z3373⟩⟩,⟨⟨Z680,(R Z4925 u100 100),Z680,Z680⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5700 u100 100),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R Z7132 u28 28),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩,⟨Z3694,(R Z7747 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4256,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z909,Z5291,Z909,Z909⟩,⟨(R Z1814 u100 100),Z6789,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2826,(R Z7322 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z334,Z4628,Z334,Z334⟩,⟨Z1108,Z5437,Z1108,Z1108⟩,⟨(R u71 Z2012 71),Z6901,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3022 57),Z7475,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4813 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u121 Z1279 121),(R Z5594 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2241 107),Z7010,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3428,(R Z7634 u95 95),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z719 7),Z4964,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1563,Z5741,Z1563,Z1563⟩,⟨(R u121 Z2547 121),Z7173,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R Z3975 u76 76),(R Z7769 u95 95),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4042 u76 76),Z7818,(R u65 Z19 65)⟩,⟨(R u48 Z778 48),(R Z5001 u100 100),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u1 Z1666 1),Z5837,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2640 116),Z7231,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z247,Z4352,Z247,Z247⟩,⟨(R u84 Z1004 84),Z5347,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1899,(R (R Z6839 u28 28) u95 95),Z1899,Z1899⟩,⟨Z2858,Z7377,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z370 71),Z4731,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),Z5483,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u48 Z2050 48),Z6934,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7527 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z611,(R (R Z4845 u76 76) u100 100),Z611,Z611⟩,⟨(R (R Z1364 u28 28) u155 155),Z5643,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u110 Z2323 110),Z7055,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3517,(R Z7692 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4092,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z843 65),Z5214,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1718,Z5871,Z1718,Z1718⟩,⟨(R u116 Z2693 116),(R Z7261 u95 95),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z296,Z4427,Z296,Z296⟩,⟨Z1030,Z5372,Z1030,Z1030⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6859,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2878,Z7430,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z430 65),(R Z4773 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1212,(R Z5509 u100 100),Z1212,Z1212⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6965,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3322,Z7581,Z3322,Z3322⟩⟩,⟨⟨Z652,(R Z4889 u76 76),Z652,Z652⟩,⟨(R u84 Z1429 84),(R Z5682 u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2415,Z7091,Z2415,Z2415⟩,⟨Z3642,Z7727,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4199,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z891 84),(R Z5257 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1765,Z6757,Z1765,Z1765⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7297 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4506 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1075,Z5415,Z1075,Z1075⟩,⟨(R u7 Z1981 7),Z6888,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),(R Z7455 u95 95),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4798 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u57 Z1239 57),Z5564,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2226 107),(R Z6994 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3380,Z7605,Z3380,Z3380⟩⟩,⟨⟨(R u110 Z687 110),(R Z4940 u100 100),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z5704 u100 100),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R u57 Z2509 57),(R Z7139 u95 95),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3756,(R Z7751 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4283,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z932,Z5303,Z932,Z932⟩,⟨Z1823,(R Z6808 u28 28),Z1823,Z1823⟩,⟨Z2832,Z7337,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z338 7),Z4639,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5442,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2019 71),Z6911,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3045 121),Z7483,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4821 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5600,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u48 (R u42 Z2255 42) 48),Z7018,(R u48 (R u42 Z2255 42) 48),(R u48 (R u42 Z2255 42) 48)⟩,⟨Z3445,(R Z7646 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z725 7),Z4971,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1577,Z5748,Z1577,Z1577⟩,⟨Z2556,(R Z7178 u28 28),Z2556,Z2556⟩,⟨(R Z3988 u76 76),(R Z7773 u95 95),(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3998 u76 76),(R Z7781 u95 95),(R u1 Z5 1)⟩,⟨(R u71 Z746 71),Z4985,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5823,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z7196,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u84 Z179 84),Z4315,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z943,Z5312,Z943,Z943⟩,⟨Z1833,Z6814,Z1833,Z1833⟩,⟨Z2840,Z7347,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z343 7),Z4644,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1135 7),(R Z5450 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2031,Z6920,Z2031,Z2031⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7506,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z553,(R (R Z4826 u76 76) u100 100),Z553,Z553⟩,⟨Z1322,Z5607,Z1322,Z1322⟩,⟨(R u48 Z2260 48),Z7026,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3471,Z7661,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4056,Z7833,(R u65 Z25 65)⟩,⟨(R (R Z806 u76 76) u112 112),Z5034,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u65 Z1694 65),Z5857,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2646 116),Z7244,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z270,Z4371,Z270,Z270⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5357 u100 100),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1914,(R Z6844 u28 28),Z1914,Z1914⟩,⟨Z2864,Z7388,Z2864,Z2864⟩⟩,⟨⟨(R u1 Z396 1),(R Z4743 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1184,Z5494,Z1184,Z1184⟩,⟨(R (R Z2078 u100 100) u112 112),Z6939,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z7540,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z625,(R Z4853 u76 76),Z625,Z625⟩,⟨(R Z1388 u95 95),Z5649,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2347 u125 125),Z7061,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3545,(R Z7698 u95 95),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4107,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z853 65),Z5236,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u42 Z1729 42),(R Z6721 u28 28),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7274,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4468,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1049,Z5395,Z1049,Z1049⟩,⟨(R u110 Z1952 110),Z6866,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7440,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z446,(R Z4782 u76 76),Z446,Z446⟩,⟨(R u84 Z1220 84),(R Z5521 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R (R u42 Z2159 42) u46 46) u58 58) u170 170),Z6977,(R (R (R (R u42 Z2159 42) u46 46) u58 58) u170 170),(R (R (R (R u42 Z2159 42) u46 46) u58 58) u170 170)⟩,⟨Z3351,(R Z7589 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z4896 u76 76),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R Z1443 u76 76),(R Z5693 u100 100),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u107 Z2446 107),(R Z7118 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3651,(R (R Z7737 u28 28) u95 95),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,Z4212,Z88,Z88⟩,⟨(R u84 Z901 84),Z5266,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1787 u43 43),Z6772,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2761,Z7302,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z327 71),Z4524,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1088,Z5425,Z1088,Z1088⟩,⟨(R u7 Z1992 7),Z6893,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z7461,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z4805 u76 76),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R u121 Z1265 121),Z5580,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u107 Z2234 107),(R Z7000 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3388,Z7613,Z3388,Z3388⟩⟩,⟨⟨(R Z699 u94 94),Z4949,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1554,Z5728,Z1554,Z1554⟩,⟨(R u57 Z2524 57),Z7154,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3825,(R Z7758 u28 28),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4019 u76 76),(R Z7787 u95 95),(R u1 Z12 1)⟩,⟨Z761,Z4990,Z761,Z761⟩,⟨(R (R Z1653 u94 94) u95 95),Z5827,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u116 Z2602 116),Z7211,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4321 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z952 84),Z5323,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1874,Z6823,Z1874,Z1874⟩,⟨Z2849,(R (R Z7353 u28 28) u95 95),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z363 71),Z4683,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),Z5456,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2036,Z6924,Z2036,Z2036⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7516,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z561,(R Z4835 u76 76),Z561,Z561⟩,⟨(R (R Z1339 u94 94) u122 122),Z5629,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2308,Z7037,Z2308,Z2308⟩,⟨Z3495,Z7674,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4067,Z7845,(R u65 Z29 65)⟩,⟨(R (R Z810 u76 76) u112 112),Z5054,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u65 Z1701 65),Z5862,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2652,(R Z7250 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z289,Z4411,Z289,Z289⟩,⟨(R u84 Z1013 84),(R Z5361 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1922,(R Z6849 u95 95),Z1922,Z1922⟩,⟨Z2869,Z7405,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z415 65),(R Z4748 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1202,Z5501,Z1202,Z1202⟩,⟨(R (R Z2082 u100 100) u112 112),Z6947,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),Z7547,(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z635,(R Z4858 u76 76),Z635,Z635⟩,⟨(R Z1392 u95 95),(R Z5657 u100 100),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R u110 (R Z2396 u106 106) 110) u112 112),(R Z7073 u95 95),(R (R u110 (R Z2396 u106 106) 110) u112 112),(R (R u110 (R Z2396 u106 106) 110) u112 112)⟩,⟨Z3550,Z7708,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4115,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z864,Z5246,Z864,Z864⟩,⟨Z1744,Z6732,Z1744,Z1744⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7280,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4489 u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1058,Z5406,Z1058,Z1058⟩,⟨(R u110 Z1959 110),Z6871,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u116 Z2923 116),(R Z7447 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u42 Z456 42),(R Z4788 u76 76),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1224,(R Z5528 u100 100),Z1224,Z1224⟩,⟨(R u107 Z2217 107),Z6985,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3357,(R Z7593 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z4901 u76 76),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1464,(R Z5697 u100 100),Z1464,Z1464⟩,⟨(R u48 Z2463 48),(R Z7129 u28 28),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3670,(R Z7743 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4244,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z905 84),Z5288,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1791 u43 43),Z6786,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7310 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4551,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5430,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1997 7),Z6897,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,Z7468,Z3018,Z3018⟩⟩,⟨⟨Z514,(R Z4810 u76 76),Z514,Z514⟩,⟨(R u121 Z1274 121),(R Z5590 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2238 107),(R Z7005 u95 95),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3424,Z7620,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z713 7),Z4953,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1559,Z5738,Z1559,Z1559⟩,⟨(R u121 Z2541 121),Z7162,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R Z3895 u76 76),(R Z7763 u28 28),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4035 u76 76),Z7798,(R u1 Z16 1)⟩,⟨(R u48 Z771 48),(R Z4998 u100 100),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5833,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2632,Z7221,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4328,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5340 u100 100),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1894,Z6833,Z1894,Z1894⟩,⟨Z2853,(R Z7357 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u71 Z367 71),Z4724,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1149 7),Z5462,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u48 Z2044 48),Z6928,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7524 u28 28),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z599,(R (R Z4841 u76 76) u100 100),Z599,Z599⟩,⟨Z1358,Z5640,Z1358,Z1358⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7049,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3503,(R Z7689 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4079,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z819 1),Z5206,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1712,Z5868,Z1712,Z1712⟩,⟨Z2658,(R Z7254 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z293,Z4420,Z293,Z293⟩,⟨(R u84 Z1017 84),Z5369,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1928,(R Z6855 u95 95),Z1928,Z1928⟩,⟨Z2875,Z7417,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z424 65),(R Z4769 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1207 u20 20),Z5505,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6959,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨Z3318,(R Z7568 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z649,(R Z4880 u76 76),Z649,Z649⟩,⟨Z1424,(R Z5661 u100 100),Z1424,Z1424⟩,⟨(R u48 Z2405 48),Z7078,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3611,Z7719,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4191,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z882,(R Z5253 u100 100),Z882,Z882⟩,⟨(R Z1761 u100 100),Z6744,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2735,Z7293,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z318 71),(R Z4498 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1072,Z5412,Z1072,Z1072⟩,⟨(R u110 Z1968 110),Z6885,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u57 Z2941 57),(R Z7452 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z461,(R Z4795 u76 76),Z461,Z461⟩,⟨Z1228,Z5540,Z1228,Z1228⟩,⟨(R u107 Z2223 107),Z6989,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3375,(R Z7598 u95 95),Z3375,Z3375⟩⟩,⟨⟨(R u110 Z682 110),Z4929,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5701 u100 100),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R Z7133 u28 28),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩,⟨Z3696,(R Z7748 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4263,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z910,Z5299,Z910,Z910⟩,⟨Z1819,(R Z6796 u28 28),Z1819,Z1819⟩,⟨Z2827,Z7326,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z335 7),Z4631,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1114,Z5438,Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z6905,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3029 57),Z7476,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4814 u76 76) u100 100),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u121 Z1280 121),(R Z5595 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,Z7012,Z2242,Z2242⟩,⟨Z3430,Z7637,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z720 7),Z4965,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1565,Z5742,Z1565,Z1565⟩,⟨(R u121 Z2548 121),Z7174,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R Z3976 u76 76),(R Z7770 u95 95),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4043 u76 76),Z7819,(R u65 Z20 65)⟩,⟨Z779,Z5006,Z779,Z779⟩,⟨(R u1 Z1672 1),Z5853,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2642 116),Z7232,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z263,Z4356,Z263,Z263⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5348,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1902,(R Z6840 u28 28),Z1902,Z1902⟩,⟨Z2859,Z7383,Z2859,Z2859⟩⟩,⟨⟨Z386,(R Z4734 u76 76),Z386,Z386⟩,⟨(R u71 Z1167 71),Z5484,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2053,Z6935,Z2053,Z2053⟩,⟨Z3211,(R Z7530 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z615,(R (R Z4846 u76 76) u100 100),Z615,Z615⟩,⟨Z1369,Z5644,Z1369,Z1369⟩,⟨(R u110 Z2325 110),Z7056,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3519,(R Z7693 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4098,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z845 65),Z5220,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u42 Z1720 42),Z5872,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u116 Z2694 116),Z7265,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z297,Z4439,Z297,Z297⟩,⟨Z1032,Z5391,Z1032,Z1032⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6862,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2888,(R Z7434 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z431 65),(R Z4776 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1213 84),Z5513,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6968,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3323,Z7582,Z3323,Z3323⟩⟩,⟨⟨Z653,(R Z4890 u76 76),Z653,Z653⟩,⟨(R u84 Z1431 84),(R Z5683 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2427 u43 43),(R Z7097 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3644,(R (R Z7733 u28 28) u95 95),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4200,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z892 84),Z5260,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1766,Z6758,Z1766,Z1766⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7298 u95 95),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4507 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1076,Z5417,Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z6889,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7456 u95 95),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4799 u76 76),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u57 Z1242 57),Z5574,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2228 107),(R Z6995 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3382,Z7607,Z3382,Z3382⟩⟩,⟨⟨Z689,Z4944,Z689,Z689⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z5705 u100 100),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R u57 Z2512 57),(R Z7141 u95 95),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3757,(R Z7753 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z163,Z4300,Z163,Z163⟩,⟨Z935,Z5305,Z935,Z935⟩,⟨Z1825,Z6810,Z1825,Z1825⟩,⟨Z2833,Z7338,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z339 7),Z4640,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5443 u100 100),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2021 71),Z6913,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3046 121),(R Z7491 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z547,(R Z4822 u76 76),Z547,Z547⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5602,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u42 Z2256 42),Z7019,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3446,(R Z7647 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z733 71),Z4977,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1578,Z5749,Z1578,Z1578⟩,⟨Z2560,Z7181,Z2560,Z2560⟩,⟨(R Z3990 u76 76),(R Z7775 u95 95),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4002 u76 76) u100 100),(R Z7782 u95 95),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),Z4986,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5824,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2589 116),Z7198,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4316,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z945 84),(R Z5315 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1836,Z6817,Z1836,Z1836⟩,⟨Z2842,Z7349,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z344 7),Z4647,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1137 7),(R Z5451 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u48 Z2032 48),Z6921,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 Z3057 121),Z7508,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z555,(R Z4830 u76 76),Z555,Z555⟩,⟨Z1328,Z5626,Z1328,Z1328⟩,⟨(R u48 Z2261 48),Z7028,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3472,Z7663,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4059,Z7834,(R u65 Z26 65)⟩,⟨(R (R Z807 u76 76) u112 112),Z5044,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨(R u65 Z1695 65),Z5858,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2647 116),Z7247,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z272,(R Z4376 u100 100),Z272,Z272⟩,⟨(R u84 Z1010 84),(R Z5358 u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1919,(R Z6845 u28 28),Z1919,Z1919⟩,⟨Z2865,Z7389,Z2865,Z2865⟩⟩,⟨⟨(R u1 Z398 1),(R Z4745 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1191,Z5496,Z1191,Z1191⟩,⟨(R Z2079 u100 100),Z6940,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3254,Z7542,Z3254,Z3254⟩⟩,⟨⟨Z628,(R Z4855 u76 76),Z628,Z628⟩,⟨(R Z1389 u95 95),Z5650,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z7062,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3546,(R Z7699 u95 95),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4108,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z854 65),Z5239,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u42 Z1730 42),Z6724,(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u116 Z2703 116),Z7275,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4471 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1051,Z5396,Z1051,Z1051⟩,⟨Z1954,Z6868,Z1954,Z1954⟩,⟨(R u116 Z2910 116),(R (R Z7444 u28 28) u95 95),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u42 Z450 42),(R Z4783 u76 76),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u84 Z1221 84),(R Z5524 u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R (R u42 Z2161 42) u46 46) u58 58) u170 170),Z6978,(R (R (R (R u42 Z2161 42) u46 46) u58 58) u170 170),(R (R (R (R u42 Z2161 42) u46 46) u58 58) u170 170)⟩,⟨Z3352,(R Z7590 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R Z674 u46 46) u142 142),(R Z4897 u76 76),(R (R Z674 u46 46) u142 142),(R (R Z674 u46 46) u142 142)⟩,⟨Z1447,(R Z5694 u100 100),Z1447,Z1447⟩,⟨(R Z2451 u112 112),Z7122,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3661,(R (R Z7740 u28 28) u95 95),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4223,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z902 84),Z5267,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1788,Z6773,Z1788,Z1788⟩,⟨Z2764,Z7303,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z328 71),Z4531,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5426,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1993 7),Z6894,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z7462,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z493,(R Z4807 u76 76),Z493,Z493⟩,⟨(R u121 Z1268 121),Z5584,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u107 Z2235 107),(R Z7001 u95 95),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3390,Z7614,Z3390,Z3390⟩⟩,⟨⟨Z705,Z4950,Z705,Z705⟩,⟨Z1555,Z5729,Z1555,Z1555⟩,⟨(R u57 Z2525 57),Z7158,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3854,(R Z7759 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4020 u76 76),(R Z7790 u95 95),(R u1 Z13 1)⟩,⟨(R u48 Z765 48),(R Z4994 u100 100),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z5829,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7216,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4322 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z969,Z5324,Z969,Z969⟩,⟨Z1879,(R Z6829 u28 28),Z1879,Z1879⟩,⟨Z2850,(R Z7354 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z364 71),Z4704,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),Z5458,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u48 Z2038 48),Z6925,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z7518,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z564,(R Z4836 u76 76),Z564,Z564⟩,⟨(R (R Z1340 u94 94) u122 122),Z5630,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2310,(R Z7043 u28 28),Z2310,Z2310⟩,⟨Z3498,Z7675,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4071,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z811,Z5194,Z811,Z811⟩,⟨(R u65 Z1703 65),Z5863,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,(R Z7251 u28 28),Z2655,Z2655⟩⟩,⟨⟨Z290,Z4412,Z290,Z290⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5362 u100 100),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1923,(R Z6850 u95 95),Z1923,Z1923⟩,⟨Z2872,Z7407,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z418 65),(R Z4749 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1203 u20 20),Z5502,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2083,(R Z6950 u95 95),Z2083,Z2083⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),Z7548,(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z644,(R Z4877 u76 76),Z644,Z644⟩,⟨(R Z1393 u95 95),(R Z5658 u100 100),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2401,Z7074,Z2401,Z2401⟩,⟨Z3608,Z7712,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4116,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z869,(R Z5247 u100 100),Z869,Z869⟩,⟨Z1757,Z6733,Z1757,Z1757⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7282,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4490 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1064,Z5408,Z1064,Z1064⟩,⟨(R u110 Z1961 110),Z6873,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7448 u28 28),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z457,(R Z4791 u76 76),Z457,Z457⟩,⟨(R u84 Z1225 84),(R Z5529 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u107 Z2219 107),Z6986,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3359,(R Z7594 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z4903 u76 76),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5698 u100 100),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u48 Z2472 48),(R Z7130 u28 28),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3689,(R Z7744 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4248,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z906 84),Z5289,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u107 Z1805 107),Z6787,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7314,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4625,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1103,(R Z5431 u100 100),Z1103,Z1103⟩,⟨(R u71 Z2007 71),Z6898,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3019 57),Z7470,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4811 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u121 Z1276 121),(R Z5592 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2239 107),(R Z7006 u95 95),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3425,Z7622,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z714 7),(R Z4954 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1560,Z5739,Z1560,Z1560⟩,⟨(R u121 Z2542 121),Z7163,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R Z3927 u100 100),(R Z7765 u28 28),(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4038 u76 76),Z7799,(R u1 Z17 1)⟩,⟨(R u48 Z774 48),(R Z4999 u100 100),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1659,Z5834,Z1659,Z1659⟩,⟨(R (R Z2634 u52 52) u179 179),Z7223,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4339,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1001 84),Z5344,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1895,Z6834,Z1895,Z1895⟩,⟨Z2855,(R Z7364 u95 95),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z368 71),Z4727,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1158 71),Z5463,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u48 Z2045 48),Z6929,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u116 Z3105 116),(R Z7525 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z602,(R (R Z4843 u76 76) u100 100),Z602,Z602⟩,⟨Z1359,Z5641,Z1359,Z1359⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7053,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3505,(R Z7690 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4080,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z823 1),Z5209,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1713,Z5869,Z1713,Z1713⟩,⟨Z2659,(R Z7258 u95 95),Z2659,Z2659⟩⟩,⟨⟨Z294,(R Z4422 u100 100),Z294,Z294⟩,⟨Z1023,Z5370,Z1023,Z1023⟩,⟨Z1931,Z6856,Z1931,Z1931⟩,⟨Z2876,Z7419,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z427 65),(R Z4770 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1209 84),Z5506,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2100 57),(R Z6961 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3319,Z7572,Z3319,Z3319⟩⟩,⟨⟨Z650,(R Z4881 u76 76),Z650,Z650⟩,⟨(R u84 Z1425 84),(R Z5662 u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u48 Z2409 48),(R Z7085 u28 28),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3613,Z7720,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4192,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z885 u20 20),(R Z5254 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6753,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7294,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4502 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1073,Z5413,Z1073,Z1073⟩,⟨(R Z1973 u118 118),Z6886,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2945 57),(R Z7453 u95 95),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z472,(R Z4796 u76 76),Z472,Z472⟩,⟨Z1232,Z5560,Z1232,Z1232⟩,⟨(R u107 Z2224 107),(R (R Z6992 u28 28) u95 95),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3376,(R Z7599 u95 95),Z3376,Z3376⟩⟩,⟨⟨Z683,Z4935,Z683,Z683⟩,⟨Z1490,(R Z5702 u100 100),Z1490,Z1490⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R Z7134 u28 28),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩,⟨Z3753,(R Z7749 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z141,(R Z4266 u100 100),Z141,Z141⟩,⟨Z915,Z5300,Z915,Z915⟩,⟨Z1820,Z6802,Z1820,Z1820⟩,⟨Z2830,Z7332,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z336 7),Z4635,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1123 u94 94),Z5439,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2016 71),(R Z6907 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3031 57),Z7479,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4818 u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1282,(R Z5596 u100 100),Z1282,Z1282⟩,⟨(R u48 (R u42 Z2253 42) 48),Z7016,(R u48 (R u42 Z2253 42) 48),(R u48 (R u42 Z2253 42) 48)⟩,⟨Z3441,Z7639,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z722 7),Z4966,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1566,Z5745,Z1566,Z1566⟩,⟨(R u121 Z2550 121),Z7176,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨(R Z3983 u76 76),(R Z7771 u95 95),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4044 u76 76),Z7820,(R u65 Z21 65)⟩,⟨Z787,Z5030,Z787,Z787⟩,⟨(R Z1680 u161 161),Z5854,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R u116 Z2643 116),Z7241,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z267,Z4364,Z267,Z267⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5349,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1903,(R Z6841 u28 28),Z1903,Z1903⟩,⟨Z2860,Z7384,Z2860,Z2860⟩⟩,⟨⟨Z387,(R Z4736 u76 76),Z387,Z387⟩,⟨(R u71 Z1171 71),Z5485,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2059,(R Z6936 u28 28),Z2059,Z2059⟩,⟨Z3231,(R Z7532 u95 95),Z3231,Z3231⟩⟩,⟨⟨Z620,(R (R Z4847 u76 76) u100 100),Z620,Z620⟩,⟨Z1370,Z5645,Z1370,Z1370⟩,⟨Z2334,(R Z7058 u28 28),Z2334,Z2334⟩,⟨Z3521,(R Z7694 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4099,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),(R Z5223 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u42 Z1723 42),Z6713,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7268,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨Z298,Z4447,Z298,Z298⟩,⟨Z1044,Z5392,Z1044,Z1044⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6863,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z7435 u95 95),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z436,(R Z4778 u76 76),Z436,Z436⟩,⟨(R u84 Z1215 84),Z5515,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u42 Z2145 42),(R Z6972 u28 28),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3325,Z7584,Z3325,Z3325⟩⟩,⟨⟨Z654,(R Z4891 u76 76),Z654,Z654⟩,⟨Z1433,(R Z5684 u100 100),Z1433,Z1433⟩,⟨(R u107 Z2439 107),Z7101,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3645,(R (R Z7734 u28 28) u95 95),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4203,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z894 84),Z5263,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1768,Z6760,Z1768,Z1768⟩,⟨(R (R Z2745 u61 61) u181 181),Z7299,(R (R Z2745 u61 61) u181 181),(R (R Z2745 u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4508 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1077,Z5418,Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z6890,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),(R Z7457 u95 95),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R Z4800 u76 76),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R u57 Z1244 57),Z5575,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2230 107),(R Z6996 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3384,Z7608,Z3384,Z3384⟩⟩,⟨⟨(R u110 Z691 110),Z4946,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z5706 u100 100),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R u57 Z2515 57),Z7145,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3818,(R Z7754 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4303,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z938 u20 20),Z5308,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1827,Z6811,Z1827,Z1827⟩,⟨Z2836,Z7340,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z340 7),Z4641,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5446 u100 100),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2022 71),Z6917,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7494,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z548,(R Z4823 u76 76),Z548,Z548⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5604,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u42 Z2257 42),Z7022,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3447,(R Z7652 u95 95),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z736 71),Z4978,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1579,Z5750,Z1579,Z1579⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z7182,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,⟨(R Z3992 u76 76),(R Z7776 u95 95),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4006 u76 76),(R Z7783 u95 95),(R u1 Z7 1)⟩,⟨(R Z754 u95 95),Z4988,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5825,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2590 116),Z7208,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z194,Z4319,Z194,Z194⟩,⟨(R u84 Z948 84),Z5316,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1839 u52 52) u164 164),(R Z6819 u28 28),(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨Z2843,Z7350,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z361 71),Z4679,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),(R Z5452 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2033,(R Z6922 u28 28),Z2033,Z2033⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7513 u95 95),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z557,(R Z4832 u76 76),Z557,Z557⟩,⟨(R (R Z1336 u94 94) u122 122),Z5627,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),Z7033,(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112)⟩,⟨Z3489,Z7667,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4060,Z7837,(R u65 Z27 65)⟩,⟨(R Z808 u112 112),Z5045,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u65 Z1698 65),Z5859,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2649 116),(R (R Z7248 u28 28) u95 95),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z287,Z4391,Z287,Z287⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5359 u100 100),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1920,(R Z6847 u28 28),Z1920,Z1920⟩,⟨Z2866,Z7396,Z2866,Z2866⟩⟩,⟨⟨(R u1 Z402 1),(R Z4746 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1196,Z5497,Z1196,Z1196⟩,⟨(R Z2080 u112 112),Z6942,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7545,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z631,(R Z4856 u76 76),Z631,Z631⟩,⟨(R Z1390 u95 95),Z5652,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z7070,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3547,(R Z7701 u95 95),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4111,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z856 65),Z5243,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u42 Z1732 42),Z6725,(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7278,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4483 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1053,Z5404,Z1053,Z1053⟩,⟨(R u110 Z1955 110),Z6869,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u116 Z2911 116),(R Z7445 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z452,(R Z4784 u76 76),Z452,Z452⟩,⟨Z1222,(R Z5526 u100 100),Z1222,Z1222⟩,⟨(R (R (R (R u42 Z2162 42) u46 46) u58 58) u170 170),(R Z6982 u28 28),(R (R (R (R u42 Z2162 42) u46 46) u58 58) u170 170),(R (R (R (R u42 Z2162 42) u46 46) u58 58) u170 170)⟩,⟨Z3353,(R Z7591 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z4899 u76 76),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1459,(R Z5695 u100 100),Z1459,Z1459⟩,⟨(R u48 Z2459 48),Z7124,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3663,(R Z7741 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4224,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z903 84),Z5286,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1789 u43 43),Z6775,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7308,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4539,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5427,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1995 7),Z6895,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),Z7463,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z496,(R Z4808 u76 76),Z496,Z496⟩,⟨(R u121 Z1270 121),Z5586,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 Z2236 107),(R Z7003 u95 95),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3413,Z7617,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z707 7),Z4951,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1557,Z5730,Z1557,Z1557⟩,⟨(R u121 Z2535 121),Z7159,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3866,(R Z7760 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4030 u76 76),(R Z7791 u95 95),(R u1 Z14 1)⟩,⟨(R u48 Z768 48),(R Z4996 u100 100),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),Z5830,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨Z2613,(R Z7217 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4323 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z997 84),(R Z5328 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1885,Z6831,Z1885,Z1885⟩,⟨Z2851,(R Z7355 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z365 71),Z4716,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),Z5459,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u48 Z2041 48),Z6926,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R Z7522 u28 28) u95 95),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R Z4837 u76 76),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨Z1341,Z5631,Z1341,Z1341⟩,⟨Z2313,Z7045,Z2313,Z2313⟩,⟨Z3500,Z7678,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4075 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R Z5196 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),Z5864,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,(R Z7252 u28 28),Z2656,Z2656⟩⟩,⟨⟨Z291,Z4416,Z291,Z291⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5365,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1924,(R Z6851 u95 95),Z1924,Z1924⟩,⟨Z2873,(R Z7413 u28 28),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z421 65),(R Z4750 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1205 u20 20),Z5503,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6953,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R (R Z3263 u95 95) u125 125),Z7557,(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨Z646,(R Z4878 u76 76),Z646,Z646⟩,⟨Z1421,(R Z5659 u100 100),Z1421,Z1421⟩,⟨(R u48 Z2403 48),Z7075,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3609,Z7713,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4119,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z873,(R Z5250 u100 100),Z873,Z873⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z6738 u28 28),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2719,Z7283,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z316 7),(R Z4491 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1067,Z5410,Z1067,Z1067⟩,⟨Z1963,Z6874,Z1963,Z1963⟩,⟨(R u57 Z2939 57),(R Z7449 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u42 Z459 42),(R Z4793 u76 76),(R u42 Z459 42),(R u42 Z459 42)⟩,⟨(R u84 Z1226 84),(R Z5530 u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u107 Z2220 107),Z6987,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3372,(R Z7596 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z679,Z4921,Z679,Z679⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5699 u100 100),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R Z7131 u28 28),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩,⟨Z3691,(R Z7745 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4251,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z908,Z5290,Z908,Z908⟩,⟨(R u107 Z1808 107),Z6788,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2825,Z7321,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z333 71),Z4627,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1105,Z5435,Z1105,Z1105⟩,⟨(R u71 Z2010 71),Z6900,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3020 57),Z7474,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4812 u76 76),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u121 Z1277 121),(R Z5593 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2240 107),Z7009,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3427,Z7623,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z716 7),Z4958,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1562,Z5740,Z1562,Z1562⟩,⟨(R u121 Z2544 121),Z7169,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3931,(R Z7767 u28 28),Z3931,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4041 u76 76),Z7808,(R u1 Z18 1)⟩,⟨(R u48 Z777 48),(R Z5000 u100 100),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R u1 Z1663 1),Z5835,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2635 u52 52) u179 179),Z7227,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4340,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5346,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1897,Z6835,Z1897,Z1897⟩,⟨Z2856,Z7370,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z369 71),Z4729,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1161 71),Z5482,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u48 Z2047 48),Z6931,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u116 Z3117 116),(R Z7526 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z609,(R (R Z4844 u76 76) u100 100),Z609,Z609⟩,⟨(R (R Z1363 u28 28) u155 155),Z5642,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7054,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3506,(R Z7691 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z35,Z4091,Z35,Z35⟩,⟨(R u65 Z840 65),(R Z5210 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u42 Z1717 42),Z5870,(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨Z2665,(R Z7259 u95 95),Z2665,Z2665⟩⟩,⟨⟨Z295,(R Z4423 u100 100),Z295,Z295⟩,⟨Z1024,Z5371,Z1024,Z1024⟩,⟨Z1937,Z6858,Z1937,Z1937⟩,⟨Z2877,Z7428,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4772 u76 76) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1210,Z5508,Z1210,Z1210⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6964,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3321,(R Z7578 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z651,(R Z4882 u76 76),Z651,Z651⟩,⟨Z1427,(R Z5681 u100 100),Z1427,Z1427⟩,⟨(R u48 Z2411 48),Z7089,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3633,Z7723,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4196,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z887 u20 20),(R Z5256 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1764 u100 100) u106 106),(R Z6754 u28 28),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7295,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4505 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1074,Z5414,Z1074,Z1074⟩,⟨Z1977,Z6887,Z1977,Z1977⟩,⟨(R u57 Z2946 57),(R Z7454 u95 95),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z483,(R Z4797 u76 76),Z483,Z483⟩,⟨Z1235,Z5563,Z1235,Z1235⟩,⟨(R u107 Z2225 107),(R Z6993 u28 28),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3378,(R Z7601 u95 95),Z3378,Z3378⟩⟩,⟨⟨(R u110 Z685 110),Z4937,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5703 u100 100),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2507,(R Z7136 u28 28),Z2507,Z2507⟩,⟨Z3754,(R Z7750 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z159,Z4272,Z159,Z159⟩,⟨Z917,Z5301,Z917,Z917⟩,⟨Z1822,Z6805,Z1822,Z1822⟩,⟨Z2831,(R Z7333 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u7 Z337 7),Z4636,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5441,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2018 71),Z6910,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),Z7482,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4820 u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1288,(R Z5597 u100 100),Z1288,Z1288⟩,⟨(R u48 (R u42 Z2254 42) 48),Z7017,(R u48 (R u42 Z2254 42) 48),(R u48 (R u42 Z2254 42) 48)⟩,⟨Z3443,(R Z7644 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z723 7),(R Z4967 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1574,Z5747,Z1574,Z1574⟩,⟨(R u121 Z2551 121),Z7177,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨(R Z3984 u76 76),(R Z7772 u95 95),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4048 u76 76),Z7822,(R u65 Z22 65)⟩,⟨Z798,Z5031,Z798,Z798⟩,⟨(R u65 Z1689 65),Z5855,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2644 116),Z7242,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z268,Z4367,Z268,Z268⟩,⟨(R u84 Z1007 84),(R Z5352 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1905,(R Z6842 u28 28),Z1905,Z1905⟩,⟨Z2862,Z7385,Z2862,Z2862⟩⟩,⟨⟨(R u1 Z389 1),(R Z4737 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),Z5486,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2072,(R Z6937 u95 95),Z2072,Z2072⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7533 u95 95),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z621,(R (R Z4848 u76 76) u100 100),Z621,Z621⟩,⟨Z1375,Z5646,Z1375,Z1375⟩,⟨Z2336,(R Z7059 u95 95),Z2336,Z2336⟩,⟨Z3522,(R Z7696 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4100,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z849 65),Z5233,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1724,Z6715,Z1724,Z1724⟩,⟨(R u116 Z2697 116),Z7272,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z302 7),Z4459,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1046,Z5393,Z1046,Z1046⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6864,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7437,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z440,(R Z4780 u76 76),Z440,Z440⟩,⟨Z1217,Z5516,Z1217,Z1217⟩,⟨(R u42 Z2151 42),(R Z6973 u95 95),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3326,Z7587,Z3326,Z3326⟩⟩,⟨⟨Z657,(R Z4892 u76 76),Z657,Z657⟩,⟨(R u84 Z1435 84),(R Z5685 u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u107 Z2440 107),Z7103,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3647,(R (R Z7735 u28 28) u95 95),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4205 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z897,Z5264,Z897,Z897⟩,⟨Z1771,Z6764,Z1771,Z1771⟩,⟨Z2757,Z7300,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z325 71),(R Z4510 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1079,(R Z5419 u100 100),Z1079,Z1079⟩,⟨(R u7 Z1987 7),(R Z6891 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),(R Z7458 u95 95),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R (R Z4801 u76 76) u100 100),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R u57 Z1245 57),Z5576,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2232 107),(R Z6997 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3385,Z7611,Z3385,Z3385⟩⟩,⟨⟨(R u110 Z693 110),Z4947,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5707 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2518 57),Z7148,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3823,(R Z7755 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4307,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z940 u20 20),Z5309,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1829,Z6812,Z1829,Z1829⟩,⟨Z2838,(R Z7343 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z341 7),Z4642,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1129,(R Z5448 u100 100),Z1129,Z1129⟩,⟨(R u71 Z2023 71),Z6918,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3048 121),Z7495,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z550,(R Z4824 u76 76),Z550,Z550⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5605,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u42 Z2258 42),Z7023,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3469,(R Z7654 u95 95),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z740 71),(R Z4979 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1606,Z5751,Z1606,Z1606⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z7192 u28 28),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,⟨(R Z3995 u76 76),(R Z7777 u95 95),(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35452 ok35452)
