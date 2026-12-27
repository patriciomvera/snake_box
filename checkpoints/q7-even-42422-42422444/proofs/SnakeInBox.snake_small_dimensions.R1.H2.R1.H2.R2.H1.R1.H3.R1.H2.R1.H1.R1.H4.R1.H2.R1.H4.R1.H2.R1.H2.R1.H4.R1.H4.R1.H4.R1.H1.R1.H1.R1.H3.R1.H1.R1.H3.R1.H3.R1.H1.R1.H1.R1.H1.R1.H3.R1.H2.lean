import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s35453 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408241) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 8043681235024925491252) (lf 1368103) (lf 1368103)) (node (lf 12027736542807803314182) (lf 134702523580428) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906726093) (lf 855766398478565398) (lf 15906726093) (lf 15906726093))) (node (node (lf 1155085) (lf 1026930675263766600) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 9150639002936354357302) (lf 3154468903) (lf 3154468903)) (node (lf 15906480269) (lf 16442392608) (lf 15906480269) (lf 15906480269)) (node (lf 1859763) (lf 8781505959779352690736) (lf 1859763) (lf 1859763))) (node (node (lf 14295441555) (lf 7822338305145354944536) (lf 14295441555) (lf 14295441555)) (node (lf 1499191) (lf 9150593976835685220424) (lf 1499191) (lf 1499191)) (node (lf 122059885166742) (lf 1103503966308384816) (lf 122059885166742) (lf 122059885166742)) (lf 3211529)) (node (node (lf 156132798865434) (lf 8634103132980131954716) (lf 156132798865434) (lf 156132798865434)) (node (lf 864796144299262110) (lf 126458870415456) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15772442787) (lf 675614716802023432) (lf 15772442787) (lf 15772442787)) (lf 3473723))) (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (node (lf 12416589991) (lf 8486484157588052852788) (lf 12416589991) (lf 12416589991)) (node (lf 1477229061188648968) (lf 1130493676490096662) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 110620845065368920025317422) (lf 108863999754272) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 918828891648401540) (lf 15033171979) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 62126769446957) (lf 9150539925943575281722) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972615) (lf 1130514568150859812) (lf 14966972615) (lf 14966972615)) (node (lf 16712130791) (lf 111063023157322) (lf 16712130791) (lf 16712130791))) (node (node (lf 954862087519273106) (lf 9150593950447406153752) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 9076653869361651826838) (lf 119860458373196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900407449987383320) (lf 1103489673596534846) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3326223)) (node (node (lf 6375858207) (lf 100067101294636) (lf 6375858207) (lf 6375858207)) (node (lf 140750441873584) (lf 131957099724906) (lf 140750441873584) (lf 140750441873584)) (node (lf 65428391780391) (lf 747672310840082440) (lf 65428391780391) (lf 65428391780391)) (lf 3211591))) (node (node (node (lf 13221568645) (lf 1116978478555529244) (lf 13221568645) (lf 13221568645)) (node (lf 828759099600830600) (lf 136351522422836) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 58829979607107) (lf 1130534358420930582) (lf 58829979607107) (lf 58829979607107)) (node (lf 24696987696) (lf 8781505953182282924068) (lf 24696987696) (lf 24696987696))) (node (node (lf 1302663) (lf 7379400274593406222360) (lf 1302663) (lf 1302663)) (node (lf 106114751766673) (lf 9150503900445091135552) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080987069697327304) (lf 1103490771497566246) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 2056379)) (node (node (lf 18143619768329) (lf 8043555121041219354652) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526425) (lf 119860995244116) (lf 12953526425) (lf 12953526425)) (node (lf 1826911) (lf 138001863344196) (lf 1826911) (lf 1826911)) (lf 3178789)) (node (node (lf 87046201075363972919820304) (lf 9150503889449974857772) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1613893) (lf 1103472077786349576) (lf 1613893) (lf 1613893)) (node (lf 16712081639) (lf 909801897425715208) (lf 16712081639) (lf 16712081639)) (lf 3473749))) (node (node (node (lf 1122313) (lf 12080021515) (lf 1122313) (lf 1122313)) (node (lf 1351106279510458404) (lf 8412670160794827784246) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1053962173398221003) (lf 137999715434528) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 811059) (lf 882796792335859750) (lf 811059) (lf 811059))) (node (node (lf 1187981) (lf 7084369463003828371480) (lf 1187981) (lf 1187981)) (node (lf 12148170915) (lf 128655746220096) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 16845045802) (lf 14698569875) (lf 14698569875)) (lf 3187075)) (node (node (lf 85232590957989897477251082) (lf 102265050841116) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564735) (lf 136353669906516) (lf 1564735) (lf 1564735)) (node (lf 193520556769312) (lf 134706147213400) (lf 193520556769312) (lf 193520556769312)) (lf 3457325)) (node (node (lf 10773348927598900822020) (lf 125355869110316) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125907840344261) (lf 1103492968507588616) (lf 125907840344261) (lf 125907840344261)) (node (lf 1117024664420122824) (lf 7231979437793722482700) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3490145)))) (node (node (node (node (lf 286727) (lf 3539313) (lf 286727) (lf 286727)) (node (lf 10847144912193109417990) (lf 109963242962996) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13893181639) (lf 1103489670241091596) (lf 13893181639) (lf 13893181639)) (node (lf 16175177901) (lf 891795195497594902) (lf 16175177901) (lf 16175177901))) (node (node (lf 80999653353768227677749252) (lf 1053954470104891403) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 7379562422871689527354) (lf 7449468967) (lf 7449468967)) (node (lf 6375989323) (lf 1130494776941264932) (lf 6375989323) (lf 6375989323)) (node (lf 991349) (lf 8191246178216592326704) (lf 991349) (lf 991349))) (node (node (lf 10537345157) (lf 8265096191712208519192) (lf 10537345157) (lf 10537345157)) (node (lf 65425170161703) (lf 125357748158536) (lf 65425170161703) (lf 65425170161703)) (node (lf 1108007568218308758) (lf 134702926594110) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3326217)) (node (node (lf 10537361549) (lf 126454307012636) (lf 10537361549) (lf 10537361549)) (node (lf 35738356162593) (lf 8634112179761805312100) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603345245797105732) (lf 882780298318970888) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3277119))) (node (node (node (lf 1597603) (lf 3473789) (lf 1597603) (lf 1597603)) (node (lf 1515687) (lf 8412724202890844700724) (lf 1515687) (lf 1515687)) (node (lf 1646791) (lf 1130500273559961622) (lf 1646791) (lf 1646791)) (node (lf 132507192090799) (lf 891820483057057824) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 139271) (lf 1053968763756265483) (lf 139271) (lf 139271)) (node (lf 11216124826914795126800) (lf 123157785346106) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101190349) (lf 1103512761596231716) (lf 15101190349) (lf 15101190349)) (node (lf 16577781943) (lf 882809986475393086) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 125354526933016) (lf 1237015) (lf 1237015)) (node (lf 101717107974297) (lf 9150611993433217990732) (lf 101717107974297) (lf 101717107974297)) (node (lf 52232909840411) (lf 1103492972131467326) (lf 52232909840411) (lf 52232909840411)) (lf 3293463)) (node (node (lf 12819095703) (lf 8633913990591875072044) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 137999850315814) (lf 5033746499) (lf 5033746499)) (node (lf 16040911047) (lf 855785093397463048) (lf 16040911047) (lf 16040911047)) (lf 3342663))) (node (node (node (lf 1351813) (lf 819749699241558060) (lf 1351813) (lf 1351813)) (node (lf 58827831877675) (lf 7379562420672666271798) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 137999044395034) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194289) (lf 828759099599880230) (lf 16175194289) (lf 16175194289))) (node (node (lf 1695903) (lf 85772107743256) (lf 1695903) (lf 1695903)) (node (lf 16174817457) (lf 116561118134336) (lf 16174817457) (lf 16174817457)) (node (lf 1080987069697294480) (lf 137999850078246) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 2105589)) (node (node (lf 10268893321) (lf 8855211860285916020764) (lf 10268893321) (lf 10268893321)) (node (lf 9150449853405433594008) (lf 9150593983432754987092) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15101321435) (lf 1130534361507938372) (lf 15101321435) (lf 15101321435)) (lf 3162407)) (node (node (lf 2886000675) (lf 8634031084182186917932) (lf 2886000675) (lf 2886000675)) (node (lf 55530505183301) (lf 134699301552136) (lf 55530505183301) (lf 55530505183301)) (node (lf 2040039) (lf 693631311247785996) (lf 2040039) (lf 2040039)) (lf 3277145))) (node (node (node (lf 9740205143286557491204) (lf 12214255627) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130304007577741) (lf 8265123229802647207990) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336231399437) (lf 134701985955872) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056437) (lf 96762929217578) (lf 2056437) (lf 2056437))) (node (node (lf 1204243) (lf 100065759117336) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 8633995070778330677320) (lf 12282388627) (lf 12282388627)) (node (lf 1531287650886656082) (lf 138004682096682) (lf 1531287650886656082) (lf 1531287650886656082)) (lf 3252619)) (node (node (lf 102814874558611) (lf 105563585773596) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732417495893935505438) (lf 125358956118106) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6913040483) (lf 630578716770140168) (lf 6913040483) (lf 6913040483)) (lf 3244337)) (node (node (lf 99517413499043) (lf 9150666019036560490540) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747289221) (lf 1130525561388253192) (lf 117111747289221) (lf 117111747289221)) (node (lf 58830516477995) (lf 882782498684698636) (lf 58830516477995) (lf 58830516477995)) (lf 3424613)))) (node (node (node (node (lf 548883) (lf 3408249) (lf 548883) (lf 548883)) (node (lf 12282355879) (lf 9150503893848021368884) (lf 12282355879) (lf 12282355879)) (node (lf 15503843527) (lf 1130514566540247052) (lf 15503843527) (lf 15503843527)) (node (lf 8855504637150434525356) (lf 828753601236353050) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112710479126669) (lf 1117009264881107028) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040468655) (lf 9150449853951027707962) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 134702523777060) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 891817192172601406) (lf 2040053) (lf 2040053))) (node (node (lf 14295441541) (lf 9150539907251877609496) (lf 14295441541) (lf 14295441541)) (node (lf 105015777091751) (lf 9150639012831959007304) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865737) (lf 138001998348358) (lf 66526426865737) (lf 66526426865737)) (lf 3260685)) (node (node (lf 2214846487) (lf 7527082324569524437036) (lf 2214846487) (lf 2214846487)) (node (lf 175926222913568) (lf 128658162139236) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789637) (lf 738665108498317320) (lf 15369789637) (lf 15369789637)) (lf 3440961))) (node (node (node (lf 2483101701) (lf 94567060045835) (lf 2483101701) (lf 2483101701)) (node (lf 1450149) (lf 8634103146174271488052) (lf 1450149) (lf 1450149)) (node (lf 13490495625) (lf 1130507970141470742) (lf 13490495625) (lf 13490495625)) (node (lf 1080995317913796782) (lf 122052099637280) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 647175) (lf 1080992560946429959) (lf 647175) (lf 647175)) (node (lf 106114751783085) (lf 126456320278586) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101173961) (lf 1130500274633703462) (lf 15101173961) (lf 15101173961)) (node (lf 206716307161204) (lf 1071961172301512766) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10256632915856606773254) (lf 9150666008041444212760) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12416639129) (lf 126457528238156) (lf 12416639129) (lf 12416639129)) (node (lf 1558295504352788506) (lf 138001460691006) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375389)) (node (node (lf 35736342732825) (lf 105564659515436) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161584323) (lf 1103458883646619656) (lf 14161584323) (lf 14161584323)) (node (lf 127008828350631) (lf 7231979435594699227144) (lf 127008828350631) (lf 127008828350631)) (lf 3195211))) (node (node (node (lf 73735) (lf 1116987274648551468) (lf 73735) (lf 73735)) (node (lf 90068884478223274941366282) (lf 8265042165009354391606) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410282221763) (lf 1130507970409906202) (lf 120410282221763) (lf 120410282221763)) (node (lf 17248952497) (lf 909828290939273254) (lf 17248952497) (lf 17248952497))) (node (node (lf 1140957193) (lf 9150359763266782461976) (lf 1140957193) (lf 1140957193)) (node (lf 3691421747) (lf 123158187999296) (lf 3691421747) (lf 3691421747)) (node (lf 1745107) (lf 16443179050) (lf 1745107) (lf 1745107)) (lf 17249018097)) (node (node (lf 1269787) (lf 8486313007608072929308) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629418) (lf 125358553464916) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101321375) (lf 1103503967784779846) (lf 15101321375) (lf 15101321375)) (lf 3309863)) (node (node (lf 12013854883) (lf 8634058105779951190060) (lf 12013854883) (lf 12013854883)) (node (lf 97926090784102505085681668) (lf 134702523547656) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1974501) (lf 747674506776330252) (lf 1974501) (lf 1974501)) (lf 3440987))) (node (node (node (lf 13490004101) (lf 12482723851) (lf 13490004101) (lf 13490004101)) (node (lf 129754184654988) (lf 8855446061760190873654) (lf 129754184654988) (lf 129754184654988)) (node (lf 182524098150412) (lf 134702925594656) (lf 182524098150412) (lf 182524098150412)) (node (lf 2056439) (lf 891820483057057834) (lf 2056439) (lf 2056439))) (node (node (lf 1466515) (lf 105563317338136) (lf 1466515) (lf 1466515)) (node (lf 1482805) (lf 8412670170690432434248) (lf 1482805) (lf 1482805)) (node (lf 134154714497220) (lf 1130507971886301232) (lf 134154714497220) (lf 134154714497220)) (lf 3318163)) (node (node (lf 120409073868947) (lf 8633995046589074866204) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405487) (lf 9150639022727563657306) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504023779) (lf 7305541231908302716936) (lf 15504023779) (lf 15504023779)) (lf 3375413)) (node (node (lf 11611185285) (lf 7527091336166825705524) (lf 11611185285) (lf 11611185285)) (node (lf 7822338331541218279556) (lf 1130488178260787212) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407546245323) (lf 1071939182068498454) (lf 131407546245323) (lf 131407546245323)) (lf 3408231)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (node (lf 11879637157) (lf 8486457135990288580660) (lf 11879637157) (lf 11879637157)) (node (lf 40136939708425) (lf 1130534357749841932) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929839) (lf 104457765732384) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 112711552835717) (lf 14630838362) (lf 112711552835717) (lf 112711552835717)) (node (lf 1071961176731410598) (lf 109963645616186) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1958095) (lf 1103489671851704356) (lf 1958095) (lf 1958095)) (node (lf 2023543) (lf 107764488273988) (lf 2023543) (lf 2023543))) (node (node (lf 14295670941) (lf 8412724187497681911832) (lf 14295670941) (lf 14295670941)) (node (lf 7010591510958326464662) (lf 8634031101774372962380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287234073) (lf 134705074077790) (lf 53332287234073) (lf 53332287234073)) (lf 3211535)) (node (node (lf 4228112411) (lf 9150395803058917769260) (lf 4228112411) (lf 4228112411)) (node (lf 106115624272048) (lf 9150639029324633423974) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892455) (lf 738665111585325064) (lf 1892455) (lf 1892455)) (lf 3195205))) (node (node (node (lf 4630814725) (lf 1116976279532273688) (lf 4630814725) (lf 4630814725)) (node (lf 12416589961) (lf 9150639001836842729524) (lf 12416589961) (lf 12416589961)) (node (lf 50033081294923) (lf 1130514567211335702) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974385) (lf 792723700276658212) (lf 1974385) (lf 1974385))) (node (node (lf 1187975) (lf 16107044875) (lf 1187975) (lf 1187975)) (node (lf 132504104607919) (lf 131953878499386) (lf 132504104607919) (lf 132504104607919)) (node (lf 16174915729) (lf 1103486373450989606) (lf 16174915729) (lf 16174915729)) (node (lf 17249018041) (lf 909834882774548548) (lf 17249018041) (lf 17249018041))) (node (node (lf 12282159251) (lf 6862963500321660567580) (lf 12282159251) (lf 12282159251)) (node (lf 106115288703129) (lf 131955086458956) (lf 106115288703129) (lf 106115288703129)) (node (lf 1126021967331868874) (lf 1103490773510832196) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3178785)) (node (node (lf 35736342700049) (lf 8633977040986658373676) (lf 35736342700049) (lf 35736342700049)) (node (lf 15235342531) (lf 1103466580228128776) (lf 15235342531) (lf 15235342531)) (node (lf 16175128805) (lf 7453367386077380771848) (lf 16175128805) (lf 16175128805)) (lf 3490125))) (node (node (node (lf 1122439) (lf 900818890580885556) (lf 1122439) (lf 1122439)) (node (lf 26941055131685) (lf 8486421108292781178934) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314800843) (lf 137999044771866) (lf 129207314800843) (lf 129207314800843)) (node (lf 974947) (lf 7231979452087373643814) (lf 974947) (lf 974947))) (node (node (lf 3288473609) (lf 8412526029114077249560) (lf 3288473609) (lf 3288473609)) (node (lf 3959873587) (lf 8634112159970596012096) (lf 3959873587) (lf 3959873587)) (node (lf 1794259) (lf 138001863180330) (lf 1794259) (lf 1794259)) (lf 17248952513)) (node (node (lf 50031738740763) (lf 9150404801462079504412) (lf 50031738740763) (lf 50031738740763)) (node (lf 137451705688242) (lf 9150639019429028773972) (lf 137451705688242) (lf 137451705688242)) (node (lf 1843297) (lf 138002265997386) (lf 1843297) (lf 1843297)) (lf 3244331)) (node (node (lf 55528894341157) (lf 9150593961442522431532) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289283) (lf 1103489669972656136) (lf 117111747289283) (lf 117111747289283)) (node (lf 16712081609) (lf 76971719868428) (lf 16712081609) (lf 16712081609)) (lf 3277151))) (node (node (node (lf 106507) (lf 12886007872) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 8634103147273783115830) (lf 3288719403) (lf 3288719403)) (node (lf 112713566560397) (lf 134703462531104) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056419) (lf 891813893100847152) (lf 2056419) (lf 2056419))) (node (node (lf 14161207443) (lf 8633977029991542095896) (lf 14161207443) (lf 14161207443)) (node (lf 12416622771) (lf 8265123239698251857992) (lf 12416622771) (lf 12416622771)) (node (lf 16577716423) (lf 1130512369932877872) (lf 16577716423) (lf 16577716423)) (lf 3482023)) (node (node (lf 981886983818403986) (lf 9150539909450900865052) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015911309487) (lf 8486529217773582450784) (lf 105015911309487) (lf 105015911309487)) (node (lf 15772475619) (lf 6493929528659879837704) (lf 15772475619) (lf 15772475619)) (lf 3522869)) (node (node (lf 125906229502117) (lf 100067638165556) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 1130493675819008012) (lf 1630279) (lf 1630279)) (node (lf 1126029664987136202) (lf 855785094336987158) (lf 1126029664987136202) (lf 1126029664987136202)) (lf 3441003))))) (node (node (node (node (node (lf 155653) (lf 3441009) (lf 155653) (lf 155653)) (node (lf 10846928735012479320070) (lf 8265042163909842763828) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027736546106405347334) (lf 138001058463756) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15906726061) (lf 7305793441184017317910) (lf 15906726061) (lf 15906726061))) (node (node (lf 24740152582149) (lf 1117002667811340360) (lf 24740152582149) (lf 24740152582149)) (node (lf 4228243499) (lf 128655075131446) (lf 4228243499) (lf 4228243499)) (node (lf 1062962225558880396) (lf 16845045792) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1728691) (lf 7305793455477668479024) (lf 1728691) (lf 1728691))) (node (node (lf 12147990675) (lf 8265060162915189489688) (lf 12147990675) (lf 12147990675)) (node (lf 34638307680295) (lf 123158724870216) (lf 34638307680295) (lf 34638307680295)) (node (lf 135254830104726) (lf 1130525564072607792) (lf 135254830104726) (lf 135254830104726)) (lf 3227913)) (node (node (lf 1279039888305635340) (lf 9150611967044938924060) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 864796144030826654) (lf 9150639026026098540640) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8634112179769926238370) (lf 8781325793804024987656) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3506491))) (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (node (lf 11879637129) (lf 8634058110177997701172) (lf 11879637129) (lf 11879637129)) (node (lf 13490512069) (lf 1130494776001740822) (lf 13490512069) (lf 13490512069)) (node (lf 13503516619794991923246) (lf 12348751904) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 918828892453732493) (lf 1117018060974129252) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 62125695672337) (lf 116560715481146) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040714439) (lf 134701180977188) (lf 16040714439) (lf 16040714439)) (node (lf 2040055) (lf 122058139484248) (lf 2040055) (lf 2040055))) (node (node (lf 954862087250788484) (lf 123155503644696) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 9076653868811560468630) (lf 9150593979034708475980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 1130511271360757822) (lf 1794139) (lf 1794139)) (lf 3162391)) (node (node (lf 10671579287) (lf 7084387488397454164012) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 136355146301546) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 7231916385199915925512) (lf 61029808136231) (lf 61029808136231)) (lf 3227975))) (node (node (node (lf 1155205) (lf 10470088732) (lf 1155205) (lf 1155205)) (node (lf 32438747504683) (lf 8043618185729653817398) (lf 32438747504683) (lf 32438747504683)) (node (lf 99739700883462732043010058) (lf 137999044313114) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194349) (lf 891802892078989348) (lf 16175194349) (lf 16175194349))) (node (node (lf 1433735) (lf 7822122132363240767512) (lf 1433735) (lf 1433735)) (node (lf 132504104607917) (lf 112163071557696) (lf 132504104607917) (lf 132504104607917)) (node (lf 1008919579920498832) (lf 1130512369261789222) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 3113076)) (node (node (lf 48930482233367) (lf 8412490002516081475612) (lf 48930482233367) (lf 48930482233367)) (node (lf 16711688377) (lf 8412724220483030745172) (lf 16711688377) (lf 16711688377)) (node (lf 12913153249393756454942) (lf 1103503967650562116) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3195173)) (node (node (lf 87046201075363972919787536) (lf 112161729380396) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55530505150531) (lf 1130493675550572552) (lf 55530505150531) (lf 55530505150531)) (node (lf 16175128777) (lf 1071931485487562760) (lf 16175128777) (lf 16175128777)) (lf 3490133))) (node (node (node (lf 9739988966106397196292) (lf 837769590141796359) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1351106279510458380) (lf 8486457137089800208438) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1053962173263995074) (lf 134701314785312) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 679987) (lf 891803991590617126) (lf 679987) (lf 679987))) (node (node (lf 11879456905) (lf 7379517368183718068248) (lf 11879456905) (lf 11879456905)) (node (lf 12148170899) (lf 9150666030031676768320) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 138003608223786) (lf 1744981) (lf 1744981)) (lf 3195139)) (node (node (lf 85232590957989897410068490) (lf 7379562406379015110684) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244535) (lf 9150593986731289870426) (lf 35738356244535) (lf 35738356244535)) (node (lf 17248821471) (lf 138004682096728) (lf 17248821471) (lf 17248821471)) (lf 3522861)) (node (node (lf 11611185315) (lf 126455380754476) (lf 11611185315) (lf 11611185315)) (node (lf 112713432342661) (lf 1130514566271811592) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925227) (lf 855760900920426508) (lf 1925227) (lf 1925227)) (lf 3514795)))) (node (node (node (node (lf 155659) (lf 3359091) (lf 155659) (lf 155659)) (node (lf 11745419427) (lf 8043699249423435006004) (lf 11745419427) (lf 11745419427)) (node (lf 15503794375) (lf 1130511268005314572) (lf 15503794375) (lf 15503794375)) (node (lf 15906676941) (lf 8191246163922941165590) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000833945388945089052676) (lf 13691314252) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449600047) (lf 7527136375461634375738) (lf 7449600047) (lf 7449600047)) (node (lf 7449731147) (lf 137999715483684) (lf 7449731147) (lf 7449731147)) (node (lf 958565) (lf 999895880608448560) (lf 958565) (lf 958565))) (node (node (lf 12147990681) (lf 8412670144302153367576) (lf 12147990681) (lf 12147990681)) (node (lf 11437512784544503578662) (lf 8634112164368642523208) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287332425) (lf 138001461477438) (lf 53332287332425) (lf 53332287332425)) (lf 3178765)) (node (node (lf 10537353356) (lf 9150638988642703196188) (lf 10537353356) (lf 10537353356)) (node (lf 175926223028272) (lf 9150621013826612281444) (lf 175926223028272) (lf 175926223028272)) (node (lf 1603345245797105700) (lf 891787497707929608) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3350935))) (node (node (node (lf 873787397950718084) (lf 3506557) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368201) (lf 8486511179185817124916) (lf 1368201) (lf 1368201)) (node (lf 13490512009) (lf 134702523662358) (lf 13490512009) (lf 13490512009)) (node (lf 131407411994831) (lf 107758045659168) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 253969) (lf 1117019160485757030) (lf 253969) (lf 253969)) (node (lf 91882494649641645491191824) (lf 9150611983537613340730) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16174932173) (lf 1130534359360454692) (lf 16174932173) (lf 16174932173)) (node (lf 2023607) (lf 8781532989073698357310) (lf 2023607) (lf 2023607))) (node (node (lf 84022336846697872777953286) (lf 126454038577176) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136901614297269) (lf 125358016593996) (lf 136901614297269) (lf 136901614297269)) (node (lf 50033349713947) (lf 1130514569895690302) (lf 50033349713947) (lf 50033349713947)) (lf 3195163)) (node (node (lf 14966579351) (lf 9150422824656682041388) (lf 14966579351) (lf 14966579351)) (node (lf 5570617411) (lf 138001997799494) (lf 5570617411) (lf 5570617411)) (node (lf 16040911015) (lf 891813890416492552) (lf 16040911015) (lf 16040911015)) (lf 3408201))) (node (node (node (lf 1613957) (lf 918828887084204043) (lf 1613957) (lf 1613957)) (node (lf 32438747488291) (lf 105565330604086) (lf 32438747488291) (lf 32438747488291)) (node (lf 113813212455107) (lf 1130500273828397082) (lf 113813212455107) (lf 113813212455107)) (node (lf 1974509) (lf 855785095410728998) (lf 1974509) (lf 1974509))) (node (node (lf 1695919) (lf 7379472332187444281368) (lf 1695919) (lf 1695919)) (node (lf 132504104607889) (lf 8634058116775067467840) (lf 132504104607889) (lf 132504104607889)) (node (lf 1080987069563076752) (lf 1130525563401519142) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 2105581)) (node (node (lf 12416393367) (lf 9150359765465805717532) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 123159530176596) (lf 1531963) (lf 1531963)) (node (lf 123710025195727) (lf 1130514570432561222) (lf 123710025195727) (lf 123710025195727)) (lf 3211559)) (node (node (lf 11208532131) (lf 9150539918246993887276) (lf 11208532131) (lf 11208532131)) (node (lf 55531042054213) (lf 137997836435464) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892553) (lf 76968632778764) (lf 1892553) (lf 1892553)) (lf 3342681))) (node (node (node (lf 9740205143287027277830) (lf 864793387331960839) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130303739076749) (lf 119858981978166) (lf 130303739076749) (lf 130303739076749)) (node (lf 182524098199620) (lf 138000520839200) (lf 182524098199620) (lf 182524098199620)) (node (lf 2007267) (lf 12348751914) (lf 2007267) (lf 2007267))) (node (node (lf 1812127763) (lf 9150422813661565763608) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 9150503904843137646664) (lf 12550824099) (lf 12550824099)) (node (lf 1531287650685304900) (lf 134702523875376) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3260675)) (node (node (lf 120407060603027) (lf 8043681221830785957916) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732417495893667069982) (lf 8634112174264247173210) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 7181475939) (lf 6051162634893771505672) (lf 7181475939) (lf 7181475939)) (lf 3260721)) (node (node (lf 125905692565667) (lf 131952938975276) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311429) (lf 1103512759717183496) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630363545429098570) (lf 999876089399148556) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3457381)))) (node (node (node (node (lf 548899) (lf 3424633) (lf 548899) (lf 548899)) (node (lf 15503581351) (lf 112162266251316) (lf 15503581351) (lf 15503581351)) (node (lf 8486430125394151096454) (lf 134699570364428) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 882790195266093082) (lf 1957999) (lf 1957999))) (node (node (lf 112711552868493) (lf 14227767307) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226791) (lf 105565599039546) (lf 12819226791) (lf 12819226791)) (node (lf 1695947) (lf 138001058660388) (lf 1695947) (lf 1695947)) (node (lf 2007269) (lf 104465953390654) (lf 2007269) (lf 2007269))) (node (node (lf 14295670937) (lf 116558433779736) (lf 14295670937) (lf 14295670937)) (node (lf 105015777091735) (lf 128656283091016) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972287513) (lf 134703731900490) (lf 48933972287513) (lf 48933972287513)) (lf 3293453)) (node (node (lf 4228128799) (lf 7822230229749414133804) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389105) (lf 9150666049822886068324) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906676933) (lf 7231862342004387381256) (lf 15906676933) (lf 15906676933)) (lf 3473729))) (node (node (node (lf 4630585349) (lf 1105931) (lf 4630585349) (lf 4630585349)) (node (lf 12416491657) (lf 9150611980239078457396) (lf 12416491657) (lf 12416491657)) (node (lf 13490495625) (lf 1103489670912180246) (lf 13490495625) (lf 13490495625)) (node (lf 1080995317913600174) (lf 130849266401312) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 647199) (lf 1117021359509012586) (lf 647199) (lf 647199)) (node (lf 132503030849709) (lf 8855491099955487916090) (lf 132503030849709) (lf 132503030849709)) (node (lf 13758963857) (lf 101166210785318) (lf 13758963857) (lf 13758963857)) (node (lf 1693419988264583256) (lf 7453376426261984362564) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 100615985504407) (lf 131951596797976) (lf 100615985504407) (lf 100615985504407)) (node (lf 16711622839) (lf 9150639015030982262860) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066907) (lf 1130525565012131902) (lf 122610245066907) (lf 122610245066907)) (lf 3391773)) (node (node (lf 53328528777241) (lf 7822320301741961707564) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235326147) (lf 1130480481410842632) (lf 15235326147) (lf 15235326147)) (node (lf 131407143297191) (lf 7305766411889671651336) (lf 131407143297191) (lf 131407143297191)) (lf 3260747))) (node (node (node (lf 188423) (lf 11543085067) (lf 188423) (lf 188423)) (node (lf 90068884532267570048622602) (lf 8633977046484216512566) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129206375243971) (lf 1130511268944838682) (lf 129206375243971) (lf 129206375243971)) (node (lf 1974449) (lf 101166210547750) (lf 1974449) (lf 1974449))) (node (node (lf 2214731789) (lf 94568200896536) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 8486529200181396406336) (lf 3959857203) (lf 3959857203)) (node (lf 14698586323) (lf 16845832234) (lf 14698586323) (lf 14698586323)) (lf 17249018081)) (node (node (lf 32437539397651) (lf 8633886960198017777692) (lf 32437539397651) (lf 32437539397651)) (node (lf 1414164371814629402) (lf 8634112170965712289876) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14967070927) (lf 1130525565549002822) (lf 14967070927) (lf 14967070927)) (lf 3326247)) (node (node (lf 15235080355) (lf 9150566939844758159404) (lf 15235080355) (lf 15235080355)) (node (lf 97926681079912863791333380) (lf 138001058430984) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16711983305) (lf 828753600296828940) (lf 16711983305) (lf 16711983305)) (lf 3473755))) (node (node (node (lf 10268844169) (lf 1026926277217255488) (lf 10268844169) (lf 10268844169)) (node (lf 129753983254668) (lf 9150593966940080570422) (lf 129753983254668) (lf 129753983254668)) (node (lf 13758980293) (lf 138001460477984) (lf 13758980293) (lf 13758980293)) (node (lf 2023651) (lf 107758045659178) (lf 2023651) (lf 2023651))) (node (node (lf 1728659) (lf 7822320290746845429784) (lf 1728659) (lf 1728659)) (node (lf 1387172460461703204) (lf 8634031099575349706824) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14967005383) (lf 1103489672657010736) (lf 14967005383) (lf 14967005383)) (lf 3350935)) (node (node (lf 837756402579759250) (lf 9150503880653881835548) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115691405471) (lf 128657491050586) (lf 106115691405471) (lf 106115691405471)) (node (lf 15772459235) (lf 7453115184498247565320) (lf 15772459235) (lf 15772459235)) (lf 3391797)) (node (node (lf 15369347237) (lf 7822239241346715402292) (lf 15369347237) (lf 15369347237)) (node (lf 8412634141899923931268) (lf 76973665943564) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9224444023324234498250) (lf 738672808166719510) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3457383)))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1335429) (lf 1335429)) (node (lf 12416508069) (lf 8634031088580233429044) (lf 12416508069) (lf 12416508069)) (node (lf 48933166964745) (lf 1130488178931875862) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856897103) (lf 96762929217568) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 112711552966797) (lf 14630469643) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 8633995063081749282874) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 1130511269615927332) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 1071964475802632260) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295670917) (lf 8486511163792654336024) (lf 14295670917) (lf 14295670917)) (node (lf 9076653869361651925158) (lf 9150539935839179931724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769369) (lf 138003608961118) (lf 66526963769369) (lf 66526963769369)) (lf 3244303)) (node (node (lf 6375596059) (lf 98967589650476) (lf 6375596059) (lf 6375596059)) (node (lf 1153027620231119024) (lf 128658296356966) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 61029808365639) (lf 747672307753074696) (lf 61029808365639) (lf 61029808365639)) (lf 3227973))) (node (node (node (lf 9463472261) (lf 10201653272) (lf 9463472261) (lf 9463472261)) (node (lf 1515697) (lf 128654940913716) (lf 1515697) (lf 1515697)) (node (lf 50032947060803) (lf 134700241453078) (lf 50032947060803) (lf 50032947060803)) (node (lf 24696987758) (lf 101166076330020) (lf 24696987758) (lf 24696987758))) (node (node (lf 1302673) (lf 16643981319) (lf 1302673) (lf 1302673)) (node (lf 12953460909) (lf 136351925076026) (lf 12953460909) (lf 12953460909)) (node (lf 16175079625) (lf 1130507971215212582) (lf 16175079625) (lf 16175079625)) (node (lf 1153058410315284664) (lf 999906875724726340) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12282224791) (lf 7379472334386467536924) (lf 12282224791) (lf 12282224791)) (node (lf 136902151184565) (lf 136353133035596) (lf 136902151184565) (lf 136902151184565)) (node (lf 1126021967331868826) (lf 1130512371275055172) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3211553)) (node (node (lf 53330676293657) (lf 9150485875051465343020) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161633475) (lf 1130488177992351752) (lf 14161633475) (lf 14161633475)) (node (lf 16711999717) (lf 882780299661443080) (lf 16711999717) (lf 16711999717)) (lf 3375445))) (node (node (node (lf 1237127) (lf 1008905281637974068) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 9150503894947532996662) (lf 26941055131661) (lf 26941055131661)) (node (lf 129207314768067) (lf 1130525562596212762) (lf 129207314768067) (lf 129207314768067)) (node (lf 974931) (lf 855775194571587622) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 8633886957998994522136) (lf 3288604689) (lf 3288604689)) (node (lf 92484965266054652776169490) (lf 9150620994035402981440) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1728707) (lf 138001997414442) (lf 1728707) (lf 1728707)) (lf 17248821441)) (node (node (lf 50031738707987) (lf 100066027552796) (lf 50031738707987) (lf 50031738707987)) (node (lf 137451705688218) (lf 128657088397396) (lf 137451705688218) (lf 137451705688218)) (node (lf 53332690018337) (lf 1130525565817438282) (lf 53332690018337) (lf 53332690018337)) (lf 3260715)) (node (node (lf 55528357404677) (lf 123156845821996) (lf 55528357404677) (lf 55528357404677)) (node (lf 125907840311491) (lf 1130511267736879112) (lf 125907840311491) (lf 125907840311491)) (node (lf 2040049) (lf 999876089398771724) (lf 2040049) (lf 2040049)) (lf 3318163))) (node (node (node (lf 221195) (lf 12885426187) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 9150611981338590085174) (lf 3288719399) (lf 3288719399)) (node (lf 130305886871693) (lf 138001997414432) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056403) (lf 101166881636400) (lf 2056403) (lf 2056403))) (node (node (lf 14161240211) (lf 8855337958876459368472) (lf 14161240211) (lf 14161240211)) (node (lf 12148170917) (lf 119860189937736) (lf 12148170917) (lf 12148170917)) (node (lf 14966907031) (lf 1130514568956166192) (lf 14966907031) (lf 14966907031)) (lf 3514795)) (node (node (lf 981886983952621714) (lf 116558702215196) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105015911309471) (lf 9150612004428334268512) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504007363) (lf 828744803935240200) (lf 15504007363) (lf 15504007363)) (lf 3359031)) (node (node (lf 125905692565637) (lf 9150449850652492824628) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630151028807) (lf 1130494775330652172) (lf 56630151028807) (lf 56630151028807)) (node (lf 1126030764498763978) (lf 891813891356016662) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 3457387))))) (node (node (node (node (node (lf 286725) (lf 3457393) (lf 286725) (lf 286725)) (node (lf 10847144907794593103878) (lf 8633977045384704884788) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736546106338197510) (lf 1103486371706159116) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175177957) (lf 882787996242837526) (lf 16175177957) (lf 16175177957))) (node (node (lf 42333143932933) (lf 13422878792) (lf 42333143932933) (lf 42333143932933)) (node (lf 7449468971) (lf 131953610063926) (lf 7449468971) (lf 7449468971)) (node (lf 1695823) (lf 138003608223776) (lf 1695823) (lf 1695823)) (node (lf 9224480056518695862450) (lf 882802289893998640) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14295474323) (lf 9150503878454858579992) (lf 14295474323) (lf 14295474323)) (node (lf 30239992635415) (lf 8634103157169387765832) (lf 30239992635415) (lf 30239992635415)) (node (lf 135254024700054) (lf 1103512762401538096) (lf 135254024700054) (lf 135254024700054)) (lf 3260681)) (node (node (lf 156132597514252) (lf 125354795368476) (lf 156132597514252) (lf 156132597514252)) (node (lf 860289795624386718) (lf 128657893703776) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1876069) (lf 738665108095631368) (lf 1876069) (lf 1876069)) (lf 3522875))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 1450151) (lf 9150566944242804670516) (lf 1450151) (lf 1450151)) (node (lf 13490512069) (lf 137998775959574) (lf 13490512069) (lf 13490512069)) (node (lf 132507192090855) (lf 130854232637472) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 918828892453707908) (lf 15301640203) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 62126769446929) (lf 8634058113476532584506) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040845519) (lf 1103503965503078436) (lf 16040845519) (lf 16040845519)) (node (lf 16712130743) (lf 130854232637528) (lf 16712130743) (lf 16712130743))) (node (node (lf 954862087519223940) (lf 8486529178191163850776) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 106115288719541) (lf 123158993305676) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232909905995) (lf 1103490773108179006) (lf 52232909905995) (lf 52232909905995)) (lf 3227927)) (node (node (lf 12819095707) (lf 7379535393577343860780) (lf 12819095707) (lf 12819095707)) (node (lf 4765294659) (lf 136355548954736) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219110) (lf 7305703361494888349704) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3260743))) (node (node (node (lf 11074117765) (lf 10469212171) (lf 11074117765) (lf 11074117765)) (node (lf 58827026571307) (lf 8633913996089433210934) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291179273090748661770) (lf 1130493676758532122) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17248952559) (lf 999889283538681892) (lf 17248952559) (lf 17248952559))) (node (node (lf 1695879) (lf 8264843990133075312664) (lf 1695879) (lf 1695879)) (node (lf 132503030833297) (lf 8412670166292385923136) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080977173958426768) (lf 1130514568285077542) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 2105595)) (node (node (lf 48929945346057) (lf 8486276978811053899804) (lf 48929945346057) (lf 48929945346057)) (node (lf 136902151184537) (lf 8486511196778003169364) (lf 136902151184537) (lf 136902151184537)) (node (lf 12913153249393756454942) (lf 1130525565414785092) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3227941)) (node (node (lf 2617548835) (lf 8265096202707324796972) (lf 2617548835) (lf 2617548835)) (node (lf 55531042021443) (lf 1103473177297993736) (lf 55531042021443) (lf 55531042021443)) (node (lf 1974503) (lf 675616912738271244) (lf 1974503) (lf 1974503)) (lf 3539285))) (node (node (node (lf 79791760533807327459983364) (lf 900819990092513334) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1351104630041640972) (lf 9150539923744552026166) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1053962173398212802) (lf 137999849668640) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13651122103079349665842) (lf 8191246172719034187814) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1187977) (lf 8412535036313332006936) (lf 1187977) (lf 1187977)) (node (lf 12550856883) (lf 131954281152576) (lf 12550856883) (lf 12550856883)) (node (lf 48933972369477) (lf 130849736343594) (lf 48933972369477) (lf 48933972369477)) (lf 3219847)) (node (node (lf 102815008792731) (lf 8043645193033766928412) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356244527) (lf 123159932829786) (lf 35738356244527) (lf 35738356244527)) (node (lf 17181712606) (lf 1130534363252768862) (lf 17181712606) (lf 17181712606)) (lf 3178801)) (node (node (lf 12148056227) (lf 9150638997438796218412) (lf 12148056227) (lf 12148056227)) (node (lf 125908377215173) (lf 134699301928968) (lf 125908377215173) (lf 125908377215173)) (node (lf 61030076801067) (lf 8781505939988143390732) (lf 61030076801067) (lf 61030076801067)) (lf 3375461)))) (node (node (node (node (lf 286731) (lf 3252619) (lf 286731) (lf 286731)) (node (lf 12282290339) (lf 8412634130898297126964) (lf 12282290339) (lf 12282290339)) (node (lf 13893165251) (lf 1103490769752735756) (lf 13893165251) (lf 13893165251)) (node (lf 15906676909) (lf 999881586957287446) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017446539126980612) (lf 13690830859) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 8043645209526441345082) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 1103478676735262756) (lf 6375989319) (lf 6375989319)) (node (lf 958549) (lf 1071953475720118320) (lf 958549) (lf 958549))) (node (node (lf 14295474329) (lf 8486457120597125791768) (lf 14295474329) (lf 14295474329)) (node (lf 11437512784544503578646) (lf 9150620998433449492552) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769429) (lf 134703329247300) (lf 66526963769429) (lf 66526963769429)) (lf 3195149)) (node (node (lf 1302559) (lf 128653330300956) (lf 1302559) (lf 1302559)) (node (lf 175926223028256) (lf 126459138850916) (lf 175926223028256) (lf 175926223028256)) (node (lf 13134604253569890156580) (lf 74772696530952) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3375425))) (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (node (lf 12416589989) (lf 9150593965840568942644) (lf 12416589989) (lf 12416589989)) (node (lf 13490512009) (lf 138001058545686) (lf 13490512009) (lf 13490512009)) (node (lf 131407411994799) (lf 1071964470836232224) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 385041) (lf 15436144742) (lf 385041) (lf 385041)) (node (lf 11216124835161333678096) (lf 125356808634426) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15101190345) (lf 137999849701414) (lf 15101190345) (lf 15101190345)) (node (lf 2039929) (lf 891817185730150462) (lf 2039929) (lf 2039929))) (node (node (lf 10256524826167014998022) (lf 9150638986443679940632) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953526455) (lf 8634112166567665778764) (lf 12953526455) (lf 12953526455)) (node (lf 1558297154224275530) (lf 104461457096766) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244315)) (node (node (lf 14966841503) (lf 102266124582956) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 138002266234954) (lf 13356277955) (lf 13356277955)) (node (lf 16577781959) (lf 101164197281800) (lf 16577781959) (lf 16577781959)) (lf 3490121))) (node (node (node (lf 13221798021) (lf 981879282806915079) (lf 13221798021) (lf 13221798021)) (node (lf 58827831894059) (lf 7822320307239519846454) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410416455883) (lf 138001058578458) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177905) (lf 882806693175001126) (lf 16175177905) (lf 16175177905))) (node (node (lf 927837191354318982) (lf 7822194189957278826520) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8855301943827497320592) (lf 119859653066816) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1728595) (lf 1130534359494672422) (lf 1728595) (lf 1728595)) (lf 2007277)) (node (node (lf 101715094462601) (lf 94568469331996) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638576050203) (lf 8634103163766457532500) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195679) (lf 134703462678598) (lf 123710025195679) (lf 123710025195679)) (lf 3227943)) (node (node (lf 12013838499) (lf 116559775957036) (lf 12013838499) (lf 12013838499)) (node (lf 55531042086981) (lf 1103478674856214536) (lf 55531042086981) (lf 55531042086981)) (node (lf 16712081637) (lf 76971719786508) (lf 16712081637) (lf 16712081637)) (lf 3359067))) (node (node (node (lf 9731907717) (lf 1053944576446644282) (lf 9731907717) (lf 9731907717)) (node (lf 96768634421388) (lf 8412724203990356328502) (lf 96768634421388) (lf 96768634421388)) (node (lf 182524098199564) (lf 16443179040) (lf 182524098199564) (lf 182524098199564)) (node (lf 2007251) (lf 882809985133166634) (lf 2007251) (lf 2007251))) (node (node (lf 1237139) (lf 102264782405656) (lf 1237139) (lf 1237139)) (node (lf 12550824083) (lf 112163608428616) (lf 12550824083) (lf 12550824083)) (node (lf 1531287650886656068) (lf 138001058758704) (lf 1531287650886656068) (lf 1531287650886656068)) (lf 3285391)) (node (node (lf 120409073885339) (lf 8633977032190565351452) (lf 120409073885339) (lf 120409073885339)) (node (lf 11732412989545260630046) (lf 126458467762266) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6778806339) (lf 630578717441228808) (lf 6778806339) (lf 6778806339)) (lf 3309873)) (node (node (lf 125906229436579) (lf 136350985551916) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182341) (lf 1130534357481406472) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545429098538) (lf 101165136347158) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3506533)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503646887) (lf 8265096207105371308084) (lf 15503646887) (lf 15503646887)) (node (lf 1646665) (lf 1103503963892465676) (lf 1646665) (lf 1646665)) (node (lf 62129856929895) (lf 90165859352608) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 95118293049477) (lf 1053962166686400519) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452263) (lf 8043681238323460374586) (lf 16040452263) (lf 16040452263)) (node (lf 1695943) (lf 1103486373316771876) (lf 1695943) (lf 1695943)) (node (lf 2007253) (lf 1071961177267748926) (lf 2007253) (lf 2007253))) (node (node (lf 12147990661) (lf 8412697165899917639704) (lf 12147990661) (lf 12147990661)) (node (lf 101717107859607) (lf 131954818023496) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865689) (lf 138002266783818) (lf 66526426865689) (lf 66526426865689)) (lf 3326221)) (node (node (lf 6375612447) (lf 8412526040109193527340) (lf 6375612447) (lf 6375612447)) (node (lf 141300197744825) (lf 131956697071716) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369543845) (lf 7305649318299359805448) (lf 15369543845) (lf 15369543845)) (lf 3522881))) (node (node (node (lf 2483134469) (lf 774702707851493400) (lf 2483134469) (lf 2483134469)) (node (lf 1515685) (lf 125356405981236) (lf 1515685) (lf 1515685)) (node (lf 1646729) (lf 1130511268676403222) (lf 1646729) (lf 1646729)) (node (lf 1080995317645164718) (lf 828753601907441700) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 647215) (lf 15704580202) (lf 647215) (lf 647215)) (node (lf 12953460911) (lf 128655343566906) (lf 12953460911) (lf 12953460911)) (node (lf 16175079629) (lf 134702523793446) (lf 16175079629) (lf 16175079629)) (node (lf 206716307144792) (lf 891820484265033796) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10671562903) (lf 136349643374616) (lf 10671562903) (lf 10671562903)) (node (lf 136901614297241) (lf 128656551526476) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245001371) (lf 1103512763341062206) (lf 122610245001371) (lf 122610245001371)) (lf 3490077)) (node (node (lf 35736342732817) (lf 8043681230626878980140) (lf 35736342732817) (lf 35736342732817)) (node (lf 13624729795) (lf 1103464381204840456) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 855758701897170952) (lf 135805189808295) (lf 135805189808295)) (lf 3342667))) (node (node (node (lf 319495) (lf 819754097288069172) (lf 319495) (lf 319495)) (node (lf 90068884532267569981440010) (lf 9150485880549023481910) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314784459) (lf 1130512368456482842) (lf 129207314784459) (lf 129207314784459)) (node (lf 17248952497) (lf 999900283486847014) (lf 17248952497) (lf 17248952497))) (node (node (lf 3288473613) (lf 7379508360984463310872) (lf 3288473613) (lf 3288473613)) (node (lf 3557187619) (lf 9150611986836148224064) (lf 3557187619) (lf 3557187619)) (node (lf 14295916739) (lf 104461456883754) (lf 14295916739) (lf 14295916739)) (lf 17249018049)) (node (node (lf 50029725442067) (lf 9150395794262824747036) (lf 50029725442067) (lf 50029725442067)) (node (lf 1414162721943142426) (lf 9150621005030519259220) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14967070879) (lf 1130534361642156102) (lf 14967070879) (lf 14967070879)) (lf 3162411)) (node (node (lf 1017911383462019235) (lf 119858310889516) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 112713432342723) (lf 1103486371437723656) (lf 112713432342723) (lf 112713432342723)) (node (lf 2040037) (lf 101164465340428) (lf 2040037) (lf 2040037)) (lf 3490139))) (node (node (node (lf 13490135177) (lf 1053947873035026439) (lf 13490135177) (lf 13490135177)) (node (lf 1062946280693858444) (lf 123157516910646) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15906480331) (lf 134703328296992) (lf 15906480331) (lf 15906480331)) (node (lf 2023635) (lf 130849266401322) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 8265042148516679974936) (lf 10403111059) (lf 10403111059)) (node (lf 169332575739954) (lf 9150539933640156676168) (lf 169332575739954) (lf 169332575739954)) (node (lf 14967005335) (lf 1130511270421233712) (lf 14967005335) (lf 14967005335)) (lf 3416479)) (node (node (lf 981871590655615122) (lf 112160655638556) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115691372719) (lf 131956025983066) (lf 106115691372719) (lf 106115691372719)) (node (lf 15369789635) (lf 630578720528236552) (lf 15369789635) (lf 15369789635)) (lf 3424565)) (node (node (lf 12148056197) (lf 8043600170231632674868) (lf 12148056197) (lf 12148056197)) (node (lf 8412670170696942895236) (lf 134699569905676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1126030764565946594) (lf 828753600967917590) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3359083)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 11208532105) (lf 9150539922645040398388) (lf 11208532105) (lf 11208532105)) (node (lf 48933166948361) (lf 134700240994326) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856897071) (lf 104465953177632) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 774704907479523460) (lf 1117015861950873696) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 62126769446959) (lf 112162668904506) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966972619) (lf 1103490771363348516) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 108863999901766) (lf 8121147447) (lf 8121147447))) (node (node (lf 810733705035399300) (lf 8634085116382599184408) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 9076653869361651925142) (lf 116561923440716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426767385) (lf 134706147819630) (lf 66526426767385) (lf 66526426767385)) (lf 3260687)) (node (node (lf 4228112407) (lf 7822239236948668891180) (lf 4228112407) (lf 4228112407)) (node (lf 140750441922744) (lf 136354877866086) (lf 140750441922744) (lf 140750441922744)) (node (lf 61029808365607) (lf 828753600028393480) (lf 61029808365607) (lf 61029808365607)) (lf 3342661))) (node (node (node (lf 1122437) (lf 810733703893778460) (lf 1122437) (lf 1122437)) (node (lf 1450121) (lf 9150666023434607001652) (lf 1450121) (lf 1450121)) (node (lf 58829979623499) (lf 137998776336406) (lf 58829979623499) (lf 58829979623499)) (node (lf 202317723713584) (lf 7231979450987862016036) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1433745) (lf 16644104312) (lf 1433745) (lf 1433745)) (node (lf 11879686289) (lf 9150485886046581620800) (lf 11879686289) (lf 11879686289)) (node (lf 15101141137) (lf 1103489671985922086) (lf 15101141137) (lf 15101141137)) (node (lf 2056427) (lf 999910174259609674) (lf 2056427) (lf 2056427))) (node (node (lf 6715326495144419672198) (lf 7527046286976412385308) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416622745) (lf 8412697198885266473044) (lf 12416622745) (lf 12416622745)) (node (lf 1126021967331803290) (lf 1103492972534120516) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3244321)) (node (node (lf 87045020344130017658339344) (lf 109962706092076) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15235375299) (lf 134699301470216) (lf 15235375299) (lf 15235375299)) (node (lf 15504023753) (lf 8781532959386884407304) (lf 15504023753) (lf 15504023753)) (lf 3391829))) (node (node (node (lf 1368199) (lf 1116991672695062580) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 112162400469046) (lf 24741897609229) (lf 24741897609229)) (node (lf 981897982156300482) (lf 1130534358689366042) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 974899) (lf 8781505954281794551846) (lf 974899) (lf 974899))) (node (node (lf 9731940489) (lf 9150395792063801491480) (lf 9731940489) (lf 9731940489)) (node (lf 12282405043) (lf 126456722931776) (lf 12282405043) (lf 12282405043)) (node (lf 1728659) (lf 138002265882666) (lf 1728659) (lf 1728659)) (lf 1157561459784024256)) (node (node (lf 85231410240267290920763402) (lf 7379535384781250838556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 137451504287898) (lf 9150666041026793046100) (lf 137451504287898) (lf 137451504287898)) (node (lf 193520556818520) (lf 1130534361910591562) (lf 193520556818520) (lf 193520556818520)) (lf 3309867)) (node (node (lf 10773132750418740527108) (lf 8634103141776224976940) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377182403) (lf 1103490769484300296) (lf 125908377182403) (lf 125908377182403)) (node (lf 1974473) (lf 792710506137124876) (lf 1974473) (lf 1974473)) (lf 3408225))) (node (node (node (lf 352267) (lf 954873081225707592) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 125356540198966) (lf 4228259887) (lf 4228259887)) (node (lf 15906480325) (lf 134703730999328) (lf 15906480325) (lf 15906480325)) (node (lf 2056371) (lf 7231979457584931782704) (lf 2056371) (lf 2056371))) (node (node (lf 10537345171) (lf 9150485864056349065240) (lf 10537345171) (lf 10537345171)) (node (lf 12416622757) (lf 8412724213885960978504) (lf 12416622757) (lf 12416622757)) (node (lf 16577716375) (lf 134701986283568) (lf 16577716375) (lf 16577716375)) (lf 3383707)) (node (node (lf 1286173) (lf 123155772080156) (lf 1286173) (lf 1286173)) (node (lf 864796144299327662) (lf 125359358771296) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15504007331) (lf 7231799291609604079624) (lf 15504007331) (lf 15504007331)) (lf 3359035)) (node (node (lf 125906229436549) (lf 105565196386356) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027628456416746422278) (lf 137998104870924) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16175177963) (lf 101165136805910) (lf 16175177963) (lf 16175177963)) (lf 3244399))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 548869) (lf 548869)) (node (lf 10847144912192639614982) (lf 9150485879449511854132) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490512067) (lf 1130507969470382092) (lf 13490512067) (lf 13490512067)) (node (lf 16175177933) (lf 8781532967083465801750) (lf 16175177933) (lf 16175177933))) (node (node (lf 42334217805837) (lf 13422362635) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243495) (lf 136351656640566) (lf 4228243495) (lf 4228243495)) (node (lf 5302214727) (lf 138004682096672) (lf 5302214727) (lf 5302214727)) (node (lf 2007157) (lf 891809489148756016) (lf 2007157) (lf 2007157))) (node (node (lf 14295670931) (lf 112160387203096) (lf 14295670931) (lf 14295670931)) (node (lf 34638307581975) (lf 9150611991234194735176) (lf 34638307581975) (lf 34638307581975)) (node (lf 135254830006422) (lf 1130534360165761072) (lf 135254830006422) (lf 135254830006422)) (lf 3293449)) (node (node (lf 156132798865420) (lf 8634112140179386712092) (lf 156132798865420) (lf 156132798865420)) (node (lf 1581121) (lf 136354475212896) (lf 1581121) (lf 1581121)) (node (lf 55531981545509) (lf 101164196823048) (lf 55531981545509) (lf 55531981545509)) (lf 3244351))) (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (node (lf 12416508041) (lf 119858847760436) (lf 12416508041) (lf 12416508041)) (node (lf 110514274869385) (lf 1103478675795738646) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507192090831) (lf 104459510726688) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 139275) (lf 1053968763756265479) (lf 139275) (lf 139275)) (node (lf 11215908654132681342992) (lf 119859250413626) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 13893214409) (lf 1130525563267301412) (lf 13893214409) (lf 13893214409)) (node (lf 2023655) (lf 7305793463174249873470) (lf 2023655) (lf 2023655))) (node (node (lf 954862087519273092) (lf 9150611964845915668504) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12416639157) (lf 8634103159368411021388) (lf 12416639157) (lf 12416639157)) (node (lf 52232909905947) (lf 1130512370872401982) (lf 52232909905947) (lf 52232909905947)) (lf 3277079)) (node (node (lf 14966579355) (lf 8043618180232095678508) (lf 14966579355) (lf 14966579355)) (node (lf 5033730115) (lf 137999045009434) (lf 5033730115) (lf 5033730115)) (node (lf 15504007367) (lf 792708307113869320) (lf 15504007367) (lf 15504007367)) (lf 3293511))) (node (node (node (lf 13221601413) (lf 810742499986800684) (lf 13221601413) (lf 13221601413)) (node (lf 58826892337187) (lf 102266795671606) (lf 58826892337187) (lf 58826892337187)) (node (lf 99740291233317385855918090) (lf 1130494776270176282) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1974511) (lf 101166210170918) (lf 1974511) (lf 1974511))) (node (node (lf 1433759) (lf 9150287705672744402968) (lf 1433759) (lf 1433759)) (node (lf 12953460881) (lf 9150539929242110165056) (lf 12953460881) (lf 12953460881)) (node (lf 1080987069697327248) (lf 134701315194918) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 2056429)) (node (node (lf 48930482233353) (lf 8633850931400998748188) (lf 48930482233353) (lf 48930482233353)) (node (lf 16711622809) (lf 8855446078252865290324) (lf 16711622809) (lf 16711622809)) (node (lf 1576312102422429726) (lf 1103512763743715396) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3309861)) (node (node (lf 2885984291) (lf 8412670155297269645356) (lf 2885984291) (lf 2885984291)) (node (lf 46734412161093) (lf 1130494775062216712) (lf 46734412161093) (lf 46734412161093)) (node (lf 16711999689) (lf 675616915825278988) (lf 16711999689) (lf 16711999689)) (lf 3178841))) (node (node (node (lf 9740205138888510980100) (lf 1116992772206690358) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 116560447045686) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 16844668960) (lf 1679437) (lf 1679437)) (node (lf 2023669) (lf 999890383050309670) (lf 2023669) (lf 2023669))) (node (node (lf 1450129) (lf 9150404799263056248856) (lf 1450129) (lf 1450129)) (node (lf 12282388643) (lf 136352327729216) (lf 12282388643) (lf 12282388643)) (node (lf 12544308436063486623812) (lf 134706147213354) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3227907)) (node (node (lf 120407194837147) (lf 8633941003393546321948) (lf 120407194837147) (lf 120407194837147)) (node (lf 96111964126363120197550110) (lf 9150612001129799385178) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1859683) (lf 5534653800828964536328) (lf 1859683) (lf 1859683)) (lf 3211569)) (node (node (lf 15369281699) (lf 128654404042796) (lf 15369281699) (lf 15369281699)) (node (lf 125908377247941) (lf 137997836812296) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076604459) (lf 7305793435686459179020) (lf 61030076604459) (lf 61030076604459)) (lf 3391845)))) (node (node (node (node (lf 286739) (lf 3375481) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 8633995059783214399540) (lf 15503515811) (lf 15503515811)) (node (lf 15503777987) (lf 1130512367516958732) (lf 15503777987) (lf 15503777987)) (node (lf 15906480301) (lf 1071939182068957206) (lf 15906480301) (lf 15906480301))) (node (node (lf 95118293082253) (lf 1080980467862077524) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819243183) (lf 8633941019886220738618) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 1130500274499485732) (lf 7449731143) (lf 7449731143)) (node (lf 958517) (lf 882809992917844030) (lf 958517) (lf 958517))) (node (node (lf 12147957893) (lf 8855392002071987912728) (lf 12147957893) (lf 12147957893)) (node (lf 101717107957911) (lf 126457259802696) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332377) (lf 134703463465030) (lf 53332287332377) (lf 53332287332377)) (lf 3244301)) (node (node (lf 2214846491) (lf 136349911810076) (lf 2214846491) (lf 2214846491)) (node (lf 1441187619047604256) (lf 9150639028225121796196) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1603345245796859940) (lf 1071931485487104008) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3408193))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 11879620745) (lf 123157382692916) (lf 11879620745) (lf 11879620745)) (node (lf 1646789) (lf 1103486372377247766) (lf 1646789) (lf 1646789)) (node (lf 1080995317913796814) (lf 108857557303328) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 647185) (lf 15435874315) (lf 647185) (lf 647185)) (node (lf 11879702701) (lf 8634112156672061128762) (lf 11879702701) (lf 11879702701)) (node (lf 16175079631) (lf 1103478676869480486) (lf 16175079631) (lf 16175079631)) (node (lf 1693419988264583256) (lf 8191246185913173721150) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10256632915856673923078) (lf 128653061865496) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 106115288719513) (lf 9150621000632472748108) (lf 106115288719513) (lf 106115288719513)) (node (lf 1558297154224275482) (lf 134702925807678) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3277083)) (node (node (lf 35736342749213) (lf 9150449846254446313516) (lf 35736342749213) (lf 35736342749213)) (node (lf 13624713411) (lf 138003608412254) (lf 13624713411) (lf 13624713411)) (node (lf 15503777959) (lf 1071957875511640072) (lf 15503777959) (lf 15503777959)) (lf 3162443))) (node (node (node (lf 1105927) (lf 1053936877918584843) (lf 1105927) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 8043681236124437119030) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206509478091) (lf 1103486372645683226) (lf 129206509478091) (lf 129206509478091)) (node (lf 2105585) (lf 891813892429758502) (lf 2105585) (lf 2105585))) (node (node (lf 1187857) (lf 8264916047727113371672) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 8486511185782886891584) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 138000520839210) (lf 6107603027) (lf 6107603027)) (lf 140754267570412)) (node (node (lf 101165338640520) (lf 8412526031313100505116) (lf 101165338640520) (lf 101165338640520)) (node (lf 32439015923739) (lf 9150611997831264501844) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101321423) (lf 138001997561926) (lf 15101321423) (lf 15101321423)) (lf 3260711)) (node (node (lf 15235063971) (lf 8412697176895033917484) (lf 15235063971) (lf 15235063971)) (node (lf 55531042021381) (lf 1130500272620437512) (lf 55531042021381) (lf 55531042021381)) (node (lf 16175112393) (lf 738667310608580620) (lf 16175112393) (lf 16175112393)) (lf 3391835))) (node (node (node (lf 10268778629) (lf 12483354682) (lf 10268778629) (lf 10268778629)) (node (lf 129754184655012) (lf 8486511180285328752694) (lf 129754184655012) (lf 129754184655012)) (node (lf 1495237412451287052) (lf 16845832224) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007219) (lf 1071961172301299754) (lf 2007219) (lf 2007219))) (node (node (lf 1269907) (lf 9150449835259330035736) (lf 1269907) (lf 1269907)) (node (lf 6863008549520194945170) (lf 8265096218100487585864) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916741) (lf 1103486374122078256) (lf 14295916741) (lf 14295916741)) (lf 3293443)) (node (node (lf 120409073901723) (lf 9150485866255372320796) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691405495) (lf 8855491117547673960538) (lf 106115691405495) (lf 106115691405495)) (node (lf 7181492323) (lf 7231754255613330292744) (lf 7181492323) (lf 7181492323)) (lf 3277107)) (node (node (lf 12148121765) (lf 7379517383576880857140) (lf 12148121765) (lf 12148121765)) (node (lf 8412670172896167502018) (lf 1130485979237498892) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1630361895557480490) (lf 891795194289324054) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3539301)))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 1106053) (lf 1106053)) (node (lf 8486322024707295297670) (lf 8412670159695316156468) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 1130525561656688652) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856929871) (lf 101166210138144) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 112710479093893) (lf 1053962168632688730) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040583343) (lf 8855337977568157040698) (lf 16040583343) (lf 16040583343)) (node (lf 1827023) (lf 1130507971080994852) (lf 1827023) (lf 1827023)) (node (lf 2007221) (lf 891820490707484740) (lf 2007221) (lf 2007221))) (node (node (lf 14295474309) (lf 119856968712216) (lf 14295474309) (lf 14295474309)) (node (lf 105015642742935) (lf 136352864600136) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769417) (lf 16443179096) (lf 66526963769417) (lf 66526963769417)) (lf 3162383)) (node (node (lf 2080595991) (lf 8633886968994110799916) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744817) (lf 136354743648356) (lf 141300197744817) (lf 141300197744817)) (node (lf 9003074083391570215076) (lf 7453223270889304653832) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 1053925884748972056) (lf 4630618117) (lf 4630618117)) (node (lf 1351817) (lf 126455917625396) (lf 1351817) (lf 1351817)) (node (lf 1663051) (lf 1130512368188047382) (lf 1663051) (lf 1663051)) (node (lf 1076488969238724782) (lf 90165859401764) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 81605370723245044590002182) (lf 15704342539) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174686383) (lf 9150666026733141884986) (lf 16174686383) (lf 16174686383)) (node (lf 15101173905) (lf 138001058676774) (lf 15101173905) (lf 15101173905)) (node (lf 17249018103) (lf 8781541999571487998020) (lf 17249018103) (lf 17249018103))) (node (node (lf 12282175639) (lf 6641602571436743295004) (lf 12282175639) (lf 12282175639)) (node (lf 12953526453) (lf 9150666036628746534988) (lf 12953526453) (lf 12953526453)) (node (lf 120410684874907) (lf 1130534361105285182) (lf 120410684874907) (lf 120410684874907)) (lf 3522845)) (node (node (lf 53330676293661) (lf 8265042159511796252716) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161600707) (lf 1130485978969063432) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 8781505937789120135176) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457357))) (node (node (node (lf 581639) (lf 864790093561856052) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 109963377180726) (lf 1417261) (lf 1417261)) (node (lf 129206509461699) (lf 1130514567479771162) (lf 129206509461699) (lf 129206509461699)) (node (lf 974965) (lf 1071957877524906022) (lf 974965) (lf 974965))) (node (node (lf 2214731785) (lf 7527082313574408159256) (lf 2214731785) (lf 2214731785)) (node (lf 3557187603) (lf 125357211287616) (lf 3557187603) (lf 3557187603)) (node (lf 14295916691) (lf 138001460477994) (lf 14295916691) (lf 14295916691)) (lf 17248952545)) (node (node (lf 50031738724379) (lf 98966515908636) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276699) (lf 126458065109076) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008928926708908190) (lf 134703731114058) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3195179)) (node (node (lf 1351717) (lf 8412724198492798189612) (lf 1351717) (lf 1351717)) (node (lf 117111478853827) (lf 1130507969201946632) (lf 117111478853827) (lf 117111478853827)) (node (lf 1876169) (lf 909804095509184524) (lf 1876169) (lf 1876169)) (lf 3211615))) (node (node (node (lf 7379382255801213173892) (lf 1116998269764829248) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1433647) (lf 8486529194683838267446) (lf 1433647) (lf 1433647)) (node (lf 13758980237) (lf 138001863180320) (lf 13758980237) (lf 13758980237)) (node (lf 2023603) (lf 882806693846089776) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 8412616101106624823320) (lf 12013723795) (lf 12013723795)) (node (lf 169332575739940) (lf 116561655005256) (lf 169332575739940) (lf 169332575739940)) (node (lf 14161600663) (lf 1103490772168654896) (lf 14161600663) (lf 14161600663)) (lf 3449251)) (node (node (lf 981886983952629915) (lf 8634031075386093895708) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115691372703) (lf 136354072559706) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369789603) (lf 6051207670890045292552) (lf 15369789603) (lf 15369789603)) (lf 3473717)) (node (node (lf 15369412773) (lf 8633895980591412068404) (lf 15369412773) (lf 15369412773)) (node (lf 8412670172896167501956) (lf 137998104789004) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1126030764565946570) (lf 792716003695263766) (lf 1126030764565946570) (lf 1126030764565946570)) (lf 3391851)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 1368229) (lf 116560312827956) (lf 1368229) (lf 1368229)) (node (lf 1477229061188665412) (lf 137998775877654) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 61030076833871) (lf 107764488110112) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 918820095555379332) (lf 15033491552) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 35737416605713) (lf 8412670162993851039802) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040714443) (lf 1130512369127571492) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 999907981276201030) (lf 7986798647) (lf 7986798647))) (node (node (lf 954848893111255172) (lf 8855446045267516456984) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 9076626847213796245654) (lf 9150566957436944203852) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691792317210304249880) (lf 138004682702958) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3293455)) (node (node (lf 6375596055) (lf 8633895976193365557292) (lf 6375596055) (lf 6375596055)) (node (lf 140750441922736) (lf 9150666053121420951658) (lf 140750441922736) (lf 140750441922736)) (node (lf 65428391780423) (lf 7231871349203642138632) (lf 65428391780423) (lf 65428391780423)) (lf 3162439))) (node (node (node (lf 11074084997) (lf 900805696441352220) (lf 11074084997) (lf 11074084997)) (node (lf 1515657) (lf 131953475846196) (lf 1515657) (lf 1515657)) (node (lf 58829979639883) (lf 1130525562327777302) (lf 58829979639883) (lf 58829979639883)) (node (lf 202317723713584) (lf 855774095059959844) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1695889) (lf 16643981323) (lf 1695889) (lf 1695889)) (node (lf 16174686381) (lf 109964048269376) (lf 16174686381) (lf 16174686381)) (node (lf 16175079569) (lf 1130511269750145062) (lf 16175079569) (lf 16175079569)) (node (lf 2056411) (lf 1071967769371279434) (lf 2056411) (lf 2056411))) (node (node (lf 1253401) (lf 7822194192156302082076) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 9150566961834990714964) (lf 16711622837) (lf 16711622837)) (node (lf 1126020317460381850) (lf 134703328460868) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3277089)) (node (node (lf 87046200935750735069642768) (lf 8633995055385167888428) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8338874188302428700867) (lf 137997836353544) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892581) (lf 891787498916200456) (lf 1892581) (lf 1892581)) (lf 3424597))) (node (node (node (lf 1630343) (lf 12080021511) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 8265096208204882935862) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053955576194228418) (lf 134701180551200) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 811091) (lf 7305793449980110340134) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 98966247473176) (lf 11879456909) (lf 11879456909)) (node (lf 12550840499) (lf 9150639008433912496192) (lf 12550840499) (lf 12550840499)) (node (lf 14698569923) (lf 16442392618) (lf 14698569923) (lf 14698569923)) (lf 3162371)) (node (node (lf 85232590831888008332066826) (lf 8043618171436002656284) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1126004372998078618) (lf 131955623329876) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 193520556818464) (lf 134705073340504) (lf 193520556818464) (lf 193520556818464)) (lf 3375405)) (node (node (lf 10773348923200854310916) (lf 9150611975841031946284) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747322053) (lf 1130512367248523272) (lf 117111747322053) (lf 117111747322053)) (node (lf 2040009) (lf 101164465717260) (lf 2040009) (lf 2040009)) (lf 3440993))) (node (node (node (lf 614411) (lf 1008916276754251848) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 126456051843126) (lf 7449485359) (lf 7449485359)) (node (lf 13758931085) (lf 138002265882656) (lf 13758931085) (lf 13758931085)) (node (lf 1859795) (lf 855780692129726512) (lf 1859795) (lf 1859795))) (node (node (lf 12147957907) (lf 109961363914776) (lf 12147957907) (lf 12147957907)) (node (lf 1098979476296319140) (lf 8634085142770878251080) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135254830104774) (lf 138000521166896) (lf 135254830104774) (lf 135254830104774)) (lf 3178761)) (node (node (lf 18143888236557) (lf 8486529180390187106332) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144299327646) (lf 9150621011627589025888) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15772442819) (lf 7305586267904576503816) (lf 15772442819) (lf 15772442819)) (lf 3391803)) (node (node (lf 8412526040113556504708) (lf 7822320306140008218676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 1130500272888872972) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726117) (lf 1071957876451164182) (lf 15906726117) (lf 15906726117)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p35453 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ebe7c083809f5b207c3954fab8d8e09c27d4c24d0d8e1b0405d80bd07020b0407082709f4f20743cf4fa5903e1c62126c24d1a3d3e8e39c81be9f3b03ac0298f9c9f1302dc4a087389f0f1b0435f81769ed319f4338805b00ba0c7c7b4424d99d21b04126801f00b202e406080c31ebe2fb41c08c5d0726321c7b78f891a0d093667486c1190e0934683839306fa0c0418983111882333402981c9050208b411c820319562fb43a4803101ae05047acc6e10dfe018a126cce9049a0964655825b1832011413c8f870d821afc6438f7b04662fb47c4817d013a02ec7b3817706020c4c1888c5d1882333407581c91eb13e2602880db1ef609e403e8f89035a06a40d28d65188231747b581411f4303ac7cfc0b71f3b1c6c7cac6e90e4a04b27c4c27900fa1b041c2838106260c441c38c41199a05040e48f889f2706947af4f87849a33a403e86c1017a031c13b8293051e333468381c904b2096c6558c19008a02740be8f8706fa0e1c6438f9104662fb27c8cf89027e050462080ed02793e2606d8f7b00aa06f439c873d0dc21ba438b87490e0602dc102806b00c616641fd80331aaa3bcc6a44f8799d209341478d0704b232ac1498ccd039209dc1808313188208cc5f68c871ec7015410187490dc21bfc06c8f7b1eb2050400180629eb301540a0812b0406213639387ff0e9d1cbe09580630e461bb640e86fe849b1b04376824d06fa3d64376824d1efa3d8c67446ed8d7e3df435e867b0ce202ec0d681a9034a35946208c5d01d61cbc7c3424d870e33a435f86c10dda269c35e89d1049a21347be807d1f123e4a7c7c46708853e2605e80cb1f213d8e7b18c408ddb1bb46744f818726347a376cf81070e3e3c7c48f7d00fa3e546b28f9d017a032c13b8293051e333468380550dd93e7602d86c1070a0c4c7cc82c71f37125c0664f9580fa3e041c38f8f00b63e247be86c11ed63e541c28301062e333402a81c90502080c3a686e90e3602dc0678f7f019a317424985291ab93e6636283a09f2b3dac35f86bd019609dc149828f1efe33346838c5d00aa3dcc29480d51f2a35727cbc47708c13e067c08f8e9f2b118423b8c189f1f3e247be8c411f2a33a47b1cf8f01d203ac7b14f959882014c7c48f7d070e3e5405e80cb04ee0a3c6838ce900fa1bb27cacf891f271b041c2832d1a3d3e461478d070ddb1bb46434f8f80a61b041be8381060209dc1498131199a1ca40e482031f1b1bc43a84f8b8ad617ac37ec6fd0fe93e2635f86bd0cf619c40d681a9034a359462e85291f0f35747c2cf250a111fde41287f69f071d4405b86f10e3d3e063608f5906f93dfe36086bf1ee93df66438f7b831a1b0435f818f032231747ba8c409ef307241014f779eb231027bac0f502f53dce1538f71816e1d944a0c81d0e2d1bb636086bf01b60a9c3b2876b0dc21bb438b873f016e3dac6b285570ab207040be8f6f02ee31723d9c23107411cbe62e8c871ede3dac03d86bf0a5225040af818b0e5e010c05086ed08ce1ecc22183a708fe35227b7c17d02fe30647b6c04301393dae35f86bd091a12246aa8f251ab93da636080c101860e127b3c6c10176201605e83848df31be44024f6587420e027b1cf5f18b93d860fb8f229ebf1b0435f817a9ebb19ec33884130942140a7adc3111a3d3d661898d1e86ff19ec338850486fb0dfc063837c9eaf1b0435e82970c6e03241c04f558d2a0f7c2784f538d2a1aea7a8c1d103a61a127a7c7dd0ab91ace27487c30d661bee37d88189e9b04dc18f4f4b8d361aba7a4c15703013b8640886f58dea208c7704f2f9e5e1df27a3c8111e8b20943b94f4385360e2a37ec6fd1043208436147dd9e6e1f727a0cf0b00551e3637e878c9e7f133c29747bf8dfa1e341c6477b905e1dea37bc7bf0dee209e41386c29e1b0bd43bac6c31e1a1dd279ec1b71e770e3479cc78f1e6f1bd441186c29e6b1a243584f33902a1efa798c7bb0f9b20bc3e64f2f905e203a1adc6c106b53cb640a877485730b2c15c80cc9e57009401385829e5302440c544cb8aba204c40a87de8983130405f84ca9e4f006401383f08ceb0ed433a4f2589360ed42324f238d2e0cdc17f435d8d820d72790c0bb017e155a78fc05f0d4e104a78ec7ff0e4d3c6e02f849b1e33104c78bc5a70b5a1a1278ac2df05fd3c4e062802a9e231a2c2c78f0f8d861fa4786c815104d3c2e0e681cf0d091406353850100be126c2094f09893a1192783c4a501993c16076811e9e07125c2644f018d7a1b0455a4eff852218d233ac49b08b9141e28386750a013bf62b186ce9df7125c26480bb0aad3be65f1852917d13bde36d86ce9deb140c28086a71de53bae1d78eea9de71254778c05f08460eb42094ee9892a3ba2777c4970aad3bb602c80e5086201da775c47309261172774c42b09913b9e26d84dd0d0619b40fe82fe9dcb1b0c1c58823104a1e3a0fec1fd03da00aa763c8270dee1dd441186f510223b1a771c69d0a361aca770c6890d853b7e21e8edd8a5a3b6e36187cd1db320bc4104ed78d121ac42c58ed590221f9e41287e68ec31b0c3b0880710513b4e30786ce9da310f429844ad895a12f40664ecf81f605d2766c6890d3a1aca765c4d509ae00aa764c6891d8f1acc32e82f28c33185c30c80b69d8b0a843204ec385b20d8c1a84ec185420982357c6890d5d) (ReplayFast.packedGroup 6 0x36c0c78f82a003123c7fd8c0e9fef00247f58153049a09fc8008cad19b62f2c24780d91fee2ff48018ff8a013063c0bf80b70116401638b881d0e153fde80290011796336c7fb841919b2401e070847f008e0282802d0011796336c7d58ff72007106c6705001815203943784fff81aa097c1544951807602724a2c94512a207644bf4ffd8d822ac2378c05b007a052403b40a980123fac0a9824d04fe105437880a917fa32b466d80d5091e3fe421a8bca9ff300bc7e48067040a1bfc00986e10f3e0ffa054c6f11f56105400486710cf216dc0a9824d04fe02a421a8ff91ff7096c4f14ff99fd62fec6078bb31fd2123c7e446f1882a002433886790b6e06a47bf824d02a610d47db8ff70de23f862498fe08de309fc39086f11fcf036c06c8bbe8e43122c2478d4a8de33fac36086bf0d7a1bc46618c551a963fa42f3874d155e2dac37481591fe51bc63908fe90ea23f243788be30f4e3f9a390c6c10d7e1af46238cc50bce0ea45578b6b07fe05643d480b70de61c827e4c7490ea21b8437886ff0f4e3f227fbc0091fd6054c126827f195a336c5e5848f01b203847fb80cb1fc233741d483ff0f3e1e9c37086f10dfe1d44033800504093fde0d48f7f18923edc02d86c1070a033418084970412338c3a6819b1feb1ba47f9c71b016d3f267e480669fe320343d14fef8aae13fa7f6c7510fb61e9a7f5c05500ae330a057c67b0ce213fa054c0db015209fc0578c651fd3072410240af81b602bc05487510de21e9c63d841508053f9e1d483fe9fc31afc35e8f96849b09347f08bcf1fc7035c6354fe1847e33b27efc6c50d8219f4338831f1f770e841be4f9987521012126c1531f32002465882891f7606340d481a5189601ec1264fbb801232c40a98fe3199e3f7c7dd8fe09fbf072414480550d7e1af47bf8c4b1fbe08142d18cf91e4a33ec2f384fb1a063f962948b729fbf3e6414480550e9a1ba438d8fde9fc701f46674fe19f320a24126cced046a08fc1264fdf816e3eee635818f0322312c7bf8c289f331afc35e848b091e3d8e67d8f2519f102c62d1840280131b041498009031a0e041c2832d1f3100260a98fb91ec60a4c36286c100120e841be838106020c5c0d681a519da01f4616822b1f750026142807d05261b0410d8311044e0df41c28387035a06a4058824d00122fdc5f78bf91f7a2eca126cc6b191e2f3c7de8c28801301f412d80d5001102c635f86bd0162122c248848f049a3f767928d529fb71c940954fd998aa3c9462b4fd780c6000c09542ab855602da7eac0891fa70a9c7e8c70d0ecf207c3b34fcd9f9a02da7e7c80d0e493f363928fcb901a1c6a7ddcbd300a609fc06c8c6f189a3eec0a080eb0e3a3c740954f63843e3d8a155c71f05561db6378876c9f93001c1ff400984fe1afc35e82a71ee61d94004805300ae1b846128c370eaa3c9412885e718713ede03d807d18913d8e14986c50d823edc7b14fc79892065c6124fc5992609646694fc38f6211127e0c81d0e453ede0a9818d035a06a40d28fb900fa0a147db8c8f184231146308ca701b612447d081411926089c5e14fbf82fa3db27dbc1531f720a1403e81a9035a06347db8c6b1852340c2488fbd1f7e2f3a7d0c0531f413efe1138cec9f7b014c01880d70282250603180b712821bfa7dbc1531f72071c0d281a9035a063406486c704de09641148fb69f7730b468d8053092202da7dbc6bf0d7a30b40298fb71f2e34527dcc22919a53ede142807d0d7e1af424585e713a209443ab86e50e3202dc06d8c430a5232127bec6c50d8202ec7b24c9b99362f0c20c8c9e849b0a1403e8cfb194231fc6ad825901b612447b941538d8e09340a9826f1efa3ea468f4fb588460fca7d8c59908093ea636083931f030c441be4f7d9efa054c6558ccd038a01547d486c11f62341c1478ce900fa0a047da8f81070a0e04180839304061d344068f690e36033424280b69f0333a4140807d00aa1b040d68d651ed602dc38d86e90e9a3de41808f809f6b09347d88d07190e1b0406b8bed1f6a06a47db8f819f020df27dbc67d0ce208e418f4fb5851e1b0415d83809f63054c12686c71ef70a6c1374f5b84f6015436080b71ee61c6c1c386e906fa1d34180820282a73dec12682570d82099c6748d0700fa09e40a9818d035a06a46b28c41190e3dac02980db016e1c6c374874d1eb633347b98f779ef20e1c180837c9eb7054c0c68f7b049a33a403e82671a0e09e40d68d651ed606a46208053190e036c05b87170dc21d9412b82a70d820e1c7ad837c82a73dec12682670d8a1b040a982931ec70e141c083110741054e6438f7b049a099c6838fb517da03646748ccd039201547bb817d1f0e31740228fa9013e09e403e82570d823d8c1be8387054e1d94370847f08ee1b7c3aa8d491aba093c01983a702a60052376c6ed0e913e46149831e9eef321c7bb8fb517d93dde7bd824d19d23ec41498ccd0392030c1338d0704f201f43608f6306fa0e1c7c84f639ef609341338d0719d2072413c83011ec63dda7dac2331a3d3ece40e87489f633dec12682671f5f1b14360838507020cb41d04f7b983209347d58c8701a601e43638ce904e63ebc0d681a9034a35946208c5d1ef605047d84f7b80a63dac7bd8f9d016e0a0410c8ccc9f5f09347d5828f0d823eba7d8c22f17d9)) (q (ReplayFast.packedGroup 6 0x18823aac6bd0d7e3c94360867b0ce21d541c04bab81921192372c0a90dca3094372859f01520934004815319ba2eac6564f7181920e125d5ccd30d7a1afc792805304fe0cb45d580cb08ca336c63380270746123c2d180db03223e4c20287a31f6e3fd25d5c6bd0d7e3c94360867b0ce22cb61c28755835a1422372c59f0b42345400485a102a6093465b86710cf21af435f8f250b6e09fc68885a3165a229a311c6bf0d7a3c942308477181d168603e859f0152054c126827f00121afc35e85a1198a308c6328f250a56123c66145a1849a08fc7f3823500fa167c054815304fe1afc35e86e504b2308465087551e4a064464f848f0b41167e1268bab1ee2054c7f285e70b3e2eac311848b00fe093413f85a103221b9412c87549eef1af45704755846a3182372c1c900aa1b0412887550eae1b8437287650e963ddc1534f5b8d820d04198837c8b43072402a827f0d821af47ad80b704b21c6c374874d1fd23de42d08301060a0df41a1833714762e8c7fdc68f05e63d1c3584fe58b3e2eac0a9848b00fe093413f8c671fca08fc5e54fe583223ef47f24ff7816e1c6c374872502613f9611a8c8a9ee3036c06c823f177d2ebe0c881971885167e5d581530152093461286c70d7a179c11a8c2104de167a3b3c76705512eae00480a91fbd1ed612c8bf88c47002465b81530012093465685e70d8e1af411a826f1912167e12c89e68a57064411f8235178e3ef464442a3998a168c6a540a9815206a47bf8153049a09fc00486bf0d7a3edc151852b0b3e33143da86230c2a3f842498eeb17f6118465f825b006e119c1548fd101192ea640f870c912b3dc415446238012188c12647b581aa3f845fd46238d7a3f847d58bfb04b6279a2cfc153001206a47bf80a90a56166c1518fb7049a1afc35e859f1e4a188c379c259194208d468a459f82a6168c0e48055049a09fc3608d4b0de6187c12887550eae1b8437287650e963de4180837d070e0a9c06a859e8c3f054c2d1824d0d821afc30f8fe11f56303c4ea89ad01aa05647ad46f382a6168c126825b0b3f3f84607459d86023de22cdc6bf0d7a311c62b85a31e4a3152295c2a303523dfc7db80a90b32093400481530916179c2958c4700aa168c62a859b04ae096412d8c4517e208dc0228bbb01b2016c21480e1092a3bcc20980a118a60e8c233803318b2111420e87b500ce1bcc384459b83523dfc0e4805504fe1b0435e82510eaa1d5c37086e50eca1d2c7bc830106fa0e1c15380d913ce22545dd452b82a60a8c05480090b3a179c7f28ccb09f6330c2cf859b1752179c7fd852b175d16760a982a30bce02a42d0859d0b463fdc7fd852b17562ebe76c834f1e012eae5d584fb175d3b6633286c31db2202a7fdc6bf0d7a2dca7fbc1530546179c7f2c6bf0d7a3f927e5cf0f0b150a8e0d48f7f1f6e02a40a9824d04fe002436086bf0d7a32b462480550b46336c79284fb1f963374671848b033614a405b87170e321c6c37086e50dd21d9439587b10e9a0a8c7fb820306020df41c382ad0c2a2dca7fbc2570d7a1afc2d18cdb1e4a3374245800f002607140af8443191605f40438bfd1fd703845c4c04501390a8e02a848b04fe02dc38c86e50f621c5c37087651eb60aa40098615089102a60d48f7f02a6093413f80090d7e1af40548f2509f60a8c6568ce318923374248807f1f96015427d8ce30d82066c5c480b71ee61c6c1c386e906fa1d3418082089f97036c6334b8989f6338c294819b00fe01545c480b7019e03645e5842b0de12e2612b807f00aa1c6438d86e50dd21cac3d8874d04120814180800f00263d9c0af844302fa119c04380a317f92256363823704dd0a8e0d480a909f63dfc0a9824d04fe002415186230bce229c62388951995229e03e805503923fa4128874b103e1d5a44ac1530012093405481a90546188c2f3848b00fa09fc36386bf0d7a066c294889513a209bc11a8237114e02dc38d86e9196e1d347f448a781b22f4a311c07d035213ec35e86bf1e4a3dfc62b8cc51ab6066c0e4849117123d6a151c07d09f61af435f8f251efe09fc12b825904b6229c15082a30c46315c6628d5b033601547f484911f053f0e7e5874c8c471afc35e848b0bce3f0c31180551fee2252311c48b0bce3f0c36286bf0d7a188c374874d1fd2311c6448529046a0e8456546238ffa188a7e1c07d182e329c665804500aa03840508fe908ce11fc3a58d450dca0e9c7e148a789f63dfc13f8feb0916179c31087fd0dd21d344538ccb116301547f448a78d7e1af445885c5114e3fec5b548b18d7e1af44588b6f1ff73fa47fbc529188d3fae03e86bd0d7e3c9413f8cc500aa3fa43a686e90e361af435f8f251efe315c13f84fb1ab612440cd80b71713036c63f40a9801219e433885b71fee02a4596c6bd1ffa09245cd40a99ff63fdc03e80091fd606a47bf8153049a09fc0548c4703923fa43a586e50eae09442f38fe118ad02a63638ff7200209bc0eb81f31ff601f405480091fd619c433c85b702a6093413f8fe10e422cb466281c91fd21d2c3728757049e1afc5b6823702b22f8c06c8f5a965b1b0435f86bd0bce2c2c5578b6b1712055c78889870792026c5965001801219c433c85b713c53fee7fb80091fd619c433c85b703523dfc0a9824d04fe3eac8008ffb00fa2fec5f88bf71fd2) (q (ReplayFast.packedGroup 6 0x1ffc38e4c3d987a307c0a38bb6987b05140a18bbe91b730f4641814117cd229e32486328d671a2426785150d651bee37d87c28f9f1b041c9837c8f7f20943e7477d8f7e1df2409c81510251ef638f80b68ecf3dfc626461f904a1ef217ac68f05e9093616982f4845b08b4126861f201a3dfc46d8cf11862014c63981910ece031c06481a71a66335c06d86bd00fa09e481a8d370c6618dc31c8599112a229c2468cbb0b66349a81ac491206d1d9e7bf88db186231cc0c8805319e21afc35e86c102f6009c66b8767206a34dc81b848509161194695503784f201f406d80b70e32342c40f8757045209440e48cbaa06b19c433d9015094a128c284476799e2335c13c807d01b61af40659035052a32ec45381c90b32094431787570c721d9a81ac299206708a46855031847e2f5a7abc21b1a15236e7bf86c511b63d5c1cf9022a05f08d413a4f578cfa19c43638323063a086c1378f5691b719f433886c71eae409c19188db0639409e1c3878d1e01408e35e86c12045403630f824d0d8a0e7c80650238f1a2a3a806cc43049a312c30f8c510d7a0e24570461f849a187c7dd8c4a91b7086c137461fa03619f43388f7f11b6069430f900d063d0936116824ca03b0e4c626424d849a406c33e86710d7a1b044f382bb06fa0e040d4823b1ecb089418f424d9e0219f4338824d18a23d5c15d878d0476409a7adc23b06353d5e35e89e68f1b1af43c6836315c11e3635e8a82849b08ec126466987161e343be424d9efe1af412682bb13cd093635e8ae10cfa19c418e8f010d7a342c1b18a82845b08b4780424383520c7a116c67d0ce21b04116901b048619a47bf88db034a3d9418f8381044a0932179c68f05e519a66268243845a406c35e861f1eb6402c0d28c43183631248118bbb028224ba116c22d203a3d5c628422da03a0c0433488db19ae090c116502b9a16086c1108c9704b233c2116c30111b6335c03e8f7f1862342c116825904ba33c4603823917ae40ac064818d034e34cc6398fbd09121234816c6231a5540ae06f8f7f18621afc35e86c102f6007c0138c7303223ef424280cd08ca0a44814cd2b091634da116cd0b192e08b4678901f180e096c66b48db8d82406c3b8c1a5070919a616c8301203a19a43be882f0ee21af43608c51174e406c1be8385189206a460d8c43189a3d6c19b83932046312c5dd825902820bcc46d501da03a40a46248f7f184a0c1c7dc8caca05340741b090288cd319a41b0901d06aa0b64814cc491eaf3dfc7ab5027844a0c6a80ed01d204e08d46265027988a0964625823b189940761b086bd203a0d8c57090270d8a08ec1cf50278d8a0e72812c22d073d40767bf83611ead3b1e76386c29eaf19f433886bd15060c7411483228cd319a433e86710d7a0d4c16c82d3150628ec19382ff1eae40047bf831c9eaf19f433886c118a2406c80e838103520c7c7ab82190011408e11c8233189609646224f7f83463dfa80fc6bf0d82407a810c6bf0d8200bc603901f81de06240bc501d8d7a3134196833713ed406e14b828f015109360d286c5049a0a5c30f83a09ecb069436286c1053602a414b861f1ec9406635e829709323fda807cc490bce315a77ccef917753fe6075852a9f773fe414d86c50d823eec7fc900f053602a414b867d0ce21b14360831f03523d9280bc4a30b5218da80ac6bd1fed404e24c80cca02309e413d8caca01f0a6c806c0a90d8a0e847abc6c106fa08547ab459f891a12242cf500b8d8206a4189838492a303744a8500181de3e4a7fec0bb1ed93fe67f282970d7a187c0648ff78c6e1714319461f8d82187a7d2c05b03523e927f2c29b01513e96189813c975f2ebc60d818f183d22a605b8fa50ead1ed645487b517f93f7e0a080629f8f1afc35e8cdd1e4a336a605c6bf0d7a11843118467178700bc0454ad9901a1d32454c25f04b6322a3fec73d0dd3203438146e580fa32b22d0c6bf0d7a122c247859f998a3c94661452b80a63fda054c5a10012167c6628153049a02a47ef8cad00fa1af435f8f251986123c611827f0a5631922d0c0a900123f7c11a85a08dc320bc3be461f87020cb41c245a180aa16842cf80a902a6093413f86bf0d7a08fc30f8f25187232845f181c501b200c437286e90552185410287490dc21bfc3fe46e980aa1da437487030ffb018c3aac14118fd1b9612c8cdc8c3f08fc2cf8153049a09fc30f8ca1193e1d5424785a31786327c02a86bf1fc23bac5fc8c9b1ff1187e0a9824d0b3e015413f8009038a187c5f182a30e42352c06c82051f92188620d8d588c3f07140a9824d0152167c31080090b421afc35e86e50b46124c311846500f2097c013861f1f26166a372c24d0eaa071402a815304fe08143a486e10dfe1b945ef803100c605146a7475581b203547f08bb28dcb054c24787490dc21c2c12686bf0d7a1d547f084931dd62ecc2308bdb00f2097c01b86e48eab1d24370870b00623f2420c86bf0d7a3f842498eeb1816118403c825f0dcb119c046462180aa09fc35f8c3918422edc61b81c501b2123c2d182051f9210647758c348b430024338824d0b3e1b04372837d0cfa02a418f85a1184a337402986c106fa0c040a9827f0d7e1af433c86711e4a16dc3aa80cb08ca32b466d8027091e168c7c98ad9115208247e3874d0dd21c6c3fe80b7054a) (ReplayFast.packedGroup 6 0xa2c7ef8ce8848b0dac633814101ae3d62095c36b034a063402886bf0d8232ac095814118de31cc8388283005e03bc05b81790e2e05f440e870b0112096c68f412b9956072c1b581a5031a01441228003204204ac1418fcc848b32ac0e5836b031a014435f86c1048a05e4074872e9957018406b8fe701a232ac635424580c2091483781a5048a413c0c6906380a22502827c28304f233c2122c1a7034a3dfc0c680c9018e014433886bd0cf609146558f59016e0a0c1428d371fbf18dc2d985089eb301447ac4cab82a208b406480c70d7a035c5fb8fe1195631fa122c17d02a208b40c6805101a23f7c12289409fbf03440e5836b031a0144044870f101a1c94097422183960dac0d381a5031a01446998c8519c6035c03e82831fbe02dc38b871b103a203439c872520c60e2468d82211a053f7e0d38ce300fa0dac64281410192031c35f86bd0d823f7c6ad8f2508ca354c01383af091e05e46a28d6502fa00cc20c8fe10c66305c324904904b6340a0e5c36b0c32069c0d2818d0192031c06080510d7e1af418081cb199634cc64280d70282338c68d807d0506086c65380311f7a018c37f881d0f3e3f7c6ad8f2508ca354c01483a3075e085c6a28599083210027efc0c9018e1af4243848b1aa635947d8c5b30c6d072e30c81cb194332b430c8ca10b3e0dac6328141034a32ec827818d00a201f41418940994300bc80f8bfa8b3f1afc35e859e8397072c64dc49120c23daa0e5c36b034a01440e5879f103a1bfc64d803119423ec46394ca1993600c40e5879f103a1bfc1b580511942319c7d8c0d71fbd3e661458ce89943072c3d1880d0e360634028806100fa0a0c65080b701ae3f9c68fc22118d532ae2f388a7190d326e0e587a3101a1c6c0d2818d00a2347c10d8cab192e318403e82831935347e0e587a3101a1c6c0d2818d19a6087c03e8c97194301441418c6f1937035c05b4c3587120ab20e5c1cb186a087c064805100c21afc35e8ca11e4a119464f83a3075e326c1fe4cab99a6086c6454c3580a2069418081cb195630d47dc4cab8192031c06086bf0d7a34ac79284651a4e00a41d18fb1042d30d603e836b031a0a0c7de822918dd072e1b58151045a06940c6807f0396179c66b8c670516334c10d8fbd1915072e1808051186a072c2cc8f99195616cc64f821b1a2132ae655821b1a3d072e06480c701821af410b8637039632aa61ac07f06d606940c680c9018e1af4833863700fe01442cc8f990b66349c63d8c3519b5419e69b8c8719d230d61418fbc86d718640a8822d034e06947bf818d00a2308c60f8c31187e035c8338c2500fa0a0c05b871b101a1e8c1b58301186a30e42f39061188130d606480c70182014435f86bd1e4a119461b802907460ebc10b8c350b3241a620c83fe86d73dfc0d38c3f20ce06946188619184630941418c1f01ae0634028807d016e1c743ff878906d60e2461682211851418606480c70d7a1c4e2d586368c33069c0d28f7f031a01448308619183e30c461f80d7050e419c83480b70e3620343a68f791849186603086190e2641be06b8fe718d51c4e83081a7031a032402886bf0d8241bc14387290282321480f80ef17ee05e403c817d1fae1d443ed87129faf3de4633472980a21ca43ed87510406003c002872e8c3341840d3818d00a241bc14390730c3232140a087290fb61d447bc8ce28e53014438387291fad41ce06b80d120e3407c5fb4619a0de0a1c830818d0192031c02886bd0c321ffc38e874f040608240068599016e18dc832c4911ed51866837828720c23dfc0d2867d0ce208041918151045a063406480c700a21af4832886920e20afc3198a85190e185430c8fc39f860822838c6c1148e26841248c66a0df41840d2818d00a2408463980d70282018c37f881d0e4604ba836c6bf14d541ae63f8f2518f54196393818d00a205040975063831a014435f86c1028204ac0de80e920c941868318151045a06947bf80510d8a307c61880d7050e41ac1cf9061071221ec7bf8c1f034a30c41c481a7187e419c0c686c11ee630941248a92a0d73dfc0d38c3f20ce06946188287183e035c0a8822d031a032406380510d7e1af43609069016e1c5c40e870b203e2fbc01780ef02f205f4045846708c230e461285e7114e31027accf590e2d41a603e8c24a0cf1afc35e8489091a30e47928c36a0c706940288307204231cc06b814100c61bfc380881d103e1c5c38690630502335a832c17d02f1418e0d28c7301ae069c699818d0192014435f86c1203e03bc603817900f205f405b8489091a302c695506199e20c1c61447718d820a3c3b8505f81d6065c03e834d060e0574822905d9f9e1cb282dd027151d416662e834d19d11e6e406879aa0af03b47d247a98f161ea282ac6bd090a168466690538522229a802d005016d414638c80b6a09f035c632504d999e0d346784f818d823e02601c17d02fe2e24601504b8ffa06f246dcc3d11b5412602880d101120194823c6e90e1d4116075812aa0871b040d29041851e0e0281fc07d049d40f680680b68e271c7c38980b7091212346058c7e8eff20943bf503b80a2035c0c881bd025640e67e7873ca06f03bc7af4b8981be099c5c4479190261e423aec41918a51bbe3ae80150fb61bba358c6b110471b0c4088825104540d633d84fea01b)))) (q (q (ReplayFast.packedGroup 6 0x1cbe3978289051632ea397cccd050e34da000c72f048a06a40008c03199a321c69b8d6519d204ac62e807b031a01447b580b70e32207c3ab872b019202ec35f86bd069a072412782571ede05740b080030a52357423084672012347e7f08c1898071cbc12281a9000204ac35f86bd1806332c6998c5b19c60d3468f848b091e3f746ad4d1f99c607240958c5b00f6063406480510d7e1af405b87190e36207c40687570f4609542f38d5b1e4a11946a983a3075e168c8348d4499430e245664c0389221cbc095818d0192014435f86bd180608b47db8c49201e02dc2f38f2508ca1c6c2cd8c5507460ebc4068c530f4641a2601c4910e5e0634028807b016e1c6c40687a31806328438e87ff0fb2347c2948cdc9a3f06342a34ca18192014435f86bd086e11941d183af19b232b46508fc698071244397818d00a201ec05b871d0ffe1e2438d880d0e9a1e8c38b881d0e1609140d480c90d7e1af46018f2508c2119423383a3075e3f8468f8f851f06303c0bf8c0a9f0b01ec65f8bfb006605fc0454f8380a23d662d18fe89a3f01446328c7b18ee32862d190689807063435f86bd180634ac2948c938bce2dca601c6bf0d7a1b041a68aa706da2ad429485270bca33145d6830986120c0c76c46e58d7e1af436086e518e51cbe12281a9000204ac35f86bd0d82035c0688c4318e632146438bf71fc2319c372cc7f069a179c2948aa4848b0004122461b9f06081230cc6bd114d000600081ab035a30c460f8619185a0e2411d8c288c3300040d58c230c3604ac60d807b035a30c41438c1f01ae063406480c700a21afc35e8619040a166431b8c410b4630dc7928c39091602dc38c881f0eae30941a685e704a9186e0e48c248c3306ac000812b1836308c0d68c31050e06343a6880d0f0e30941a683688b3f1afc35e848b091e41aa103c6130151000600082070b3e06b46394207840e00040958c43060e0a1c075818d00a204c439387ff0e9e3f5a2cfc129048b19c433d8502840f000463241cb8d7e1b048368363154d06f635f8acc8003072c1228001037a081c18087cf196d081e0de81cb048a00040d68ccb0b3e1b940958c470282035c0c680c9018e014435e90450e4e1ffc38e80b7195a0a144538ccc837b09140d680c9018e1af40548637025219c433d85a90a1100060a080d700a2000439e880d0e061c940318141031a0144001812c8003081c0a080d7031a01440de817d0c321c8c393881d0ffe1bfc3b2871d0e9e018c0168001000a00bc019872f031a032405d80c70d7a09ec15382ad016e081412b86390c3602743198c188e5f02ec5ff8ca119e918660c680d70282070c0d6812b00a2186462d855b18b118660c680eb0259081e1038301035a050406b812b031a01443e78c4d1a3603ac30c8c931eb20daa30cc12b189a01ec0a080d7031a03240288c0319a606f47ce82810e7e02dc3ff8489091a1c446058d1486d701441b542458396050406b812b031a0144122861904421cbc6288cf101d6411481d872302fa05fc40e8bc3180e1bfc0328b890062325a397c18d048a18640a080d7050e1ca230cc2450256072c0a0818d00a2311c65d90450e4a20343c38cad05060d9e1a68366848b04ac0e58141031a01441228c47197601ec075872f17f618640be8ffd04ae32b4141834d1a3e2e2464481c7049e3e543ac4d1f8256311c65d8cad069a1b141cf86c1152518660958c470282063402886188e5f04ac6238141031a01440bf861986ca0d34656436581d601ec1b242458256050406b818d00a20c1c62880eb048a05f439781bc848b0c1c68f41cb8d820e1c0e5830106fa091418386191a3f2f0c0958c5101d6050406b818d00a2347c0328f598dfe2074391812c9a3f02ec016802f0066301c6508d22978710545e18d23083a34c25e1c12b18a203ac03d814101ae063406480bb00a204b4391881d0e161ce468f81bf0ab2130c233847f1786301a68fc0bb02fe301c655c043194311fc04f461982561b04180837d060e3144075814101ae0634028817d0c3206fc397cf950e791866095818b0d820c041be830718a203ac0a0818d00a204b4391881d0dfe186469884150ab2032405d841d098611fc69146198282035c028806a848b0e1c36081cb06020df40a0812b031a01446238cbb00f603ac1b1824502fa0d960ae8f950e5909160958c4701761b044b0817f036e2fec5548043013e332423f84b1197e107454c41cb8282035c095818d00a2072c1038c4700f641143918727103a1ffc37f871d048a02dc1b28c8906d700c4031436581ae0144031802f17f62e248088cb0848b167c66581ad19760e2482a8cb08443050406b827b0e51072e0e5820780a205040c68221208a1c8c40e86ff0e4e1ffc3a7814101ae063406480c700a21af4394806305020a2400282070b3218dc67442218282035c095818d0e520a0462441cb8256062c0be814101ae04a40c68051188e01ec07590450e4e1c943ff880d0e3a1cb40ae815f03963f8466241cb80f6063433e86710a52332c0d683231976409c1b2843f016d04ae0d3861902563284665412b834e3dfc11081cb193604aa0e5c6bf0ce21af433d807d00fe3e1466e412b83960dac0d381a51efe0634028812b19ae319c06b81410e5e02dc38d8245101a000c7ed472f8192031c33886bd0cf6) (ReplayFast.packedGroup 6 0x1c6c38e881f101a1ffc3ab87250e9a1e2460886ee90df035c63f424b99ba1b041a6886f019a039c12540af892a02ba65fd01b1a55304618b8fdb0e4231fa377c28500021b046628c111a560e1418086ee982333140e48285175a066c03d834d04aa0db42f283088ddf01447bc40ad80f6000402886bf0d7a02b43778c111e4a127c2328d5319c60ebc6a2803308323f8460b80d102b609dc14882951a06332c12d81c9049e019c374875882b7127c35f86bd08ca008c0ad863298231bbc056807b1ab61c3413b8291052a0a5c6818ccb1a66338c06c81c90332304421f8f009823126402886bd1572186a5f8c3931a351bbe03d86bf0d7a066c294870d019609dc1488295052e1bbc66b8fbf1a5633c4230847308ca03641d18bf1157316643c3c6470c5d1bbe3868295052209dc0658529033602b403d86bf0d7a2ae479284611fc211cc23283a30dde304432380510d7a18bc2cc8bf119861e1c67c4bf180a212347fa8bf0982303640688bfe97e301443d1874d07fe10647f48cbe8ddf14a40cd807b00a21b947e38cd901a200bc24686ee95730a5414882770196014466e8cfb198a191c3c3c1c90d7a1b043178599040a1d344068ab90eb21e1c12782a106d11bbe20c8f9885971afc35e84650046056a125ccfb19ba0d8436286c70d82038463f839f182209c40c6c25b1345056e35f86bd17e21182056c15702b6063405682cb052e092c69942cb987e0004360824b1a660e141c08301070e2fe464240ad82ae056403d8051015a0b2c13b8291052e1bbc66b824519e20344017825b200a02227abc02301991c3624c901485970b2c24f9014859702b4294818d02b6055c00086c11fb634ac14b838507020c041c38bf918fd06360c6824b1a660a5c8058d1a84970d34671418d8d82016c056824b1f7e0a5c0008381201614a435e818d093e033431982cb1ef9092e056852902b6055c0ac807b00a21afc35e848d1eae126480c86ef1a560344017846108ca119c1d1808b0e1e1c34406881f0dce1c6400a824b016d0636695829703193d5e02d80010d7e1af424c8cdd19ae118414b863317e312e4066418da0163452056c34d015a3ee2095c5990c3502b61a6848d0a5201ec02886bf0d7a126466e8c670dca118406b802f08ce402413b827d015a18ca000c6bd018e0324095818d01b203440008c4b17e23f844538f569edf1af431989490c9233e2630cfe1182d1bbe6998c070a523e0a372cce317fa14a421dcfe119b902b63248cce8003063406c80d7000231ac0568fa918dd02b60c680d701a22fdc7f08c7f18ce3dbc64385e70d7e1af43608c73015a0d341d38aa518ee10ec23f8a9a815b063406b80d117ee3f8463f800118ce3dbc64385e701b231ac056812b1f6e31cc372834d190a06ac60f80eb0dde086463046ef80a200c40e386ef04a93fe61a681629fbf31ec1b2817f0c453f761a686bd0d82179c55a4fdb987e14a461c4fd99882122c61c4fcd9f8e122c6744fb1992e3ec27dfc6bf0d7a349c6998f250a5234aa7dccfc70a52338a7d8ccd7050a34da7ccc0b70e2e207437f80669f2b119c2304f7780a20504096418d800208940c64f578256326e116900f18b911262f38448992f0a0c7cc4c458a820fe4338867b0a112f0e7d48d1a92bb05fc4ae49498d7a3ec22cfc283069a00440098163088209520c6c18d000208a4676418d800241840c642a9869a2a4a0c6c2a9190e01440958001055200247c28c731f6e063406486bf0d7a252463385e70b3e02dc38d880d0f462f0c62b8f2508ca31543aec3a3075e1d741fe4bc3869a0aa400086c70d8231bc10d8c6104de09644d64949845a25246334ae59ff230924a4c34d1e01185e7928d5a8553000406480c70d7a0aa431980090c2e0e2481946178552000406486bd018e18cc00486c5073e25245728f8502563edc0c680510d7e1b1c3608bc30c2e3174674905913462a3454782711ee610fc7f08d5c8c2f04ac7db818d00a2185a5e1c12b1f6e06340288d370c2f3dcc35e861715c12b961508f7705421b04549800104923ee24a4c6c50002032435e80c7055218cc004839f12922f0c5724bf9828240ea5e1c3892056335a4a4c00101921af406382a90c6600247c286c5073e04ac3638ae507122f0c628808102fe062c1388948978703241c48d371786122c247902c978704ac7db818d00a22252154c0010d8a1b1c64d8f6f00120e7c7c282a9043e09ba390c14120890d963908d55090e3572154c2a90282051c1b28ce1188a09647ab43659a6606ac61842a98c7204ac0008fb705523e541b281ab010200bc0c58bf904b631146288c31178605fc8244c45871226c25fcc12b0102062c6248cd70e0705fc1c489688553014401880630e0620343b482a9186a096466b4365800204ac0c680bb00a23e540d58fcd1842325c6228bf91f7e322c1a683649f9b087c0004f9d8e2e02da7abc0011eae06ac7cacca70436346a7c1cfe11a553d5e0a08c21043630b24d1c389069a268a64dc001193618e409580011f6e06340288f6f00123e1405b8f830e2e20743b28c351ead3e16827827d19ad3e0e05b88950e2e20743b28c3519ae096464b4f6fa0c200027b5c6bf0d7a12242468fd8980716a467c400181921af40638ff70001091635f86bd091212346958f251a4d000612281a90002)) (q (ReplayFast.packedGroup 6 0x94e05680010cfa19c435e86c106c2094c06780d701b203446358c67069a269424b886d0c4631fc63d8c6509f617941918c1f190e2a6e1838a978bce29124d2c25301ae03445fb80d918d6319c1a680cf00020a2c4368fe1087121b602e828d019910e61fc86790ce21af436085e50b6e31fc6438c650bce21ba145c4970159094e145834d04a610e443686bf0d7a02b424e8f2502a21b1c36089a50bca33e4311808104b609c463d818b02fe24e24d2c6bd0d7e127479281510d82188c0408fdf03162582436c439015a094c145834d091e21b44aec6bf0d7a127423283af0002155c230834d06c21b1436386c10bca3f8425a84b104e20e7c4ae83ab152e26941508a8892bb05440c586c119ea2ffc635841912b921b635f86bd015a127423283af0002155c23081510d82352423b8d1f083212c4643818b12b910e635f80ad0002094c24e86bd08ca0ebc1d1846108ce3c941458283033201ec02880b70e2e1c6c40e880d0e161e8c39284391a7600cc4368cc3129233e4311825b01192526146836c90db094c35f86bd015a127423283af1e4a0e8c145828300f6066402880b70e2e207438d880d0f4610e469d80330e32207c371870b039200540aa8c0a887301441fe83ab883610646a0425385160664056800100a21afc1d584850aae156437982531a96017c27d8c391ab203ac0a2812d0e46207439c843918fe070c1c48cfb051a3e62386c295129110e661c82830e523312129c0ad05160eac37986bf000212142ab8559069a0a0c0cc807b00c21af4360848b087210fc54d886d153a1c341b28d3709f61c8c39384b5096e20743ff8c8711b62acc06687390eb60a340e182530542341a386c2950e192a7635e86c1090a0d8433e8671153a17941b28bad199a13ec183832314892a761b0867d0ce21b1435e86c1153a13ec1919027073e2a3a54ec3610d8a1af43608cf918f60e7c3aac389151d1c3635e84b50c651bce35f8001090a155c2ac819900a20fe424383650c421c3463f8d590522051c67d838900d61ff40e143ab85160a0c0cc80ad00f6014405b871b101a1c941d586f31fba352c27d8c3901d61d5409646f387560a2c141807b0332014405b871b101a1c9405686f31a6e3b746618a9d0496352c27d8c389dbb1af47ab4d3780a22eb4075812d028a358a54ec6bf015a0004379855705160a0c03d819900a202dc38d880d0e4a1c6440f8757069a1af43608cc30392095421e824b175a325c31784b51539325e028812a975b355427d8c408497066403d824a8de712842528d5487570a2c141807b0332014405b871b101a1e8c05685410de63f745d6862107fa0eac76e4c11800e019a379c0ad0d7a1bcc6088d5d094a3d5a608c28b050601ec0cc8051016e1c6c40687a30e32207c3ab872b0b3e34dc14a8c108de7325c145828300f6066402880b70e32207c3ab834d1f06331467d81c90de6093a7c1c28b050601ec0cc8051016e1c6c40687a30e32207c3ab872b06c202b435e859f092e258c14c8ab9080934de145828300f6066402880b70e3620343d18719103e1d5c39580ad0b3e258a64bc0ad0d7a325c6ae84a520a5325e145828300f6066402880b70e3620343d18719103e1d5c39580ad0b3e258c1488c119efa0ff24b1c0510d7a125c1fe84050836166431b8d6285170664056807b0516304435f86bd093a11941d780010aae118421b836102a21b147e38cd9091e10646748fe102b612c45fe818b0522319c1cf817f199e0e244b14c118d7e000424e86bd08ca0e8c21b80511f8e30443d1880d0e3602dc13b815b192d0a2e0568d371f060a2c2478fcc85173e0c1458199015a01ec02880b70e3620343d1872519ba3ea466d84fb184a03ac096814519c13ea61d48c1180a23042661c051198613ec61180eb025a05146644f9989423e5607380cc9f0702b469b8ce89efb106c6b14d378d7a129469b8f57852a1c4a69bc19917e2351469b8d5309f632b46708c251e030514394c3070e51354e66d848719b9351613e8287196134de0cc807b00a202dc38d880d0f46318466d8cbf833201ec27d8cad04963092630c05119ba0ea4608d00307f92fc625285e58d7a414a125c0eb060e14aa056c6bf0d7a02b412585e51e4a354c6088bf1016234cc3778bc39aca2f0c142848f00f601440e485a30c3502c65f8807b033202c25f8c0d118c102c66b282850d7a1afc7928d53091e014405b8717103a1c2c0588d031fc2124c2938c1681631af435f8f2517e235946a9848f050a014405b871b101a1e8c1128d651aa6123c02880b1199530461258ce297e31af435f8f251aa610647758d4490df168c55745e58496356c2f2886f1a652f0e6658bc3001121be056824b01520004360828f17e20e02377c18f19091796056824b1aca3f74671452784b63e54184436d8d7e1af424980e71eae11921b4c1531a6d092e33886bd0d7e092c7929034861300bc046424b8a52092c65f852919ba092c13b80ad20ca066c03d8051069a0c241468cfb01b202dc38e87ff0f120da2184c0ad0a52357466e824b04ee41940cd807b00a20c2443780b6861314a466286bd0d820d3455a85e5175a149c0cd871d0ffe1e24184836c86d30da41c48c7e849702b42948d5d0a4e41940cd807b000201443608cdd050a02bc1258d2b070a0c0443780b70e32) (q (ReplayFast.packedGroup 6 0x12646a48cd7033202dc1568719082a106440f8cd90e561ec43238eeb040e18cc66e80bd0886119c2624547815e151c05490190a8f02bc05686bf0d82151a2d0c6bf0d7a3d8a156c07b00a202dc38d880d0e9a1c6440f872b0e2e20743b286ff015a1af46568cd70c46019c2cc8003000a18bc0b182030c720d8c1564547a09a2a9a1b2c52b19e1054e8088281196102c603386ff103a1e7c1fe40af800202bc02e828d016212147ca40b1815e0a340008bc3015e0a3402e80010d8202c42a3838506020c5c0a980011f29054e03d805102a60d9414280b70e36203439284950e41151e05880af051a017405680011f2a054c29584951a4d14ae35f86c110d90d9624c84951aa9054e24a8cda816302bc146807b00021b041fc80b106c20e1418083650bca054c2a380eb175a0a142954365816202bc000828d0d820e1418b8365188a125c54a4547816202bc000828d0d820e1418b80ad00f60144612836d050a30e405b8ab3153a1c621b2c3f90ce219ec37740b1815e0a34056807b000201442a386191f6202dc38c871b103e20343d887a3181e0d945c480b11292168431083a91566258a1b2c07b00a202bc14685470c323ec41b2454780f601442a384991f6202dc61e84971a6530f638c881f0f62126424b80b08a8f12647d88546981f335c1b4836d156634aa5e1c1991a3d2e2638d880d0f461c6440f872b015e02b403d800100a225241fe85a100223fe2058c0ad00f6359467180b11566356a390cc370e4231ea559c3a908912a565e18ce28ddf129428445a18e3620343d18c608a8f01ec0288365816e1c743ff87d90a8d0b2e0cc819b1a6502be000867d0ce21b04057828f07020e141c9831f059612142f2828f02a64194245836d06ca13ec6ad42cb859602bc360828f00022aca165c5a1092e0b2a2d0c0af0d820a3c00083810726168424a8d108c2f000414786c107020e4c63745a1893202bc0a986c1051e00041c08393196e0004057828f0d820e14180807b00a20a242d18fc3016d0b2e0cd86ee84a70a047bc40af815e02b435f86bd04a617941b485a11a4e3c941658d2a8b430da46a58cba84a702bc65d80ad0d7e19e433884950932349c2db8d5d06d102be05680010d7e19f433886bd033202bc24282530aae17942ac8617134a3c9427d83231fb2072c54a85a1060e29aa54ac0611a6e358c3918c3d190e20747ab49a58d7e12140008557015a054435e836508c23f8477584b1031634ec7ef8d4f083a25aa30bc6bf090a00042ab80ad02a21af436083f9091e0d942308eeb09620eac82c8a9484a71afc35e825320ca3594247848b0c2e0952129c4850bc902be0cc807b00a202bc24b85e50e5e02dc38d880d0f461c9412989a5198602bc24b819900f6014400080ad0bca1cbc05b871b101a1e8c3928253134a1c5c40e87390dfe1afc2ab855900c219f4338824b171213ec1918c1f11b6072c0e14b8998f6353c0a381bf06d605f40bf8c9f1712303a129c0511a6e3df412940af833201ec02880af0bca1cbc05b871d0ffe1f6405686bf0d8221b467181990a8f02b42a34d5d8b462db26a5c6bf0cf219c41fc85a30b6e2db2649c7a1153b207c3d8486d869a2a9a311c051016e1c5c40e86ff00ce001430d4439858a0332165cc9319ad0a8e023809e851702b412ac6bf0d822a9c1a68cda84a70fe41fe840307460ea460582a31ab9081e0cc80ad00f600441d48163069a3372056c0010d8202b41298207019e035c06c8c7318d60a3c1c08393092e2a72103c6bd0516081c12a82cb05261c4c00442cb84aa081c165828b04a61afc35e8d2719e23c943868f85205210e212ac20700020a2c073886c840f09543118d4b040d3d5e39c81c29a97188c000828b0d820a3c559462384aa184c16582530d7e1af469386231e4a40a212ac28b04a60da42f2825518230da449dc29700023eba12ac0ad04a60a2c35f80010aae1794165855900f6018435e8cbb1a4e33c46988c731e4a13ec8088c3d031e34ac6188cd7087210fc07581c91eee1c8c393881d0ffe1ce43ad81bf02ae0952311c72f08730b2c056825300f6014469384fb186234c40758197028a3e7a165c28b04a601ec028843905963b741b48009091e33c46988c7304fe106c0c78147016e1c5c38d881d101a1bfc3d18065000e0ff2165c4390516094c03d805105960da424789a50c461e8c406871b016e063c0548c728597000414582530d7a352460884871276106c3108d31052e0b2c319493b851610e46a48c11090e02b435f80010aae094c0a886c70d7a405414b8cf11a56335c7f08461180e09c40c58c73096205fc12d893a9a931af413b8ff698230a2c12986bd1822106c6988d41852e3fda608c28b00f601446a080b70e2e1c6c40e880d0dfe1e8c60883fc9a83094c0c79015052e31ca21cc2250871347e0a886c1031e2ebc6398cc9862e0e125d6c6710d8219ec66b8385062e141221cc28b04a601ec00080510bca0da42478bad134a1e8c406871b016e063c21c8c7f18e60a3c1b6443984a60a2c2f28369091e01ec0008bad00a226943d1880d0e3602dc0ac818f086e10e463349a5891e0fe402889a507460ea460582a30c42100a605c6bf0d7a11925d6c6c104ee1cbc559c3810726039c54ecf6901992696247805107fa101420d85a31991188e13f82891961) (ReplayFast.packedGroup 6 0x2eba055c0ab001a02a400680ab127502b62928001001a054c29280b1015600340568c47189609ec22380a88163149400680b10002054e3608293070a0c440568c4c8163003433e86710162054c7bf815b06cb410c3b88393063d054e06b80ad188502c600680010d7e19f433886c1016209dc1c08385070e0c041b28f7f1f0e05ec18f817d01d20e4c0a9854686cb1b04006800104ee0e040568c4704f6407462540b18a4a02ac0068361015a315c62380b109163042058c0ad18ae01fc006800100a21b0405b871b06ca312440682970e9a16741c240ab801a02b4000867d0ce21b041478381070a0e4c3b3831e801b02b4006852518a101ae2528edc801b0db405686bf0d7a01ac792800d0a4e02ac058819306fe3dfc62140b18d7a1afc79280ad000219c4360867b0162168462a40b18d7a1afc79280010ce21b0433d83ab0b3602b402880b0875702b40288f7f0163312c7db8c5d01b2123c05b871b101a1e8c249875d181502ae24f8edc801b1af435f806b1e4a02b4028800d015602cc057849d18160dfc1d183af1efe314c62a83ab006602c2006c6bd0d7e01ac79280ad00021b04006825518a900361b6806b0d7a1afc79280010ce21b0433d800d0b433dfc2cdc17b004e119424e8508801b35142238437015a014462e8c4b188e166c24780d90926302c1d78c530832188c7e4800d0409111e35e86bf1e4a02b40008051093e302c01383af1ebe314c6258c55188e3124019841901b2019c37f881d0e921862035c06b088d0c5618a8c40860733ec66785e71a0d01ae24c8edd06da126403583030a4b000481b43039a8a02b46258c5718aa311c06c830309f6306c62c819d1e010c0e0568c49039208b42f4807f189603645d380510d7e1af436080af18b63dac30d80b7192e1c6c317880d0c721d3444a8f7904921a7c1818aa70a4a3b62035c3f900d63dfc1bf406b815a315c1d4848706da02b462580d918b202b4028841b07fa1e7c40e86ff00d6051c6214527a09e3e146674449892611921b6c16100021124146903706d9112629380ad00021afc35e86c10b421124792846518aa009c0bd45a182c21cbc29380ad0002014435f86bd0b4210dc232802707463d7c62e8c470b36123c20287a70fb61d4405680511fd231222d0c3f902c219c433d83651efe14122a3cc2517f2319a1b6c0ad045a000462e836d201d149e065800106da11260b0844780021afc360825506cb02b464d43158bce309215bc28719590956077817a848b3e9c37f416189321792057c19d034230fc7bf8c5a815b02bc06b80d918d602b405780d70c2d02b605780d9015a09141b28225048a000405680af01b203440b080d7019e1afc35e8255180e0da47f08d2b0bce225c1568495019a0abc15b82b513a22dbc565838f0f2a1e5c4048ec4855b32ec1b486bf0cf219c435e85b71a4e168c5b5428b90121e5c3ca839084ab02b42958245815e03646678cd7044a02bc656816119d2000405680cf0cfa19c41228d4b04aa017c06682b51eb606f2122c0ad02c21afc33c8671092a16dc6ae828a82c312642f280af02b703647f140af815e056c054816102b61af42428d4082b702b435f86c10dde21b40ad41cb87122a320adc16102b6419435f86bd20520da46998f25091e26920adc6210dde058405980b500a201840ad81cb048a32ec6998d2718e613ec61888db01d63ddc3918727103a1ffc37f874f00c63fa401985990e41072e15686ee82b7056c3778161090a02b40a880010d7e1af4243848d039634cc695855718e63f8477584610962062c60383ab02fe25aa0e5c161091a121c05780ad069a072c4ae86f283971afc36386c11ab63f841388c1704b6269a0adc161090a02bc00081cb052a3dbc0ad848719f5072e0578cf10dde0584056867d0ce21b1418a8cf90b42122468184fb073e0c8c0dec1cb03790c560b080af090e123467d895d1a0509461c481bc840f0cc418d4161815e05840548161015e24ea0b0c547015e02b403d80510d7e1af41038f85016e1c6440f872b0eae1ec43898161062a14ac1b48d271e4a34ac2f38449088e0044009846702be09440be825704b6301c051c0e101450c560b08713040e01ec0288547015e3e1405b8719103e1ec438b881d0e1602b435f86bd062a0da45598d2b1fc2124c2938c06862b0ab40b0ccd302c2335c1038547015e3e1405686c5062a072c1cf81bc862b01ec180831515c91c4e0b08621852a1af424c871282c3081c056807b00a21afc35e81610e5e02dc38c871b103e20343d8874d0c421bbc1568d2719760da47928d2b1fd211242cc83a70e433bcc69146ef99ae151c05780ad0d7e1b141cf8ca118cd1886103807b00a2058439780b70e3620343a686210dde0d3465d8f5906d11bbe05686bf0d822a9a310ccad015a0584338867907f216dc35f8d5d19d1058610380af00f61af424c8161209e0ab465d81c9192e1e1a156c0ad0a55058666b820702c212642a3827d1f8e32b415684150c8e01ec02880b70e32207c3d88499015a1af4319862f017a325c26280131f1d081e0cc818f18e5058610380af209e151c056807b00a202dc38c881f0e561d5c3108cbb069a058c0b0800f02fa093c12b825b04b22fec7f58c888c431c6c406874d0932014435e861995723fa2103c547015a01ec02886bf0d7a))))) (q (q (q (ReplayFast.packedGroup 6 0x3411e80b082b3014c02a8c2281630544116800117c601ae0b08bed0bce2f2a006c001001a01ac5dd8227189901ae0359033001901ae36280b1073e1b040358cfb18fe33741c482a8829b0524282413181b6034c5ff406b801a02c4362839f045600045e781cb00d60532058c00d000205640068001026202c40068223031906662058504831b00045f68fdd179502c6006828d0d7a02c425288a68163003400080b102b3088c5eb413184462f8a058c00d044602c2095c4a30e1900360068c4d000208fc5dd40af80823bb2006c00d1a16003e0009030801b04ac0078d450cfa19c4362839f026200346628cfb18fe01541c480db031a356c0d5832318720c1c525400d8262003c095800d035619f433883230d8a0e7c6a286bd0d8205640cc8c6518ce321c60f8307015d06660de819900f60e2406d9023087e0c5402980b70e3a1ffc3c481b50bce092c65641b583323334674830706cd056635e86c10606413482d4131801e0564098418d98fe066403d86bf0d82419405b8acd15261c5c0ab881d0e7207042ad8d5882c70154102415d8a8a02dc80687d882b31b14007839f02560a640ae800d029a01640ac80dd1f350566007812b0d8a0e7c0ae86c70d8209c40c5818d02b20034362800f073e351435f84970aae15640b1418d98ce1c0c5fe414d80021af43608bed17962efc2f3834d0ea9003600786c5073e072c006814c82bb1af43608303209a2ad2095c12b01921af40638ff682b331940c68bfa829b0574665412b801e04ac098ccdd069a33ec36286c1073e31fc1c48a92825712640078d45033201ec00086bf0d8a1af4360839f02562f1c6568cb118ca0164072834d0712036c4358a8f151a10f421f8529151602dc66587170aae20742ac84b10e7207040e1817f027e2fec021807682571b14007839f093235140cc807b0d7e1b1c3608055001a155c2ac816301c205641a681c9029a06d4098812b1906093c0dc8251053e31bc4d6823304dd094624c86bd0d822a3c21e8a8b08fe12d42588c770c5e2a2420b85a918f5093e33e86710d7a1b04243843f050631ea0dcc055033201ec05b824b0e321c6c60f881f101a13ec39587570f46093c63d412b80aa126435e86c10712036c547843d087e2a2c25a812b0c5d06d600086bf0d7a1b045df8be71fce0e245478a8d087a10fc545824b08fe12c45db8bdb151213ec20b8bde829b003c02a800d1a8a1b141cf84990d7e155c2ac816302b20d3407080010d8e2f3c6358cff00b200ec09882ad04a20adc0dc81b519da417c614814d00ee08cc258826f01410ade24c86bd0d822a3c21e8a8b08fe12d42588cf50c5e2a2420b8c02855b19f433886bd0d82121c21f8cf905072a3c27d8323204d09460008bcf00aa066403d80b704961c6438d8c29103e203427d872b0eae1e8c67c824f8b3e0ff420a86f082b31afc24c85570ab21b141cf8d4500021af43608bcb199e319c670838901b604c41278a8f087a10fc5458cbf08fe12c466d8cd9082e2a22098c03b00b219f433c86710cf605640de8323027204dc27d8eed077e08cc098424f833201ec33e867102ae070439f87ff0e3a02dc21f8d530f1a13ec191416380aa066403d86c70d7a1b04138818b04a20d340e48163056e0a0c5fb825b01aa26a4127843f11510a0e141834d056e1b1c35e86c10712036c4d18a8f04b61ed421e843f007e2a2c125848317de0524776428380021b045df818d1765058e1a680010d822f3c6358bff02fe24e412e8163191d09460cc807b0d7e1af46678bfd18ce05fc06a83890382259c4b2873f087e40f20adc71d016d003602a86c5001e0e7c6a2819900f61af436081cb050609441a682ad02b614a4642838901b62a3c21f80b70e32207c3958757001a096465382331a350ab60ae8d0284a30204362839f199e319c372825085071b1c360827103160a0c1a682ad056e14a4642818d182d0ade35f86c1151a269c1c4825b17ed0ab635f86c118d62ffc681817f0a52257a141c6bf199e2ff46338ce302fe0e2429489648397000435f86c117962f3c5df8ef9069a072a0b1c23319d90576294815b847e056633e86710d8a0c6c1cd81bc8263075401540b180023be42958bca815f0d3454b40ad81ce02ae24a80cc8107039c7cd402da00a0232007c6790ce21af4360800f005a326c0cc8197059634ac65d8cd706d230c427d85e70b6e349c15685a302b22aba016c02d18a22fc4057402d97e20b2a007cfb7000202b40588c9b02b6003c33e867106461b041a6802d198a30e41838a46805b19f4338832301560d340b180e3005a020c7ee8ccc81070c1c11c8c2c805b0d3435f86bd0d82218c5218a45087e0c542f3844101d633340e4824b02621c9c39287ff101a1bac3ad872d002a093c0ae802d0106095c0be809d1831058e00086bd0d822f1c5db8a9b17d9056e0588c9b015a02ac0008bcb19ae32b4612805501d60c1c09887270ffe1d3c1178c8b038a080a058c291015a1af480b86710cf62fc428440ad815a05840588c9a82a70ad406640b1847a000435f86790ce21af43608bc717ae2f8c5f6834d0bce2a9477c84fb0b6e21bc5ef40ad80022f2c11c8cd2815702ac1418281197502ae15b8cd6801f08f45eb400d849e003c0e48163198a14a466540018d82000400680ad01560a4c1c28317206e) (ReplayFast.packedGroup 6 0x187c3f385890cbe139a549c6ab0a110c76355831c951f1b5c3674a8d8a7217d42f74a8b87ce0d7a525c6ab026e0c72522c6890d61290e2b98314944711541b349d187820d624d6c6ab026e140a4d4c16d0825269e16782f4934b20b426787d113473ccc27443558cc60d524b5c6d905920e820e5c6930395259e40984e90cb61aba4b2c1bb0ac1258e32c858892bf15dc2ba802a92bb1c6c236494989a60d9a49dc16d127313642094439856610e23c8c7910719236e1a083a08e631b8439848a98c4214f2453c6950d9d1f4e2f487d2912f1a2c410489580fe01e4236487580fe01f4417486f90461aba0c1c1b7030521b640986ae90d7125c431c4bf019920be2b585ee905b133c298482b87fe20a61228066904b15e418a481f806610641ff824500c9207640a8e87083a3a0a40ac41908363a12406c553101713641b34809834603d40b948078c1e120a299c5331d9d1e36044878d037d1ffe0d187fb829604f23fac389032606f23f9c4d90a920d9a3c2c5ff0f091fae37f80668fd3026c0c541b98b0206e23f1c5830d091f8614782cc8fb70ee41db86848fb312541b2473f89a20d62134c2690e7d1bb60e2836b0dda080a3eac2dd05fd1f3e02d81a901991f2e823808a8f9306ac09e47c38c020eaa326c6550c9a1b3a3dcc0d10f6f00bc03147b587021ec61c187af85ca0d723d6c37301991e9e14781ad01051e8e30386ce8f0f06b43c3479f823e049c07882fe8f3b18d4319857907551e662688f548f2f0e941fe47958c4e03323c6cba90e751e2e39183f48f1312943a84787852e3c1a3c2c57307551de63fe81be8ee73afc2488ebc8ee31bfc7e0872e8edf125426147678c9e192c367476384d61b3a3aec3950d9d1d6e01483f28eb3156c0df903902591d5e3718fa28eab040c0f2802a8ea30a5c31a474f825a41740af474d8eea0bca3a4cf0b03fd094e03386ed04a51d1e2518745875a0d923a1c6970d220d2239fc48101411cde301826e8e6b06a4399c0ed02791cbe0cb80eb02591cb61d6842507e91cae30086ce8e4f3c3c2c64725875a0fd2391c3b307621a12390c29707051c7e0ee86e50eb11c5e06a803504be1c5a38ec46b0e3717ec29d43218d560c6a18cc3190cee0c8238ccfed07fd1c5e03c8fd4805b01e4016471380be3c62386c0571f911c0e0c88fbc8a03140428146f3876a3c6a378c27d18691bbe02f8f5c815b017c056422183220882184c0790611019e028806680c70144031406980a201a2032c05100c91636345858c84070154101408d80f202320afc07b02bd100602b840087ff015c1ff408980f20222222c07f08890ff602b83fc880b015c202440380ae100a104c055041104b6029812c825f014c097444380fe110a045c07901150bde34782f689db1a3427644eb8d1a13aa274c68d09d11ad634486b489cf1a34273458f8d16163a2c4c68b0b11162e345858a8dd720543f446e7904a1cca293c80d0a4d1b9640687448dc720747ce44f1903a13c236fc81d0f5d1b0e3cb87948d771e5c3c246658f2e1de2311c7970ec518863cb87368c371f8c3f046198fc61f5230bc7e30f8517ee3f187b88bf31f8c3d645f78fc61cd22fac8070ff517ce40387f28bd3201c3db45e5900e1faa295c82f0a55168641787f48b3f1e2c3e5459d8f161e722cdc7db0e8d0b6e3ff82da8b2f1ffc3e445478ffe1cfa292c81f0a49151640f87988a7f207c3a1453d905a1b0a29dc82b0d8514e641486c28a57202c33242db8ede0b6a00ac6eb0029149e37380148a4b1b8c00a44f18dbe00520dec0d700a206f2129c05504a50936347824c888f1a8c7a9444181ca3ba221fc6bd0be9085e02e821688271afc29d43ab8d7a17e21b6c6bf0a790da635f853e86cf1afc29c436580be104a09ec05b027901de02c807686bf1a4c2cb43598d2a13c21a7c6bd0bed0d3635e85fa862b1af42f942ff8d2e0bfa188c6910d750c0e360835e85971b041ac406b886e01aa15bc14b20ad0ab634b8f14855300045f4429f80022f9a141c00117c509460008bda849f00045e7424b80022f2a11cc001177d08ce0008bb6845b00045d9422780022eea102c00117ad072e30586ce8383051c0df41bda096018a0dcc57f00550636307826e826309f406d8389054d04ae36d8ed2816f155c26c853e8163180c138406b801a19f4338806b1efe0d92035c00d00d61f3c0c6406b847a058411c806b045a0034360828f07260e040d6829b06c2000435f86bd1df22f2c5658aa5069e0e2c3c788250ee60c9c17a8a2280d708e4000806a801b04c468a81311a160034058813102c201fc0a8867d0ce23dfc18e822d0d8a0e6c0de843f016e0874293812b0a4e33b4637819d00a6036c1c48fc51ee504ae03f8f7f183e30a40dc8389025502de00681310162058411b80b6836b01e406a825f006a0222098c00d016208fc0da40b78d8a0e7c7bf81590cfa19c4191807f02a208b46a281bd087e10f40dc819d026231ac63283071fae1d443ed871f016e03548384131833a35147bf8159203e04c40e083890f6a3dca0e0cbff191e333c12e8035005906e67bf8c1f185230840c980db07123dcc12c8c24836b00043628bd7073e06d2095c6bd00ae21d461b812b062906d60008bcf177e0e240008bcb179e1b1c80f8bb304e2096c4d8418d847a05860008bd28163)) (q (ReplayFast.packedGroup 6 0x8d442488311dfa0164325824e90630e1c14d827510a2016461a805f00b6013c418889f180e35a46ca8d771b3236146cb81911ace121c7c44d69806a3f4c0464d67828606440e14c0780ba016413d82791b35227e02c8c3500be017402d804f1ae235a46b98d67180e06442438f7290a301646c88d6b04b235b2424c415112211f4239855f181e227c77e4847908e0d1c1988851109230f634e8c3d1911364612d825f1b21332e1f38f8f1eb2178244fc0c301821b041c0800c9123008c00b86950d260fd2433c25b0059192e062805d00b2008c605806b050511d606280b90c9611d426245f987ea0fc430585f89073197417a455f8842227a265c6af0a56203a210c5591ed6132c20a80c50172017c02c842117ba3c52210c4cb1ea610842af84151ed6031405c805917ca3e122afc5170a16146441c889102263d5c42e86ab10ce157c7838c88998b19fc33985048843031405c84150992193c6628f6b084217e4455c6950ecd17e600f80171892048a210c0c50172105426584c919963d4c21085f90a2e142c44845f980ba01646e18da10b461714455442180b601640a78f53021a0d0439f83c11f32145c35a84210bf220627ccc841036e21da265cf990836132c7ce4305838a09ec01880d70282088403183050dfe1c0417a8fb30a7e07847b181629f3b3d4c45e4f999ea63e6428b850b0a32224441c81131eae2174355868f10ce3e6e3ba8c889f3310547b580c50172017c6a68f149f2b17142644f8f8d4e3d5a7c3c6d91a7522ae26588aa9f0b13246628f848997132c35a4f858c9e1b3a7c1c5d107e53df622a83149ef30e0c7564f778a6a155a221c3a908853dbe0cb8fa09ed7031406080590d7e155c1544c3790a221740ec88a2905730dc35a45938046005c303859307e50016009800510553da61688cd29ec715a42c44f5f8dfe3e9c1fe4f5d8c1a1b3a40fc3a5103d3d663518f569e37336c5eb4e15818a030402f805b1e36155a6f9cdf31b32050470a4f5780be016c26885049ea7303c06280c100be016c2ab86a31e3713642824f199e32016c02c8d7b9b5a050c6bd4f1980b2361a662c0c50172331278ac76709913c1e79687de9e0305047104ef98c1a07e4559cab305fd332e06280b919951c3638681629ddb0b941814ee9874a105c1fe4edd838a3b6e14481629d7f0d6409140b587fe02d40b1403b8076037403b4ebd9e260d92742c4a306c933261498cc89d0702fc05e86369ba311e46b2c3af08b9358e13f80d51fe5357626d83bd0d09356e05c83af009600aa6acc5350ce93556226880c9aa70fb4024835e9a83303c256425584aa062a3c1cd410f05353e196839c9a97023c0c54d498046005c25d84b507e5351640887e70b11350630c852e9a771b043674d3789a234ce35586849a571a94693c3330621347e1e58d1b8ad61622688c6ab0a0531ce32d865d18e5341e1e485888eef1ddc2f2858b0cb219847fd4d039e8e0bca3bbc777102e0bcc32e8f3499ff062c02180a099f711542414cf98bf61fb267ac573087d33c604384718a7217a42384ced8d5613fa54bcf2d0dd62a5c17a4ce98c2a15bc2f54ce38c1e026c1384ce19c8e39442f38e5690071bac4014cdd8ad6162c66dcab90fdd336679682f299af1a2428b886e99a71a7c2b78ed8999f0f347884ccd8ad21a2c76c4ccb8c8e1322662c64b0991330e03a814e997f0f342c44cbb8c2e139a658c6050d9d32b63448ca79e6e328640886b4993f1abc61bcc371021326e286886e992f1a7476b4c8f8b16322e2f2877699130b4417a41998d4e06625d9cbb30a79321e34489678a1a14ec413861712cd321621e85ea8a5b10f42964c838a1e31fe26784e898f715ac124843d0bdd31de267850f18e713a4635c2f50cca1f12633c34716dd319629c86f90c75318629c8c5d8bca162262dc5710d09316634e8a4498af1bf42f64c5585b20d42629c56b0b1530f63328c3c98a3206476642d385a63c32626c4d906d1312e0178065208e0c22624c6970d9d311e2868c1a9347268c4134c458dee139a31fc63f18873cdc4004c418d1221ba61fc6a30daa0c4261ec81b1e6930e609b84d106b2140c28284a11de130de3478f3686a3092441086e106a113c602a81c509e1068614381a11fe530d606a80db1ad130c60e281dc985b2e944f68c1915cd30a61e58f10984b3b5479a4c2389b613e41dc86849843101c0154c0f80b6303a60fc56b0b19306e4118ecc98330a847724c178df2205a3c8c7911d9930461a6860108b9167e290859f0e11303e02f8506980f09e413d8dd09807012409145b38b66085a5ffc5e708892fee147838297f3014c7cf4bf7809a00aa5f8c1c704ba40fa5f7c57b0d521a125f6c2c10c1e024c1384bb789362eda5f4c36105952f9e1c083570f692f8e1b78bdf85ca0b2a5edc28f07092f5e2b4858a97a70aec1d04bcf83de0bfa5e5c6d50d9d049e07781728243049c00c8120978f1a3c4104bc389a60d625dfc5fd0d9d2eee07084c6976f0ed41b24bb38c4206125d7c56507421e9c1ce4bad8d1a14e25d3c56b10ea16243fcc6eb0ff12e2636886ce96df1a8c18843f78dee13b21f7c3ef003a0fda5b5c5390df21902572c0e101412b2e1688ab98cca0bca559c68106bd2abe3468eda954f17a42374aa59db620b254dc71b08dd2a5e3308588952b) (q (ReplayFast.packedGroup 6 0x36965c28a830a1a030616880c11d99368e1f58da183f60d7a6cfc6890d1a28726cdc4290a0d36663468d929b2f07cc1af4d959152060242cc00110b1364e3ba82f69b23142c2868b069b1b142c2868b109b170f2c60f487d800221f20c0c1b70301362607781249b0b0af413a4d818d1635da6bfcf2d1e6613a46bec66305e935de2b58a8c9ae71a345d94d718d3a27e26b7cf37102235b676689f89ad7142c2868a068f1b034c3c6475583ea1d523acc1950eb135a626c89ac9ac701e46b141a180aa06820e0c0d70381192e01a864a839301540e44d378d2a34da618c03118611bc606d86f090cf069c4334cc9834e1eda2d9c1a919910a5614a85b28fff03d43ff426981c209a2184c0d1061105de35f86c102f2009c35e8177019211940d2800c9acf1a247714d4985be0b2a521c5ff148535163698b6e868b0d1461f4533834e14ca002c5a30009225620988898d060d72132c8610d1e1c6c430889504c9213e33b82ca909705b45fc47618f9a14c237ec68f0df90996132860b1119098e3b0826284cb229434782651096180c307888884cb01f403c81d904ca188c347853c90971a3c4258601109d21d6172831a909f21d44274889911221d637e88749823304421f4ccb85be0c0a200c3a508011c3612c8130800b00143864c39835a155a61ac0490249303e15781fe980f0f3460f48c19186230428888c696ab2c3c30a8b12965f2d541e68b2e909b21340974203838a0a1c101493f807a03b40a4811e927b24f44a183cd127d2fe62698412824f069c09348b18d0a1c8c44fc57d005522461ae838490f316a474240fb81f614dc0bd4867893a3dda418c0f51f491fee300857f08a60c52318c6d710610c3e076830f0ff518be31780cb0c61214629f874a808301042198076908f1a6c423484985a23b62423c5691a8a3cd241ac5a31db5207635385e0902b133c27347dd8e96080a2b0c7dd0ac11ede29a81748ef306443bc47ab899e0c123bcc0db17f11c5e54784c48dcb097c0e2827b0e2e1de41c3870f0dca2b64618820305e20c041a4477984be0222394c2a1072106f60c881bc8df706bc15340638322035c03141c980fa0724292406382821de403146ed8d4e1422325c25f011917e60e282028abf092476144758df61ad2210c05f00b619fc3398508883f1a0c1fdc6770a110c1637d84e6800300042a08c0e81833d1c17a405d81b209ec3718bf90dfe000c031404f9fca093a000c55f0c96030402784150832106c02e83fb00020c143db86ce860b08ec74c404f8c960304027855e8503076417b8c8b0b1d013e20a8419083601741fd804e80bb224469f404f883610640008415018a02e402e805b009e1b3c3db8e051cc220543b3847501b209ec71584c51d7206442338481090e37a43948e7284430a0445840c18c96016c02f85f91c1238bc0a080d71d3a10841828eb50066018c02d805f1c1238bc0c8814101ae017473180c301821c142a381c3070e08ec743822107120c047bc430580b6017c2fc8e090c9638bc02e8e631d3a0f0411a841f1c861eac3f38f4504760c1474345f98abe192c1fd8001082a017c02d8059083a1bb474b814f0bf220d425a8cca8f6f031405c847d0b261312376c64b083a157c37687b7103920ce3558c38903b000402f8d390ecd1ede2e88d488ddb192c20e855f07f6108420a805f0dda38a43db823b10391ede02f805b1c0606440a080d71a72017472f80b9018a1314000822106020c1c7538833070e070c367873d09021ba43db8de69067017c02e8e5f04f634e405c80c5098a119c00080c1009e1c8475b86cf08ea12047598de7091639c4394c02f10cd1bb605c8415018a13142af864b07f60004448847d0d9d0fee02f83fb0dda1ca42b1823b1d111bb620d85631d4608ec74543fb8dae105406280b900ba016c02780d90dda106420d88330ac63a8c75d8e0d046a13147228e3108ce11fc018819107f637aa419c5631ccd1bb602f805d0e521bb42b18e648e53158c74f46ed8dda09ec42880d900be1ca411a8e428e530514419819d0e5120ce36d80c30182017c4238383066220ea376c27b10a2036436d80c30182017c42488331c5e05143768301060e0e0c423483384f620cc381485180be016c2b18e0a909309ec06c86db01662144424887890a31b6c06180c100be214471781450e521bb442383010705214602f805b1bdd212613d80d90db6030c060805f00b60e2442383830602088437681471c11211e2b18eae8bf3008c00b85f88c97016c02c864b029e3c6441d464b8c9602e420a80c5098a211c4244835817220d2424c37f10921d9a423c0b9082a20d606284c50046005c7c148318c121b3a325c55f181e0dfc20a805b00b2192c11a8849106a36046c68d991b76064401c823b1b4e036c4188efc87f709ec0e2825f005a02341fd870f15b2058a418c05d00b2368413d805f1b7e119c0278475090237046ba8487106120d62af8c0f0c96212411a856306fe017c02d805910a235fc6c5814304763694367860f090235c46c88835067a211a428c41500b6016420b8d7d1b12064411d8da301b63bf402c805d1b3e09ec6c98467009e11d42408db91ade121c6c880350059212602f805917ca2f7420b8bd890633644016437f80be016c1bf464b882a224423e847f08e6119c2af8c0f0842) (ReplayFast.packedGroup 6 0x14f41678dba9ad335a415c4c5b89b233b43558c5b176d35a63468827102628bc2868f4b0b7228da622c5370d09262e3558c5a92db1bac68f45c18d1a311215ccff90572030c6d28d691276254c4a3898b03b217041e585d912d936967fc82b90186369449d8957129a07643468f8e9b4b24ec2ed89829a07340c7664c478d1a27e46238a2e923b177450442b9850a030c7f582b9123a1a346b489bf0d822e244f24d698d822e245c7491d923a12d46d2491d990e31cc28a84b51ad2247215cc0c3050a3fac3468ff905723fec4138f2d1fc232244d04ffb85721a344138f2d1147322453e42b98d1a10dc15c88271e5a2f8c4518fe10bb626ba451c2e50c42176c4f642b9889a1b047fd9003200a2a6c1b78b8902de228c15c839ea00b176c56a500385ca10dc80186218d1a14f431088271e5a0bdc17a8661151a097412c81851dca05441b08302a007176c4ef4ffb8d1a1b5c36c86d115aa2dec7d7c53d0c423ebc0c04ff9850a3fac7fbc68d10713fae7f58a3a9feb2f8c4fe4feb946a3fac7f6c5db14813fae7f5868d104e1bac2e18d1f14113fae7f584b5145d3fae3468827102614347574207842a081a6b9c1d90ad2323e6478fda99f307641688cdc999f1a7c64dc68b0d6116362378cf90b192fc62f28d1a93131a6c79a49878d1e24f2142c28516b6174414280c312eb287c4b8c68f139a2d4449ec1d91f1d0a1649d80c3050a255c49e8971128e333c2e889808b831a3441386eb0b1a15a42e08986927b174449e49438d1a26244be869b193524f6061893b050a24f421b8d7312e924f63468943127a2fc27f1ccdb180d3f6e16882f29ae7261453cc3cd0d1a14ec4138d770bf61bac237825d180d0a162e880c3050a3f6c70484370d1a267c7f180870a7a14ec6b986650bf60544644846f079a1ebc53c4fe3964e26fe0ec8d92933f1a344df89dd079a1dd429d8c890c2e267c27584cd19d93f6e3468437141e265c0438a310a7617ec23783c70b9e2812142c5d1050a030c7ed4fdf8d1a14f43328fe29f171a347c54fdb9fbe1a3429e86650a7617ec21b8fda9fd3021c7d78d729fb73f6c7f1cb2b1fc3076417b4fdf8d1a27847c589c2850b17441424fdd8d4e316a7c5c3cd17e315ac630471f8dd61622042c68d010a35da142c0c3069610dc7ee8a35142602161e6868d0a76209c7c585fb0dd60a142378c07010e02140e3871f17e13f763468d770a7628344ca85fb1fb7021c2364acb959614f27e9c953128e25c44c08ccf83b2333a54dc2e506de0c0a43ac6a910e928c634689971462283c1e6808715350b0e7e982c307053f6629e8fd78cca1b0c0db818307220b3c14d8fbf05e53f560c1853c9f9b0afc137484f8ad632fa061c0c312760b0c7e98fcd1c120fee67683fb09fe0e0c4274fd3817a032c159845f04e2007404f42c3858609bc13880451f8d3f36341853706b90e3e15f8d968307188436181b706ba0b2c0a8836103060e3c040829b04e13f2629d877505ea185c33184ea9f8f038404f4fc58c2e13b27e1cc07057e3efe0eb826e9f7b0ef42c14fb986c20e2a7d8c1d705e53ebe0a889389f531b5c69d4fa389c205c42094d7d9afa13aa639cc73193d22a633688a89f3f1b041728bee9c130ed424d845e8f2317443c84d9783e609ba50dc3af1b2d1ec60ba87b08f2312d43c843fb87f6286a6dcc2e506f60b2a3c8c0c30f22032423283bb1e4a36e41fdc1a503520fec1ae4db9819211941dd8f2514370b2c1ad8677034614223c8c6c11712030c7cf8e0906b60d741b082e507060acc13781d70f22286c3478b5b1f1e2d4250dcd9f142e3e3c50d47919f4636e43468f8f0f213e8e51d868d1f1e28d2704c0c31f3e3c940ba802705da119416580cb1c113e7e36086d9058609bc13884ab0ec6119433780271f3b0d747ccc2cb1f0706940ba487f800221fa549c6c11f39030e44a816f1f0614dc7cc805b00be030c7cf82cb15260e0a7d0c2bf04e13e7e44a805f00b614dc1fd4f9d88ee19341384f99889a22540b7817108a23e127c7c56b1f95340e1688d029f1310e4015809904e13e1621c826f04e202640f1802a9f070b0c23b82709ef3124c2644f77817e11927b5cecb06b20ebc7a3c10500553cc67a386b49e3323dc57e851d123123de28b851b11ed3c5606483829dc703bc771802a97572eac0ba4f0783ae3c42771c3af06b13b6e344868b14653ade1f38358910700044414eb582f6062a759c027003a048a757cf4b146d3a8e28686b49d3f12cc0664e73804639ca74ec6910da61b3a74cc4db00553a1e2678e869d2f05444164e8b8d3a3cd2744c3c11a353a1e35788110c3e13a26f7c6c11bdd39ce06284649ce31a9c2db42d38d1e0b4a733c4eb1ccb185c3f64e638d4e13fa57fc50d0a222bfa23ac47509d1398633f867309fd397e0d180f502e922a633384fe90733cdc41388111e5a20e479a41879152061a722c56918c11bde37b84ea9c871fdc400863a9093133c4244e318d4613fa717c6a30d0938a679682f69c1b137434247f98ad61fe468f4e0b899e20b479884e69c130e0c702c4dd02722a4a701c3cb152b2a544084def8d261d9a5c4c691171137ae28684ec9bcf0b0413a4bcb8d222f2a6e0c04904e91fe63fc85ee9b7f18545ab4dbb8cca0bd23c8cad7172e2df453e8985036e14343c84db99746)))) (q (q (ReplayFast.packedGroup 6 0x29742b581d9192d061634d8b308307174400a884b0306134c2098185107a1a3c420885b13921a3c4bb84d3082612d40a882c313b221760ec88438d1e364a420c0151096134c2098185107a194425a8ad51096260c34784d3082605446ca8b7a907b054432884b512aa27ec76d8d95145917de35386848b9b250c60f4185830600542e6885b030a005442584d308261a2441e882710261bac4c2898906b20f041f48c1f1dc6075c4a282eb041e15f40ea4185830a2b5c34484d31085061634484d3086e209c3758841096a1a24269841302a214ec2fb88271e5a06140c082f705ea275c330825d1519216e00a84d30ca2104a42bc53b010e17dc0c245cd8d120054269884b0b9a253c421c56b104e1bac41fc9d10b11173600a84d3082619444fe8689104e1bac41f85cd09a621067448358907f1a2429d85f709a6104c0a881808ca3124c22f802900460074771444d941a021c4ca41838ca2060c22684510c12005434a8fa909a6104c0b78fa3109620fc347884115aa21dc42b48418d1e216c42189831082215a42dc89d16f6215e21c8a2890871a3c42b483f8c123b6c42e89fb145a269c4aa483d80023d5441f465183061134228801509a6104c0b781511f46212c41e88430c121a5469d885b0d121944514c60917e121fe172887386f20b2a42dc60910e63e12421c6090d2a11342288fa909a6104c0b78fa3109621fc42d860910863e1243fc60906b23d5423c887f087209c242dc68910af18247ec483d889a1144304883d10ae3e1241ec44d08a2182442d883d1f09216e30486950d1211347d48b2710b628a421c8bf184de075c7c74b278d1236524d3cf8905d63f52161c68f1b29060e0c18015164e1a3c304801509a6104c0b7884b104e3cb416189a705952c9e70484d319d9060e00a884b0d2a18247d48edb0c1229044fe8957146a28bc29e818305ca17144fc8ccf146d00562ed801495d31a4436082e50d4a1a123f6c0cd06e60b2a00ac0150fda2d82518c38305951fb600a8a310fd929b66128d1a946317143478b570d361ac23f6c015143d1bde1e58d1f19761fb2042c68d1e6d005604280150c0e030a00ac5db002905561e683cb15d100560aa80150dee17445c883c58d1a28ec4f38ba3078a2e1237bc5d1010a00545c886f716e62e8c5c28b35099e1434515c3cd0b8100562ed80148697124c1a549c9929624f44c14977927a26ba4b8c985127a253200ac01502ab12d40aa4875809a0fd200ac5d10029217e1e3850b0f63133c2e044cb85a2132a3c8c21510e9076e5f887c109cd005600a8085086e076c3c8868d1fee2e5c4f681d9104e208479687cd1fb620b454381510f5d1e463468b6516ee2da44ea83c58a1a076476341db8d1a289c5208c4710420b943e681da802b021400a83c50def173c3c843c58d1a3c9423183bb078a2e5c59d88270dd63f0a1e2c3c516fa3e2c59243c58a1a327c34c84fe802b0054042843712ae28d45138a41145e133c28683c51426173e15f8ce2878b0f3427387c10bca17a4603846f03ae020413940158ba200521a5c4b508c1005600a834b14761a345c889bf13cd0d2e2e8808502fa1e4400a868d16e62e4459a84cf079a1bda16dc50d14d900562e882db02fa05543c8801506961a3441386eb1f1e347c0ec89bd0bb227b21a5c5db172d091e702824685b73fdc00a424785ca0d746dc817482ab0214061c49308c100567f68085086e00541c380c30ad63fd40aa41db9d2e0d720aac68d10421f3451389f9099e20b434e8ed902a20b3c1ae40c38d1a209c4098a350b72173c51b8a090a223d2a00ac17d0d1a02141a584370f62030c3c888270dd6347c00a85c3141100564cd868d1aee091c41087cd104e1bac03e856b144e217c51b84cf105a1a6c6678ed902aa3e3c68d82db03b60f1400a40c382fa118423180cb0192009c0ba80c28f63174451a45cd896a28a2061c7b106b5021604280c30c0e182421b893b0b9a25c458c89771392021c347895c93bb0b444cfc68f0e9925c62e6808501861a3c3028b51127a18244e645cd943e021606186071c1218143048437127602147e986070c0a182434685cd146226fc4cf45cd964e3fa44ee4085886e17340428a7912e1264663584ec92e3030c302893b130a02142e680870d1a10dc4ae4085810a173406186070c0a3f7a49bcfc50fd917be3468fc88b9b030c04286071c1218243468775191222544d0853719d902162e6893b0186182421b834b0c0a181c49b8995010a26422e6c4370186181c3028a1314f228d2295c5690d363b5a15cc2d10d3e14aa142c50d1455030e15c80c3127625ea061c285096a25c42e689710d263e1c15c8ac912e20ae406185cf086e17bc62d4c7386c23d0a2f7c68f16b627345a58b6115ee06dc28b853d0a72209c66b86c30cca17d44098659072217bc12c8ec898b70ae450f497181860ae4310494399160bda310ca1f12e22d6a15cc285096a0ae42e686208ac306ec2b04621857224ec310898f0b72250a310c285096a188257fc6a9063d188615c86931f0e188457f85cd15cd2bfe62d86210572173c3468c730b9a1b0429e866519122bfc5394c738d1a3eba57fc2e515fd316e31082b90b9a2902310c2b90d263e1c3108c8715a12bfe3498c5a8c430ae434680c3086e35a46438c730a22173c57f89b70c42) (ReplayFast.packedGroup 6 0xebc22f446f8ca21bb444c868f08de204c39f8b7717460f0438d894288df194437685410d1e2c944ed8b65170a10f476f873f0a7214f432f8663078217a43328a8d08de097417948998e7e0fb41ee84d10d463d4c082802b11171a4c36082eb0aee1a12376c7991bde3bea328c6ed10261cfc4458b7711321942445c68f07ce0f0429c85e9116a250c4ac83e7111619424a1c959167522d645a86511745204e39f868f104e204c1f289430d69256621e846a9287146c28b810d11fd23e628c85608f47146c28b810d11f11bb63478b8516ca1cfc1e083e7164a14e421e85e908d5081e35482068ca30fb41f283dd0d261b042688651020a1bb4351802b05d61a12376c5770ae23af2226c6c10ecd0e3e0d6835a830724ec2ea801503060e3c347843716be2d045b08539104e20842fa88130f9a33a45ab85710d4e11347458a66889b1a4c00a86c1086e0b943428d5d099a256429883c502a22a6c36e43c58d26182c69d438f90963c94328801503060f14226868f0a7214f441385f50cca204c4258f25002a10dc3d18ce9071e118423180c9004e0eec086813d19121bb453f438f8c160f9c1c7835f03ae3f6c2df8a7e8f472a145d28d67021a24ca2e3c2590c7911364258f250ca22f8c34986c10dba1b3c3058463077a170a1e2c01510960f145f18f250ca21a3c4138813170e3a2c53a43c590963c9432886930d821b74367860b0899060e0c187a316b6250c4f3868f172207641e58b13104e1bac5eb8b9b0b8e0f124a1c7a3128525761508b6a92b324ec23147a38f4625644ae497186c23bb24aec68f086e279c4c68b35010e25724acc3fb0c162e143d181830d8225645d18bcb131a1a3c7d78ae092b3321c5ad47a392760fee00a81831e4a0fec3d186930d82182c36789590daa2e8a4accf250d1e10dc36e8b5b16e620843e6882d02a2222471844d7854218f21fdc183170a0fec21b868f16b62dcc286882110de1f3426b43fb802a25643568f250d261b0436e86cf0c160fec2304959877611224a9c68f128f3ce41c846e78d8200ac17588b08307060c26986e706b20f044a1cb910502279a373c1830d1e10dc373894307821c7459a49439786060a373c4d31d6d060e0c18f2509a21b9a41ec3af08c51e8e23183bb0dcf38c45d1465189a238c226bc65b0b9e14c40a88a9a83072e140c184d68b9f1a7454144d79e4a1cfc1e083af08c60f7c268882b1cc61b9a1c7c3bd0891060e22683e709260e3c23241819e620bda00ac015030220f200ac183147600540c0865109ae173c328c68f0ba2060c00a81811e4a2e444f3882703b23cb47ed8a8309a233b20c0c0150d2a060436b84d308261b043d1865090af076456541818bb60054269841302a2212c0c186950302250c7c386090c0a251c4a98a0f132e3b6c42b49478d1e1a547c386050c12212c4ac8981137e251a4acc4d30826054434a8f870c122cd44f380870d1e2eca4abc6091a75250e00a81811c12134c1ac83af08be0fee06583fa91472e3c4f28b991ae62a020c0c183002a228c269884b1eaa2e14269841302a20602423c6a711611b9e28b8b05108e2c2a0c0cae11746263458985170d6a204437381808b871b042e141838bb6060a3a6c1d90e99091e3478f0c8307060c0618247128629023b0c8210ec22dda4a7c1d913d9252e0ec89dc8afb1aa42be86849287005430382470d2a250c549868f127a27b24a1c2470ba22e5a123c015048e17444a58a34848f060c00a8247089a228e34a883f8c0e3e1a123c183048e20f62268014848f253c00a8183048e20f42b58689104e1bac41f868910421f3421b84cd0d060d740a885310d623c9434a86c10d361a745b68a6b09a20b947cf8e051a6e045c232857d1e2520f600a883d09af228c1ac868309ae250c7c1835c907b161441e494f802a253c30386951f51253e0c18247129e00543448e730d2a1b044aa882710261344086879906b2045c78c8f6b193e3d2c01282eb0d3222c45c6495587ce1cfa4a7c5d11309091e00a824712971a244a2c8270dd615ac268883e92871a0c26a84d717560c0a123c183002a091c226c463075e0e3e1dd8358848f3c9400a86950c0e113469d86d7071e091a451c60708f23e8244ec6810595091e0be8b7d15ae3f5c40d87991612145c766824714f90e3e303838e889b00541a584370ba211322e1c2e51a6d113656b89e116fa1a2429e86c3104e204c79686c1036e0e443cc88a316120b9469b85170ace3b2412c8a8c8307005434a84d31096104c0a881831f0e18243028607089a170c76d89551422215c4cc45c3889a00540c186951f0e1814304884b0d1e170c4a5898303b2209c66c82d117c625622e1c44d002a060c34a8f870c1227b400a8183089a261c34784d30d2a3e1c30386050c1210dc4ef8b29010e0d6429c83c1154d113600a884b0b86255c2e18183002a134c20986951f0e181c302860902a22274226491d86b20f04536489d8c0e284c2b58689104e1bac683891c889b1a242268bb28b87060c00a85c30d2a3e1c3028609109620f634489708b87060c00a868909a6104c34a8f870c0e18143048151113a250c5f1856b0d12209c375883d127a341c2e189bc92871a547c386090d12209c409893d1312278a44ecb2b10ae278243bc4d306b2216e1d7884180960fca41ecb2b1386)) (q (ReplayFast.packedGroup 6 0x1efe3038b888aa715ac2f6445f82da283c49d84d90aaa154c1b4835d08be0b9400e87bf142b02f4050818a941f05b426c83691ea611441ae8943012e062a506c3350621098e15082629417045c1ec8942940f142c1e58814928f06ec4a34a05904e3cb437582f30cc2162a145c28b0c81280e1508ec50f260e2a253c4a71d3d27fe2ed861093731a344b6c96d104d215e52989b910ae28124fac43d079a382c4f9c15106b927c639183f28fcb1f343f249ef8d163e3a4f1c68d1e1e301a4ebc33f0559274628185050942155a4d3c04302450e5648385e911fd02ae0558395134b0b7c4c5c16d06b9237628c8af48f271be43c943eb85420faa30fc68d0a1e15821cac5d707290fae4108ee50f9a0d841f5861e90bf0b7c7b043e1893a11821cac5d5072a0b7c7b083e088df136c34243eb82a2332a1f0c5d511ba11bc1f58b4b07d617541f043eb88de17541ca898b07d62dcc42f8b3487d717541f58b2116ee2bec1e385170d331a6462043eb8d1a17544d285e907d62cea4d2c68d07d62c5a4c5cb6115ee2b2434488f91303042c489463f854218fa3b0c7cd0a5d139e50f876109ce28123b0c50b0ec1139e21e84cf09ce282242fc85f16251dee30a84d6815717540558a410ef611bc0558c87143d203e36583a08ef728bc055c0ab072a1dec347816d0a7617ec59d818b09b202041b4843708d91dee1ca877b101e05b454d846f190e21f634788271e5a3224533480f872a05b43bd8a9b187a29d23bdc0ab072a24ec0b6838f0ef61fde67f80bd0f7f0e0c1ad477b82da1eba38dc49d08bd17ce168824688d70cc47a643958bae0e52210c1bb07210e56055839508de265c2108a11140e28745128a39099e10f42354421872a02ac2378421132e367c2f9871b183627d238dcd9f0e361dec60d89ee8ef7133c1e3846b102a10f430b8c5113ed1d86267876108d51c6e60d89f08be70e542378421132e367c4118ecd13e50e5621080ab072917a6267843d09cf142c235c3c709ce11ac2f487c0872b11bc1ca85f30e362ddc59d885f162d1c6e28680c114d6143406087b114ba0f1c52b45f388de0e541f0c3e1170d0e565a58b61072a0304533442188de10844cb80ab0e36367c17286c10a763cdc30b881118fe28945058a01078e3d2c2e085f314411d8621e8a3a8e3711bc50f4421815610842378b610d1e14ec30c82e506ba05445bb882d167610f45d1461f899e3b422f9c4cd0c3d108605584210be51a6632d85c08c3f1a4c4c545f388de1a3c57b8b4b1e6e145c65044218d1e0fae79b83e110223a8a1f0cb0316ca0f8428887b087c32c941e38b02840317cc44541818a1a144428a88f481731a7434d8a628157175c46e81811e521a4c3058f870156355426440ab91ba060454d846f0b7e0f8405583c1017229045bb877b099e1a642e040b990960c3435788110c3e37ac40a8b648157182c3498f8704023ca44e8835f01720d7411a82310d06250c055839886e73c9427f40ab86e20dcc066844b01550f865b085bf0ec2287a0c0c16d03020806305801d012e0fac224418182da23742378421030208041e083e10b7e2f8c38d8997143e29046b688110c3e2054513471b8d1e1c6c5b0877b16ee133c2e083050a1636341688cd316191dee3478a7316fe269c7b48b828e371d84186871a8ec30fec38dc84b193d17ce287851316010fee5a583958a2e2bda185cb4b0a36244a100c60b06be060e11a82310731060621086930c1623747c383c508de0d5c1b78395072e06041e083db07c216542df83fb0402060c4cb8a3b1482212c7578817147e28dc2f986150ade16920c1c36f06ae0d840b6830b03062ddc26785c1170e1a662858b16860b29cc2858a548307060c2868511060a133c57c418390961abc407877b060a060c2678a6a87f70754120805913010c2e5b0830b109621f45a58f351302145c40781d5149a1dec1008182861721f44c081d504020c2a182c305061b14342888b02860b0c1435a430b8d6a203c3bd8a6703070b4434e830a83030d5c46e8371084205940b686930c163e1c360835f03ae175c2df81e70172260426d86850d323bec05588dd176e10dc1b7836102da0544349860b1f0e11bc0c089970a0e1a3c1fd818302520c345bb84cf0ec10c36286830c830305b42378181143e29047438a26830310dc0b68151030606044d28b768157120c1df8091015510860b4816502da15dc2ba8f1308422602186c84b1e6a204440787bf0fee1dec416871b061a29a24e8c68106b9272634d8a36934f2d8c2678b48932f265c5038a2d0a1628724cbc9971ad6145c4ff49979406144450a48fd94be144452848dd878a174436e488b924223f42858910818b250c16540b981720312425c69d0d3629fa062c0c509911bb62bb81e706bd11be39f846f07ba0fb42688f590d46222c4c0446f82321cfc23784d3109605b41b4849d0dd911be237873f07ca265c0868a2f134e282428b851911b9269e4ca8a40932f1cfc1f683dd05ca134435585c311160d744c08165018a10824cac6891add10862ab8420931b40941ce498792860c0a4c0c943005625de0b4835c92870bac176802a8893112424148b589060384264489990421f3476848138d1e1974437471b8cc20b442f58a710c2a29ba237c46f09a605b41b4884b093a0d64376c3e70ca3) (q (ReplayFast.packedGroup 6 0x29ea1c8c475072202ac5cb474d97d20e2a23ac47510ba1d344ed44758e9a11d416f8a2e8e9b11d417682eb0d060e443a68967113e0d64086811711aa1e8c28d83d7106e250a46ac8b3125a00ac28c83d71621227e23a874d113e235444f874d072221744f2489f8e9a11d416f8391113e28e246ac2e513ce07646818a82913f0b9451089f68e9b11d417282cf0d06227c46a874d12cd24760ec89748e9b1d344d0869d1239235644f847505be0bb417586770d06251446a889f08ea0b9416f868b1add235608685170a363d5c1ac88d5022e0f5c0154967913e259c4e789cc92cf251423a8959859e1d324a2c47505be227c17289d70a1a287a42acc1b10a9227e23a82cf048e11d416f89448e9b1a2c3a645e78d4e1a14273c57b113d11d623a84e70d1626fc4ed44e788ea25642f384e708ea2d2c51785150216248a2f3c5e708ea256608c8a2e8bcf179c23a8b4b11af133c34589a28bcf11d44c58b6489cf179c23ac9671452146c273847510ba17ee08688d289cf139c51d89671452146c28b89f309ce1a2c23a810d09a223541ac853b0f320f042fd895911ad28a64e1896694431a2c60d49fd827a27424f9c35d02da139c4f9885d13a927ce1ae816d144d25d666d8c1e92cf0e442738a410d16209c4a78e28928b0e4452044e7823211d2265c1e503ea00aa23ac4e712ce251423a898b17c6132c4f3893d9506252c51d44cb8a1a1a242b584cb127a2652265c9d5099e1a244cd84cb134111d64a2896709ce262c5f1810b08ea2dcc2e786b3125d11d65f1856b08ea29ac34e89811dad25164b384e701562d6c4ba8b5b02162f8c4898a670a361a744a2898183ae3c8a4b3c4e70d12259c4c049d78d1214f43328f37102235b40608fe1134126063448ac9139a3cdc29e88110cca260450f81d912963b244c48a670a362d5c48986a708d7085423549818d123cdc408878f1302299c085891303760e341b08bde9303359c4c044e7872202ac5cb839113da0e445d1839109ce1a2c49e8a408fcb1aac23545e787222e1a273c391170e275c3f289a507220b7c5d18b7706ba35240b284cf05be042c49a85e71676139c58b88bd06e2129a4f5c4db17dd1f961c88d490d160d8408589350fca2b9a4ebc39116c1273e28689c38d16329a4a3c6df0e1521b6375886d0cb2162a23ac4cf0a1a11d22a9c68b1e6e20847c788010b4218f412c855289971a7426549458d5e3b5462949078c0e34ea3f2c1bb1e75187e3f28c1e8bd3399460f43918bd20e440558b7c8bd317a41c88b848bd31a2c1c885e90c3e25144e2461f8d1614e42f28d1f0c3d17a62f4839113de0764517461f8bbe26da2f4c68b13ae3e3a273c3cb0a26076a22fc68b18310e461c883eb868630fa1cac6d505be0cec3d982fe872302ac22f8391072a2b5c5b483eb16562e4451a868f09ce2e542ec8b090bd223e45a8810d1251139e51a868f1e6e200476289e087d72da40858119139e2d421cac3eb120e0e441f583950c3e1a2c29c85e5128e139c4f585d90c3226f42f489cc89cf187c1c883eb072a117c34585390bca251c21e8a7913fa176430c84e715ee07641e48c1e928f284c59a8b39138607642ec8c1f0c322bb448ac3cb1639241e2ed8ba08c3f117c1ca89468c331a2c4a2439587d60e4430c861f0232042c48a8907126624bc48985d90729241e08c82df13e6241c4f349f382321a2c4138f3313e6176447c8b1315ee10f453c49158bb62ce230fc6190216117c08c89170c3e2d0230cc10b05be0e4422f861887d70e4422f891507d61a2c4d889c313ce10f438e83c1079a1cfc4e649b18d1625721f5c45f07d6251e51089d4922b1a2c56189b1159a2b8421e871d14f20f0439f8ac887d70e4422f89150232042c16f868b128e0fac4e189e711a6241e2f389cc87d73cdc3c787290376241c49783eb1225251e0858946922b042c16f861982322b0c5668ae111e22b242f3c50f13e90e4605586c10f7e179c5ca85e70156117c48a8a2915ae2da408689e1146a2d44347853b0c320e4479f81510f5e17cc53e43918d1e3cdc3c7853b0c2e133c1508a53072128a648a85e701562b5c4a9c9e1125228d415081bb12a524562f380ab08be042c08c8ad7122a2d4408589cf8d1a28a44944915939e245459e81bb0d1a28b22f3c6c10f7e117c2f389fd8d162dd44f58ba10a76185c4f9893d147d27ce08581191266320c5af46238a1e35fc41345e78d1602ac22f89fd13e604342f389e7139a14e42f28d1f0c43177c4de45e7821a042c34586a3144214f441085390cca1f342f28621146e07647ed8bd714ba054479f882d0a82179c5cd8a8305ca0cd409b8f4d0b5e141a2f3c68b0a7a188c76085e70c7d29761ae82cf05e528de51d8d1f0bbe2822510ca21144d27ce4fe868b08be28dc4f988d3104e3ccc47c89bd0f32320c4e649f393e627f43458f370f1e1084497893d11bd1086150842093e7117c4fe8a37023227cc4698119139a143c0dd833f1c4527ce16f868b1e6e20843c787cd0e5206ec48984cf14ba27cc79f4a5d8d16209c7998a538ab613a251bc68b128f275448b82a1128d28b679b878f0e5127f634589b115c228b408589fc945b117c5668ae113621a2c51689fd927a27f2516c8f102322b243458a29904e3ccc64149d783ae275a510c68b127a2dca507c68b1e6d) (ReplayFast.packedGroup 6 0x1e1a1e2c6030d7a3bda011c35d059605940b68371019a008c22e83c5072e338a25fc08f058209c213bc9170a262bea0edc2770f8a076a1cac3431a8909de05584b503b609dc17280ab0d560d747ab884684ef09dc4f3801704ee0e5425f8a3b0a9b07643bb44bf96b61454085892e872b02ac0ed86ab04ee0b941ca88b31b7220da1cac395015509de0ed8017097e09dc4e680ab0a2212c44de446b826e0cc46614277815609dc235885d0a2212c4504446b8a2a042c4998515136223c213bc2770ad6287c0ec8ed70cba337213bc0ab08d6223c13b446b85ca2b2423582a118a61fbc3618fb91a9112fe25f81db0d5602ac1ca868b0a7217940558d1f0a9912fe0ed86ab01562d841cac6d31a4d09de5ef837b06f203020edc017015612fc0ed84b104ee26f428e85fa84ef005c25f81db023202ac258885d1412147408688de83b712fc3dd827703b6279c345856b139a266c4d089d50d3a212213bc7bb097e005c49e8277072a14445048cf914ad1fde3fb85110a2a232a3fbc9b30a3a23323ddc4bf002e09dc08586438c86144428a88fe8c872bdc2c9c51d122512fe25f859317461fdc520459381561b0474e886d0b2612fc4f385df0c861a2c4b689bc8c87264c4ce82d10f75164e05586c11d3a21b425f85df0b26190c51d8b1303b230a2321c5df10ba1a2c4b68a088b270e545ad44bf802e046413b88d516c2042c1c7c9350a262c5a13bc4b10155005e05586c1002e1a5413b86db0d9e190c30886c101561a5436d86cf09a212ec2b28359095e12fc326838f0b261ffa321c0170c8609da3fbc9ed19f22a1a321c6c101561a5436d886d0d9d09de13b882b0fee190c00b8683022e09dc172810d06b20bb433b868b10d621541f9889f875a21ce28287c909fd2156341835905ca045c1eb8855128521ae1ef88591415211e0b2883790e60302321c2771056190a409c69d1509190e13b87f7002e190c51d856b12ee1a54360811709a21aac1ac8f57078222c42c48ed51d5d190e13b87f7132917361e0873e84ef1fdc00b86950156227c36b890704ee1a0c16782eb05ca0d6408681170782176c0ff83491c7630dc41b8f6b1d420d2c2e689e503b228e22e6c43d144a24744e9434b82da0da213bc0170d2a02ac44f86d7120e1b04268811706b209dc355872309760fca13bc7f70d82005c34a889f01561b5c483811709a20d6445183c1021a262c4bb86cf069212ec2b28e2311060e3c1a58643015e21ac423813d1d423a946d68277102637f403f8a4109161c0c2e648a38bb21a8c4f8489f8fee227c00b8ba309a20d6452083c1129e173244fc0ab0d823a74308801710db11f439f461f8c3e3b42431c0bd01760e0a42bc20d063d20de4e081d91421205625788629027228c51c47f78232005a3f6c84b0d5d1f1605586db06de353a3b0c33712d514be4368826802f270c00b44cd89960bfa235c1d71025076e3b080aa802f02ac00b82cf0cde0b7c0ed846b0dae241c3f6852f148213344f28b3316e207641e6881515721f12266c7f7097611d44a784cc88eb0f3423a47f793a62c7c0ec8fe28fdb02ac4e58b591636287425d8af507922472297c16d097e33fa235c01703b619bc360852f0c221b3c2358b6116ee1ec41e68b3a88d702ac36d82e50d0611aa297c0ab0ec20b9416f852f16ee1ec41e5854d89622c5a297c9cb143a252c532446b82da26a42a687f683b702ac17282df0ec2076c2ef852f16b5076e05582e50ec20b7c16785df0f761fb423584cf12b2076c1e589bc88d711ac4ea47ed944e133c0ed83cb14111eee50f8cdd03b22732297cb73099e14ba235c1d9113e07644ee8a4e872b287c67c8a66802f02ac00b83950ec21eec3f68b71099e11aa3ffc0cd06e20e7a3f6c017072a1eec0558761106d1eee00b839516c11d862a4893a872b02ac36089ff1d39005e00b83948bd327a40ec8a3c899b17a440a439596c2235c4c58b76802f25dc05586d3099a0e541a285650a9e12dc09180170fda13a61b882ca899b02ac6a2833311ca02ac36986a31a8a1b0474e869109d2235425884810aca062c3ff88d9099a14be34585c10796215a274c8e5131602ac36986a30d82351434888d5096215942a0835d02a21ffc46c84cd0a5e076c27483cb0f761d844da452f83b613a41e587c10f7617943e68c530a5e076450048f786663512472c2cb0d821efc1b089cd16be280c56448d98d0a141461185a70fb12356055833f1a89227e1e58974906f2ddc4fa8b3a90270c9c17f4553843e0c7a1c7c165071d11d61e58aea88d72d645158b32872318542a940c1896e12a406640ab88ea02ac5be846b0cee1a0c1c884750156204c08680c111ee0d647ab811707ae250a060c0ab08d60b9416f839108ea0302409c0ab08d60b9416f839108ea2352235c83717c6204c055846b072211d4086889f0a3623942f988d8913f02ac23a8391102603060608a34906f0e4423a80ab113e0b7c17288d5021a20da44fc39108ea02ac235810d1026227c28d8928913f2b5c51a8953193e2e5434d85c5171920de51a80c10be6146c4724813823211ae1c884750156262c44f88d5106e1aac51a8b5116d2204c64f8c770d3624a42358b8c91ab28d441b80c0913f1a2429d86170216227c286851b1215227e5a88c7f16d120de2868b508183030453e47a38be6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1aa410a82dd1e9919a615086688ebf3b347978ec28bdb15e43e1426184c209242f6875e8f3b1e741a74cf99c3a05046fc4cf58d1e3b9266ec17f037d10162438404971318245c44cdb804e137c0b9c36902e60d9a66cc28f06ba069406641718ae6009c1768a390f0a0d7424f817108b9335e30683ed1b41333e39b8cc384e632ee06f809e994f15dc0f58a28994307bc13742f585ae0bd264fc6930d2a33cc3968cf6992f08942db4c8b852e10fa643c49f0ea10c26823830898ef16dc2f04c6b8ca632323e3cfa70f8d09161228a6c98b711dc0708493098931460e28c4784f6058a622c09304e930de10b82409853199c3368c25885213fa611c6c9183715442b24c178d9206b42b24c07980e34e4686841b047e2f62603c417083a343c11f8bdc97e31a5c3488695132e1a4c44581d917972d3c6c88b7a95fb14445e54af195fa36445784bcb8a2e2d0a5ddc6930d2a1c925d9c54f1a812d165d986c90aca1544256490d968a146c486491b8a1a145448d491f8a1a145448f4bb38cce19b402d805f0a092ebe3458826975703bc6644ba186c63dec1c54b9b811e09d2542c29b15092e163e2802a97071a2c7874b7586d2049c1b3475b80361d6a1b5c0d906d522c6458802a932b069c4ca42d585aa0bd20adc05101b209e40ad40218052008400d80c496e713445b8c6ab026e1412022c04515c926b647e83af0019189626889ac8adb012c1ac43c38d8231141ae41df894a2caa009c5790c49001e12f8013000e1d2c5d4853f0c96077c2b683c318c12d8e0218ae48bf703bc2fd4287864e1f52104c287041100162478004967b034403346699d860d8c3344b398db62cd611e83a096670bf41d04b3180620192595c2970c651dae2a3876a964f35ec0a381411bf92c965928147028237da592cd790286369a044c02f01112c861d983f2963f05dc1134b118752121c1ff4b0d805e0192585c0bb01921312328c4930ca12c0e00c8b0286a70b641a94173834e05ca582c07d00f63722581c02707e51c56014802705de1c8a2cec59d0e292be60d58eee92fb00f409148c991922b4447881b312d12326464897d0362248a464c1bb036e2322577c5ff19e92bae365826e959718241374ac388aa0da255cc137029d2ad607f802a8a5f1a2c29748cf8d7e2e22466c6830cee140a2a1c543119e143446647d79396276428788d08a87146c28a89c482bf150c0af8fad0fad200e31d88030b112a9e7658358952707dc1924a8d88b60d9a545c4dd0a090c9619287d4950b15ac2f28fbf0b1517ae72185ea86e73c241b94a81809a24f253cc477177529ce2d78ef094e312347744a6d890e0ea41fe41c18ab606540e04a6981ea332252fce53060e3a4a52ec0d900cd29562bc8a388e33123c0e2871894a70d040a74a518d362912527cc171e6928f63408673063d1fae6ce85a31b5513c601884f10fd528ee44e8a398c0610fa312c5fd0c49201e04d8806946f183c6d14a298c162a2a325c0d50c9528963008cfa94431b4c2b24a1b8d1e3b6a506c6a50da62832372c0d10dc920d636d8bae8e33168c38c8834941701ec7b74a019f5202aa1fbc68d07ed0b0616082b1019927fe01e807693ef184c31d43f180960fc24fac08f1bcd27ce06380c90c6527c609c89e98a0a23cc28149d782720c7a458c86d1161274e07e802a83cf15dc0f3820d05ce07524e7c1ad070127261b38369101a069c06648dd826a053a182c8dd0609270e0c580ef1805270602581229093212457349bf805605a44c349b589b60efa4d9c2e5108d11be355846e84c3092413049b18a9224e24d4cfbb049d1896312843e933b39ac73d825b1bbd266e2ab8867132b06b41814993932639a46ee825d1c71264e4c9825904be37624c9cdcf04b638da4c5c24f1f7600324bac16b0bf5259e26c8d3292b31b3c81b818a92a70a4421f494f8f622dda4a5c1a301ea04f24a2c39d126706940bd437f86fe062c49980ef2002012c006893d875e00aa499c029004a1afc0bd8f93019223f6605800c87770eec22e48dd91fa145c46e491d8d1e367a47ac673198a042c27f81ab020604f231bc2970c6d23ce2508364916722cc4f6484995760d8c54347ab90921eaa472c71b06d1059e0b3841291bb2934528850d14a907f608181fc91b31aa4436868491af0d8c55a45ed8b4217b246ac3ad111d03e618f80f90d09232e05e80bb070122ce5d18249157522c63558e0c9147040c0154895936e14344d9488f85c20b8c015486f8d12212c437486d85ce21b2445c9bb13b2142c4e5486d85d200aa435c497098502de0c480b690ab2154479851b15dd215628a850d11e9017602a805c8403080444588dd169120de35584dd05d21a121fdc837061b0c341fd4849957e2b0c1e38ac8908f1aac7a6483f826e0c62182c30514c920de58b8b610a162e1a3d5cae715ba2b2456687ab1e9520ae7498e7b0712388a3ffc36311d91f160788e0c8f7703bc0c547ad81ee14123bbc0cd011e09522fdc4e1082516f64e48f34804715cc301843f004616f40b6889506b60a5c0d687b48b7b1ddc301809b03e609ca011c5730c0610fc1d5849f0d2612fc0118677078a17ec3bb8693078a15cc30183ab087e127c25f8ce3107e3bfc2de84c88eef15cc30183ab087e127c50d845c86e30dc43d645fb897e05b444a835b1c2a) (ReplayFast.packedGroup 6 0x1bfc52e40598a461172000c00100b222b42e5888490b310dc3f9405994a222f42ef8c5d14a201640008883067e0ccc4328859000222043458f9a98bb29442eb85d5110520ee04d8ddc80b715a462e40599f26016c02c814f1075297e52f8dfc9f27016c02c8b269f2318246244f8f86ba0d6c34082e5035a1c8451c4f8b8d16391274bc3411d2d3e2610f8c768eab1a543e284ef1dc9007e013801f0eaa0a1a7c3c2cb02f53e163558505198a19ec341846e91631a2c3468b4e88e30f34238446f88de22c2270c4e109be00aa7c1cc351a9e0d7a7becdab093e28e27bac6030b0210fa719c1451c65250606c805104fe123c4a04961817603242644939927225824dbc5110a1a26da5c2c059007a2e127b7c4d90a053da65b0850f170d3d761be894306b93d6607384c89927110c6498a6c9eaf0f3449b8cbe9eab07cc6dd4d078ad2341a039c07304813d0e268835916e63d0c3124f5380ea2ae27a6c13706620c727a4c64b1fa23ffa7a1c3ad11e53d062688b731e1a0eb41ac4f3f96e6109439f4f398ae236ea798ceeb0629359e24f845c92d315446b34353804e0074092415782ae133c1a9478392d21cf21a9c78306a53cbe33a83bb0a09256e436895a9e3701342ca872c90f310a443c4d6983c607c4015476b81b60a9c3b581c292d33f3c3974939927225a24adc6ab1f2235a2104c4d11dea0d620cec19d041124e61b1895a901313641b384d9127220242804f198a921592786c101022200aa66ec18f19b93b5e5258ed68ffb00cc3fe4d038d2a340a66dc45119b5056e03e815a86ff1b041bf41db8b0a076a00bc585002d110e24384429e131b6c2b2464981ce1922586c0d116192cf60178b3c94f3124c53c4b0580f22c12778c4d10ad9068e0d18f7499570384655499b893a266a4e4c4d9139103e617480f89ddf17f41d54ee98c1209ca4b3c6bf12cd15f6173857c9dcb01247a04cdd81a63372771c3471a89022612d80888f7b014c0ce87bc9b27124c6c94397872e1b3a3acc1430eb13b7e08b810509cd3b6e1d68fb490731a2441c4a958d12209c62086eb0cb2341a30eca950d690a7614e861d0c793b6618784468bcb182445345c18a7217042f2865f0b113b5e69d80aa99631a4c65846338c1e229a252c4a50c6534ee3078d3a9dab1a4c7ae4ecd8c123bda507ca0f0f1d3b2634585691e1e341a763c695151d365e30682bb1b2d38960ec8f1a9bff2e745d28615174533e667c8da885af38946ff81411b5d001e0e2805504be00d403c874b000e14fc29281dd05ae091a760c6a70a091556190813c82cf15540b340f781ee0bba512c45516ea138408f804b00862892328c6510fe53af628280ed10e53abe1208ea38526085a3eac1a507050cae19587d48e63055c0d883631e921cc41a94d9185fe19dc18849a38d1a268a187c4d106b2012c1f9802707660ebc1d684ff0a0a06ac0a58fa5027a0c3c0068d369497180469d49db86de0b9452546218bfe36422cec59d0c4215644ed4a4f8d36293c31d459d8a1627321e8c03707a216740454a058d1e2812750cda70cfe2b0a74fc3cb07ed188e34786229d330cd45b74e97858e0e826bac141028635d2744c191037d06f60a081bc9843246c2c18f2b0036047246acd1119da04e4610405f80be23525ffc48b17fd3a1e00d8025023d39ee08a810309cd1e2e025878a8f8f12342ad83fd0f8e147a739c363157d39ae214876e8ffb10740e087fd109920a620c88289cd3010c0c54829905229b2732c05104f62502721c20d108d38ee0798e989c73153c24a85069c6f05c40118f9c9c530cfc5e74e1581de05d2706c0431f8d382e021809e9c0b1b5c5df483f9192388a037c6a7042a3d3441f813713661a0c33e866f0d02140c28288cb094206b420780cd11b20a3c0378049048137461d58273093e37426fcc6011ef904ae3338671025537de30182729bdf181c5474bbf8d7a2efa3cac6290f2937b6024832486530b741948a4a9bd7196c4d14de785ba0ca44234ddf83de0a1a6eec60f04e9246e013801d023924362498f969207246c48649019202240c286890497e71b6c1ce418797e6061a6e7c6090c1e1312401c569100535be0738f02964f2c9c6b74dc98d82406c1c04dbb8c1a0d7a6d6c6d918911d3e075874e9b57180c1d54da788aa1f0a6d2c6010c1e02aa6d1c6cb1b43120c2b7c0e10139098630a856f04c111e623c883c8c930a4432482cc97ff0e9c5ff49bf8c5e18d424f83aa812f025c4df4d9f889e18044124d9388e613122cdc59b0e0d36462b9835e84030eb41004d8d81ce36322dac5ab0c6916c62d885b50d0936361489012909b035c0a3806484130c1c42682089aff0c1c1014bf7874e1112484c19304fa1b8a462c72317ed1946239865090ab099c8034201884a21e20c0c20110aa060428e85171211230e46188c50a1a231a6bdc2ff1af3012408f4b438a2a146c5a14d778c120afc6504ab195ba2ac41b18a7e9ae729f456b836315591ffe47487ff11e135be7118d87028a37b24edc9ed13b614344e64d6d979a0e245ea4d6b8be62a1a3ebc5430fad35a6436831c9acf04ec6884c4b81a2312a6aac0430249353e02581249777011c5dd4d4186ba069416548918d022242699c0e513fd349e5338aa306c62b2268dc01b00520fd2642c56f1909340e26885f699f7)) (q (ReplayFast.packedGroup 6 0x16fc2e2824a8f23316418246f7a0a60d622c9ccad0b263164471465b8d2e134477881070bcd092e32d833d19f6092a32dc24b0d520b7410a8327063e196c07686f68cb7092c2e5865a8497092c4098a448823144428e890e8497104416e8215064e211c20885cb04951d7e20785b68def0c940f28ded1c7637b416e86a9064e085418d8fed09ce103c67681df1ce1092e16e86a9064e085418d83610cb60c943c881d704961bdc3448c410a5e19744f08aad06a22e4237bc51d125227bc497424b8f220c9458989bd15321b9c12482370495196e16e86a9064e085418d831f0352372432d86e70559196e16e86a9064e085418d831f0352372482088cb0cb61b9e16e86a9064e085418f8697027227ac265465b864e173e4ff82408823172c739865b082221642e78113203e1d7c3fc86e707962a0c52389a10f621bda42cc5110ff1173e80f85ce8ff3044c80f8aa316b6273453382490cd22b242e7c10f1faa0ce48248bdb081e40a2208c5cb1ce610442e7477f8b2632b237bc24914d621643fc46e78d3a1abc408881b0dce1b0c4f388d715c11b9e3bf87e71a3e412a2e7c5cf0b2714442c944118d4e13447788359020e3af420784110dee1b9c1be89ad0d2e017c2f346e78d2e1b9a37bc33700be133232dc5cb1ce6415c089830d861a173e620865b0d3a173c53386f714f9415e2e58e73195a145c28e8922a063009c20790309303103c81648d78542235c1c5458b8ace1a044c0858a9f3f310432d869d11d23e7c5334085810a244a7efcfdf0559412619e888f2091415626a84cca0a70f5c7fa504f9e1215442a784bd095a0dc415a8fc8841f083c0ea504d8e7e15b408283d7128635a41ae818904d9412e5ad8aa31592157c4e65049956a009426650478af626d2822c1ad17b51ca619e87288f5b1eb4342504385763f5281fc3d70e7d40f60d2872094ef1a7434d8a76958b04d44ca8506817302e46204a2b958a2a7a05cc65b0d3a1a6c05c8a2b14b12b165308b4d138e157c5624a2b945629da296c4cf0a5940ee5a88515125129be5ab8515125528665ab850d17010a161428a1894c729bc2868a628ebf1d7c53e490b9686242a81cc4d11d7940de81581e5114540d62a0880aa067009c818c4db10e540b634182e310e540ae17f8115111d40a60d681a90a0d1f5616f8d490faa0d72813c1071f8540961ee902385c23fd27e1c6951f854086801840f1d791d7e56b8b9113c22ab4124875ea03f0cf434b86c105be0ab40f281f501fe139c2fb501d87ba3d1a80dc7c5023d406626e89f0a02f07dc1435015857622125a3c60d1ded247e48f8b470a36243a2bbc5750aee3fd268ac0bd0196131a18cc4d112d104ce099837b063101ae0358d1493e31aac4f850139d061e1a48cc4b90956033241bcf2b106d242e48c850d1215403e1eb8f46a01b1344284416789b2059a5bac4d316e9402e2b6802a88c70de41bd80cc87c7118c1f1809908913fd608d8ff4a01340141ac83d91e19401626a8f0ca0073bc41f9873e9ff721b418d4ff9835a0332037c33100dd3fde6e488fc9feb041c015479186de0cb43c84fed85ba275c26583249fd70b7c79181e503ea1a5c3608e3b0bee179c73d810701fe3f8a2fbce3b0bed3fa626d85e69fc70b7c7918fdf83ea3f6e1ae8fd981de047a7ebc45b1b553f561a088849cc7103c7314fd38af2340a7b7c5491edd3f462838501081e2eda7e4c6db073d3f1e58b8e7398b2295a526c6db1e31238e526851511c52a26315862d019929267e38a891491018e018806295133f1c7398a889f8f2a641b18a56830f021c0c34c618d1631827e2c21105313f0e26885e69f7f0abc7ddc2bd01993ee60b282c09f6b08d41364e1b8e2a0fca592cb251c351d56071807682a70b1c0a9400180021d527c2c0011f09138600084e088df00042374f4180023d02772c0011dc935a60008d689e1b0004786495b8002256a7aec0011eb93b7e0008ede9c77000471d44e78002139a2f3c0010bcd39ee0008e7a91ab000446a406f800201ba3cac0010f29025e0008096918b00044624a8180022a026c6c0011b1933660008cd891b3000446c495f8002257a0a9c00102a52a9e0008aa6818b000406242c180020b0255ac0011569274e00089d2939300044e4493d800224f20fec00103f90dc600083709e8f00047a3488f8002223a060c00101812056000881490db0004436477780021dda253c001094d132e00084ca928700044a149878002261a373c0010dcd3dae0008f6a906b000441a4439800210e23c3c0010f0d1e9e00087a6810700040414ee780023b9a066c001019912b600084ac805700040154ecb80023b2a7d7c2df067a2f3a7d6c1b914713ea634b8bbe9f470e2c14d8ce29f3f14544d14f9d8d2e3b4a542c60f013609ca31ec6f9150a18f27cdc1d7050d288e0008a2308aa17f41a784b90f0d227644e8daa9f2f0cf41564b078c0211546d3834f0af21e2257aca230cfe369a546caf508ea2c1a3c9c00109c22a3401541b9800206e2394c0ff099b000426644d78e521e4c26b4f93811e02c26fec6030d9d36b61ec83589147000408a88a29963000430180b11b560d3c3408d411b1931767b085e08e330e9438c433986722fca5c1c1d7117b2e0c5eb48ad8c0e229a442c6db0741220e3038dac91031b5c65848659f66) (q (ReplayFast.packedGroup 6 0xcee0fb88b106763e7c5cb46e7974627bc5cb458b80be0e6e81f8ff4868b08c4117433b9e1e162a117c33705fe0c9402f81f98cee10a481641ed90963cd202fc1f900be07b419b8b3883f319f436281ed1e4608bc599405f866e07b402f82370649017e3b0805f021640dc00e80270ec207b403b80bd01760b1c1d083990d96371c1c281ef01563fac0dc8ec680bf07e40f686971ec207dc77386770d020b845c2833b0292141402f835f0d962cd219dc03d203601dc1ee82c7101e0d7a0fcc1ed046e07e20fec7db0a0907e60f6869705fe00f433b868103f21b541a28447203507e617f81ed007a223c156822b047a17844098399081e0a5c814838483db0cdc41a81ed0dce042c19281fd03f240120fec76103da2a4c0f68ded05ba1b9c19b8103187e3bea0f6c337106a0cdc37381ed0cfa042c80282ff03f308c419d41ed8dce0cdc0f6839b03fa07e40818ef91dce042c17f902b075a19dc439439b8db23e420fec6e7021607f40f642c983d2228a0fec6e7066e40dc0f78bcf057600a401384db0cee0e6a0f6c2c90ba20b2442f8337100a1b9c19b82c903fa00a42ba801d004e042c0f682b5058e08c47b08ab30cee40b402f8e0906be2724365894519fd291e01386a7148d1296148862f094a398a0f6c5ff1db22bbc4a982fb03da26fa751cfa901550b2619b82c91d461b641d04ea38dce0cdc751811502060b2419d8efb8d2e17847f490369d471b9c08582e30cee1a0c3738337206e30fc751439b8736090443985af0bc10b2611882c9066e1b9c17f810b2056040c61f86770d063a8e751887297e71cfc39190028dcf0cdc3738bf311093a8e20785e097e708c45f94c5d8e7e0eb48014bf38dce0cdc4428bf3056a1b9c19b82ff1b8e15440d488cc97e70cdc5f986e694a723cc46646e7866e058419b8c3f0dcd220e22987848dcf1d843738883202e1782373c6e71107294c4418f7e94a731747518a5318ba0cdc77d41ed8d2e07b277dc6971b0a012417d81e50b4e17da6c2c5af048131766c28a538ec2294c7bf8c5d0d0619dc1718873021e4124810833715661782529c5c51efe294c0f281f50d4e1a5c17d8e3b0bce03fc75e4a539fd61a9c19b82ff0d060b8c439810f209213fc66d8efa8aef40842bb85e08aa7333c2a946e78dce0c9209ac13514a5409e3cf801d1ee323cc1b28f710a053a8e751902183ee1782751c33705fe09041708ea29eff1d842604cfb99f60e62751cea30731017e025805e84670c9416e81370d56154a113c18f0322089c7bf8232a00b04640c0829e8c9b1594073864d092e13127f6cf2510e6009c1b94fd58d4e047c71d901b01da169c28448c19182144c28e89788ae31af42bc85f683db07b42b885f69acb35941d54fd38d7a3f4a3fbc7f71f2f272c28988d09ee303243994dcd804e0fd26e3c325055a0e1249bc93713c935d66e38d751b993d5e4b084c1004e114462d8eb49d1b3b740b1827b1d193d1e0038edc9e270ebc7fa4f0588a64122774c80f07550e6e36a85c907353b66310893d0f09166e2cd8c309d8f26fc21f4eaf9d4a3bfc4df857f1e253a960dc843e86770cec36a83a09ccb012c1fa4deb85fe0b841cd4dd19c6a374c12e8e46900b20141cc4dbb804e007408f480599f6258440284c89567182c1ed8ab283c3166c0f04d85892a3d6249bc9cb126e277a5aacb5516290e6e757839a9af7046c03b4d79a0461332683c3e709812a7e0e28007188d271e54f8249138d24de1e589371a3d06ce49a8b870366263a5b3c2491395055e4c18aab14f6055c5b34cfb81963dc2667c2ff00923c12205c40b0d4e40b428282ff09ba35e24dbcdff136d16562ca902505fd329e77c81f907c12fe649b8f628b831a342e04bdb8ad23d5a5cdc95f10da34da328c6510e7d239626988e5075e0da258ccbef09ce23624b1c827148a1bac4b14a618b7e279e4258a44813f279c04f8ee893f327e4522824b109527e662c883913f123ee0fc8ef905fe043c47d42db85b62982579c5890cbf197c275443988722e6c0664aa3867a2a8c33e8bce95c307dc7cb4aad994e401475b4aa38d2e18240f782bf1bde043c13a89e7013d2a3e1ae8d411c2923ee1ed888e91cb134c4728bf88823104447d4a838ae2340a523c40f10e528a65148a31822e04144af49e78c120b1413749e196a62c646838af2938b19dc81649b78c5e3a924d6c677205a101c44749a18d4e134481049578d2e2a3a376c60d03e636ec3768575022e3d1a2bbc57714511ca616f8728921f1afc395408981a20222458c689116124266e8843e8dcb00bc37248f58d463b62471c0d91cc9195e32b8dea91230a5c448419b85ba35ea0afc19b02bd235e33f88f4905300cc414488b81b62422144c603199d0016144800485731a3c15c47f98ff2222a0fec1fd2055225636b89568ff322544db851713890f86025879e861b1824763424b8ff2092c19e810f07c241240f78093179e19dc34181130216377c2df85cb081e0c3427f85050aa2153c49f80cd0427084c157824087c3092c2df87f9067a044c5e786810b960fbc6ef86770d06043c1869049081e0f844da430d861a39ca1f0c4ff0a920f82049c60f0126361242ccd411461214608d86c105be409a409c6a70d021d7c44747f98496377c2e58e73195a291428e869d11d11ec642881628497) (ReplayFast.packedGroup 6 0x41c0d486971a8a1cfc1e08819134220fc59385e11c0a27e449388d1118e24143458cf0907f1ccc60d86d7161520661ec8d78835302140d48bcf03de19dc40c879f008620fc18888858d9609ca40cc1a9179e07bc34186771aee0b8408d8ff5103236b44428311113f1b2c447ccc304dd22162f0822d8cee26020d4c22d03521d8616f8fde835308b40d48885010a1d842ed883f830220fa3b0c08506fa27e434b858f164e1ffc44782050baa17243b081f5023e3cac35187c48ec30bfc3cf86830cee0b8c00e8760911f060446888eb11ce24b46968c548b1f3a1c0428ccf0e6619dc17d902d0176163a442c03d101b08dc3cf458f818e163c6c28338845b02140d489f9101a08b416f82ad06ba1f540fb84c302a202f46bd85db164e231c49088ef124e1a2c6ca4249913e223a116c80d0bb602141be81a913f2041c11689511ffa04f459387ff11a2231c475892111de24b412481b71c3108b640680851a6608b4437c6970ecd204e4fc87ff11a223ac493892d0d160d42116c37d040a2c7c11c822d02fe24e2406c86f046e21bc0f28ff50352009c0f281f51d96221459388130d462032442c02712c204f2437c2ff10bf041c341867705c2204c7fa48198d0640941ac4813913e0d62406c9f9126916ce1158812835306a40f786030b661e7c3f6c04304e51d8652988728b6b258439945b383522f3c34182e11fea19dc3408603066f186c75e41a98352176c2d941a983521fb419b86010b6a17240fa811f01e6009c3b088058d463af23f6c5b30bb613023d9c68b1f951d867428bb7069d16ce0d481f5066e16d42fe87610302079404287b3005603bc7ae8237164e08c410f85b28f67009c08f4761999e19dc340888f205a186e1da83aa8b6b06a40fb81f503ca178434b85b5111e15c22dac4db148e178219bc337035207947fa85fd004e07d43238ea48b6720ac52f88e0866f06a40f281f503ee0cda2c7c0c701760b32261c94b0e6a0c0a19bcff50afe3b2c35e869705f615c434286a30bc106a617f80f10d0619dc0d484c3066d162e6da84191d59130e4398013204d0cde0d4879f007a007404282ad05fe1a0433b868301e20cdc05d813d0986274219bc337098728942604339859a30da19bc9fd018e03241668c110b6a09020d4c2ff0352409431041a985fe0ab41708ff503521a0419b85fd0756115c22982ff0d0219dc2fe83ab0cea03c419c80bb09850ce609e855720190cde17f82e11fea0bfc3408337076a103c1d585e10d96111a19bc9c505fd08be6298bd7173106a622d8b7482af055c5a74085810a0cdc117888506720ad402f8075029e06a41188dc68acf14e437c863b0abb2e7c4f78b92845f0214117852f850e087c6f3422f845e02142b3876100be175c08985df13ce2e946ff88b118c90e8627f833b95f21412117c05f045e0214394857f080e0cec22d842f13690cee117808505be017c3948407158a009c085823382ea0d72117c085066e08cc3b0822f05f602140879049004e1af419b86971fd20cec36587b28677021408790490afe0e84782833a845f3c8c042810f2092017c03a83370a5e08bc33b8683080e13fc822839c8a5f3c8c042810f209215fc36583ab1e0a0ed422d84570cee1a0c7978af909fd0d162c7800c810b021419b8345110908be143805f066e172c6f540878b660a4c59640858ec2017c11781e503ea0214043858b06ea172c1bb85df03ee046445881d70c3619fc46a8541094e14bc2388f0f100914be0fb88b10aba07dc458852f1e9e2df2297c1d70a5d186e117858b00be07940fa80850b96163c17d869708dd17ee0dc846e8b1f1af431782310151162e04286ab045e0bec19b821f0635154e22987c2810f021411782fb066e1aac04385528abb3d3c2c540858ec2021228ac5151245116681d852b14dd0d362bf834c874315fc1d54085845e07bc0f28085114607d471d83a10156116422d834a874308bc0f781e5010a228c02f84070232159c1a2833708b20e842ef88d70bf618bc6ff8471116639d21d0c085020611640b3813d045e07d40f781e51146017c20381190ace0d140fb81d7066e235c28383a10a82059c20387ed102220643f3861b101a26d41e0858f0aba2df2406c4510a6a0e6450a83848bf7116c774458d8c2a2e3222cc22f03ca0214451805f080e04642b38345066e177c46b845908e226dc774845707321cd461c850688b3021408c822f03ee159c22c458b96922c8c5bd8bdb16fd159e2e5805e830f061c4f64085810a021c7f144719ed224d222cc1d710de0e86485852b120506ce22c880c830f263c0d981871675021e11781e50b15021611781f503ca0d1419b83a10b16017c0f782fb199e102c42f86d5046e021c5128b27126a021448f8903149e185449740858fda02144084087845e07d40f28345066e0e842c5811f00be07bc17d8ccf0816217c2fd80ef1c760da401386cb0e36021c662833b9a2a3b1a043c22f03de07941a283370742162c0fa811f00be0bec667840b10be17ec0778e3b06d210dc362869709f2406c2b3822f03ee07bc11b833707421b5445881d7164e0cec3eb89011186021c2c6892708e224422c6c90b0b1a0f34489491f923e24c242fc3a119f6047c365885f0aae366a42fc027018e02ec7fe84c7085e11247638429198920164858bd71205)))) (q (q (ReplayFast.packedGroup 6 0x55e4fc884905b102e6036810f0172055c0fb8ab32091055e0368071017206a408981571a8a0ce2205c9ef1e221ecc58983cb0ad22d4a19cc08513f222c46ff89ed174a18fc57341a9821e3c14824857f0f85055e2e4808500da02e40ab89f9022622c442485cb05b2044c45888271e661bac4fc88491f8e06a40eb89ef17450b8e2a48808835322c417f82cf0dee0f820abc10f1e0a17b205cc06d010a0df408780b90baa07dc17f80ff0d020b8419c89f9109216fc30840b980e2351405c8b97029b316453e40b980da01c4089814d0172055c40c85df030b075c0aac68b104e27bc78886eb02aa27820abc9f90d16209c3758ba316c2213c59d40b9829a01b408981570bbe02e40eb868b104e1bac78887b317ae19643308b2f188206140d440b982ae177c036814d0d16043c08982ff059e0b8c41386eb1e6602e42058af3030b13941e68185199a2cbc62c8a58830b0614597869f14b5102e2ef8500817302e45b08c7f16ed055e0388d450bc205360368113010a05342e485cb0d1627e44138f330dd621247e3858f1e0e1a2c17f82cf15e60f820a6c5cb00da044c2e48fc7029a055a171c68305c6102a0a6c1d7029a140428884751e21055e04285c91f8e01b4089868b021e0bfc07f86830816209c79981570a02144423a84eb099e2dda280ca6718b22d820fcc8490a2206a662c8a6682af0fbc7e3837d03f221242c78ea8829b055c2c78f1080e305342ed814d0bbe17542808b0900e205342ea81a90a022e540428d730b9218bc1be86e716fa14f435d8a2b0a163ac4295c58d172114060d4814d010a177c2e4862f06fa1a2c29c86f90a5629245aa873103ae1402398c9bd1c822c542e38e6e8a5701c404281a90d1614f435d88271e661bac29586f787962bca373c68d19aa271c5a6452ba096299a280c9ef16250d463178b55137a3904737825d1bc9092634082488353053403685c90bb6319c35186cb03520d440f281f515690d4617f80ff021e0b8401541a9804e00742bf84db1d8e102c1d580c701960ed47f7414d80e202140a681d703ee22c40d489f910920b6441386eb18a62e8a0d4c50100da06a40a642d9955629ec5c782d906a114060a680710a0207dc0eb852b0b96195e4588b97104e1bac7888bd7165d14ae28085cb13cd14060a681f703ae01c47e385010a56195a357ccdb1569195e4588ba3104e2e5c3758d8b16c119365eb8c1f173114ae326852a8a0314ac2e280710a01193635e886e8a5705340fb81d70c9a1b9c0a6852b00d919360a6806d13f214ae26081a983ea079478287c30afe2ad20a6c14d0bba0534042837d0a5606a442485cb0c2337fc3178595916639ba0d4c14d00da0bfc341810f01fe06a2295c14d00da0bfc341810f01fe27e40d4c40b00ea0bfc17086770d06043c04285cb03524124208c40709fd053617f82e10d0219dc167868300da021403884110ba222c47e3852b109205341f08ba306a20fec74f43c7878e0f2c594414d810a21247e3810f01fe0df47778249081619d449e8b970b1e3a9c754841b029a36c22c7c3c907962c6a295c5c50a03212c3c88c4088230bfc1708681059e01b408780ff00e2104428084c115662ad2280c085109222c47e3850107c2209c3758ba31a3e2e5a280c249098110464fc824906723f1c3c881f8881705cc22d904886a32aac1a889de87c314044e543398c4217fc49e83aa84933c143e141f98d123cdc40881570d5e195c5a84157952a3a7c58e4071822601b60ab876100da177c03881f9179d01c603685dd02ae01b403881f50672092420589e712690ce60ab807103ee07d40eb808506fa01b4124840b067208dc67c43399ae621242958ab080e30ce40ab806d0bae22c43cf80710b1e102c79b8811126a2624495433980da055c3cf80710b1e2c9a124c9ad199d06a60d485571e42032c19c41a9818e02ec19c415780da055c0f281f51d961bda0abc06d05fe046c4d6406d82ae27fc036880d02ae27fc036823705fe041c341867704920d620abc1a91a8a055c16f82ad03ea3f6c0ab86c10d2e1d9c0ab82ad03ca07d47658ff51b5a07dc4d085e082af02140d4859502ae2f3c0f78d770d0619dc1718dbb07c223342a88873094223cc1098fbb1b090f8665388191f8e1e7c02183e106fa252c4d8826d053618443268e93116210445b5893088232dac208464d9d2614744608513158e29945508731167d18463ff89391ae6212428e8d270796384c6f4817f1c5512be369831082af16546dd815703ee0bfc2e886830cee16fc2c78a531d79055e2ca8dbb035239946a280850b2a36ec1be81a902ae12bc47e886e8a032d641a88aa082af02141be85950b1e2c9c3ff82051b7606a434b861102ae006402184cd0d060b3c28086011025055e25b8fc7116236ec08f809d01e603bc4d885010d9618042b289f9125a15040ab896d1221140677e850109051846042837d0b2a163c59387ff040a36ec74381a90d2e184400c81f5099a1a0c33b88cd092e158c262864d017a090410b85af1d791846042837d0b2a163c59387ff040a06a434b811f118e3bf441f8610918f03cc6dd8e390a0e3c7c28148c39d3e2442395c6bd0e55217e4248dff1d2920fe74386970f3e0bec2b885e08b2b165442f8bce90331b4c6c84595820e20fc1ac8595103120fe34190549033) (ReplayFast.packedGroup 6 0xab481b81f502063fa2048c06d0122040c17f81f503ca16fc0388d45010a172c11b837d0d2e15c477d89f910920812048c06d021601b4116903680e301c416f806d206e042c2618bcf015615fc04881f90bfa0c5414a899b076a141a14ac16d09be116c1b441f980e201b416f8bcf015640dc2bf86c10d2e08cc0fc425d81963c52119c4db1c5d07e603882ad03ee1b0416f806d021607940fa9037179e02ac2bf809103f20d3416f89a50bc2101c261899b0a0d07e634b85f68123024403882df010a17742e581f90595024603880910bb602142e48d4903f31d4414b8f14812301b403882df179e021434b80910c8a3a8a048c6dd1dae1302038c06d206e0244038806d0bb617142e8823313f207e41e08119116209265cb8e45173907e6048806d010a01c42ee823313f207e42e885db1f8e0df434b8119172e2d841e58d230ecd08ce00e80270bfa3a920fcc0850ba217742ed8fc70b8a21245588d73023207e46938e031e95024603882330ff601b404882e107aa0a541d883ad04b9024617d823300da01c43fd836305c202144fc837d0122177c3fd8dff0b29024e5ac8b6715410246036811905f608cc03887fb06c60b84042837d052a17540498091172a14e437c852b0c75024617d808506fa3a3c17d83c700e208cc3fd806d05c2046420682490122075c2054091810a0df4036836306a2024426442498ff60464042837d0796092474a43c780da08cc03887fb05c20a5408586a320650bee042806d00e208cc3fd89f91092177c52485d51ae60b8408c8d2707960bea1b1c1ef15090bee6b9868b1c8a2ac2170c40f00da0b841d8810b148d0b862bd89b50b963d5a119c085046627e4038837d0982177c2e5885e852b02144fc837d109237fc08c810b03023ac2119c07104660d3212ec10b100908ce036845708b6009c53c84c701763ad2038c08506fa01b40388233001a0a5481b836304ba0f1a14ac06d206e01b4038823307720a547778407081e3a0c3b7429580e200a414a808506fa01b4119800d05c20bec2d4862e85f7177c1dc823309461a5c20780c71dfe0eac3658c670d4627fc3ed82fb04810b8603882e1078f103c31742e180e20eb417083b783ee1882170c0710b52101c2f04233876a40da038c08506fa01c4119800d05c20976303825c85c301c403682e106c617243174363a06e0ce62bf855285c30214119806d00e21a5c36e872b0c5e0b84085806d206e0ec452342e180da411c81b423380e208cc2ed806d021601b40428071206e114c4fc8119109208cc2ee860706fa0604698825d8c8a3122119c06d206e114c4fc8451004e18bc4f9825d0b9202141be88490dba08cc624425d82f611ec0c542338cfa081411b82fe84272aa4568836314e9031e05e80bf0c6901c632384c1093201c2049c68b0dcd01c668a85cb0c6901b603882df0d821a5c036872901261f6c1db8213004e02143ea80c7046613e41b3409f95e22bf45e54093842601c40368729004e0b7c04f809284932d7c6df8b5a813f1fcc56282328127084c0498071055a075c0368729004e00a4570811305be1b0408786971c76179c04f85df07aa22c41df85dd0afe092204fc07100da043c39482130126044c7d78085013e19cc35189b50782154c1fd89f907ee2d82109c09300e201b4394802705be021422887d5018e08ca04fc0291c760b7c36086971aba1c8c27f8da30faa02f436786071e05024e036809f0426177c03882ad03ae044c0878ae111621ca4013802905be1b0434b8e3b0bce024c2ee82330fe6116c124c9f91bfe159a110c027198a141c4da8cc906b9084e10981a900e1084e04f8d4500e201b4570901f0bc1027e038809f03531a5c22641858bbe130204fc071010a34543ea4093880e2b12038c06d00e2024c08781ef11f61834447409380da01c40f78bcf05c2043c04f85db0bbe20640c280930d5e41245e786770d060e8420684c8830b01b403881ef013e043c44f8d90813f01c45e7867d0d2e027c0c28def035212c42f041a980da01c40f78697013e2f3c33e81851bde043c82481a9044216cc10988dd018108863078683094a09ba0d4c06d00e22f3c0c2810f0491061604f807100da2a8c03881ef04ae02141be806d027e0bc40d4841500ea08844fc88490b960612110c06d013e01c45e786810cee19f4341810f0d2e180c824861b1dfa13fa0d4c07100da044c042837d07de3f1c05281a913f202e42f081ef021e04fc178859904ba088471e425d9c1a09b2110c257197637847368035038e07743a0853f1f661c0411087b91cb2088c6d841a980da01c40f78bcf021e41242f086030352383413a41a98c061a0433b81a9104a0ed464b41a9857a18ac262409f80e2027c5e781578cfa21ba04fc071013e2f3c33e80850dba3e72052cd731092349c0fc83cb0c39027e036807103de095c042837d021e04fc17880a513f2027c42484c1082a01d40ab81859bfe18bc7208db7006201a4380853f03ba071c737415780da01c40f7810f013e172c26040b98b1e0f1c5a740a580e235dc0388603179e19f404286dd189101c605c85db0ba202e403884b5010a01b40878113017206a42ee8fc707de0294458837d067227e40ab88490b1e37840c2858f05fe38f416783e11cda09744b689e4867301c405c82d98d2e38120d4c5c50171)) (q (ReplayFast.packedGroup 6 0x31ec21b87f316ed003e007895683df001c0b182d913f1058e042806d067e055c0b189f91092001c19e8205170e07bc6bb88b2840b0214036833f02c627e457341ef957624d454381bb0efa3b0a0eecec9173906a60c0887716e906364258c9a82c71af4437800682af06a4003409189a236b47fa400780da0cfc0ab89f9174a0214036833f02ae058c00382e10c1a02420b1c1ef023207740ab89f900da0cfc0b18dff031a27e45b0868d0c7d07be0ee806d067a0cfc0ab89f9126a263c0d881631bfe135c0c6c18d13d90776042815713f201b419f8ae682c716fc003415780da0cfc0f7808502ae01b411d833f03ba21245738a0302c627b20abc06d067e055c0f7cba503bb29840034157800e0edc0fb804b010a15cc16f82fd069a0f042eb85bf00da0cfc19e815703de24f401583dd07622d846dd834b03b907be1e0810701e603bc7938b61158607761c7894e82af012c4258f35102e206c37c86c302ae077449e89f71485077616f810301de0c0c1b0835082af012c1e08abf11e214740ab802b07ba0f6c6dd82950f55055e08386991591001e036833f02ae27e45d2808500da0cfc0ab89f9044221241be81dd1bfe18bc003841505e2081412b81ef1c822b9c11d8229047e3a0472e8db7054a00c42cd8066840b27e41024221810a01b419f81dd02ae08840c6c1ef05be021442c835d017a0abc0c6826d0312382a110c9f9174a0a5c34589f917462e744f68ae718861dea107cadf072226ba0abc1dd000e0214036833f041e0cdc11082050c0607bc0838156840b2e944248b97040a27b20abc2f902360e6c0dc81571ee90d461c5838d0542234c0d8894c866f083c042806d067e22c419b81ef0c06088455d8ae7150e3cdc3c78ba0866f01b419f88b1041e02141108849185908860ee89e6841f0d34110811900da0cfc1a88b61010a01b419f8351172e22c40038697041e0cda1b1c3cd1cce32fa107c20f14950d460ee884b00da0cfc45886b0869b0b7c04281ef0e6e0abc42c42fd83aa082c42c422185be0774003806d067a0cfc04282350452130c17e8107023606e40ea8ff520a6101c11042fd91620bf425889e716c22e5c19bc8270dd63ccc59d83cd0cbe32fa17ec8b11192279c4f68ba5145a2b9a170c9f913da2aec5d28ae7150e22cc334429793f22e5a107c4b10db9081622f8ae683bb172c003c06d067e001c2f040a5976e1d1c18a400780da08fc00380a500da08ec34b82f9023204540818e65075e262c7f441638c063282003c0a5010a01b4003816313f207bc12b81190b320cfc178823b045220ec0ee837d1f8e212405c8db11c7a396473e8c31038a09ec3d841dd80da029400381ef022a0be434b86c11cf6083c2fb41638c06024611d8ca0802f039c3f082ca800f029403682f9010a07744fc833f0232001c2ac833d04762c5c49a801706fa21240b1820505f20bf40be8697012238fc6da8f1709ee38040318e26802f130c4fc893505f6005c5928b9315aa0a844ef41dd814a01b417c82fd045204542bc86bd0d2e07542fb41639f2e144c5ae8a03158d02960368229046a08ec003833d067e021417c80a502c60df47e989f91092081432d4163810a01b419f833d000e08ec11a822905f2029408d8107052d029617c85990d2e22c4116816306fa3f1c05282050122169c2d485ad2036010c17081dd017238f47558e591cfa3d1c6f041dd9f8e22c40ee8b97174625b45b041dd86fa3f1c0528205045a02442d385ad2036010c34288b10c0209d427b81dd0fee0bec4988c1911dd0b863bf8fc682c73a1c17c869705c2130c0b142e18b261b041708935066e34ec307856304ea010c7ea43379f8e130c1ae8fd900860bec6f98d75164a097c49b42e19f8e130c36087370c023bf4170893505f7144c5b042e18a0e07767e385a9104a316c0ee88c3124d07766f98d75164a097c4f6416396160d7470a85490a0e16b47b7400780da0cfc2f0806d047e1664036833f010a1b7419e8697047608d411484c105c2001c69d86dd0d2e1664170800705be1cac36e8ed7030227e41ae8fd90086264c49b89ba800f060414f86dd0d2e0bc41be8fc7000e05f4624872b13f2212472d8e7f1c7e36d437284811bc5001e1be88b1014a396c73f8e271c7e36d413d81c50062058c3a58fb3000e14fc37f8de303ba0dac12b81411ffa1ccc70042e190a21b74268837d0d2e0be4083811b0e5627e442482050bcd0a5e3608fc2845b36ec73241f993f227b44fc8ba315762b9c2af8a86812307e4048858a83f33a9c6d8841b1d51055e4df820b03a9024620e84171b6501c67bc848280db02440d480910bba01c404884b5010a01c46a2815703ee3f1c0368697012238144fc884902320df41f780b91d1d055e048815705fd02460fc82ad03ee01b408c8071045a024416f810b09862f3c81b84070a0e0d740c48995046e177c0eb8b27095a0b2c147893511a611644ce422d83f20ab4048807103ee35142f041f980e2351404881f90c5e02144fc837d10bd07e60388d4500da40dc03681f902060bfc0fa81e502162f3c038822d052e101c258804505c2141c2a88eb485c3252c0c5429780da07e417f81f502061af40fb8efa845b15243c941f980da042c03680710d0619dc6a280910d0240dc00e89ad0bc217fc19b409180da1a5c04886c105be) (q (ReplayFast.packedGroup 6 0x8b634a83c4843b22741ad8a3b093e3ee210cc603147235045448ec6822b180c08a4205879a0f2457b41fd8db22efa0fcc5bf000e1a2441c8f37102216f20fbcf43030d07d66b284991e6107a61728f4c83cb13441ee89f103b70fb41ee8b9a83371f147c1418d8bee00ac341840f0a11061e77884d1123627c408e4167865a09020abccd72039055615d80a8822b059c0d982c104dd038e0718274821f0c243dc410b84fa0e243b541078512011c6fb41038a1a145207fc6ab0d0a1414189800c81f31c8c04840b78b4e3312049cecf1cbe140a048cf0b0fc50216304843880db055c656401f85fe07a47fa400f96f6260c0db8ad4800f001c00782dd0d2e02143538327042a0c6c57f813b1b9227ac09c84cc801f1a5c00f833f1a8a003c81b80910d820b7c1198e2900d9024600f833f001e02146a29037003a00a435185db0d2e001c16e832b1a56177c362821f08de1f6c18d8e6111963c0a007c01f0d460cfc34b80910d820b7c15681e503ea38ec003800f054a1ca2048c01f000e003c6338de701fe1b14087400f840a001c16e800f003e1a8c19f8186801f007c19f800f09a2041c6d684cc803f003c07c869701221b0416f80071bbe405c14381e503ea11bc049801f0372076c5cb40938122001c14381f503ca1a5c16f86c108de0c9c35590171bbe003c19b88370b063ef44628da30d9e181c049821f1365024e0c68dba8123003c04286970122001c19382dd02160a1c355811502060794049860702aa228c71d85dd0226401423788c51aba1f6c0fe8e61090612ac09d80b682ab12d40074093810a03e40498337000e0a1c0eb8ddf202e22c40fc88270aba1bac1178aab1716277c5c782a104c1024e08c8091800e024c04883370ba208141948007064e1aac0c34091800e0a1c0f28091001d024e0038ddf01f205543178dff0336024c10281d703ee209c375822f172d066e00787990aed055600382dd064e021414b824b040a07d47438dbb052a047a08dcd5d090501b62bf80aa801f003c03685db1a8a0612089c21d045a01da036c00f00da044c14381d7202e046407c86568227003c34b811b0d820b7c15681e503ee07d40cd84e100da1aac237821906ba160c3ed811302a9086608d800f00da0bf415642118b3a27620cdc11b05be2a3a0c3c21f0679043e1068211021d046e007811b030e3d4c0364187801e01b4355811305f20cf208dc00f00da046c19b833b066e061c007806d0236044c35582dd0d2e0cf4195819b199e087410c883713520c7219ec06d05ba333c18f418781f2046c089834d066e003c0368f9b0679024e346809319c9044e00781130e7e01b482981e5050d044e268800f00da0b7408985d5088e1b142b68d3716421cfa089c351001e01b408980851bbe0b7407c86970146405c2f08345030d0d46007806d0d560b7434b86bd202e2fca1a6c0b915190cf619e8b9686971a2c393433d8d163c3c32642d9879a187a107cb4f0a1e2dea0fccae315aa083c56d40f981f2377c00341a9805638ec076850281f303e408dd017000d03e607c85c5000e1aac007811b055a0b7419b835d01de079434b86c101f207e4462873f035107e65ef837905ba350440a80aa8353001c08d800f0d561b0415682dd06ba03bc0fa81e500561a5c3ed8e3b02ab2dc47ec411b800e03e4007815503f2044c08c87990d56181c16e86970236041c699856f03520f6424182871aba194c10f89a9063506a601584cb041a06a2116c8cb063507e607c8155096a001c07c81550c0e0b7400786ad03f2042c17f85dd045a193c624422d846e40120fcc0f902aa181c19b8007001e07e42ee82dd010a1a5c6dd8e87045a0b6414a84490086047a19dc329050d06a6329824082ab0cdc00382dd01f2003c35680850d2e055408c86ab09a2044c1a2833d020e0d2c0d484cd0e7e0eb419d8cec8697177407c43458d561b5c78c873f0632177441e8bf31b92003219ec113010a17743448c410d3624ac56e8b0f11f22e020aac007066e08140eb80f906521774656815520750ca60f286970652379c1088219043a26a441b810f8d560b740428697021e0ca409b89cf08de38ec01583b90a110cde1028007001e0bf617c81f503ca1af416e86970d5611bc18f857f0272132a17cc21f04090b863ca843e852f03fc08786bd05ba1a5c6f3820d0bf507be072824080e701cc06640f9800e0b7407c81ef000e03e414381e5020e1aac16e86970e7e3c4c1a288c48497041c08d82dd0d7a06e469b422188660d6207cc00705ba003c34b82210d52085412586bd0af203e44f584cc844332b4110829685b3336c2c189668443001c16e800f0d2e042c08782210d820ab439481e5151e138435582a58fb62dc2110c007021e088431782dd010a1a5c35583291bce04dc07f88cb0fc208347c2802b01521f6a110ccad04420a5e5288a6e852b0064079813913e2235418e895b139d088635e800705ba1a5c087820503ca03fc2fd4205850e001a0fcc52f000d07be12586bd0af234da0c6c7990bc1058e53b8a4482af291434d869d14c5003e1938007800e1744042806d02ae003c19f88491ae6001c2e2818c801f058c042815706fa001c03681ef0c12003a0f7c1ef000e058c36b808502ae0df4036833f15762e5c4f6800f1f52181c45981f917462cec3c085f5105e) (ReplayFast.packedGroup 6 0x11cc6e982011ca10a8e1d48e4f08360104049808d07e20ebc728820114da374c3d282a30a8e385c0be81c110d63952248c3a90096023403b81490a0e0104729808d1e06176c1fd447996aa18bc72b43df800e353a1d4c0410747012c39283ad0b7e1f62020c0410e7d03d62158d9c808310bc0208cb5196e03d2020c08d0082393c24a873f07be3e54779432184be043a020c73f1ca6024c23f84731ba63944020824504b70524057404188e63944243847f1ba6385c02b8e5308ce138c0468df504b609e420d804084f3385c6fa819101a6053c11b823d1c6a392401a825f005a09e4723425b8752024c3e38a6d192639543d28523092e155c78e81a70e5e3842122cd9d0403106c1d484871ebe2c32049c0931c2d03d63b384c0808301046ce409381ea04fc0498d9d015e03b409f80931b3a001c39f897c83e7001c09041b5800e048a0d7c0eb1be903d672981431be9033e003812481773854708408d81c203946e98d9d019e1ee40468e5701ca367405d8e53083a106c72682011c9d02ee729870117521bfc7d380e51b3a03846e98e1701ce392405d80f5036a393c0f9842f1c9a29c472a81af02fa05fc70880ef0f6d07ce0468e571966191c0f941b5811a395c1da887881eb39441228e4f011a395c32385a9018d033e0728d9d1c2e024e0a38e52811b394c0498e4d01ce392413f80e51b3a01440708dd3005e01e470b80cf083a213437f808d1caa12440ca86e2811b039c07280e11ba6385c0498e4d1b3a00bc20e884d0e022ea4724808d1c2205fc0d7408d8e022ea437f80931c9a039c724827f01ca367402880e11ba600bc03c8e17019e03d437181911bea02342348e5114d205f40d7c0891c8d0236046815d84b6391a07ac0cf01ce03940708dd31c2e024c72680f5017e32d465b848f0916393c72883b51ab212cc5db8f1f09e6169c3e28ee481eb1c1c3b6870117521ba4724827f1b3a014471a864b036a097c234817d02fe0a9c7288e11035e03bc6b18cc909223952049c0e71c9209fc0728d9d00a203846e9802f00f2385c0678cb5196e024c727848f1ca6106c42686ff0e021c1c7d386e317521db40ca818f032239547088df501ea38d40da825f0df503d607a84fd09ea0ff41d18ee48127108c05f83ad1e3e3bcc0738e4904fe03946ce80e11ba600bc03c8e171ca6051c04984fb1bea05742458e5108e63bac2a484c10b7221020aec191019e418a049c0e51b3a385c729814701ce392413f805101c2374c03c80cf017639542ad8491032a1d5c0ae817d02fe148c0498e10848705b428042398cd637e20f9cc651629055643683208013183433d86bd0ce219e433e86bf0b7e17440f9862f09aa0024006847904ea08f411d8160801319f433886c102aa02a46e4837d001208ec1214227844e08e2062c023018914067c7893a89f310dc38e424d849a3d143c78fa289ef07cc54244eb865a2f4a270c68f18ae198412344db88e6364c3ad8b031ab5135e2a084890ee51356349835f0d8e1a12266c84905fa35ca201c9470115082e24b8ff883a3082c0e88858879b1a2c1e6407382a601ca19bc02b10da215a195c79708063a6c2d18e4c84c30cb441a40c58ae628dc3498261147236ac44180c51286321c1ae83371a820cac767831c8997172447941078c1a15cc01186211212369c08344c389a21a8c39f83dd1ee23af225fcf350d362c3a238c1fb03d600aa081c10308e103de0e680f6895f015c03f84871fe512b613d85f8894b141428384d91e41128e2b58ed10e3e1f42246c66f06b911ee30a863c84d70df40064045808a09ac77e44758032373222ecd5d08b911be3dd897c87ef17fc1fb406380c630aa056c0ad0b6d117e727848d1ca9116624e855688af0d641ee8f0c88a719fc66b8eca85c30b84419444d9ad209b21e4c6ab079110e65d980cc88171a9425743f78ae63b1a1f1c69507c30b847a143cd8d1a1a3c50b437b92a63aba1bcc57f1fae2a3a170c4d10afa3d02038c07109810af617282bf0c1202c4165835d011e0dec1e682e084330b94165835d06f20f3410c82bd1f250f362bf8169037235a404a8df687930ba44eb438b822e0e2a1dfc6010c36114c1df43c785d203b41cd43b996760f345b043b7840a24521cdc21515fd0e3e1738e42863b1af418e438d8d7a37f21c5d00f154d0c2e4ba87928207040c18543858576236a10ec21d01610d4675989c108910d1602481fe867f120c21a803a8497092c6a6433d897e0dc219cc6a70a1219fc1148e7081bf250c1ae40998e6e37dc19c80991286031412e80de86770aec137426188aa36ac44e867f04c10cde1658f7d17da0dc2195ca550c5a2162184c007107207e41848a3486530f342754309800e0c2441c8a12864f0b2c63987368613001c41c8308863b15e446c43098d123cdc17f8811079216f42e58a0885fb20e417e42ff8d12258a17ec0071ae2326a17cc56903b21eca142c5cb05090b0603a80e509890a962b683591606047214bc02720310a5626a8dac84471afc35e8f25001a06b4360828f139e0e4c33e84fb0ce23d941c240098d7a372406486c106fa085431b800904463e040b0428989a2413200ec01d07c50a1e003874884c3288c5838af481bf037c66c424b883234fa119c0ef126508be30187371bee27d404a821d06e23df434089770371))))) (q (q (q (ReplayFast.packedGroup 6 0x33a044c1290022000c299812706b201d40a7803d019d01d6090811f00920ab2032c033109900de01b80110e7d00de00180651ba600dc2598df4806f04a401b808d000601946e98f6d0c1e0fe40208cb5196e3bf4283406587f2000c0208559012601946fa85070a92154470a8e1701123842032c037008212c40088081096a394c72684170006024c49f80751b3a394424180d1090e180440f859908f100de7298003012602347058dd300ca394401b8df5127e091201bc0651ca2121c04680031c16374c0088e4d08d200dc1d28e53082e01042ac80930f2e324c3d087a50a46151478e859703e60f4c39785211c220bf40778e15026605e2032c08d0006382c6e983f90082156404980751bea019422f8e1701122eac70840898f06337203ace530022393420b8003012624fc6ce8b0d0dfe3e9c5388e5514d20572032ce530022393420b80410ab2024c3cb87a50b2e0c2429040119ca6000c04980651c9e32ac6e980751ca2091404480651c9e01d47288487000632ac6e980410ab2024c12d8df51c2e034c008817f0fe6141c2a880ba8113019472780751ca2121c0018cab1ba6015c0258e53008215640498cb5196e106c6ce825b015e08dc11e8df5000e385c71a8e49032200d412f810b0f1a392c0bf8e111b12069470a82791292152c2338767058101d60328e4f1ca6023403a8d9d0836023403a8d9d075e11cc0018cab1ba6024c58687050b2e0224271842f07e1022672980410ab2024c28f4075875e11cc775843107e221dc2e88d9280cb01d46ce84270096023403b814900ca000c1ef8041196a32dc044820908fa3bf203ac0751ba601940258003012632d465b8ef30d4e0f7c277808908ce3adc0878257050e3742044c4231de61254025808d1db616e42624075800632aa032c00300ca32ac6e9406581da37d40778e11032e03a40208559012604b47e7873d01e9011624a87128007011472680031ba6385c0c48e11031e01040be8559012601d46ce803301ae06fc39e86e900ca107472940758006374c0c48e11008605f4020808d196a32dc03a8495085601dc0a48df50112028431884c4811303ac2ac8cb5196e11dc2408e511dfa3954294848902bd01d60018dd3008601040468cb5196e393c03a84b1090201dc77e81490a0d01d60228e4d074a394c20b80570006374c70b81891c22063c03d804302fa0104049808d196a32dc050863100ea09a41338efd1c6a391c72a8039038e29c43e387a109c614940da81ae80eb1564049808d1c92036c0df873d1fe229c472a8497086a1312022c0031ba6385c0c48e11031e010c0be8041011a32d465b847f200e02cc31880451b3a08f4218825b1ca639242628df501b6125c07587591ca9011672785590126035c0df873d0a8e1ba40228e351662106c729404588fe32d465b8855008a3924723845f02b5000e70b80031b3a01d4726804b0082394c068817d0ab2024c046808b0166393c20d8b0d0e021c145d48547037e07040c98e551c961e9c72380891c9102ce21184950165022e01780d1196a32dc233847d01163bf43888e550a8e0702059c4c51de616e476d401183223a240088738800701d47268431015e043400183a31c9d000e03a8e4d04b637d40be80930082156405984311c2e3a2439d8ba90e7a3f3c39c819100a602bc086808d106a01e465b812d00061e34045825708ce0fc41f783af1102394426284870196126437182cd1cae09fc724407580ea02ce0698e1680eb394c1e080751bea02cc0ae81ff1b39057670880410ab2024c20e8b0d0e0a151c07accdd1c2d02ce03a8df5078205f40208559012632d465b8e1701ea393c20b83a502ba119c2348e5103fe36743fe8b0d1caa1bfc3828efd0a6a3e9c2a380c3037e17c4059832a83ff1cfc0da415d806e024c0ff83d11b3a138c0da40f59c2e01d46fa803702fa01042ac809301ea119c04587110a8e06fc0ca84d481eb385c01b817d00821564049808d01ea022c38587110dbe151c0df80b3032a064c72a8e4b1ab21e1c7288ce117ed03d623480f51ca101d60208835006e05f4049815d0f4a1c4403a808b1c9e119c2348e510cea148c07a8e11032e1d3a07ace09092a05f4020808d196a356472a8e171c0a1ff407a84c482bb05f402085590126151c7448e1680eb0e9420b80370ab2024c1fe80b3091e395c70b878d04ae19240ae8e488083024c1008415060a3934248804102fa01d423384771ba600dc0ff84351b3907fe58680d10f9501d62488493011a131c65a8cb70ecd0106248808d008211dc7054041840201040ff8d9d00ea07ca0ffc201082a374c0498b0d0e0e1db42488493011a07fc71a84f3098e119c6e88c4a89e718e432986471c92395c13f8ffe83ff08040498491092601040468049082a001c2eb85dd024a131c012846703fe095c62544d589f63952259c0ed000e3552248ce51060a39341008415085210d47298e4f1b3a00cc53687a90e12213470b43a99b3a024c0344305885e0802008cfa71f820ff4008812c836b03b401e81490369080602082011ca6001c4cb8181048e17cc1678847060908065b786d10402023478142018d5a02345b786d10402367401e80770292110428342019caa394c1008e4d012600cc20e8e170547156c2cf884c84030ea47278e5309223674151809308fe) (ReplayFast.packedGroup 6 0x1792054c6c509d500fe00c82350d2a1344355826703b6033c00c809100d600fc07c8f0b00922a9a01fc6c1007e0582048c01903e2006404882150151024604881db1f8502a611a83c88123006411b823502c101ae06781db09a22dcc312806b1e86103c048822306b23eac23f900281232dcc26886950b621f92035c62516e6043409b8019019e076c13386ab09a21a543cc8199080e02441118e0d1f550066035873f1e7e006403580cf0eb63d0200cc06b026e1e64307873f07d20062035c13901521cfc1eb8117020a00ac10684d102721cfc15181390e7e1aac268806b084a1412035c13901521cfc268811707ae065c035813b02ce074c0aa823b09a204e403580a90276099c03a80cf02321cfc1eb8197020a059c0e983c1089a2b2c575808f0c5e0a6407a80fe83a70c4c82082210481059e09d873f0232033c03a82891f7e153c1e080ff84920792054c4d106b215b4152406b84ce01ac09c81db032e033c69b832518420e2c0e9873f08660aec0b3406b832e0c9409c879903b6099c35584d10d2a1b1c33c86bf06b215b441e8255001a27d41bb8375019a10e420489d109fe03fc18b901300d602a20cbc5cb0273065c06781390c1e13440ed86c70d2a2fbc8014197819e04e403a86090bc104e63f681390e7e00660ed86ab09a2141468883ad11e60064111826e8033134434a8d3716323b7c00c4139819e076c13386ab09a21a5409c873f0096038c0cb872307e62a14152c00704a9065e35f8197075e0dca0cbc1611f4a0032067c5d71de2076c2688009019e34dc2ba8297173501d60ed826709a21a5439f807507ce0f741f281970d8a19e435f84470b7620f400680ff06261bba0cbc0750e7e076c26880cf032d01d60ed86ab09a21a5403a81371d320cd418f86c51ea23d0203ac4d10ada1cfc0ed8267000e095403a86c50cf21afc22382a501360dfa152c6ab09a21a54187883d084a03fa03ac33303b61aac34a873f0e4634dc268856d000e095408283eb088e00ac36581cf03a605541378273147a0a3c03a813b0f69095600c811c83ef091c52041db8e7e076c77882e705d207dc01583ad16e60f6416e82670d56134403a88e50741076e77882e705d207dc01583d7075a2dcc1ec867d03b60b7435584d10d2a13fc152854f0c62023c26241f79de20ba417282dd04ce134415689690ca2095408e904308d601bc0fb42ad9de20b9c174802b05660ab41eb84c0856718247d042ad89a20342151c42519d9099e268800704ce0b9c1748ef1054624f401583b516e63afa151c2670d0236aa13cc5490eed09a621f8d670755038e01d80e300ed099e35e8d3703523bc40dc41a989a2041400c8358830f109c5454019803204e435582688033099c26e813905d2009c00c80250d56001c0908695151606a40c384a1042a0f1c191832d035a3fdc78b4269884a2a2a133c33102720f240138019004a1aac54581a9094229ca12dce791d220e247104249907232b446f851b145d011e1f783f5008e3772122c4d91d9d083e26e87ac840315e42d48675062907fe1ea83be82233e2c5ce408b955a043414a83e70c1604445e1808a8283381c6de81411c5907ee6c78e331be1079650d8248838f001c1a441c18a32144c5a5408583ae02120dfc5d30e7e065c261410b8da6042a032c41d00c906be198838e834b0cbc4ed419f8c56367a0c6c3b50936302c37941138d4e063201fc03f0225065e1f281e4831f0714746417f8062418a0bcc603121105be5a1820e82bf10543fb415d8d8a0f82099c1331611056e0188865095904ce2ea868f162e16fc41184be825f118c5ef412d90b20df2093c2b304e1047e15d836f065a0e62046c08d020d042e36a821281eb306c21c40f38e2a2102078c84901d73a4c748841b1b51035e2ba835e802b193c00a40cf8d263f7200ac5d1019e0052069c66f0595033e30384551d420d3c0b786291231005606789f90029033e25584b90ca6191c2318eed02de3f1448c4015802a033a068c2952015033e25a85db0d7e181c6248a1b0bba033c81a8b8707f63d3a067c6bf1159005630386bf1892005429a848d120d02ee804891a81672a2452a40af807611ba04ec5371d9d024e3498b46811b15cc6d581eb03f605c422d802a8117112404e8f771b4102260a8897080eb010c07781890239018604a8270808b1fac6d740419092387201ec495007a1c5c3b7403d8902373c57240378de2222c3b2401f8a461192008c5c5176d000e00880370e7e007c6fa80111c9a394c001893f1b3a10740328e16806f007c6fa80111c9a394c00180410ab2024c3828597006e1cfc49f8d9d083a14840088e4d1ca6000c00f8df50e7e24fc6ce841d000e048409b8e72806f00dc2148e4e803f00447268093003e03bc708803d008a367401987710751011600f80f301e2009c01b8e4f196a32dc24a842b0e2500f607980f1004e00dc7278cb5196e1054022401f802239347298003003e107401e401f8252004400180751c22007c01ec03d1b39007e70b80111c9a394c00180410ab2024c046806100ca053c382854719ba374c0218f6d1c16047c08e82952046007a03ac0891caa067c72981290022393400180410ab2024c70b803d1b3a053c019806505461bfc3828fc10b2e04bc28f830109c627e403a8179144a0c2201ec03d0e7e)) (q (ReplayFast.packedGroup 6 0x23471b407b8dea002e03c809110f601f403d800b05862282005c2f1117e002c07880ea80fb002c4224079800e2182005c8bf012203cc003887b0016176c03c807d10a6218445c868f04c5002e03f811700f2038c03e80a7160a2ff400580a9113603e408a84f7112e2292053c0e3014e069c0c540a78152038c22c807900fe03fa005c0a901c60444095801d08b2002a00ec1650fd1002e08887e90222038c0be80a7001601e403e801d19c6376c5fd81191baa20c46e58dc50eb2376200ec02102d2038c05481110d821efc09584f71b4a03d405e8d49150a338c5408c0f0522033c51d801c81eb038c08884a70d821efc095847301ea338a095c4f7100e0f0465888b7174e229208cc07900fa0cd46ea4111822202a605484f701c6046403f807900fa11546eb411980fe01f44528d81116d02a6071818b00fe02a408bc0e300f203fe03e8dd68153219c07f880b08b606cc26c80e30c0605ac0548117023209ca08bc36708b6180c35f8b890d22042418582711eea3bfc08b827282330b2460141178d423b92071c1891f6e045c36886090bca233c03d807f1136038c4494117813604440c48a791899045637087cd00f601fc03e853106aa21c2089c1b91b55044603d807f00f22234054889b112611b43e9882c81ff382443385371c6103e60d186750d221a8c20f850908ba032407d403f811e025404d824302ca05a439b80b3007e06e41bd40f380fe01e403e80f308762ff2079c00701d503c60bb8fb681d7099474e40e3955e20b206ec603067902461f588be80eb153417f83c10e7e001c3568a45195a1a6c1428996809f1a540c08d16809b0134000873f1de2013c306895507ba01d42b9809102e20b8c0fa40918c1a11c444740758122006402789550e7e013432889f90ba20f7477880011616082403a8e150e66052c06e80f9130e03c458b40dd8b7e3bca048c04f0032255439f8651107a024430686951df9013e02084b500821cfc239804f008211fc39f404f80320244020860f0d2a3bf402740918d8209aa027c2090aca03b436280410c1e0134268869501a217843538f0b04e5010639f804f0032071c0a58041009a134403b8ec10bc2182415f902e809f00040268019009e1cfc581884100ee216c1d9809101c603ac07c80f301ba3f1a079c7f301e503e612e8863098903ce585817519960d7416781f681bb0df442480dc81d7006434a830d112a09aa071cdab13f1037603a80ea8123013442083b310b6000400c86950122037407189f90c060e3418a86450db9038e00781dd014903762e284c0814b25cc56081b71645024658482fd160225bc0db8abc80ef0eb4420404f809a013c62e8e20809f01340278c6f009a00641868e2300ea361c20d8fc680eb34cc0a480e51c721312027c4c10d2a31bc3b340419c1a000608b810501e6180c0dc800103c63dac1d5400181221a54079838d0032013408680a90232134408b807706b2037407181050372010400087e9022a00fc0ab85e0800300640718695009a043404880a90232013c268811700ee0d6406e80f3071a04140dc80410d4e01d438a8001022901d600c84d10d2a1a9c7e9807505dd010636e89b1008202940fc84cc814b0df40e38da91d2602940a38e1c814b237c61e88e880830df40e386031092010447f88df11de23b4075824d04020292079c0e3009a0434048811700ee02a400c80f3038e27e449a804186fa21247498da9028e0102079c0e301ba13441ac804d009e046405480190d2a03cc38a83dd103903ce00c80e309a20d640278119020a013434a80f91dca2a146cb80f281f3013c02680f9012604ac80140f981ba0064026810d0b6a13441ac8ef501ba02446a5804d1e05038e06e80a90122045c026801901be13441ac810d020a0f741d6881d10e5037602788aa819f026c038407780ee03740c5404f821a013400c84d10d7e19c435e8ebd1fda00347b3873513fe140c1118787009d02a6086804d0032134434a86a307d63af405486c10cfa0df40c6800c81531cfc086801909a21a8c75e83ad020a04640488117009a1a5406f8ee5150a03cc2dd81be8123043400c84d10d2a252c082818901221a8c39f850506fe0eb40358ee51109024608c8189020a045c086804d00321a5406780910d4e139c054875502c2340c07f82ef039a2a14139860d1c361cfa054c0190312033c08b81050122139c05480e313f203e408886c11092342a088c117020a139c08c81890032340c07f82ef039a09b207fc1170d4e0434818894281f340041be83571a05038e40782708123024402680e30dda178207ac0e70982183c03840e3812201342f080cf020a045c08680191296013430683dd08e2038c0fc8b271269033e0868019038e062415d8fb4815302a40868019129638e41168105022e06e43018189009a134405883ab1d4a254c7b58fd1207a00842a882788153041408b81b90d2a0e3430186bd0122062408680191296134436e80b1075609cc75282b110ce26fc3538f0b0225024615f8609031209c203acf0b0b0205e2035c633009a3b5447a404d8b96177c00c804d05fa01aa020c37d008101ae39f83c1022101362ef873f07ca001c00c81630f4628ca01fc0290c0616041344019803201ac01f873f009a001c0f1838b04a900fe0678075012200fc05485e10db2) (q (ReplayFast.packedGroup 6 0x1a4434985e10852105434380d900ce1c1c3b6807b0103327464a8c5f03261bc40a3811718c901ee34986910bc2105406c80670dfe3ecc00b86c9073e02046388c6d0452318c0ad8d7f060201ec60e40818d261a442f0841501b2019c383876d0e0a151c37f8fc1085219bc0a380811a4234941d28d09045232e40ad827b020e0c040748743029630bc071872f090e313c6948535034e3e1a040c14701b21a4c348869504fa064c1c487f503862b240bf817d0ab21434040800f014a13942c383628107328c5f28d2f1902036403387070eda1c3466f40819a4230243fa813102fa095c0514065802e1b241cf800519e62f3467e8c6919de323403286ff1f6633ac1148caf040635fc1808c2700f7052c3a1404f809e2f6401c8bc080db1a5434886930bc2105400b86cd0102097c32582750e1e1ba459e8be50fae08445e8833100d901ce3498691085e1782002c235000901be34986950e5900160028d0d17a21a542178f1b0266343c20d8d16800b01bc5e8821f000600142148133083a345a002c01719d6036468e86930cd6199c3488f891a1e1054002406f802e087c03486670cde1a5434b8ceb17a2000c68780d9006610641d2813314ba172c37f87011a2e3e9c5388d190f120c6c6848cd104a6072418380e9185606ac09e813f186a05f43fa8c6c80d31a4c348842900f5018e686847f1801013e01980311931005e1128017056a01a402780c900e5013e00b815300d2172c3298017009e0d0441a8960809f01a42e5823d002e0b1c15a86c9009e1564118823b19222f44037839d18da05f43e7806280df1a5434b8120802f01a42e2806f0d2619bc34880830476039c00b87e10319020e041806900de02b42e58c2312c102b61578382810708ec03786930cde1a44165818c80df020c09d80690cde01ba041c6670cde020c147828d1eb5020e034821500e719ac3338d8d015901be11d839a809f1a4411d804e80d319bc348823b044a08f4034806f108e2f4449a8c6d028e345a037c65304760894039806900de19bc096869100d201cc11d80d310923422037c66b0cce19bc34886cd051e254c148831b059621246ff8d3480d31a443498653046208f4112823b0bc2020c5a286910d2617843378069108e01d468b40698d2a105434982fd1922000c5e8806f006207144088f451a2e2d0c16d806919120782041c66b0cce19bc366828f033101d634a8691020501ce34886930ca608ec2f082b50576020c0398d17168a1a4c34a890b00ea150a039c6910d26194c15a823d044a08ec11880730bc1020e34986530d22178414d82310476089411e82b5057605bc039c1350cce19b40398409010613fa0b7c6930d22178434a8697126a32445a2819b14662d3c0b780d683371a5c34885e90d0e2daa0ccc953063627e20cbc04b0e4906362668d088267066c5878007141204cc0038a090d1e065c58981a30342063429c85db08f62c520cbc1a303322c240cb8abf036606fc17281c7141e0c9a0e3c19917062c220dfc00714120b4c54c41b394ae001c2f98a088347066458481a305f226f20d1c007141106860038a090342068c42e89bc834716143078aed0d96063447a8af7040a17ba0d0c1991611066e2e4818c833317540c6419787d6063658b8e7302ce2c5a0c4c1eb111d037606e85791ef905fe06a825f054d05e61148d1682ef0bac1ae41638a22058a0b8c2330315011e43a804682371c8c08d406f80de07b20b5c2c51889035e12386631345024e1ee80d68013002404941679dc201be0fc806f0e7e0f0479a865d0cb2001c1238c611469058e28b8b4a80df3cd432e806f048e059a037c1630d6a172c037864282cf001c2de416384c21ad479a869b0d5a0fec2e58a1882af1a54785834482ab1a4c0cd413981ea1f7201bc66b0d2631da005c00b006d04ae005817e8233002c3ab41178016250208ac00b0f79044600588e2820f002c27840ff80161de202ec00b00b903e600581a081eb002c29240f380164142078c00b0a4d03ae00582aa81c7002c38140cf80163dca054c239121d029e229845681230764647406b8a163a7a02dc09116ee016c2ef8afa80b701ac5bb805b0baa2da202dc0cf00b6001c0548a2680b7016c5bb806b81c632b202dc007144e038c2ea8b6900b61b4c6a28d2b0b9208fc5358b6d053e0b440538e25168201ac4ea405b922e17545b48007144e038c5b2805b07d62b3439f83c1152e1f7c4b2405b8baa2da40718b41079613b42e487c100b62db2071c0e316d203ac2ea8b7681d7038c0fc8b6881c710542c280e3122e09dc28e851916822ddc5b286d30b921a8c39f88f51a5640e42b283d911e5038e07180cf14d5038e19880e316ee1a4450686a516ca0c4428586c505c22d02071c511168206bc7a040cf8602033c0038a270b92029c5b68b4101c617347b140e38fde199464440cf85fa2dda054c0a7168229ac0548b770a9a00644ea40a9882a029c5a0869502ba3a62048c6ad000e0242053c0070122177c0538007144d029e57d83cb0bdd0246513883916ed01ee2d485e080f307ec0a181471b05002e005807b10223cd434d88af0b7e024400588a50a9a01e2048c853001601ec40880911e6a1a6c45786b50032224c28885cb110d024603d881100163a2c434408d8c02113c24c831480ff041c0eb82f680fb) (ReplayFast.packedGroup 6 0x3cbc06d814303222f8424580ff141604640748033177100be0088017179a00140998129005e2f643238beb04fe2f4434986910d2a1a5c0e08997013e058c05c8bbd10ba1fe4027805108ee026c5f08055824a122c07480fe80a3005c366902e809f005c36680431b8100be34986670d2a19b40cb850480232f9400b8cfd005e0014008800b005e00143238d611aae122c27d8c3b04fe345c11a8ca301c63202019c17d02e900be09986930d2a00bc019404782661a4c34a803387de00ca017c13300663534349869508ea119c0058005002e199c3368cfd096a11cc23f80d91aae304c017850515f2148c00a8173088605f4201400b8cce19b400584fe8067301c125400b8d9215940238005009e30a4033864700ae01cc69f803300aa125403683b509ae009c33380510c7219b42818229198e01d47d28d2f0016320203ac13f0222065464040738cce1a4434a866d0302052c281406d8b8a0d92033cc2900cb1a4c34a8196808f30a4099804f000a005c349869519fa106c0408cf707de0eb478d8c6b096a011c03640559abe005c6808c290266013c00286930d2a107420d8d431aa20fbc23f8f1b08ce12d460a80551949015e6148133009e1a4c34a8d17083a106c68681971a1d01560e08320809f199c336850300622f9401ac017179a001434886950d9a1a5c07689a718062ec413a8bc104be1f5c0af84bb026500c60a58bd0805b1774099400f8b9604ca002c6670cda001424a8064800b00d420a800f000a00b4651842f085234fc018804f02f2331a027cd4d0cce19b438c80671ac100b602b8035000a01cc03a842f009e021c20a80830dfe3e9c7d9807b082a005c0168cf7195e33cc1d28054805b1054628802d080232f2043c005006a015c0398075085e013c20a822901061bfc7d38d0f08023432041c017109a2974634407b882a32742008c9880eb10a401a4073806a10a403d800f00e6199c33684ff205214142cc8075001e1a440418dff056e3472041cc390d921a4434a866d01523454263810316e23a5c1c14075801e0014364866d00ea30e45b8808310c627e405484c68107005c33386c90cda0d0474b8371010e090203dc005001e00d403980170cd6199c366866d097a22a421f820b05260904282807b062627e203dc6cd0cd610fc00b826f0b321a446ff8d051952339c12c89ec80e71664333866d00cf1e2427f4057806a10a402b86670cda019624b84fe80af00d4214842f000a003c20a85cb0ea22fac02b8064806b003c00280170d261a4434381330bc2166401a8bcd17ca2f040338bd9082e2f7424a85a90b5e2fac5e28c51153e1d2c5d88a9d01c2316c2628be108ce2ffc5e4406797822f9400b8bcd0d261a5436683ef08fe119c13a8bb100da192c25484b70e1e305c56c80cd18a20a4c5e240358d261a4400285e10b3204cc01a8067194610740398c9880cf1a4c34880050bc2166401a806700e7012c037406782661a4c34880050bc2166401a85a90b5e019c20e8081197a31447d986ff00f5019e24a80170d0e33f46b08cc7031e2a7c3a58c13153a038462d8bbb098a355c69f846717fe337a01ac133002e1a4c34a868700e6020c01a405784522f42016c01719ee3144660400f801e172c0164031882a166400b8be519fa3534217803101b234fc03383a50dfe3e9c7d983ff091e35842d58cc700ab071405a402d80aa003c2cc8005002e1a4c34a8687026601cc0168be5006b33f46a684191a7e0fbc23f8c131a2e2a7c1148cc6805b04cc00280170d261a540418bcd17aa2f7413e8057082e2f641f7847308fe119c5f08bb1090e00d406a825f005a064c5de40838266005c34986910d2a1b3420e841b1a7233dc1f7847f08ce09d4606825f021e04fc0af40739782327420d8ca280ab00143498695085204cc02a8bc1194610740cb8c9880ab003c21485af0b5201540394081802e2f3420e8cf280ab04cc00b86930d2a01545e6841d032e33ca02ac00f0266166434986950d0e01542078e65010210745e28a9f176102063438cbd153e302202ac017000a36140998c5b1776013c02a8cbd083a2f1202ac6cd0cd60c542cc866f0d2a1a5c02a81c5188e1d2c7d986ff00f62f645ea8be1074e03d4074808113f2081c4d340818d221a545b08513126a06740a58bb480f71a4434a836b0a3a0bea039c017001e10a42d485af0b321a1c5f28cfd1a5e358466380d904fa3b7454f8ad91f1a304c62d8d57091603e408a8d5f09f630ea036c1330d2a058c5f8400f801e199c34986910cda30942f0406597b22f745e087191789003e0028073009e1a4c34886870bc210542148065010601ec258806d01b2019c38087050e0e2ea42a3876d0102036423380170d920e7c32580a3001e31d463c8bf508ee20a463e40a39a4234946028477105234a2007c14701b21a4c34886950d2e064c1c481310fea070c564817d0a1a003c0ec89fa80db1a4400b86930bc212c42338429082a00140278bd9177a2f545ee8bc101b635b413e819300da015c1d28bb108ee2f8424384af001603cc0678ff10f362a7458883d30722111203dc005009e1a4c34885e1082a10a40328083002e01ec5ec8bbd17aa2f745e08d6d00ae0e945e88229178a0714051876915b203c41018d7f01d20c045da814b0f91028e13e813102fe095c5b18bb080f7)))) (q (q (ReplayFast.packedGroup 6 0x407580b919060492016c023006e119c21e8173005a004c02080ed023615a407584cf000e030c3118bc7024a0ae40f480d282e7178c01b811b0ad203d408b85ea804716fc0b985d1000e030c01180d509ee02ee08d8117017603ca0bac35d06b606b45f34173825a39a402f835d12be1a0c1758143127a3d520b8c5bf022d05be26780ea81771bf4642406b825a01aa00ec09b0176007448c416d825a1fa20b5c12b0285059e64480d282c70e5441a832d01a6001c1ca85f30185051e24e81468147028c0a1416190c60974264415f87ca341a04fc6ab013d00ce093803282bb133c2514133883204ca0adc41b0265056620e813282a7144c099414f882e04ca0a6c50b0265052e2918556828f148c23041458a4605ea02dc41300b5050e1b4805a828314dc02d413f88b6016a09ac45100b504c62a5805a825f152402d412d82da016a095c4df00b5049e26c805a82431afc02d40d98096095205ac3b1016902ee3048126814b31342ab4099841a0742044c57f03fd019e6ca80891e79014e42e803680a3001c06140159a92004e00980bb0029004e00a802d002617440204013805a004c08d805303ae174445e8036802b18247e6801500a21744009811b006e15a40eb811906950146041802d03ae001c00a836101aa174401b8051013205440b6805b01d6019c079409986ba0b3c043c99f0185019e26782d880bf0bb44bb4051806e247402889e300bd005600386c1002a338c32a8066802b177400a85d1006d0056099801500b6020c01680a501aa004c043811a80a718240b580530131021e1b085690b0a24744138c611e660f2c0438b4a814b24740418361005a26e402fc05f1695021e50d8037140e017e5648f3d01b101460528f3b020d00b636c860900be00b4028405f8bba017c0958087024104ae36c8384810f021c05dc5d101aa186401b40a7805202ea045c60d0116029c2b68188825316fc08d4037806e2e5a05cc0370171049601b8934814b00dc052411b806e2e7208cc0370771045e01b8dfe822b00dc45d4111806e2a42087c0371421041e01b8ac0820700dc59b40ff806e287207cc03715cd03d601b8ba481e700dc59d40f1806e2aea076c037170d03ae01b8b6081d300dc4d540e7806e2ada071c037131d036e01b899881b300dc4bc40d5806e2e8a069c037150d033e01b89ec818700dc52040af881a112c4da40a389a6016a04fc6c105ca013a01bc167006d01e615e821880d31af40278f7d1b560eec0348daa80d70db402d40558d7a015404f4053895604ba01ec16902da0d42019c36700b500be0358132805b00b4363833a805b08dc0b086bf0d7a00b4006890d05763eaa016c6bf0d7a1b0412b838702e20e4c10d82b7044e023c04d824f02b240447f28fe70f0e0aa40168639018603ac2448282805b056435e83871656121406740098012000480a904305763f2415b83430db613ac003802f005a00cc1f780af069a0944051805304da023c04a84c5000e02bc1f78343069a09442a7803d09320ce42f0402d8db613ac821802d05fa29f45a889290d3a1acc526805a805b40541a18b97208624d42ee82bb01a63f24784802d056e05f41c3904f03be001c21785cb1bfe03540a081fb00f2383c1e781bd1b85035655082d31439034e11f9014801f0f2c00740b9817206946b540b9800e290205ac4ef1cc9014e02989c2800b001408d40ad800a083a054c00502b900f6002803c81470014766409f800a0c72043c00503f9020e0028894810300143ae407d800a0a1a03dc0050c6101d60028f8480e7001476b406f800a0e5a036c0050f1501a600283c280cf00147694065800a2802031c00512b101760028ef680af00147a84055800a2fba029c0050ec5014600286ce809f0014342404785ca01f201bc1f9006500d61db813280670bf40a64031800a0124143402f800a1b6c3078ed301361fa4800898d04e500b600283c4804b14640994017879600b2008c3cb0265002e2c0802505d605dc6d38f98800b001434a81b5000a00bc00881330062002c00280170d261a5468e8ceb04fe00d468784171a1a00cc11b83ef0c7232442338f4900c500d60028035026601946868237002e33ac64880050456002c349866b0cde1a4434a86cd108e10fc1378cd113f209644ef83cb139500d669980048067002c00286670d2208ac01b4031800a08fc68b402f8cce19b421685048017002c008c23f0009002e0028435093200140728647002e33ac34986910d0e131411b80690bc23244687822b0b32000c54f8c511802018c3a98c5b074a1ea42028d12800b002c2ee80048017002c01784fb002100be018802f000a12d40234011802204cc017841d0d261a540188005096a0fbc619800b18ea064404086471a8e09fc0a280d90942199c2a48f2f1a7a122c02e812b197a087c64c40318cce004434a86910cda002c099802f083600c42828693013e1a5c4cb8181083a00cc735814f01c20a0402887f880670044099802f0016106c018841d000a191c33386950d2219b42828693013e1a5c4cb81330382005c14087f9009e327c0378c331a8e343413f805118ea11dc04d80551a7900c634a8691030213ec0a58d0e805f00440178bb5006200d2017c017179a001400881290c8e2fac13f80530016125c333802f0ab2308c2a484b5177a) (ReplayFast.packedGroup 6 0x16347877500fd000e00980050156000c01d80230c0a182c0068031000e043c0048a3e8077049c097812d00b500c6009800501561a3c06a80230006182c365800d01d603cc2b288210a8204bc3e6852c8027033c009805101ea174402940138026014442180cf004e1aac02882f10d8200340ec80370bfe15cc0aa4013819e18e4028868f01aa209c7968fe1006e05c434788431e6e20042e384e0801b004c0068027800e007606180198be6034a009c5d50d4600342ef801320721cfc03b84d106b2003435180132072177c00c85030e6603242e4874480330a5400686a3002640e42ef84ca80273b8c2ed80130202134408681850e7e183c06881e3195609ca009c5df0bb63b8c260801309a2001c2ea86a318ce1b140ab85c9068e040408685df014e27a4068814900ae0902009c6a30b923b8c2ed84d1021a001c2ef8013014e1f646b784fe8027176c7718184801b004c2ea80130e7e00340b1803b02bd003677881a9002625540068013000e047426880191462027a00cc01900260034003811d0ba2007439f831907ba2e6c36386c515ca018a00ec019001a049400380c30d1e0b4c29e80e91552044407386c308410036268801316e618942508955003a1af4090814706b200341d681ad1fed00761f185d70027001c009801d0d8a34aa00ec0130e7e009c06c84d10032012c082801d007a0fac3558031007e177c19984c107b203444368337041a04ec2aa88cb07020a3c2e7403f8bb21b4445688f4807b2ba40dc80aa804f3a645b984250151007647b801380320074009802680770cb44b5402781b60b4c074401d8046007439f84d1013e036409b80b71e850076011873f1e7e0362009c0530185002606a843d01fe133c48e8821104e16847998ce9023616fc1948036800b008c2ff8003804e1b04009805d00460024002801d01d61a340018151154a10dc521861318ca03d2009c027003a03ac346801301f2257407a4009804e0024002801d01d6133c346802301aa034c00380c305a2334c09440278ba2008a004c01d01d61a34172800906060d840098a9b01f2306407a400982ca008c3608009039617445f186dd10fe0302004c151000a0074075868d0046002455284370f0900260a8800100ca1b04055805d01aa001400e80eb099e1a340098899020e0024081401d804628c42e18023004e075c049800114620d7c1f6894314520014360803b0606041400e80ab00ba3d7201dc6c10002008c01381d7012628c41af83ed145200140b4801d01560174015894301320752013c00700460004360802700ba02ac2b985d1000605a401d8d5305d60d5c0c18ed880771b0402e80ab09d2174454183f6804f008c2e88013018603e407a868f13ba14f406982e505421b0c3a64023800e030c01b885d0025007675283ab093e0162009c001019d0026172868d17d23062002c12d0009000e54d8001015600240bb86c1003a02fc011818b1cd233fc0cf821700260c0c0408e3b000603f44e981b9011202bc1ed85e08007000c33983aa8007049439a8e3b033e046c064802d009e009c448803d00060cfc0c3803a807b10243ec402d83720232011c0bf000202ac2278cfe803b062c53c801c80070b5c00180450b463c046fd401d800202ac004879c80271a041d54005800a004c097806a80270014360805d0002222402d818b1cd20d740ba8943017a04d4050400986ba0d6c3408c8a800b000405580051cd2037a002c12b027e050a000c0010012004c0b28169005a001406a80790c062fec3908060800b004c0008009005a04b40b28151004600dc0028bfb19c6013400e4005802600b41ab81690d821aac01e860f01362a140028d68807b0004004804d004600dc009812d02a20072016c001001201341658013025a05bc0118037175e008c16f80c300260b3c0968151006e1a2c796802d01aa0bcc44c81d7150a03ca016cf2d00020b7c06182cf00260024360807b1f62180c01f8df680270d6c3f48e690d82000403d8009005a3e3c0d681df0026037c3d7835d070619dc34082df0526030c3af80bb01a900b63f4800100121b0403d818b011e1ebc12e84c5000239a4444800906ba3d7433b8410802b3ae475d85291c25004e0c5835b0002002404a80150262023c009846302d63d7200ac05b0256037a009c0010012008c0b686c100f600dc3458f8f02621c6c0ef81ad1c120ef4066835d052619dc07a85b7022e3192000c01501e6008c01b868b005a004c09380010286046427c4013802a004c06a80f3087a008c01b80f30d161c740008118802700b4009860306ba0d6c16782df06c2037404380c301f2075c7bd8cf4805b004c0b2802d0af202cc7be808f1f7e02c2016c12d02a20054011803701aa000400ec0f301d604640ae401580e6007402086dd000e1fa4000809b0c1e02e401e4013802a04b400987e901e5004e00a812d0236008c01b8467002603d402f80d5022e05cc401843701460462009c01306b5005601680d500be005400982cb14760d6c16786270c520594042808680bf008c01b80410c06046c2b486c101ea017c40087e70b122f5c08c81d7114e08bc36e405f80be180c31d86410c260a6c030c0611f59010630186c1013601cc00e8ce30dba01bc10e402d823603b40118037005a03cc3078073003a1b7407a847b0f82)) (q (ReplayFast.packedGroup 5 0x13044b0804d001a008c0048017001602fc249849700e200cc73084ff015a26d400781450002004c11e806a8003000402f8014801f1a0c0078021012d002e0018f590016007a00bc495176e005a014c04d094a3c0c283401f9d1e39dc1c48e1e803700447c540018002053402e4005809a008c0028d1b003e006c0038043007e048a00fc4c901c200a44b080611eb20024365805300a2005c1388f29018e007c034805700ce03ea00fc0290036073c03e843f003e0502002c497000a016426040059a36125c24984950192032c014801b0952201c01680ab008e00140278039041a3fea002cd1b003600b440380ab000e0f3429d86170192032c0238507027a0524009805d00c6017c002406b80163a3a034c4c91eb207ba018c3530062399202fc05d0022017a00cc01902c10006085800080cf006404c406588160002031c0190425018600c8ff680bf00646b9405d8032349a02dcd2b00010166510800080ab2dbc00040538d720002028c6b70001013e3528000809b1a8c000404b80322b3a024c0191591011e00c8380808b0064569404386220002020c01915ad00fe1a38000807b3514000402582a600945a5403b801a00042ea8b4b16fa004400085c91f162e0201bc03700462d4201bc007000200dc5a58d45066621f450f40398666000201bc019000200dc56481b7000e287c0f98c670516281414d82a103ae2bac4e640378002176c5af40318b220552015c01117f1009e008899080471754000401d8bbe000200cc3eb0001005e45a84c08027004c00b8db302b23ab200bc14f026636d2009cea91b62056c753400f848a0d72005c25b029e20aa004c5c90001000e2ed8001801a014416980f10d1e14f433280010006047c0b3400181f200240758001019e2eb437c8ec4800300040054009801203d2005c0f105a60142004c0eb000e030c2f780eb0ba2005c01b4005829a13b2000c0090106001c076801d01f200040718005006e1a2c03340098002002401382e506ba002c6fb80ef0092003a005c009004e0004005400f85ca0d7443f8db90c0606e40898ec7013a0152005c2e506ba21fc30180ef06f2010c01581b900163b1c35480688013003407a800501aa00dc3458009023614e47c5847b0c1e0462004c007000a00dc34588271e663cb406180eb001e35f2002c051000a174400480d5003203ac3478f371042168407a88271e5a20043f88301048e36642f782f505aa198432e81d700720f0479c80f9022a046c08b8ce90b4a0a741d3813880130bc42e880c5008e0072002c0070186001400080e301f20bc4347801d05ca079c22982cb06c23cec04581b10249) (q (ReplayFast.packedGroup 4 0x2e3453f8003125500360068b568007054c16880268003004c0078001003a0044001800d0022008c06b8b508007001400d800d0ad200540014013803a004400981530036008c005892880270034011800516a215a400980158122299a009c00d00462d440078001003a000e0068003139a20ec01a8f8a8023003400e800b0046237c51a8a1f02a6004400685c1143d000611d8000801f08d4000400b807e0002002c0390001000e01b897a8003007400080650046002400680050006002c0244003800a0004032800d0046001c0048003145e2d2c5bc80110bdd000e002800d00122d5c002800100ca000c0118009029a388c0db81bb005e24944bf8ab9035e0052002c0130002019401d800f00120a5c0068003004613045a8814d1c4606dc0dd89851252001455c8015826e042422080748027003c0118007001a0f34001800100ca002402d86cb1c8a00ec00683c10022005c0148137122600942b0400f801a012400080650046003a000c02300120004006803d0092002c007c03b00820534015400b809600bc02240018006000401e80188003008c0048003000e0034026803d00aa258436586c50002136c7798d1b0052002c27f8f03092e35bc0a580a5017a039410b8241006201b409680f68017008c05a400180aa1b143658003007a) (ReplayFast.packedGroup 0 0x7400380230012000c000800c8007001400580110002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35453 : (runProg 6 (evenMask 217) (s35453,get4 s35453 0) p35453).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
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
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h63 h64 h69 h74 h80 h84 h85 h94 h104 h107 h108 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s35453 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,Z5355,Z917,Z917⟩,⟨(R Z1789 u43 43),(R Z6062 u28 28),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u126 Z2806 126),(R Z7261 u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z247,Z4490,Z247,Z247⟩,⟨(R u7 Z1141 7),Z5504,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z1966 104),(R (R Z6334 u80 80) u108 108),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2962 121),Z7704,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u74 Z470 74),Z4849,(R u74 Z470 74),(R u74 Z470 74)⟩,⟨Z1341,Z5691,Z1341,Z1341⟩,⟨(R (R u107 Z2237 107) u108 108),Z6522,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3352⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),Z5043,(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨(R Z1603 u127 127),(R (R Z5846 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2551 121),(R Z6760 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1001 84),Z5392,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1844 u40 40) u52 52),Z6180,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2848,(R (R Z7446 u28 28) u80 80),Z2848,Z2848⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4671 u63 63) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1197,Z5549,Z1197,Z1197⟩,⟨(R u71 Z2021 71),Z6380,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3046 121),(R (R Z7755 u28 28) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u74 Z489 74),Z4887,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1392,(R (R Z5731 u63 63) u127 127),Z1392,Z1392⟩,⟨(R Z2267 u43 43),Z6570,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3390⟩,⟨⟨(R u7 Z725 7),(R (R Z5221 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5870 u63 63) u127 127),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2631,(R Z6814 u108 108),Z2631,Z2631⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4114,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1017 84),(R (R Z5417 u63 63) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1888,Z6232,Z1888,Z1888⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z7538,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4739,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1222,Z5606,Z1222,Z1222⟩,⟨(R u104 Z2077 104),Z6422,(R u104 Z2077 104),(R u104 Z2077 104)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z551,Z4929,Z551,Z551⟩,⟨(R u84 Z1437 84),(R (R Z5767 u63 63) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2401,(R Z6616 u108 108),Z2401,Z2401⟩,Z3488⟩,⟨⟨Z782,Z5266,Z782,Z782⟩,⟨Z1712,Z5974,Z1712,Z1712⟩,⟨(R u116 Z2697 116),(R Z6870 u108 108),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3712⟩⟩,⟨⟨⟨Z141,(R (R Z4311 u63 63) u127 127),Z141,Z141⟩,⟨(R (R Z1098 u30 30) u54 54),Z5467,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1921 u69 69),(R Z6296 u80 80),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u57 Z2946 57),(R Z7608 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4800,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1270 121),(R (R Z5649 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),(R (R Z6480 u85 85) u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3318⟩,⟨⟨Z623,(R (R Z4978 u63 63) u127 127),Z623,Z623⟩,⟨Z1553,(R (R Z5788 u63 63) u127 127),Z1553,Z1553⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6698 u108 108),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3531⟩,⟨⟨(R Z888 u20 20),(R (R Z5302 u63 63) u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1750,Z6006,Z1750,Z1750⟩,⟨(R u116 Z2713 116),Z7001,(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3832,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z942 u20 20),(R (R Z5362 u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u107 Z1796 107),Z6070,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u126 Z2813 126),(R Z7274 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z268,Z4539,Z268,Z268⟩,⟨(R u7 Z1148 7),Z5509,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1992 7),Z6352,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7715,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u74 Z477 74),Z4861,(R u74 Z477 74),(R u74 Z477 74)⟩,⟨Z1359,(R (R Z5697 u63 63) u127 127),Z1359,Z1359⟩,⟨(R u107 Z2241 107),(R Z6534 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3359⟩,⟨⟨(R u74 Z683 74),(R (R Z5050 u63 63) u127 127),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1614,Z5853,Z1614,Z1614⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6785 u80 80),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3877,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5397,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z6192,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨Z2855,(R Z7461 u80 80),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z303 7),Z4695,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1205 u20 20),(R (R Z5571 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u104 Z2058 104),Z6398,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z3059 121),(R Z7772 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z493,(R (R Z4893 u63 63) u127 127),Z493,Z493⟩,⟨Z1423,Z5741,Z1423,Z1423⟩,⟨Z2310,Z6578,Z2310,Z2310⟩,Z3428⟩,⟨⟨(R u71 Z748 71),Z5231,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),Z5902,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2645 116),(R Z6839 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3651⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4194,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1032,Z5431,Z1032,Z1032⟩,⟨Z1897,(R Z6248 u85 85),Z1897,Z1897⟩,⟨(R u104 Z2914 104),(R Z7578 u28 28),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4750 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1226 84),(R (R Z5616 u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u104 Z2081 104),(R Z6436 u108 108),(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u74 Z574 74),Z4934,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨Z1443,Z5772,Z1443,Z1443⟩,⟨(R u107 Z2428 107),Z6628,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3498⟩,⟨⟨(R u1 Z823 1),Z5273,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1724,(R Z5982 u85 85),Z1724,Z1724⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6920 u85 85),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3729⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4367 u63 63) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1118,Z5481,Z1118,Z1118⟩,⟨Z1931,(R Z6306 u80 80),Z1931,Z1931⟩,⟨(R u121 Z2950 121),(R (R Z7639 u85 85) u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z387,(R (R Z4812 u63 63) u127 127),Z387,Z387⟩,⟨(R u121 Z1277 121),Z5659,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2159 u10 10) u46 46),(R Z6492 u85 85),(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,Z3322⟩,⟨⟨Z631,(R (R Z4990 u63 63) u127 127),Z631,Z631⟩,⟨(R Z1577 u63 63),(R (R Z5827 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u57 Z2509 57),(R Z6716 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3547⟩,⟨⟨Z895,Z5310,Z895,Z895⟩,⟨Z1756,Z6020,Z1756,Z1756⟩,⟨Z2738,(R Z7012 u108 108),Z2738,Z2738⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z948 84),Z5371,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u107 Z1808 107),Z6080,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2821,(R Z7322 u28 28),Z2821,Z2821⟩⟩,⟨⟨Z288,Z4582,Z288,Z288⟩,⟨(R u71 Z1165 71),Z5519,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1997 7),(R Z6362 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7734 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u74 Z481 74),Z4866,(R u74 Z481 74),(R u74 Z481 74)⟩,⟨Z1372,Z5703,Z1372,Z1372⟩,⟨Z2256,(R Z6544 u28 28),Z2256,Z2256⟩,Z3376⟩,⟨⟨(R u7 Z710 7),Z5197,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5859 u63 63) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2589 116),(R Z6794 u85 85),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3907,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5404,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u104 Z1857 104),Z6200,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2873 u127 127),(R (R Z7483 u80 80) u108 108),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z313 7),Z4709,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1210,(R (R Z5580 u63 63) u127 127),Z1210,Z1210⟩,⟨(R u104 Z2067 104),Z6408,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7793 u108 108),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),Z4901,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u84 Z1428 84),(R (R Z5746 u63 63) u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6588 u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3451⟩,⟨⟨Z770,(R (R Z5246 u63 63) u127 127),Z770,Z770⟩,⟨(R u65 Z1694 65),Z5954,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2655,Z6848,Z2655,Z2655⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4246,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,Z5447,Z1046,Z1046⟩,⟨Z1902,Z6260,Z1902,Z1902⟩,⟨(R u116 Z2922 116),(R Z7591 u28 28),(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4782,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),(R (R Z5637 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z6454 u28 28) u85 85),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 Z3301 126)⟩,⟨⟨Z599,Z4947,Z599,Z599⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5778 u63 63) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u107 Z2434 107),Z6642,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3505⟩,⟨⟨(R u65 Z851 65),Z5288,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1734,(R Z5990 u28 28),Z1734,Z1734⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6959 u85 85),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4419 u63 63) u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1126 u85 85) u94 94),Z5491,(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z6314 u80 80),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2954 121),(R Z7660 u85 85),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4837 u63 63) u127 127),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1288,Z5666,Z1288,Z1288⟩,⟨(R (R Z2183 u108 108) u110 110),Z6500,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3326⟩,⟨⟨Z644,Z5008,Z644,Z644⟩,⟨Z1581,Z5833,Z1581,Z1581⟩,⟨(R u121 Z2535 121),Z6724,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3563⟩,⟨⟨(R u84 Z902 84),Z5316,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1760,Z6040,Z1760,Z1760⟩,⟨Z2748,(R Z7201 u80 80),Z2748,Z2748⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z997 84),Z5377,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1822,Z6100,Z1822,Z1822⟩,⟨Z2829,(R (R Z7425 u80 80) u85 85),Z2829,Z2829⟩⟩,⟨⟨Z292,(R (R Z4646 u63 63) u127 127),Z292,Z292⟩,⟨(R Z1177 u85 85),(R (R Z5531 u63 63) u127 127),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6370,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3018,(R (R Z7744 u28 28) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u74 Z485 74),Z4883,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1388,Z5713,Z1388,Z1388⟩,⟨Z2260,(R Z6558 u28 28),Z2260,Z2260⟩,Z3384⟩,⟨⟨(R u7 Z719 7),Z5206,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5864,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2613,(R Z6802 u108 108),Z2613,Z2613⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4042,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1013 84),Z5413,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1873,Z6212,Z1873,Z1873⟩,⟨Z2878,(R Z7518 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4727 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1217,(R (R Z5585 u63 63) u127 127),Z1217,Z1217⟩,⟨(R u104 Z2072 104),Z6414,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u116 Z3115 116),(R Z7804 u108 108),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u107 Z535 107),Z4923,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1432,(R (R Z5751 u63 63) u127 127),Z1432,Z1432⟩,⟨(R Z2342 u110 110),Z6602,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3469⟩,⟨⟨Z775,Z5254,Z775,Z775⟩,⟨(R u65 Z1701 65),Z5966,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2693 116),Z6857,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4266,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,Z5459,Z1077,Z1077⟩,⟨Z1911,(R Z6280 u108 108),Z1911,Z1911⟩,⟨(R u57 Z2939 57),Z7597,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4793,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),Z5643,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6464 u85 85),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 Z3305 126)⟩,⟨⟨Z615,Z4964,Z615,Z615⟩,⟨(R (R Z1495 u85 85) u94 94),Z5784,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2454,(R Z6660 u108 108),Z2454,Z2454⟩,Z3521⟩,⟨⟨Z882,Z5296,Z882,Z882⟩,⟨Z1743,Z5998,Z1743,Z1743⟩,⟨(R u116 Z2709 116),(R (R Z6978 u85 85) u108 108),(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4466 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),Z5495,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1957,(R Z6322 u80 80),Z1957,Z1957⟩,⟨(R u121 Z2958 121),(R Z7690 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4845,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u74 Z1317 74),Z5680,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u107 Z2232 107),Z6508,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3335⟩,⟨⟨(R Z650 u69 69),Z5019,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1590,Z5838,Z1590,Z1590⟩,⟨(R u121 Z2544 121),Z6753,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3570⟩,⟨⟨Z908,(R (R Z5326 u63 63) u127 127),Z908,Z908⟩,⟨Z1765,Z6048,Z1765,Z1765⟩,⟨(R Z2770 u85 85),(R Z7248 u28 28),(R Z2770 u85 85),(R Z2770 u85 85)⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3828,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z938 u20 20),Z5356,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1790 u43 43),(R Z6064 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u126 Z2807 126),Z7265,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z259,Z4506,Z259,Z259⟩,⟨(R u7 Z1143 7),(R (R Z5505 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1975 u110 110),(R (R Z6336 u80 80) u108 108),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2963 121),Z7705,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u74 Z472 74),Z4852,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1352,(R (R Z5692 u63 63) u127 127),Z1352,Z1352⟩,⟨(R (R u107 Z2238 107) u108 108),Z6524,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3353⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5045,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1604 u127 127),Z5848,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2556,Z6763,Z2556,Z2556⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1002 84),Z5393,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 Z1845 104),Z6184,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2851 u63 63),(R (R (R Z7449 u28 28) u80 80) u108 108),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z297 u69 69),Z4686,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1198,(R (R Z5550 u63 63) u127 127),Z1198,Z1198⟩,⟨(R u71 Z2022 71),(R Z6386 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7763 u28 28) u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u74 Z490 74),(R (R Z4888 u63 63) u127 127),(R u74 Z490 74),(R u74 Z490 74)⟩,⟨Z1393,Z5736,Z1393,Z1393⟩,⟨Z2295,Z6572,Z2295,Z2295⟩,Z3422⟩,⟨⟨(R u71 Z742 71),Z5222,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,(R (R Z5871 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2632,Z6831,Z2632,Z2632⟩,Z3645⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4118 u63 63) u127 127),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1025,Z5423,Z1025,Z1025⟩,⟨Z1893,(R Z6236 u80 80),Z1893,Z1893⟩,⟨(R u104 Z2907 104),(R Z7548 u108 108),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u71 Z328 71),Z4741,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1223,(R (R Z5607 u63 63) u127 127),Z1223,Z1223⟩,⟨(R u104 Z2078 104),Z6424,(R u104 Z2078 104),(R u104 Z2078 104)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z553,Z4931,Z553,Z553⟩,⟨(R u84 Z1438 84),Z5768,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2423 u43 43),Z6618,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3489⟩,⟨⟨Z783,(R (R Z5267 u63 63) u127 127),Z783,Z783⟩,⟨Z1718,Z5976,Z1718,Z1718⟩,⟨(R u116 Z2698 116),(R Z6880 u108 108),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3713⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4313,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5468,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1922 u69 69),(R Z6298 u80 80),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z2947 57),(R Z7614 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4801,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1271 121),Z5650,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2136,(R Z6484 u85 85),Z2136,Z2136⟩,Z3319⟩,⟨⟨Z625,Z4979,Z625,Z625⟩,⟨Z1554,Z5821,Z1554,Z1554⟩,⟨(R u104 Z2488 104),(R Z6700 u108 108),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3534⟩,⟨⟨(R u84 Z891 84),(R (R Z5306 u63 63) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1751,Z6008,Z1751,Z1751⟩,⟨Z2719,(R Z7005 u108 108),Z2719,Z2719⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3833,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z944 84),Z5365,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u107 Z1799 107),Z6072,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u126 Z2815 126),Z7275,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z269,(R (R Z4550 u63 63) u127 127),Z269,Z269⟩,⟨(R u7 Z1149 7),Z5510,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1993 7),(R Z6356 u85 85),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7727 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u74 Z478 74),Z4862,(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R Z1363 u28 28),Z5698,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2253,(R Z6536 u28 28),Z2253,Z2253⟩,Z3372⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5052,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5855,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6786 u80 80),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3613⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3878,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5398,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u104 Z1851 104),(R Z6194 u28 28),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2863,(R (R Z7464 u80 80) u108 108),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z304 7),Z4702,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1206,Z5575,Z1206,Z1206⟩,⟨(R u104 Z2059 104),Z6400,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7775,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z514,(R (R Z4897 u63 63) u127 127),Z514,Z514⟩,⟨Z1424,(R (R Z5742 u63 63) u127 127),Z1424,Z1424⟩,⟨Z2313,Z6580,Z2313,Z2313⟩,Z3443⟩,⟨⟨(R u71 Z749 71),Z5233,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1674 1),Z5926,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2646 116),(R Z6841 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3653⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4211,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1034,(R (R Z5442 u63 63) u127 127),Z1034,Z1034⟩,⟨Z1898,Z6252,Z1898,Z1898⟩,⟨(R u116 (R u104 Z2916 104) 116),(R Z7588 u28 28),(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4772,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1228,Z5628,Z1228,Z1228⟩,⟨(R u104 Z2082 104),Z6440,(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u74 Z575 74),Z4935,(R u74 Z575 74),(R u74 Z575 74)⟩,⟨Z1447,(R (R Z5773 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2429,Z6632,Z2429,Z2429⟩,Z3500⟩,⟨⟨(R u65 Z840 65),Z5275,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1726,(R Z5984 u85 85),Z1726,Z1726⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R Z6934 u80 80) u85 85),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z3732⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4369,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1121,(R (R Z5487 u63 63) u127 127),Z1121,Z1121⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z6308 u80 80),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2951 121),(R (R (R Z7648 u28 28) u85 85) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4824,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z5661,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2161 u10 10) u46 46),(R Z6494 u28 28),(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,Z3323⟩,⟨⟨Z632,Z4994,Z632,Z632⟩,⟨(R Z1578 u63 63),Z5828,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u57 Z2512 57),Z6717,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3548⟩,⟨⟨Z897,(R (R Z5311 u63 63) u127 127),Z897,Z897⟩,⟨Z1757,Z6026,Z1757,Z1757⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7031 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3860,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z950 84),(R (R Z5372 u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1814,(R Z6086 u108 108),Z1814,Z1814⟩,⟨Z2825,(R Z7373 u108 108),Z2825,Z2825⟩⟩,⟨⟨Z289,(R (R Z4587 u63 63) u127 127),Z289,Z289⟩,⟨(R u71 Z1172 71),(R (R Z5520 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6364 u28 28),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7737 u28 28) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u74 Z482 74),(R (R Z4867 u63 63) u127 127),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨Z1373,(R (R Z5704 u63 63) u127 127),Z1373,Z1373⟩,⟨Z2257,(R Z6546 u28 28),Z2257,Z2257⟩,Z3378⟩,⟨⟨(R u7 Z713 7),Z5198,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1637,Z5860,Z1637,Z1637⟩,⟨(R u116 Z2598 116),Z6798,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3971 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1010 84),Z5406,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u116 Z1860 116),Z6202,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2875 u127 127),(R (R Z7485 u80 80) u108 108),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z315 7),Z4714,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1212,Z5581,Z1212,Z1212⟩,⟨(R u104 Z2069 104),(R Z6409 u28 28),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7797,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z525,(R (R Z4902 u63 63) u127 127),Z525,Z525⟩,⟨(R u84 Z1429 84),Z5748,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2334,Z6592,Z2334,Z2334⟩,Z3452⟩,⟨⟨Z771,Z5248,Z771,Z771⟩,⟨(R u65 Z1695 65),Z5956,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2658,Z6849,Z2658,Z2658⟩,Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4251 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1047,Z5450,Z1047,Z1047⟩,⟨Z1903,Z6264,Z1903,Z1903⟩,⟨(R u116 (R u104 Z2923 104) 116),(R (R Z7593 u28 28) u108 108),(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4783 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1242 57),Z5638,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2115 121),(R (R Z6456 u28 28) u85 85),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3302 126)⟩,⟨⟨Z605,Z4948,Z605,Z605⟩,⟨(R (R Z1470 u30 30) u61 61),Z5779,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u107 Z2438 107),Z6644,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3506⟩,⟨⟨(R u65 Z853 65),Z5290,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1735,(R Z5992 u28 28),Z1735,Z1735⟩,⟨(R u116 Z2706 116),(R Z6961 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3738⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4446,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R Z1127 u85 85) u94 94),Z5492,(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨(R u104 Z1951 104),(R Z6316 u80 80),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2955 121),(R (R Z7663 u85 85) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4839,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5668,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2226 107),Z6502,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3328⟩,⟨⟨(R Z646 u69 69),Z5010,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1582,(R (R Z5834 u63 63) u127 127),Z1582,Z1582⟩,⟨(R u121 Z2538 121),Z6725,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3564⟩,⟨⟨(R u84 Z903 84),Z5317,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1761,(R Z6041 u80 80),Z1761,Z1761⟩,⟨Z2766,(R Z7211 u108 108),Z2766,Z2766⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z998 84),Z5378,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1827,Z6172,Z1827,Z1827⟩,⟨Z2831,(R (R Z7440 u80 80) u108 108),Z2831,Z2831⟩⟩,⟨⟨Z293,(R (R Z4647 u63 63) u127 127),Z293,Z293⟩,⟨Z1182,Z5538,Z1182,Z1182⟩,⟨(R u71 Z2016 71),Z6372,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),(R Z7747 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u74 Z486 74),Z4884,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1389,Z5715,Z1389,Z1389⟩,⟨Z2261,(R Z6560 u28 28),Z2261,Z2261⟩,Z3385⟩,⟨⟨(R u7 Z720 7),(R (R Z5207 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1654 u94 94),(R (R Z5865 u63 63) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2625,(R Z6806 u85 85),Z2625,Z2625⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4046 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5414 u63 63) u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1876,(R Z6218 u108 108),Z1876,Z1876⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R Z7527 u28 28) u108 108),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4729 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1219 84),(R (R Z5586 u63 63) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u104 Z2073 104),Z6416,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R Z3120 u108 108),(R Z7812 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u107 Z538 107),Z4925,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1433,(R (R Z5752 u63 63) u127 127),Z1433,Z1433⟩,⟨(R Z2344 u110 110),Z6604,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3470⟩,⟨⟨Z777,Z5256,Z777,Z777⟩,⟨(R u65 Z1703 65),Z5968,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2694 116),(R Z6859 u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4286,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,Z5462,Z1079,Z1079⟩,⟨Z1914,Z6284,Z1914,Z1914⟩,⟨(R u57 Z2940 57),(R Z7601 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4795,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1256,Z5645,Z1256,Z1256⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6468 u85 85),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u126 Z3306 126)⟩,⟨⟨Z618,(R (R Z4965 u63 63) u127 127),Z618,Z618⟩,⟨(R (R Z1497 u85 85) u94 94),(R (R Z5785 u63 63) u127 127),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2461,Z6664,Z2461,Z2461⟩,Z3522⟩,⟨⟨Z883,(R (R Z5297 u63 63) u127 127),Z883,Z883⟩,⟨Z1744,Z6000,Z1744,Z1744⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6979 u85 85),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4467 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),Z5497,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1960,(R Z6324 u80 80),Z1960,Z1960⟩,⟨(R u121 Z2959 121),(R (R Z7693 u28 28) u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4846,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u74 Z1322 74),(R (R Z5686 u63 63) u127 127),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u107 Z2233 107),Z6512,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3337⟩,⟨⟨(R Z651 u69 69),(R (R Z5020 u63 63) u127 127),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1591,Z5841,Z1591,Z1591⟩,⟨(R u121 Z2547 121),(R Z6754 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3572⟩,⟨⟨Z909,Z5350,Z909,Z909⟩,⟨Z1771,Z6052,Z1771,Z1771⟩,⟨(R Z2771 u85 85),(R Z7250 u28 28),(R Z2771 u85 85),(R Z2771 u85 85)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z940 u20 20),Z5359,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1791 u43 43),Z6066,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 Z2809 126),(R Z7268 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z265,(R (R Z4510 u63 63) u127 127),Z265,Z265⟩,⟨(R u7 Z1145 7),(R (R Z5507 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1977,(R Z6340 u80 80),Z1977,Z1977⟩,⟨(R u121 Z2964 121),(R Z7708 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u74 Z473 74),Z4857,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1355,Z5694,Z1355,Z1355⟩,⟨(R (R u107 Z2239 107) u108 108),Z6530,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3355⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R (R Z5046 u63 63) u127 127),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R Z1605 u127 127),(R (R Z5849 u63 63) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2560,(R Z6779 u80 80),Z2560,Z2560⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5395,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u116 Z1847 116),(R Z6188 u85 85),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2852,(R (R Z7452 u28 28) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4691 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1202,Z5562,Z1202,Z1202⟩,⟨(R u71 Z2023 71),Z6390,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3048 121),(R (R Z7765 u28 28) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u74 Z491 74),Z4889,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1421,(R (R Z5737 u63 63) u127 127),Z1421,Z1421⟩,⟨Z2306,Z6574,Z2306,Z2306⟩,Z3425⟩,⟨⟨(R u71 Z745 71),Z5223,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1663 1),(R (R Z5872 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2635 u52 52),Z6832,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4119 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1027,Z5427,Z1027,Z1027⟩,⟨Z1894,Z6240,Z1894,Z1894⟩,⟨(R u116 Z2909 116),(R Z7561 u108 108),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4744,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1224,Z5611,Z1224,Z1224⟩,⟨(R u104 Z2079 104),Z6428,(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R u126 Z3195 126)⟩,⟨⟨Z555,Z4932,Z555,Z555⟩,⟨Z1439,Z5769,Z1439,Z1439⟩,⟨(R Z2425 u63 63),Z6620,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3491⟩,⟨⟨(R u1 Z814 1),Z5270,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1720,Z5978,Z1720,Z1720⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6905 u85 85),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3715⟩⟩,⟨⟨⟨Z163,Z4322,Z163,Z163⟩,⟨(R (R Z1101 u30 30) u54 54),Z5471,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1923 u69 69),(R Z6300 u80 80),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7615,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4807,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u121 Z1274 121),(R (R Z5651 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2138,(R Z6489 u85 85),Z2138,Z2138⟩,Z3320⟩,⟨⟨Z628,Z4983,Z628,Z628⟩,⟨Z1555,(R (R Z5822 u63 63) u127 127),Z1555,Z1555⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),Z6708,(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,Z3545⟩,⟨⟨(R u84 Z892 84),Z5308,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1752,(R Z6014 u108 108),Z1752,Z1752⟩,⟨Z2732,Z7008,Z2732,Z2732⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3854,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z945 84),Z5367,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u107 Z1802 107),Z6074,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u126 Z2816 126),(R Z7287 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z270,(R (R Z4551 u63 63) u127 127),Z270,Z270⟩,⟨(R u71 Z1161 71),Z5513,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1995 7),Z6358,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7729 u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u74 Z479 74),Z4863,(R u74 Z479 74),(R u74 Z479 74)⟩,⟨(R Z1364 u28 28),Z5700,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2254,(R Z6538 u28 28),Z2254,Z2254⟩,Z3373⟩,⟨⟨Z705,(R (R Z5053 u63 63) u127 127),Z705,Z705⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5856 u63 63) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2585 u54 54),(R (R Z6789 u80 80) u108 108),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3614⟩⟩,⟨⟨⟨Z35,Z3879,Z35,Z35⟩,⟨(R u84 Z1007 84),Z5401,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u116 Z1854 116),(R Z6196 u28 28),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2864,(R Z7467 u80 80),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4706 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1207 u20 20),(R (R Z5576 u63 63) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u104 Z2061 104),(R Z6404 u85 85),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3071,(R Z7778 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R Z515 u43 43),Z4899,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u84 Z1425 84),Z5743,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6585 u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3445⟩,⟨⟨(R u71 Z751 71),(R (R Z5234 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),Z5930,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2647 116),(R (R Z6844 u28 28) u108 108),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4221,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1038,Z5444,Z1038,Z1038⟩,⟨Z1899,(R Z6256 u28 28),Z1899,Z1899⟩,⟨(R u104 Z2920 104),(R Z7589 u28 28),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4774,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1232,(R (R Z5631 u63 63) u127 127),Z1232,Z1232⟩,⟨Z2083,Z6448,Z2083,Z2083⟩,(R u126 Z3204 126)⟩,⟨⟨Z580,(R (R Z4936 u63 63) u127 127),Z580,Z580⟩,⟨Z1461,Z5775,Z1461,Z1461⟩,⟨Z2431,(R Z6638 u108 108),Z2431,Z2431⟩,Z3501⟩,⟨⟨(R u65 Z845 65),(R (R Z5276 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1729,Z5986,Z1729,Z1729⟩,⟨(R u116 Z2703 116),(R (R Z6942 u80 80) u108 108),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4406,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z1123 u85 85) u94 94),Z5488,(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R Z6310 u28 28) u80 80),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2952 121),(R Z7652 u85 85),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4825 u63 63) u127 127),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u121 Z1280 121),(R (R Z5662 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2162 u10 10) u46 46),(R Z6496 u28 28),(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,Z3324⟩,⟨⟨Z635,Z4998,Z635,Z635⟩,⟨(R Z1579 u63 63),(R (R Z5831 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2515 57),(R Z6719 u85 85),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3550⟩,⟨⟨Z899,(R (R Z5312 u63 63) u127 127),Z899,Z899⟩,⟨Z1758,Z6028,Z1758,Z1758⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7192 u28 28) u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z952 84),Z5375,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1818,Z6090,Z1818,Z1818⟩,⟨Z2826,(R (R Z7407 u80 80) u108 108),Z2826,Z2826⟩⟩,⟨⟨Z290,Z4633,Z290,Z290⟩,⟨(R u71 Z1174 71),Z5524,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6366,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7740 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u74 Z483 74),Z4877,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1375,(R (R Z5706 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2258,(R Z6548 u28 28),Z2258,Z2258⟩,Z3380⟩,⟨⟨(R u7 Z714 7),Z5202,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1639,(R (R Z5861 u63 63) u127 127),Z1639,Z1639⟩,⟨(R u116 Z2602 116),Z6799,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3982,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5407 u63 63) u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u116 (R u104 Z1863 104) 116),Z6204,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R Z2876 u127 127),(R Z7491 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4718 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1213 84),(R (R Z5583 u63 63) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u104 Z2070 104),(R Z6410 u28 28),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7799 u108 108),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4903 u63 63) u127 127),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1430,(R (R Z5749 u63 63) u127 127),Z1430,Z1430⟩,⟨Z2336,Z6598,Z2336,Z2336⟩,Z3456⟩,⟨⟨Z772,Z5250,Z772,Z772⟩,⟨(R u65 Z1698 65),Z5962,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,(R Z6852 u108 108),Z2659,Z2659⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4254,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,Z5452,Z1049,Z1049⟩,⟨Z1905,Z6268,Z1905,Z1905⟩,⟨(R u104 Z2924 104),(R Z7594 u28 28),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u7 Z337 7),Z4787,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1244 57),Z5641,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2117 121),(R Z6457 u85 85),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3303 126)⟩,⟨⟨Z606,Z4950,Z606,Z606⟩,⟨(R (R Z1472 u30 30) u61 61),Z5781,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u107 Z2440 107),Z6652,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3517⟩,⟨⟨(R Z859 u85 85),(R (R Z5291 u63 63) u127 127),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1739,Z5994,Z1739,Z1739⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R Z6972 u28 28) u85 85),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4453,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1128 u94 94),(R (R Z5493 u63 63) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 Z1953 104),(R Z6318 u80 80),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2956 121),(R (R Z7684 u85 85) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4842,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u30 30),Z5670,(R (R (R Z1311 u10 10) u28 28) u30 30),(R (R (R Z1311 u10 10) u28 28) u30 30)⟩,⟨(R u107 Z2228 107),Z6504,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3331⟩,⟨⟨(R Z647 u69 69),(R (R Z5011 u63 63) u127 127),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1584,(R (R Z5836 u63 63) u127 127),Z1584,Z1584⟩,⟨(R u121 Z2541 121),(R Z6727 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3566⟩,⟨⟨(R u84 Z904 84),Z5319,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1762,(R Z6042 u80 80),Z1762,Z1762⟩,⟨(R Z2767 u85 85),(R Z7217 u28 28),(R Z2767 u85 85),(R Z2767 u85 85)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z999 84),Z5380,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1833,(R Z6174 u80 80),Z1833,Z1833⟩,⟨Z2832,(R (R Z7444 u28 28) u80 80),Z2832,Z2832⟩⟩,⟨⟨(R Z294 u69 69),Z4666,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1191,(R (R Z5541 u63 63) u127 127),Z1191,Z1191⟩,⟨(R u71 Z2018 71),Z6374,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),(R (R Z7750 u28 28) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u74 Z487 74),Z4885,(R u74 Z487 74),(R u74 Z487 74)⟩,⟨Z1390,(R (R Z5716 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2262,(R Z6566 u28 28),Z2262,Z2262⟩,Z3386⟩,⟨⟨(R u7 Z722 7),Z5212,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5868 u63 63) u127 127),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2626,(R Z6808 u28 28),Z2626,Z2626⟩,Z3641⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4058,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5415,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1879,(R Z6220 u108 108),Z1879,Z1879⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7531,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4730 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1220 84),Z5596,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u104 Z2074 104),Z6418,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7837 u108 108),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z540,Z4926,Z540,Z540⟩,⟨(R u84 Z1434 84),Z5762,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2345 u110 110),Z6606,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3471⟩,⟨⟨Z779,(R (R Z5257 u63 63) u127 127),Z779,Z779⟩,⟨(R u65 Z1704 65),(R Z5970 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2695 116),Z6862,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4306,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R (R Z5463 u63 63) u127 127),Z1082,Z1082⟩,⟨(R Z1919 u69 69),Z6292,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z2941 57),Z7604,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4797,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1265 121),(R (R Z5646 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6472 u85 85),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R Z3315 u127 127)⟩,⟨⟨Z620,Z4967,Z620,Z620⟩,⟨(R (R Z1498 u85 85) u94 94),Z5786,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6672,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3524⟩,⟨⟨(R Z885 u20 20),Z5299,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1746,Z6002,Z1746,Z1746⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6988 u108 108),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4474,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5498 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z1962 104),(R Z6326 u80 80),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2960 121),Z7697,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u74 Z467 74),Z4847,(R u74 Z467 74),(R u74 Z467 74)⟩,⟨(R u74 Z1328 74),Z5687,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u107 Z2234 107),(R Z6518 u108 108),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3341⟩,⟨⟨Z652,(R (R Z5041 u63 63) u127 127),Z652,Z652⟩,⟨(R Z1601 u127 127),(R (R Z5842 u63 63) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u121 Z2548 121),Z6756,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3589⟩,⟨⟨Z910,(R (R Z5351 u63 63) u127 127),Z910,Z910⟩,⟨(R Z1787 u43 43),(R Z6056 u85 85),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u126 Z2800 126),(R (R Z7253 u28 28) u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z941 u20 20),Z5361,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u107 Z1793 107),Z6068,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u126 Z2812 126),Z7271,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z267,(R (R Z4511 u63 63) u127 127),Z267,Z267⟩,⟨(R u7 Z1146 7),(R (R Z5508 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1990 7),(R Z6348 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2965,(R Z7714 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u74 Z476 74),(R (R Z4858 u63 63) u127 127),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1358,Z5696,Z1358,Z1358⟩,⟨(R (R u107 Z2240 107) u108 108),Z6532,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3357⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),Z5047,(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨Z1606,(R (R Z5852 u63 63) u127 127),Z1606,Z1606⟩,⟨Z2570,(R (R Z6783 u28 28) u80 80),Z2570,Z2570⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1004 84),(R (R Z5396 u63 63) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1848,Z6190,Z1848,Z1848⟩,⟨Z2854,(R (R Z7457 u80 80) u108 108),Z2854,Z2854⟩⟩,⟨⟨(R u7 Z302 7),Z4693,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1203 u20 20),(R (R Z5565 u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u104 Z2057 104),Z6392,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7769,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u74 Z492 74),Z4892,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u84 Z1422 84),Z5739,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2308,Z6576,Z2308,Z2308⟩,Z3427⟩,⟨⟨(R u71 Z746 71),Z5227,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1666 1),Z5890,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2642 116),(R Z6835 u108 108),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4190,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1030,(R (R Z5430 u63 63) u127 127),Z1030,Z1030⟩,⟨Z1895,Z6244,Z1895,Z1895⟩,⟨(R u116 (R u104 Z2910 104) 116),(R (R Z7568 u28 28) u85 85),(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4749,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1225 84),Z5615,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u104 Z2080 104),(R Z6434 u108 108),(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R u126 Z3197 126)⟩,⟨⟨Z564,Z4933,Z564,Z564⟩,⟨(R u84 Z1440 84),Z5771,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6626,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3495⟩,⟨⟨(R u1 Z817 1),Z5271,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1723,Z5980,Z1723,Z1723⟩,⟨(R u116 Z2700 116),(R Z6913 u108 108),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3725⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4362,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1114,(R (R Z5472 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1924,(R (R Z6304 u80 80) u85 85),Z1924,Z1924⟩,⟨(R u121 Z2949 121),(R Z7627 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4811,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u121 Z1276 121),(R (R Z5652 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2157 u46 46),(R Z6490 u85 85),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3321⟩,⟨⟨Z629,Z4987,Z629,Z629⟩,⟨Z1574,Z5826,Z1574,Z1574⟩,⟨Z2507,Z6714,Z2507,Z2507⟩,Z3546⟩,⟨⟨(R u84 Z894 84),(R (R Z5309 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1755,(R Z6016 u108 108),Z1755,Z1755⟩,⟨Z2735,Z7009,Z2735,Z2735⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z947 84),Z5369,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u107 Z1805 107),Z6076,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 Z2818 126),(R Z7289 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z287,Z4578,Z287,Z287⟩,⟨(R u71 Z1163 71),Z5517,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1996 7),Z6360,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7733 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u74 Z480 74),Z4865,(R u74 Z480 74),(R u74 Z480 74)⟩,⟨Z1370,(R (R Z5701 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2255,(R Z6542 u28 28),Z2255,Z2255⟩,Z3375⟩,⟨⟨(R u7 Z707 7),(R (R Z5056 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5858,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z6792 u80 80),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1008 84),(R (R Z5402 u63 63) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u116 (R u104 Z1856 104) 116),Z6198,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R Z2872 u127 127),(R (R Z7470 u80 80) u108 108),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4707 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1209 84),Z5577,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u104 Z2064 104),Z6406,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7779,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4900 u63 63) u127 127),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1426,Z5745,Z1426,Z1426⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6586 u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3446⟩,⟨⟨Z761,Z5245,Z761,Z761⟩,⟨(R u65 Z1692 65),Z5942,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2649 116),(R Z6847 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3661⟩⟩,⟨⟨⟨Z88,Z4239,Z88,Z88⟩,⟨Z1044,Z5446,Z1044,Z1044⟩,⟨Z1900,Z6258,Z1900,Z1900⟩,⟨(R u116 (R u104 Z2921 104) 116),(R Z7590 u28 28),(R u116 (R u104 Z2921 104) 116),(R u116 (R u104 Z2921 104) 116)⟩⟩,⟨⟨Z334,Z4777,Z334,Z334⟩,⟨Z1235,Z5633,Z1235,Z1235⟩,⟨(R u57 Z2089 57),(R Z6452 u85 85),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4946,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1464,Z5777,Z1464,Z1464⟩,⟨(R u107 Z2432 107),(R Z6640 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3503⟩,⟨⟨(R u65 Z847 65),Z5286,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1732,Z5988,Z1732,Z1732⟩,⟨(R u116 Z2704 116),(R Z6955 u108 108),(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4418 u63 63) u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1124 u85 85) u94 94),Z5489,(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z6312 u28 28) u80 80),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2953 121),(R Z7659 u85 85),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4836,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1282,Z5665,Z1282,Z1282⟩,⟨(R u74 Z2171 74),Z6498,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3325⟩,⟨⟨Z641,Z5000,Z641,Z641⟩,⟨Z1580,Z5832,Z1580,Z1580⟩,⟨(R u57 Z2518 57),Z6723,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3559⟩,⟨⟨(R u84 Z901 84),Z5315,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1759,Z6036,Z1759,Z1759⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7195 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z969,Z5376,Z969,Z969⟩,⟨Z1820,Z6092,Z1820,Z1820⟩,⟨Z2828,(R (R Z7413 u28 28) u80 80),Z2828,Z2828⟩⟩,⟨⟨Z291,Z4634,Z291,Z291⟩,⟨(R u71 Z1175 71),Z5529,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6368,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7741 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u74 Z484 74),(R (R Z4882 u63 63) u127 127),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1384,(R (R Z5707 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2259,(R (R Z6554 u28 28) u108 108),Z2259,Z2259⟩,Z3382⟩,⟨⟨(R u7 Z716 7),Z5204,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1641,(R (R Z5862 u63 63) u127 127),Z1641,Z1641⟩,⟨Z2611,Z6800,Z2611,Z2611⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4034,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5411 u63 63) u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1871,Z6208,Z1871,Z1871⟩,⟨(R Z2877 u127 127),(R (R Z7508 u85 85) u108 108),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4719 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1215 84),Z5584,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u104 Z2071 104),(R Z6412 u28 28),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u116 Z3102 116),Z7802,(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨(R u107 Z529 107),Z4921,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u84 Z1431 84),Z5750,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2339,Z6600,Z2339,Z2339⟩,Z3458⟩,⟨⟨Z774,Z5251,Z774,Z774⟩,⟨(R u65 Z1700 65),Z5964,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,Z6855,Z2665,Z2665⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4262,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,(R (R Z5453 u63 63) u127 127),Z1076,Z1076⟩,⟨Z1909,Z6272,Z1909,Z1909⟩,⟨(R u57 Z2933 57),(R Z7596 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4788,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1245 57),(R (R Z5642 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2119 121),(R Z6460 u85 85),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3304 126)⟩,⟨⟨Z609,(R (R Z4951 u63 63) u127 127),Z609,Z609⟩,⟨Z1485,(R (R Z5782 u63 63) u127 127),Z1485,Z1485⟩,⟨(R Z2451 u127 127),(R Z6658 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3519⟩,⟨⟨Z864,Z5292,Z864,Z864⟩,⟨Z1740,Z5996,Z1740,Z1740⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6976 u85 85),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z3752⟩⟩,⟨⟨⟨Z189,Z4462,Z189,Z189⟩,⟨Z1129,Z5494,Z1129,Z1129⟩,⟨(R u104 Z1954 104),(R Z6320 u80 80),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2957 121),(R Z7689 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4843,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R Z5671 u63 63) u127 127),(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R (R Z1314 u10 10) u28 28) u30 30)⟩,⟨(R u107 Z2230 107),Z6506,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3333⟩,⟨⟨(R Z649 u69 69),Z5017,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1585,(R (R Z5837 u63 63) u127 127),Z1585,Z1585⟩,⟨(R u121 Z2542 121),Z6750,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3568⟩,⟨⟨(R u84 Z905 84),Z5323,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1764,(R Z6044 u80 80),Z1764,Z1764⟩,⟨(R Z2769 u85 85),(R Z7244 u108 108),(R Z2769 u85 85),(R Z2769 u85 85)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5381 u63 63) u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z6176 u80 80),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2837,(R (R Z7445 u28 28) u80 80),Z2837,Z2837⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4670 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1196,Z5545,Z1196,Z1196⟩,⟨(R u71 Z2019 71),Z6376,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),(R Z7751 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u74 Z488 74),Z4886,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1391,Z5730,Z1391,Z1391⟩,⟨(R Z2264 u43 43),(R Z6568 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3388⟩,⟨⟨(R u7 Z723 7),Z5218,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5869,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2630,Z6810,Z2630,Z2630⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4074,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5416 u63 63) u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1885,Z6224,Z1885,Z1885⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R Z7535 u108 108),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4731 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1221 84),(R (R Z5597 u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u104 Z2076 104),Z6420,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7839 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z546,Z4927,Z546,Z546⟩,⟨(R u84 Z1435 84),Z5766,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2346 u110 110),(R Z6614 u108 108),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3472⟩,⟨⟨Z780,Z5264,Z780,Z780⟩,⟨Z1706,(R Z5972 u80 80),Z1706,Z1706⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6865 u108 108),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4309 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,Z5466,Z1088,Z1088⟩,⟨(R Z1920 u69 69),(R Z6294 u80 80),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u57 Z2945 57),Z7605,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4798 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1268 121),Z5648,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2126 121),(R (R Z6478 u85 85) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3317⟩,⟨⟨Z621,Z4971,Z621,Z621⟩,⟨(R Z1499 u85 85),(R (R Z5787 u63 63) u127 127),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z6690 u108 108),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3527⟩,⟨⟨(R Z887 u20 20),Z5301,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1749,Z6004,Z1749,Z1749⟩,⟨(R u116 (R u84 Z2712 84) 116),(R (R Z6997 u28 28) u108 108),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4486,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5502 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z1963 104),(R Z6328 u80 80),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2961 121),(R Z7701 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u74 Z469 74),(R (R Z4848 u63 63) u127 127),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R Z1336 u94 94),Z5689,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6520 u108 108),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3351⟩,⟨⟨Z654,Z5042,Z654,Z654⟩,⟨(R Z1602 u127 127),Z5845,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u121 Z2550 121),Z6757,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3591⟩,⟨⟨Z915,Z5353,Z915,Z915⟩,⟨Z1788,Z6060,Z1788,Z1788⟩,⟨(R u126 Z2803 126),(R Z7256 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35453 ok35453)
