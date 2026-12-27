import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s39684 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 702645114081869848) (lf 909811792090497050) (lf 57349)) (node (lf 53328528744465) (lf 8043735262827291246616) (lf 53328528744465) (lf 53328528744465)) (node (lf 105015911309471) (lf 981890279399964736) (lf 105015911309471) (lf 105015911309471)) (node (lf 6778806339) (lf 999873890375434248) (lf 6778806339) (lf 6778806339))) (node (node (lf 81000833945388945089052676) (lf 94566456066059) (lf 936856480001851424) (lf 81000833945388945089052676)) (node (lf 1515687) (lf 954848890426392604) (lf 1515687) (lf 1515687)) (node (lf 12027736542807803314182) (lf 1117015867118059604) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 130857723248842) (lf 6493920523659648335884) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 3422740499) (lf 125353386082376) (lf 7674701315354766327856) (lf 3422740499)) (node (lf 11745452199) (lf 1116994974249336884) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 134702523645972) (lf 7449731143) (lf 7449731143)) (node (lf 17249018041) (lf 7674737324360576057356) (lf 17249018041) (lf 17249018041))) (node (node (lf 12416393365) (lf 16644137086) (lf 12416393365) (lf 12416393365)) (node (lf 105015642841239) (lf 1117009268034928694) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023575) (lf 1103496271069052996) (lf 2023575) (lf 2023575)) (node (lf 3326241) (lf 7674755343157132083220) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1204363) (lf 1008889885857349643) (lf 855785094605422618) (lf 1204363)) (node (lf 11476983971) (lf 1117015863091527704) (lf 11476983971) (lf 11476983971)) (node (lf 106115624272048) (lf 981896874993221704) (lf 106115624272048) (lf 106115624272048)) (node (lf 6778552356) (lf 7231871349203642138632) (lf 6778552356) (lf 6778552356))) (node (node (lf 90119) (lf 864791188308672523) (lf 909828290805055524) (lf 90119)) (node (lf 32438613270563) (lf 1026906485403975708) (lf 32438613270563) (lf 32438613270563)) (node (lf 50032947060803) (lf 1117019166055645274) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826438291503) (lf 7453160222693544607756) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46731190542357) (lf 112159246647372) (lf 999907981276201030) (lf 46731190542357)) (node (lf 11879702701) (lf 8265060178308352278580) (lf 11879702701) (lf 11879702701)) (node (lf 53331750395977) (lf 1103490770692259866) (lf 53331750395977) (lf 53331750395977)) (node (lf 3162371) (lf 6272586620770541846548) (lf 3162371) (lf 3162371))) (node (node (lf 120407194820755) (lf 8264916047727113371672) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416639129) (lf 8043645209526441345082) (lf 12416639129) (lf 12416639129)) (node (lf 15101239449) (lf 7305541231908302716936) (lf 15101239449) (lf 15101239449)) (node (lf 3309867) (lf 936831191234117654) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630814725) (lf 837755296490422283) (lf 882795691481792544) (lf 4630814725)) (node (lf 15369281699) (lf 8486313007608072929308) (lf 15369281699) (lf 15369281699)) (node (lf 15235342531) (lf 136354475016264) (lf 15235342531) (lf 15235342531)) (node (lf 495452590436827174) (lf 7674638242969750470664) (lf 495452590436827174) (lf 495452590436827174))) (node (node (lf 1695883) (lf 102263910105146) (lf 891813892429758502) (lf 1695883)) (node (lf 24741897609229) (lf 8043645201829859950636) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921925) (lf 136354877800550) (lf 44535388921925) (lf 44535388921925)) (node (lf 811059) (lf 101164465258508) (lf 811059) (lf 811059))) (node (node (lf 99516339658901) (lf 1008926172627337306) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148170915) (lf 1008905280094470196) (lf 12148170915) (lf 12148170915)) (node (lf 1008921229322190992) (lf 1103496268921569316) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3178765) (lf 6125057704176870785044) (lf 3178765) (lf 3178765))) (node (node (lf 17594132365324) (lf 7822239225953552613400) (lf 17594132365324) (lf 17594132365324)) (node (lf 34088820228122) (lf 8412697184591615311930) (lf 34088820228122) (lf 34088820228122)) (node (lf 999919527894007962) (lf 8191020976244990836744) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293511) (lf 7305703369191469744150) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740205143287027277830) (lf 136349911965724) (lf 891809487940616224) (lf 9740205143287027277830)) (node (lf 88859811120685952352403462) (lf 8265006121918684200988) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 1117012568046256204) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805189808295) (lf 7305793433487435923464) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288604689) (lf 954868679756480523) (lf 936849888971980842) (lf 3288604689)) (node (lf 1062946280693858444) (lf 8412697176895033917484) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306155323533) (lf 1103503963624030216) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007253) (lf 7453250294686092181516) (lf 2007253) (lf 2007253))) (node (node (lf 10671562903) (lf 125353386180708) (lf 10671562903) (lf 10671562903)) (node (lf 1098979476296319140) (lf 864791188845625398) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5704925252) (lf 1103489672657010736) (lf 5704925252) (lf 5704925252)) (node (lf 3293461) (lf 855785094202769428) (lf 3293461) (lf 3293461))) (node (node (lf 6375596055) (lf 864774698855563288) (lf 6375596055) (lf 6375596055)) (node (lf 69823350956091) (lf 105560633049152) (lf 69823350956091) (lf 69823350956091)) (node (lf 14967070927) (lf 828747002958528520) (lf 14967070927) (lf 14967070927)) (node (lf 3285391) (lf 8191237156723686408214) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548869) (lf 810731505138958360) (lf 6494001596149522546714) (lf 548869)) (node (lf 87046201075363972919820304) (lf 954846691403137048) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 864796144299262110) (lf 1008911877164236864) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1876195) (lf 828752500516749320) (lf 1876195) (lf 1876195))) (node (node (lf 112710479126669) (lf 98960878764043) (lf 999907975236206624) (lf 112710479126669)) (node (lf 1450149) (lf 8412697168098940895260) (lf 1450149) (lf 1450149)) (node (lf 15503777987) (lf 1117019165652992084) (lf 15503777987) (lf 15503777987)) (node (lf 130857051963562) (lf 7305577262904345001996) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 12013707411) (lf 16644104264) (lf 882809992917844030) (lf 12013707411)) (node (lf 16040452263) (lf 8265006135112823734324) (lf 16040452263) (lf 16040452263)) (node (lf 14966989007) (lf 1103503964429336596) (lf 14966989007) (lf 14966989007)) (node (lf 2105581) (lf 5682272796012252938260) (lf 2105581) (lf 2105581))) (node (node (lf 50031738724379) (lf 7822122132363240767512) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651925158) (lf 981884781841825846) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577716423) (lf 1103496271203270726) (lf 16577716423) (lf 16577716423)) (node (lf 3260709) (lf 6272586621870053474326) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597587) (lf 136349642588167) (lf 936849887898239002) (lf 1597587)) (node (lf 15235113123) (lf 1026904286380720152) (lf 15235113123) (lf 15235113123)) (node (lf 140750441873584) (lf 112158642372680) (lf 140750441873584) (lf 140750441873584)) (node (lf 125909316706469) (lf 8191102041038283653128) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 385031) (lf 981884780365135883) (lf 7674728330355460833316) (lf 385031)) (node (lf 102816082665643) (lf 810742495758942252) (lf 102816082665643) (lf 102816082665643)) (node (lf 12175256455500754599946) (lf 1026943867859796064) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911055) (lf 6272586616372495335436) (lf 16040911055) (lf 16040911055))) (node (node (lf 46732801122309) (lf 112158642372619) (lf 1071971072872398928) (lf 46732801122309)) (node (lf 11879686289) (lf 8265096207105371308084) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192777) (lf 16443179040) (lf 62128917192777) (lf 62128917192777)) (node (lf 3252619) (lf 7231817312605183361044) (lf 3252619) (lf 3252619))) (node (node (lf 8043492070650799079562) (lf 810731500642664472) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115288703129) (lf 918836583665827898) (lf 106115288703129) (lf 106115288703129)) (node (lf 52232909840411) (lf 5534689829625983565832) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260721) (lf 7305649325995941199894) (lf 3260721) (lf 3260721)))) (node (node (node (lf 319495) (lf 954848891969896476) (lf 101166210138144) (lf 319495)) (node (lf 12148121765) (lf 6863008536317934354460) (lf 12148121765) (lf 12148121765)) (node (lf 1613893) (lf 125352782102600) (lf 1613893) (lf 1613893)) (node (lf 15504007335) (lf 882806691161735176) (lf 15504007335) (lf 15504007335))) (node (node (lf 1433759) (lf 981886982677020730) (lf 1071957877524906022) (lf 1433759)) (node (lf 24741830492172) (lf 954857684640268332) (lf 24741830492172) (lf 24741830492172)) (node (lf 43985633099844) (lf 1103463281693196296) (lf 43985633099844) (lf 43985633099844)) (node (lf 2007267) (lf 909804095509102604) (lf 2007267) (lf 2007267))) (node (node (lf 954848893111279762) (lf 136354072715354) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12282388627) (lf 1026919679543509044) (lf 12282388627) (lf 12282388627)) (node (lf 6107603027) (lf 134702523793446) (lf 6107603027) (lf 6107603027)) (node (lf 3293453) (lf 7674584206371291693076) (lf 3293453) (lf 3293453))) (node (node (lf 10537353356) (lf 819738703521300504) (lf 10537353356) (lf 10537353356)) (node (lf 105015911276699) (lf 8486511182484352008250) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701903) (lf 6124994647185017716744) (lf 69825498701903) (lf 69825498701903)) (node (lf 3342667) (lf 855785094336987158) (lf 3342667) (lf 3342667)))) (node (node (node (lf 221195) (lf 864785690750451723) (lf 108863999754272) (lf 221195)) (node (lf 12282355879) (lf 1116998271173656604) (lf 12282355879) (lf 12282355879)) (node (lf 125908377182403) (lf 1117019165116121164) (lf 125908377182403) (lf 125908377182403)) (node (lf 2040039) (lf 8781532959386884407304) (lf 2040039) (lf 2040039))) (node (node (lf 11879456909) (lf 1035933474257109003) (lf 8191210146121038413866) (lf 11879456909)) (node (lf 4228259887) (lf 1117015864433705004) (lf 4228259887) (lf 4228259887)) (node (lf 1062963875027697804) (lf 1103472078054785036) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8523800631) (lf 7010555458514021908492) (lf 8523800631) (lf 8523800631))) (node (node (lf 6715326495144419672198) (lf 136354743804004) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 8486367065097252634678) (lf 1499191) (lf 1499191)) (node (lf 14295916741) (lf 1103503966308384816) (lf 14295916741) (lf 14295916741)) (node (lf 3277079) (lf 936849887495585812) (lf 3277079) (lf 3277079))) (node (node (lf 14966579355) (lf 954846689523990552) (lf 14966579355) (lf 14966579355)) (node (lf 69823350956063) (lf 918839884616663104) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332689952801) (lf 7453178234893030866952) (lf 53332689952801) (lf 53332689952801)) (node (lf 3187075) (lf 8781541974282720559126) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286739) (lf 864774695634010123) (lf 828755800259641370) (lf 286739)) (node (lf 2617548835) (lf 8412697165899917639704) (lf 2617548835) (lf 2617548835)) (node (lf 35738356162593) (lf 1117018064799170624) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007363) (lf 7453223270889304653832) (lf 15504007363) (lf 15504007363))) (node (node (lf 918820095555379338) (lf 1035926877187244043) (lf 1071971067906097184) (lf 918820095555379338)) (node (lf 12416589961) (lf 8412724189696705167388) (lf 12416589961) (lf 12416589961)) (node (lf 40136939708425) (lf 8412724223781565628506) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676941) (lf 8781316788803793485836) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161207443) (lf 9329164360) (lf 999903583229689918) (lf 14161207443)) (node (lf 62126769446959) (lf 918833285130944564) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040714443) (lf 1103478675795738646) (lf 16040714443) (lf 16040714443)) (node (lf 69826908110942) (lf 6493929535256949604372) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 85232590831888008332066826) (lf 8486204919017992585240) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653868811560468630) (lf 1117018064128081974) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568218308758) (lf 5460866824533992112136) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3227943) (lf 7305604289999667413014) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 83571944439832) (lf 7674737332057157451802) (lf 1409359877)) (node (lf 55528894275619) (lf 7822194192156302082076) (lf 55528894275619) (lf 55528894275619)) (node (lf 5033746499) (lf 116555749425224) (lf 5033746499) (lf 5033746499)) (node (lf 9003074083391570215076) (lf 7305676339897124077576) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81605370723245044590002182) (lf 100063074762763) (lf 8191291207615796346916) (lf 81605370723245044590002182)) (node (lf 12550774955) (lf 6863008545114027376684) (lf 12550774955) (lf 12550774955)) (node (lf 120410282221763) (lf 1035951068054077536) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584202832) (lf 7305604284502109274124) (lf 7584202832) (lf 7584202832))) (node (node (lf 83418980840616371454885892) (lf 1026937269984591883) (lf 7674737351848366751806) (lf 83418980840616371454885892)) (node (lf 1466419) (lf 1117009267900710964) (lf 1466419) (lf 1466419)) (node (lf 101553901283135817486237712) (lf 134705073340448) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3326211) (lf 747678904554356756) (lf 3326211) (lf 3326211))) (node (node (lf 1286173) (lf 8486313005409049673752) (lf 1286173) (lf 1286173)) (node (lf 12953526425) (lf 136351924682810) (lf 12953526425) (lf 12953526425)) (node (lf 50033282596890) (lf 6124985639985762959368) (lf 50033282596890) (lf 50033282596890)) (node (lf 3350935) (lf 7231871356900223533078) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 1008892084880637963) (lf 936839987327189024) (lf 1368199)) (node (lf 1026919682631049378) (lf 1116992773615435804) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 55530505150531) (lf 16644030536) (lf 55530505150531) (lf 55530505150531)) (node (lf 16577781959) (lf 999900281473581064) (lf 16577781959) (lf 16577781959))) (node (node (lf 1187857) (lf 136351924568071) (lf 7305793449980110340134) (lf 1187857)) (node (lf 130303739125901) (lf 94565516771372) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082885) (lf 1103473177297993736) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023635) (lf 828752500785184780) (lf 2023635) (lf 2023635))) (node (node (lf 30238247673875) (lf 1035951068658057312) (lf 30238247673875) (lf 30238247673875)) (node (lf 1482805) (lf 136351522357300) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 1103492970520854566) (lf 14295916691) (lf 14295916691)) (node (lf 3244303) (lf 7674593213570546450452) (lf 3244303) (lf 3244303))) (node (node (lf 2214846491) (lf 8412553050711841521688) (lf 2214846491) (lf 2214846491)) (node (lf 104466155454618) (lf 1117019163908161594) (lf 104466155454618) (lf 104466155454618)) (node (lf 105785658228184424664121374) (lf 7305586267904576503816) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260753) (lf 936849887629803542) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1269899) (lf 954857684640038923) (lf 130854232637472) (lf 1269899)) (node (lf 8486322024707295297670) (lf 1026906483658915868) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125358554259650) (lf 8412697198885266473044) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040960203) (lf 8191291192222633558024) (lf 16040960203) (lf 16040960203))) (node (node (lf 14027202705) (lf 105562445430848) (lf 891813893100847152) (lf 14027202705)) (node (lf 7449468971) (lf 136350985601068) (lf 7449468971) (lf 7449468971)) (node (lf 5436465227) (lf 1103486371706159116) (lf 5436465227) (lf 5436465227)) (node (lf 2040055) (lf 891813890684928012) (lf 2040055) (lf 2040055))) (node (node (lf 18143619768329) (lf 136354877988966) (lf 18143619768329) (lf 18143619768329)) (node (lf 531458844581576726) (lf 1035927976699035702) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1827027) (lf 134703463465030) (lf 1827027) (lf 1827027)) (node (lf 3195163) (lf 7305766418486741418004) (lf 3195163) (lf 3195163))) (node (node (lf 999903581552459926) (lf 83570400493592) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 96111964126363120197550110) (lf 8412670166292385923136) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510215200) (lf 765686706262507528) (lf 6510215200) (lf 6510215200)) (node (lf 9060286475) (lf 8781587010278994346006) (lf 9060286475) (lf 9060286475))))) (node (node (node (node (lf 1138823) (lf 954846692946640920) (lf 8191120065332397817882) (lf 1138823)) (node (lf 11208532131) (lf 981868290106933272) (lf 11208532131) (lf 11208532131)) (node (lf 106115691389105) (lf 1035933475868033088) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 6272640657369000624136) (lf 1876069) (lf 1876069))) (node (node (lf 139275) (lf 136351521865739) (lf 828759099465662500) (lf 139275)) (node (lf 828759099600830600) (lf 1008892086894460956) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 43985364631560) (lf 8486529214475047567450) (lf 43985364631560) (lf 43985364631560)) (node (lf 69826572574823) (lf 828744804203675660) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1220629) (lf 1008918473160097803) (lf 999906881764573252) (lf 1220629)) (node (lf 62126769446929) (lf 1035926877187407924) (lf 62126769446929) (lf 62126769446929)) (node (lf 1712209) (lf 1103496267982045206) (lf 1712209) (lf 1712209)) (node (lf 17249018081) (lf 7674521155976508391444) (lf 17249018081) (lf 17249018081))) (node (node (lf 120407194837147) (lf 6715389545532692463640) (lf 120407194837147) (lf 120407194837147)) (node (lf 136901614297269) (lf 136351656575030) (lf 136901614297269) (lf 136901614297269)) (node (lf 2040033) (lf 6124949611188743929864) (lf 2040033) (lf 2040033)) (node (lf 3162411) (lf 855766396733489174) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 774704907143184412) (lf 765702099425329184) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 1116987276057215004) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14161584323) (lf 136354072313928) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 7010555456314998652936) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433745) (lf 100064014286859) (lf 7305703377987562766374) (lf 1433745)) (node (lf 6862972516324592599178) (lf 1116994973712465964) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698537163) (lf 1035953267077333092) (lf 14698537163) (lf 14698537163)) (node (lf 974947) (lf 8781343810401557757964) (lf 974947) (lf 974947))) (node (node (lf 117108257235091) (lf 136353669611531) (lf 8191291225207982391364) (lf 117108257235091)) (node (lf 3557187603) (lf 981883682330198068) (lf 3557187603) (lf 3557187603)) (node (lf 123709085556881) (lf 1103486373316771876) (lf 123709085556881) (lf 123709085556881)) (node (lf 3227913) (lf 855765297221861396) (lf 3227913) (lf 3227913))) (node (node (lf 18143888187405) (lf 6863008534118911098904) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531963) (lf 1117004870256787514) (lf 1531963) (lf 1531963)) (node (lf 122060489244874) (lf 7231790284410349322248) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162439) (lf 6494019608349008805910) (lf 3162439) (lf 3162439)))) (node (node (node (lf 40133852274697) (lf 85769423388683) (lf 891806189405683744) (lf 40133852274697)) (node (lf 56628540203047) (lf 1116994972638724124) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042054213) (lf 954875278705459276) (lf 55531042054213) (lf 55531042054213)) (node (lf 127008828350631) (lf 7453340364479616499720) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5435957261) (lf 102263910547514) (lf 828759099868315690) (lf 5435957261)) (node (lf 792728653582860428) (lf 8265096202707324796972) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 112713566560397) (lf 1103489669972656136) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 7305658327697637818380) (lf 1728691) (lf 1728691))) (node (node (lf 10256632915856673923078) (lf 136354475016203) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 3557064724) (lf 7822257256844736544822) (lf 3557064724) (lf 3557064724)) (node (lf 14698569923) (lf 1103490771766001706) (lf 14698569923) (lf 14698569923)) (node (lf 3178773) (lf 828759098391920660) (lf 3178773) (lf 3178773))) (node (node (lf 2080595991) (lf 7822284261949826400280) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 136351925125178) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 693629111553441800) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277151) (lf 7453340372176197894166) (lf 3277151) (lf 3277151)))) (node (node (node (lf 42334217707533) (lf 94565516541963) (lf 999903577189629984) (lf 42334217707533)) (node (lf 12416589991) (lf 1117004868243521564) (lf 12416589991) (lf 12416589991)) (node (lf 56629748359235) (lf 981901275455766612) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040878283) (lf 666609712812425228) (lf 16040878283) (lf 16040878283))) (node (node (lf 1812111379) (lf 119855827861576) (lf 1071957878195994672) (lf 1812111379)) (node (lf 11879702699) (lf 1116992775226048564) (lf 11879702699) (lf 11879702699)) (node (lf 5302214727) (lf 1103464382010146836) (lf 5302214727) (lf 5302214727)) (node (lf 2023607) (lf 7453340366678639755276) (lf 2023607) (lf 2023607))) (node (node (lf 10268893333) (lf 16643915787) (lf 10268893333) (lf 10268893333)) (node (lf 105015777091751) (lf 7822338321638029361206) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023647) (lf 134706147819630) (lf 2023647) (lf 2023647)) (node (lf 3178785) (lf 8191237155624174780436) (lf 3178785) (lf 3178785))) (node (node (lf 53328528793625) (lf 8265060162915189489688) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115691405471) (lf 954868682575216704) (lf 106115691405471) (lf 106115691405471)) (node (lf 17248821457) (lf 882780298318970888) (lf 17248821457) (lf 17248821457)) (node (lf 126452897726475) (lf 101165404782618) (lf 126452897726475) (lf 126452897726475)))))) (node (node (node (node (node (lf 90117) (lf 774702707851493400) (lf 936833390257373210) (lf 90117)) (node (lf 53330676293657) (lf 8265096191712208519192) (lf 53330676293657) (lf 53330676293657)) (node (lf 7084410014100092207262) (lf 1117012567240949824) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6778806307) (lf 1071931485487104008) (lf 6778806307) (lf 6778806307))) (node (node (lf 81000834017446539126980612) (lf 837768490630152203) (lf 999906875724562464) (lf 81000834017446539126980612)) (node (lf 1368201) (lf 1117009266290098204) (lf 1368201) (lf 1368201)) (node (lf 12027736546106405347334) (lf 1008922873220038740) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 130857723248810) (lf 828743704692031500) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 5570224147) (lf 125351037042699) (lf 7305793455477668479024) (lf 5570224147)) (node (lf 12819226795) (lf 864790089333997620) (lf 12819226795) (lf 12819226795)) (node (lf 7449862223) (lf 1103486372243030036) (lf 7449862223) (lf 7449862223)) (node (lf 17249018041) (lf 7674755338759085572108) (lf 17249018041) (lf 17249018041))) (node (node (lf 12416393353) (lf 6715317487938654404632) (lf 12416393353) (lf 12416393353)) (node (lf 100617327796375) (lf 954863185017077814) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967005383) (lf 1103503967650562116) (lf 14967005383) (lf 14967005383)) (node (lf 3178789) (lf 8191291198819703324692) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335435) (lf 1008889888743620632) (lf 882806692369694746) (lf 1335435)) (node (lf 12013854883) (lf 8486529178191163850776) (lf 12013854883) (lf 12013854883)) (node (lf 1153027620231119024) (lf 1035940071326974024) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906676963) (lf 7305658325498614562824) (lf 15906676963) (lf 15906676963))) (node (node (lf 253963) (lf 864791193341919286) (lf 936849888569327652) (lf 253963)) (node (lf 90067113590792198824411146) (lf 1117019161894895644) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99739700883462732043010058) (lf 136354072494170) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503521126143398363182) (lf 7674521151578461880332) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 46732801155093) (lf 112157702848523) (lf 1071965575314260038) (lf 46732801155093)) (node (lf 106114751783085) (lf 918833287546896436) (lf 106114751783085) (lf 106114751783085)) (node (lf 62127843418185) (lf 134701180551200) (lf 62127843418185) (lf 62127843418185)) (node (lf 3187075) (lf 6493947549655459119124) (lf 3187075) (lf 3187075))) (node (node (lf 120409073901723) (lf 8412490000317058220056) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622839) (lf 8412580091001303466042) (lf 16711622839) (lf 16711622839)) (node (lf 16711852185) (lf 7453115184498247565320) (lf 16711852185) (lf 16711852185)) (node (lf 3178801) (lf 999881586956828694) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1105927) (lf 864776894657298443) (lf 891802890870751264) (lf 1105927)) (node (lf 99517413499043) (lf 810733702350274588) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161633475) (lf 1035953265466703944) (lf 14161633475) (lf 14161633475)) (node (lf 531485236082032678) (lf 8191147077034557440008) (lf 531485236082032678) (lf 531485236082032678))) (node (node (lf 1302663) (lf 918836583665713163) (lf 909828290939273254) (lf 1302663)) (node (lf 26941055082509) (lf 864785693971841068) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 136354877915238) (lf 44535388921869) (lf 44535388921869)) (node (lf 679987) (lf 855760899175350284) (lf 679987) (lf 679987))) (node (node (lf 117108525703317) (lf 1026940571136852058) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148170899) (lf 1117015864970575924) (lf 12148170899) (lf 12148170899)) (node (lf 123159329751184) (lf 1103503965503078436) (lf 123159329751184) (lf 123159329751184)) (node (lf 3195149) (lf 6493992585651732906004) (lf 3195149) (lf 3195149))) (node (node (lf 86322065875085) (lf 8043600154838469885976) (lf 86322065875085) (lf 86322065875085)) (node (lf 32438948806682) (lf 981886980865081402) (lf 32438948806682) (lf 32438948806682)) (node (lf 1826911) (lf 8781316786604770230280) (lf 1826911) (lf 1826911)) (node (lf 3342663) (lf 7453277321781414592534) (lf 3342663) (lf 3342663)))) (node (node (node (lf 83572548509830) (lf 85770362912779) (lf 936845484885409824) (lf 83572548509830)) (node (lf 11745419427) (lf 8412580074508629049372) (lf 11745419427) (lf 11745419427)) (node (lf 97926681115941660810297348) (lf 8412724216084984234060) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870067985174806694) (lf 7453367386077380771848) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436088337) (lf 981890277923356683) (lf 999900283755282474) (lf 5436088337)) (node (lf 1433647) (lf 8486484153190006341676) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 1103512759717183496) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007221) (lf 8191120057635816423436) (lf 2007221) (lf 2007221))) (node (node (lf 12282175639) (lf 125351842578443) (lf 12282175639) (lf 12282175639)) (node (lf 1098979476296319124) (lf 7822284278442500816950) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 5704925204) (lf 1103490772168654896) (lf 5704925204) (lf 5704925204)) (node (lf 3162391) (lf 882806691967041556) (lf 3162391) (lf 3162391))) (node (node (lf 6375858207) (lf 1116998270905221144) (lf 6375858207) (lf 6375858207)) (node (lf 35738356211759) (lf 136352327336000) (lf 35738356211759) (lf 35738356211759)) (node (lf 14967070879) (lf 7010456377123196321800) (lf 14967070879) (lf 14967070879)) (node (lf 3309935) (lf 7453376400973216923670) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 155659) (lf 819738704393715736) (lf 828753601236353050) (lf 155659)) (node (lf 87046201075363972919787536) (lf 1117009266021662744) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 864796144030826654) (lf 1117015865775882304) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369789635) (lf 7010501413119470108680) (lf 15369789635) (lf 15369789635))) (node (node (lf 112711552868493) (lf 918833285130780683) (lf 936859778536783904) (lf 112711552868493)) (node (lf 12416491657) (lf 8486484144393913319452) (lf 12416491657) (lf 12416491657)) (node (lf 15503843527) (lf 1035944470984310868) (lf 15503843527) (lf 15503843527)) (node (lf 1941733) (lf 7453151215494289850380) (lf 1941733) (lf 1941733))) (node (node (lf 14161191059) (lf 16644137032) (lf 891817192172601406) (lf 14161191059)) (node (lf 16040583343) (lf 8486367063997741006900) (lf 16040583343) (lf 16040583343)) (node (lf 16040730831) (lf 134700240994326) (lf 16040730831) (lf 16040730831)) (node (lf 2007277) (lf 675621310113693716) (lf 2007277) (lf 2007277))) (node (node (lf 50031738740763) (lf 8043483061248158040088) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651925142) (lf 1117012566569861174) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14966907031) (lf 1103503967784779846) (lf 14966907031) (lf 14966907031)) (node (lf 3309861) (lf 6493947550754970746902) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597603) (lf 136349643497496) (lf 7674701303260138422298) (lf 1597603)) (node (lf 8338730055520019054755) (lf 1117019161626460184) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1597507) (lf 1008922871206674504) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 8781397851398063046664) (lf 15906676933) (lf 15906676933))) (node (node (lf 385055) (lf 981884783653765174) (lf 7453376408669798318116) (lf 385055)) (node (lf 11745468587) (lf 8043591158634331406380) (lf 11745468587) (lf 11745468587)) (node (lf 113813212455107) (lf 1117018066946654304) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040911023) (lf 828747003226963980) (lf 16040911023) (lf 16040911023))) (node (node (lf 83417800140907063963435012) (lf 1008922873824018516) (lf 7305793463174249873470) (lf 83417800140907063963435012)) (node (lf 106114751766673) (lf 8412670159695316156468) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843385361) (lf 134703328296992) (lf 62127843385361) (lf 62127843385361)) (node (lf 3260675) (lf 7305604288900155785236) (lf 3260675) (lf 3260675))) (node (node (lf 8043618172539944263818) (lf 7822230218754297856024) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 136902151184565) (lf 1008908577555415098) (lf 136902151184565) (lf 136902151184565)) (node (lf 51683154083914) (lf 5682263782215928414216) (lf 51683154083914) (lf 51683154083914)) (node (lf 3309873) (lf 7674584207470803320854) (lf 3309873) (lf 3309873)))) (node (node (node (lf 581639) (lf 954848892238331932) (lf 855775192826560544) (lf 581639)) (node (lf 15369347237) (lf 7084369465202851627036) (lf 15369347237) (lf 15369347237)) (node (lf 46734143692867) (lf 136354877718600) (lf 46734143692867) (lf 46734143692867)) (node (lf 16577847527) (lf 891813890416492552) (lf 16577847527) (lf 16577847527))) (node (node (lf 1695903) (lf 1008908580441292858) (lf 7231979452087373643814) (lf 1695903)) (node (lf 26391299260428) (lf 1008900880974020652) (lf 26391299260428) (lf 26391299260428)) (node (lf 43985633099788) (lf 1103464381204840456) (lf 43985633099788) (lf 43985633099788)) (node (lf 2007251) (lf 936825693675978764) (lf 2007251) (lf 2007251))) (node (node (lf 954862087250813074) (lf 119855223881739) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12550824099) (lf 1035926877858742324) (lf 12550824099) (lf 12550824099)) (node (lf 1745107) (lf 1103486373450989606) (lf 1745107) (lf 1745107)) (node (lf 3326221) (lf 6494001592850987663380) (lf 3326221) (lf 3326221))) (node (node (lf 86321998758028) (lf 7084387477402337886232) (lf 86321998758028) (lf 86321998758028)) (node (lf 105015911211163) (lf 1117015865373229114) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701855) (lf 6493929528659879837704) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178833) (lf 882806692101259286) (lf 3178833) (lf 3178833)))) (node (node (node (lf 352267) (lf 94562832187399) (lf 111063023042592) (lf 352267)) (node (lf 15503581351) (lf 864776898818342940) (lf 15503581351) (lf 15503581351)) (node (lf 125908377247941) (lf 136353132970060) (lf 125908377247941) (lf 125908377247941)) (node (lf 2040037) (lf 7674737322161552801800) (lf 2040037) (lf 2040037))) (node (node (lf 14026940557) (lf 105560632983563) (lf 7453376411968333201450) (lf 14026940557)) (node (lf 7449485359) (lf 1117018063456993324) (lf 7449485359) (lf 7449485359)) (node (lf 1062962225558880396) (lf 1103473177566429196) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986798647) (lf 7305703363693911605260) (lf 7986798647) (lf 7986798647))) (node (node (lf 1253401) (lf 126452897808486) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 1116998272918487094) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916693) (lf 1103512762401538096) (lf 14295916693) (lf 14295916693)) (node (lf 3293463) (lf 999900282278887444) (lf 3293463) (lf 3293463))) (node (node (lf 12819095703) (lf 1008889885857742872) (lf 12819095703) (lf 12819095703)) (node (lf 34638576148527) (lf 1117004870659440704) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510329936) (lf 7674539163777948139528) (lf 6510329936) (lf 6510329936)) (node (lf 3219847) (lf 7674755344256643710998) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548883) (lf 83571943997464) (lf 7010528444612839030810) (lf 548883)) (node (lf 2885984291) (lf 8486484142194890063896) (lf 2885984291) (lf 2885984291)) (node (lf 4362584112) (lf 1026926276613275712) (lf 4362584112) (lf 4362584112)) (node (lf 15504007331) (lf 7674584199774221926408) (lf 15504007331) (lf 15504007331))) (node (node (lf 918828891648401546) (lf 98963563118603) (lf 828753601907441700) (lf 918828891648401546)) (node (lf 1515697) (lf 8486511165991677591580) (lf 1515697) (lf 1515697)) (node (lf 44535120453641) (lf 8486511200076538052698) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676909) (lf 5682272791614206427148) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013756563) (lf 954875280248963148) (lf 891820490707484740) (lf 12013756563)) (node (lf 35737416605713) (lf 981883680853655604) (lf 35737416605713) (lf 35737416605713)) (node (lf 14966972615) (lf 134702523662358) (lf 14966972615) (lf 14966972615)) (node (lf 69826908110910) (lf 828744804740546580) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 85232590957989897410068490) (lf 702645112269930520) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115288719541) (lf 1026920779055136822) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843413) (lf 5534653800828964536328) (lf 1843413) (lf 1843413)) (node (lf 3260711) (lf 7453178242589612261398) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483101701) (lf 83571339624459) (lf 7674755346455666966554) (lf 2483101701)) (node (lf 55528894341157) (lf 8043555121041219354652) (lf 55528894341157) (lf 55528894341157)) (node (lf 5570617411) (lf 136353669611592) (lf 5570617411) (lf 5570617411)) (node (lf 1892455) (lf 7453250292487068925960) (lf 1892455) (lf 1892455))) (node (node (lf 1187979) (lf 136351656763446) (lf 6494019617145101828134) (lf 1187979)) (node (lf 102816082649251) (lf 8043600165833586163756) (lf 102816082649251) (lf 102816082649251)) (node (lf 13758980291) (lf 136354475147360) (lf 13758980291) (lf 13758980291)) (node (lf 7584202800) (lf 7453178237092054122508) (lf 7584202800) (lf 7584202800))) (node (node (lf 83418980840616371656237060) (lf 116557293158484) (lf 7674755366246876266558) (lf 83418980840616371656237060)) (node (lf 3691421747) (lf 954862085505450036) (lf 3691421747) (lf 3691421747)) (node (lf 101553901350691461298487312) (lf 1103473179177041956) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3350935) (lf 765693303332274196) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236565) (lf 810731503327019032) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711688377) (lf 102263037689914) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066907) (lf 6493920521460625080328) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178821) (lf 7305658333195195957270) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1630343) (lf 1008892087766876188) (lf 1071947978161569824) (lf 1630343)) (node (lf 1368103) (lf 819740902544556060) (lf 1368103) (lf 1368103)) (node (lf 55531042021443) (lf 8043735291414593568844) (lf 55531042021443) (lf 55531042021443)) (node (lf 15503777959) (lf 1071957875511640072) (lf 15503777959) (lf 15503777959))) (node (node (lf 1140957193) (lf 136351924568075) (lf 7674728331454972461094) (lf 1140957193)) (node (lf 97318390243469) (lf 136350985158700) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323595) (lf 1103478674856214536) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023603) (lf 7010501415318493364236) (lf 2023603) (lf 2023603))) (node (node (lf 30238650343447) (lf 123154362925152) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557179428) (lf 98964503134260) (lf 3557179428) (lf 3557179428)) (node (lf 1794259) (lf 1103496269055787046) (lf 1794259) (lf 1794259)) (node (lf 3260687) (lf 828755799856988180) (lf 3260687) (lf 3260687))) (node (node (lf 2214846487) (lf 1116994972370288664) (lf 2214846487) (lf 2214846487)) (node (lf 104466155389082) (lf 1035930177333149754) (lf 104466155389082) (lf 104466155389082)) (node (lf 12913288357932668928030) (lf 7674521149379438624776) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3342673) (lf 999900282413105174) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1400971) (lf 1008900883591462956) (lf 891817184522125344) (lf 1400971)) (node (lf 12416508069) (lf 136349911416860) (lf 12416508069) (lf 12416508069)) (node (lf 1026937276964839618) (lf 8486484175180238897236) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040960171) (lf 8781587002582412951560) (lf 16040960171) (lf 16040960171))) (node (node (lf 936845489248239752) (lf 112159246352456) (lf 909828291610361904) (lf 936845489248239752)) (node (lf 4228243495) (lf 819754093060210740) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 1103490769752735756) (lf 5436465223) (lf 5436465223)) (node (lf 16712130743) (lf 909828289194442764) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143619751945) (lf 136354877718539) (lf 18143619751945) (lf 18143619751945)) (node (lf 531458844581478422) (lf 100063074910262) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 1728711) (lf 134703731900490) (lf 1728711) (lf 1728711)) (node (lf 3244315) (lf 7674701299961603538964) (lf 3244315) (lf 3244315))) (node (node (lf 18144022470681) (lf 136349642981400) (lf 18144022470681) (lf 18144022470681)) (node (lf 96114251522628260181950494) (lf 8486457142587358347328) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101321425) (lf 792708304429383688) (lf 15101321425) (lf 15101321425)) (node (lf 112159246352395) (lf 738675003700281370) (lf 112159246352395) (lf 112159246352395))))) (node (node (node (node (lf 1204359) (lf 954846693215076376) (lf 828759098794573850) (lf 1204359)) (node (lf 11476967587) (lf 8412724187497681911832) (lf 11476967587) (lf 11476967587)) (node (lf 141300197744825) (lf 136352327663680) (lf 141300197744825) (lf 141300197744825)) (node (lf 6778798148) (lf 6494001586253917896712) (lf 6778798148) (lf 6778798148))) (node (node (lf 253969) (lf 136351522578484) (lf 7010555471708161441828) (lf 253969)) (node (lf 1400875) (lf 8486529180390187106332) (lf 1400875) (lf 1400875)) (node (lf 43985364615176) (lf 1026940569324912730) (lf 43985364615176) (lf 43985364615176)) (node (lf 62129856897071) (lf 7010438364923710062604) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 29139004465171) (lf 1008918476045942860) (lf 1071964475802632260) (lf 29139004465171)) (node (lf 11215908654132681342992) (lf 98963563282484) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750412361) (lf 1103503964563554326) (lf 53331750412361) (lf 53331750412361)) (node (lf 17249018049) (lf 693635708623208468) (lf 17249018049) (lf 17249018049))) (node (node (lf 102814874558611) (lf 6862963498122637312024) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526455) (lf 136351656689718) (lf 12953526455) (lf 12953526455)) (node (lf 1843353) (lf 6493884492663606050824) (lf 1843353) (lf 1843353)) (node (lf 3195179) (lf 882787994900365334) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 810733703893778460) (lf 792723697592205344) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 810733699665920028) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15235326147) (lf 119855223881800) (lf 15235326147) (lf 15235326147)) (node (lf 65427854647335) (lf 7231916385199915925512) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1695889) (lf 100064887291958) (lf 8781442903887011250214) (lf 1695889)) (node (lf 1417261) (lf 837764097147093036) (lf 1417261) (lf 1417261)) (node (lf 14698504387) (lf 136354743582820) (lf 14698504387) (lf 14698504387)) (node (lf 974931) (lf 747674506507845644) (lf 974931) (lf 974931))) (node (node (lf 99516339626131) (lf 136353670062164) (lf 8191264204709729747014) (lf 99516339626131)) (node (lf 3959873587) (lf 1117012566435643444) (lf 3959873587) (lf 3959873587)) (node (lf 123159329751244) (lf 1103489671851704356) (lf 123159329751244) (lf 123159329751244)) (node (lf 3260681) (lf 882786895388737556) (lf 3260681) (lf 3260681))) (node (node (lf 17594132414484) (lf 7084369463003828371480) (lf 17594132414484) (lf 17594132414484)) (node (lf 34638576050203) (lf 8265096210403906191418) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489244826) (lf 7305577260705321746440) (lf 122060489244826) (lf 122060489244826)) (node (lf 3211591) (lf 7674611229068567592982) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9739988966106397196292) (lf 85771236016156) (lf 999892582073188384) (lf 9739988966106397196292)) (node (lf 10846928735012479320070) (lf 837755301054070812) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55531042086981) (lf 1117009269511323724) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941383) (lf 7674701293364533772296) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 2214731785) (lf 105562176553024) (lf 7305703380186586021930) (lf 2214731785)) (node (lf 1062946280693907620) (lf 1117009267363840044) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130305886871693) (lf 1103490769484300296) (lf 130305886871693) (lf 130305886871693)) (node (lf 1108019663920054450) (lf 7453232280287582666764) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10256632915856606773254) (lf 136354475368544) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101716973740181) (lf 8412553067204515938358) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698569875) (lf 1103503965905731626) (lf 14698569875) (lf 14698569875)) (node (lf 3195157) (lf 7305703368091958116372) (lf 3195157) (lf 3195157))) (node (node (lf 4228112411) (lf 8265006119719660945432) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244535) (lf 918839882200711232) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195679) (lf 6051225685288554807304) (lf 123710025195679) (lf 123710025195679)) (node (lf 3318163) (lf 7674701301061115166742) (lf 3318163) (lf 3318163)))) (node (node (node (lf 42334217674757) (lf 136350984929287) (lf 1071961172301299744) (lf 42334217674757)) (node (lf 11879637129) (lf 8043735265026314502172) (lf 11879637129) (lf 11879637129)) (node (lf 56630151028807) (lf 8412724220483030745172) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040878251) (lf 6051198665889813790732) (lf 16040878251) (lf 16040878251))) (node (node (lf 3422724115) (lf 119856096297032) (lf 7231979457584931782704) (lf 3422724115)) (node (lf 11879702695) (lf 837768491569725492) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 1103472078591655956) (lf 6375989323) (lf 6375989323)) (node (lf 17249018103) (lf 7674701295563557027852) (lf 17249018103) (lf 17249018103))) (node (node (lf 10268893321) (lf 8456634379) (lf 10268893321) (lf 10268893321)) (node (lf 105015777091735) (lf 1117004869988352054) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826967) (lf 1103489673596534846) (lf 1826967) (lf 1826967)) (node (lf 3211553) (lf 7453376399873705295892) (lf 3211553) (lf 3211553))) (node (node (lf 35736342732825) (lf 8412634115505134338072) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691372719) (lf 8265123235300205346880) (lf 106115691372719) (lf 106115691372719)) (node (lf 140752589668560) (lf 891787497707929608) (lf 140752589668560) (lf 140752589668560)) (node (lf 16644136967) (lf 855768595756744730) (lf 16644136967) (lf 16644136967)))))) (node (node (node (node (node (lf 155653) (lf 774702701744422923) (lf 828752501724708890) (lf 155653)) (node (lf 87045020344130017658339344) (lf 8412670144302153367576) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 864796144299327662) (lf 8412724209487914467392) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 13060754226330580041762) (lf 6125057697579801018376) (lf 13060754226330580041762) (lf 13060754226330580041762))) (node (node (lf 81000834017453136398098442) (lf 864790088797028363) (lf 909835981346619424) (lf 81000834017453136398098442)) (node (lf 12416589989) (lf 954848891365916700) (lf 12416589989) (lf 12416589989)) (node (lf 12027736546106338197510) (lf 1026937270790029396) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130857723052202) (lf 7010429357724455305228) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 10134659219) (lf 126452897726536) (lf 7453376415266868084784) (lf 10134659219)) (node (lf 16040452267) (lf 7822284277342989189172) (lf 16040452267) (lf 16040452267)) (node (lf 14027448523) (lf 1103489670777962516) (lf 14027448523) (lf 14027448523)) (node (lf 2039993) (lf 8191264172823892541452) (lf 2039993) (lf 2039993))) (node (node (lf 828746454143238280) (lf 7084252369413516525592) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802505322647) (lf 8265123229802647207990) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967005335) (lf 1103512763743715396) (lf 14967005335) (lf 14967005335)) (node (lf 3195173) (lf 8781587009179482718228) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597579) (lf 1026904286984699928) (lf 891813891624452122) (lf 1597579)) (node (lf 15235080355) (lf 1026904285441196056) (lf 15235080355) (lf 15235080355)) (node (lf 140750441922744) (lf 112157702848584) (lf 140750441922744) (lf 140750441922744)) (node (lf 15369789637) (lf 7453232278088559411208) (lf 15369789637) (lf 15369789637))) (node (node (lf 385035) (lf 100064618414134) (lf 7231979450987862016036) (lf 385035)) (node (lf 10994466657705893576714) (lf 136349911744540) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12175202411205714526218) (lf 136354072608858) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13503584177088541343790) (lf 8781325796003048243212) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 29139004465157) (lf 136353132675083) (lf 936859785516154954) (lf 29139004465157)) (node (lf 12953460911) (lf 1117004869854134324) (lf 12953460911) (lf 12953460911)) (node (lf 62128917192781) (lf 134701314785312) (lf 62128917192781) (lf 62128917192781)) (node (lf 3195139) (lf 828747003763834900) (lf 3195139) (lf 3195139))) (node (node (lf 120409073868947) (lf 1116987275788779544) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614297241) (lf 8486367067296275890234) (lf 136901614297241) (lf 136901614297241)) (node (lf 136354475966616) (lf 7674476113383164837896) (lf 136354475966616) (lf 136354475966616)) (node (lf 3211569) (lf 1071939182068498454) (lf 3211569) (lf 3211569)))) (node (node (node (lf 73735) (lf 85771235688476) (lf 936838887815544864) (lf 73735)) (node (lf 125905692565667) (lf 1116991674103791644) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235375299) (lf 125351842578504) (lf 15235375299) (lf 15235375299)) (node (lf 16040911075) (lf 8781442887394336833544) (lf 16040911075) (lf 16040911075))) (node (node (lf 1433735) (lf 954865381221548043) (lf 936849888703545382) (lf 1433735)) (node (lf 26391299309604) (lf 1116998272247398444) (lf 26391299309604) (lf 26391299309604)) (node (lf 42336231399437) (lf 16644030576) (lf 42336231399437) (lf 42336231399437)) (node (lf 64877763379250) (lf 882782497342226444) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 117110136348821) (lf 119854284357643) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550856883) (lf 1008905281033994292) (lf 12550856883) (lf 12550856883)) (node (lf 123159329734800) (lf 1103512761596231716) (lf 123159329734800) (lf 123159329734800)) (node (lf 3244301) (lf 828752501322055700) (lf 3244301) (lf 3244301))) (node (node (lf 86321998758028) (lf 8412535036313332006936) (lf 86321998758028) (lf 86321998758028)) (node (lf 279255615845777434) (lf 1117012566838296634) (lf 279255615845777434) (lf 279255615845777434)) (node (lf 53332690034767) (lf 675614713043927048) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162443) (lf 7674638250666331865110) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1138699) (lf 837764092583575563) (lf 104465953177632) (lf 1138699)) (node (lf 12282290339) (lf 8486367050803601473564) (lf 12282290339) (lf 12282290339)) (node (lf 117111747289283) (lf 1117015866581188684) (lf 117111747289283) (lf 117111747289283)) (node (lf 16711999717) (lf 7674728314962298044424) (lf 16711999717) (lf 16711999717))) (node (node (lf 5436219409) (lf 981890281211904064) (lf 7453340383171314171946) (lf 5436219409)) (node (lf 3288719403) (lf 981879284283686956) (lf 3288719403) (lf 3288719403)) (node (lf 1062963875027697860) (lf 1103463281961631756) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023543) (lf 8781415867995595816972) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 136354743771236) (lf 12282159251) (lf 12282159251)) (node (lf 1098977826827436180) (lf 8043645207327418089526) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 46734747664404) (lf 1103492971191943216) (lf 46734747664404) (lf 46734747664404)) (node (lf 3211543) (lf 891813891221798932) (lf 3211543) (lf 3211543))) (node (node (lf 10671579287) (lf 864774699795087384) (lf 10671579287) (lf 10671579287)) (node (lf 69823350956087) (lf 105561572573248) (lf 69823350956087) (lf 69823350956087)) (node (lf 1008928926708908190) (lf 7231817306008113594376) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162487) (lf 7674737329858134196246) (lf 3162487) (lf 3162487))))) (node (node (node (node (lf 286731) (lf 837753097467133963) (lf 7305658335394219212826) (lf 286731)) (node (lf 87046201075363972785569808) (lf 954846692342661144) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 860289795624386718) (lf 8486529200181396406336) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15369789603) (lf 7231862342004387381256) (lf 15369789603) (lf 15369789603))) (node (node (lf 112711552966797) (lf 954862086109429812) (lf 1071967769371164704) (lf 112711552966797)) (node (lf 1515685) (lf 981870488190664732) (lf 1515685) (lf 1515685)) (node (lf 1035941177349128326) (lf 136353669840980) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941709) (lf 7674512144379207122956) (lf 1941709) (lf 1941709))) (node (node (lf 10403111059) (lf 9060728904) (lf 909831590682116158) (lf 10403111059)) (node (lf 1450033) (lf 864790092018352180) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 1103472078725873686) (lf 13893198023) (lf 13893198023)) (node (lf 17181868268) (lf 6051207677487115059220) (lf 17181868268) (lf 17181868268))) (node (node (lf 50031738707987) (lf 8264843990133075312664) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076626847213796245654) (lf 8412724203990356328502) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577716375) (lf 1103496271471706186) (lf 16577716375) (lf 16577716375)) (node (lf 3162407) (lf 828747003898052630) (lf 3162407) (lf 3162407)))) (node (node (node (lf 873787397950750854) (lf 136349642588171) (lf 7305793443383040573466) (lf 873787397950750854)) (node (lf 1351717) (lf 136349643309080) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 1026937269984591944) (lf 4765294659) (lf 4765294659)) (node (lf 15906676901) (lf 828755799051681800) (lf 15906676901) (lf 15906676901))) (node (node (lf 647199) (lf 1008906378532012043) (lf 7674737337554715590692) (lf 647199)) (node (lf 102815948431523) (lf 8264952087519248678956) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410416455883) (lf 1026943868799320160) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407076245678) (lf 7010456379322219577356) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 83418980732527781374738436) (lf 1008922874092453972) (lf 7674728344649111994430) (lf 83418980732527781374738436)) (node (lf 12953460881) (lf 8486457135990288580660) (lf 12953460881) (lf 12953460881)) (node (lf 62128917192721) (lf 134703462531104) (lf 62128917192721) (lf 62128917192721)) (node (lf 3293443) (lf 7674539170375017906196) (lf 3293443) (lf 3293443))) (node (node (lf 8043618171440365453450) (lf 8043591147639215128600) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416622745) (lf 1026922976333332538) (lf 12416622745) (lf 12416622745)) (node (lf 51683154083866) (lf 666607513789169672) (lf 51683154083866) (lf 51683154083866)) (node (lf 3162431) (lf 6494001593950499291158) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1122439) (lf 981870486713761803) (lf 882796790993436704) (lf 1122439)) (node (lf 15369412773) (lf 8043600157037493141532) (lf 15369412773) (lf 15369412773)) (node (lf 55530236715075) (lf 16643915848) (lf 55530236715075) (lf 55530236715075)) (node (lf 16040911047) (lf 909828288926007304) (lf 16040911047) (lf 16040911047))) (node (node (lf 1695919) (lf 102262098051083) (lf 7305766428382346068006) (lf 1695919)) (node (lf 97318390292621) (lf 1026915279751938092) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336164282380) (lf 134699301470216) (lf 42336164282380) (lf 42336164282380)) (node (lf 2007219) (lf 999876089398689804) (lf 2007219) (lf 2007219))) (node (node (lf 954862087519248530) (lf 1026943869403299936) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12550824083) (lf 1117019163505508404) (lf 12550824083) (lf 12550824083)) (node (lf 14698586323) (lf 1103489671985922086) (lf 14698586323) (lf 14698586323)) (node (lf 3162383) (lf 828753600833699860) (lf 3162383) (lf 3162383))) (node (node (lf 10537304204) (lf 837753098406936600) (lf 10537304204) (lf 10537304204)) (node (lf 102816351084699) (lf 1117018064396517434) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364451407) (lf 828744803935240200) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211601) (lf 891813891356016662) (lf 3211601) (lf 3211601)))) (node (node (node (lf 614411) (lf 918828891043889196) (lf 114361557975072) (lf 614411)) (node (lf 15503646887) (lf 981870486714122268) (lf 15503646887) (lf 15503646887)) (node (lf 116561924366530) (lf 112158642667596) (lf 116561924366530) (lf 116561924366530)) (node (lf 16644882660) (lf 8191246156226359771144) (lf 16644882660) (lf 16644882660))) (node (node (lf 11879456905) (lf 136352327270411) (lf 7674737340853250474026) (lf 11879456905)) (node (lf 3154468903) (lf 1117019162968637484) (lf 3154468903) (lf 3154468903)) (node (lf 1062963875027648652) (lf 1103478675124649996) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1684415537855905846) (lf 855785093665898508) (lf 1684415537855905846) (lf 1684415537855905846))) (node (node (lf 18143619768341) (lf 126451354222603) (lf 18143619768341) (lf 18143619768341)) (node (lf 279253416822489110) (lf 954863182198407222) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 14295802005) (lf 134702926594110) (lf 14295802005) (lf 14295802005)) (node (lf 3326231) (lf 1071957876316946452) (lf 3326231) (lf 3326231))) (node (node (lf 14966579351) (lf 1026904284635660312) (lf 14966579351) (lf 14966579351)) (node (lf 69823216705591) (lf 918839885556187200) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510329888) (lf 738665108095631368) (lf 6510329888) (lf 6510329888)) (node (lf 83571943604235) (lf 8781559988681230073878) (lf 83571943604235) (lf 83571943604235))))) (node (node (node (node (lf 548899) (lf 83572212432920) (lf 7231889373497756303386) (lf 548899)) (node (lf 2886000675) (lf 981868289167409176) (lf 2886000675) (lf 2886000675)) (node (lf 4362584096) (lf 1035933474928508992) (lf 4362584096) (lf 4362584096)) (node (lf 1859779) (lf 8191093033839028895752) (lf 1859779) (lf 1859779))) (node (node (lf 7527046286980976582794) (lf 98965375549492) (lf 7305658340891777351716) (lf 7527046286980976582794)) (node (lf 1450121) (lf 1008892085954936860) (lf 1450121) (lf 1450121)) (node (lf 44535120437257) (lf 1008926170815397978) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906480301) (lf 675616912067182604) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161240211) (lf 954875280517398604) (lf 909834889216999492) (lf 14161240211)) (node (lf 62126769446957) (lf 1008905279020531764) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040714439) (lf 1103489670912180246) (lf 16040714439) (lf 16040714439)) (node (lf 69826907979838) (lf 7231799298206673846292) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 87421711769747) (lf 1116978479695626264) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416639157) (lf 1117019163639726134) (lf 12416639157) (lf 12416639157)) (node (lf 2040021) (lf 5682227753418909384712) (lf 2040021) (lf 2040021)) (node (lf 3309863) (lf 7674539171474529533974) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 83572212875288) (lf 8781587012478017601562) (lf 4630585349)) (node (lf 55528894275589) (lf 8412490002516081475612) (lf 55528894275589) (lf 55528894275589)) (node (lf 13356277955) (lf 116556688949320) (lf 13356277955) (lf 13356277955)) (node (lf 61029808365607) (lf 7674611221371986198536) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1187975) (lf 136351656099851) (lf 828755801064947750) (lf 1187975)) (node (lf 12550791339) (lf 1116992774689177644) (lf 12550791339) (lf 12550791339)) (node (lf 14698520779) (lf 136354475262048) (lf 14698520779) (lf 14698520779)) (node (lf 62129789599792) (lf 7674539165976971395084) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 86321931657363) (lf 136353669611527) (lf 7674737355146901635140) (lf 86321931657363)) (node (lf 3959857203) (lf 8412697181293080428596) (lf 3959857203) (lf 3959857203)) (node (lf 101553901350691461298454544) (lf 1103478676735262756) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3178761) (lf 792714901499150356) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236557) (lf 1116991673835356184) (lf 18143888236557) (lf 18143888236557)) (node (lf 136902151184537) (lf 7822338323837052616762) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245001371) (lf 828743704423596040) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195205) (lf 7674593214670058078230) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 1026906486276390940) (lf 101166478606368) (lf 1122313)) (node (lf 30239724199971) (lf 7084387479601361141788) (lf 30239724199971) (lf 30239724199971)) (node (lf 46734412161093) (lf 8265096220299510841420) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143526599) (lf 7231979435594699227144) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 2214731789) (lf 136351925231674) (lf 7453376409769309945894) (lf 2214731789)) (node (lf 130304007577741) (lf 94566456295468) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 134702523547656) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859795) (lf 7305649320498383061004) (lf 1859795) (lf 1859795))) (node (node (lf 84022336846697872777953286) (lf 123152819290123) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557179412) (lf 136351522471988) (lf 3557179412) (lf 3557179412)) (node (lf 1728707) (lf 1103503965637296166) (lf 1728707) (lf 1728707)) (node (lf 3293455) (lf 7305676346494193844244) (lf 3293455) (lf 3293455))) (node (node (lf 4228128799) (lf 837753102030815256) (lf 4228128799) (lf 4228128799)) (node (lf 102816283967642) (lf 136351925010490) (lf 102816283967642) (lf 102816283967642)) (node (lf 12913288357382577569822) (lf 8191029983444245594120) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162463) (lf 1071957876451164182) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1663115) (lf 1008900880973791243) (lf 909831583300042784) (lf 1663115)) (node (lf 11208532105) (lf 85770363273244) (lf 11208532105) (lf 11208532105)) (node (lf 125358554316997) (lf 981901274516242516) (lf 125358554316997) (lf 125358554316997)) (node (lf 15906660523) (lf 5534689831825006821388) (lf 15906660523) (lf 15906660523))) (node (node (lf 1204243) (lf 116557292929096) (lf 936849889374634032) (lf 1204243)) (node (lf 7449468967) (lf 8043600170231632674868) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 1103496267310956556) (lf 6376005711) (lf 6376005711)) (node (lf 2023655) (lf 936849886958714892) (lf 2023655) (lf 2023655))) (node (node (lf 17593863929864) (lf 136354878021734) (lf 17593863929864) (lf 17593863929864)) (node (lf 105015777091763) (lf 136351656247350) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728663) (lf 134704134553680) (lf 1728663) (lf 1728663)) (node (lf 3277083) (lf 7305793440084505690132) (lf 3277083) (lf 3277083))) (node (node (lf 35736342749213) (lf 83571340017688) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691405495) (lf 954868681635692608) (lf 106115691405495) (lf 106115691405495)) (node (lf 17248821471) (lf 101164196823048) (lf 17248821471) (lf 17248821471)) (node (lf 116557292929035) (lf 747682203089240090) (lf 116557292929035) (lf 116557292929035))))) (node (node (node (node (lf 1335431) (lf 981868290979348504) (lf 7305703371390492999706) (lf 1335431)) (node (lf 12013838499) (lf 8486511163792654336024) (lf 12013838499) (lf 12013838499)) (node (lf 141300197744817) (lf 136352327778368) (lf 141300197744817) (lf 141300197744817)) (node (lf 6778798116) (lf 828753600028393480) (lf 6778798116) (lf 6778798116))) (node (node (lf 385041) (lf 98964502642699) (lf 855785095276511268) (lf 385041)) (node (lf 25841543503907) (lf 1026906484464451612) (lf 25841543503907) (lf 25841543503907)) (node (lf 1663051) (lf 1117018066544001114) (lf 1663051) (lf 1663051)) (node (lf 69826572574767) (lf 7231799293808627335180) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801122323) (lf 1026932874287022156) (lf 909835988728627270) (lf 46732801122323)) (node (lf 11216124826914795126800) (lf 136351522029620) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843434569) (lf 1103473178505953306) (lf 62127843434569) (lf 62127843434569)) (node (lf 17248821441) (lf 6051225691885624573972) (lf 17248821441) (lf 17248821441))) (node (node (lf 120407060603027) (lf 774702703623634968) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115288719513) (lf 864793387868880954) (lf 106115288719513) (lf 106115288719513)) (node (lf 2039961) (lf 828739306377019400) (lf 2039961) (lf 2039961)) (node (lf 3244331) (lf 891795194289324054) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483200005) (lf 810733704162213916) (lf 101166075904032) (lf 2483200005)) (node (lf 11611185315) (lf 8043591149838238384156) (lf 11611185315) (lf 11611185315)) (node (lf 13624729795) (lf 1026943867054456904) (lf 13624729795) (lf 13624729795)) (node (lf 531485236082262086) (lf 7305703361494888349704) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 1302667) (lf 864793387331960843) (lf 855785095410728998) (lf 1302667)) (node (lf 26941055131685) (lf 864785691287486508) (lf 26941055131685) (lf 26941055131685)) (node (lf 8043708269824413548682) (lf 125352782200932) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974899) (lf 765688905285763084) (lf 974899) (lf 974899))) (node (node (lf 117108525670547) (lf 116556688949259) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282405043) (lf 981883683269722164) (lf 12282405043) (lf 12282405043)) (node (lf 1008921229322190992) (lf 1103490771363348516) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293449) (lf 891794094777696276) (lf 3293449) (lf 3293449))) (node (node (lf 17594132414476) (lf 819738699897421848) (lf 17594132414476) (lf 17594132414476)) (node (lf 34088820293674) (lf 1117009268303364154) (lf 34088820293674) (lf 34088820293674)) (node (lf 122060489179290) (lf 7453151213295266594824) (lf 122060489179290) (lf 122060489179290)) (node (lf 3227975) (lf 828759098526138390) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79791760533807327459983364) (lf 136349911056391) (lf 101166881308704) (lf 79791760533807327459983364)) (node (lf 10847144907794593103878) (lf 864776895194464284) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 55531042021381) (lf 8265123241897275113548) (lf 55531042021381) (lf 55531042021381)) (node (lf 135805726941351) (lf 8191210127429340741640) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288473609) (lf 918839886160166976) (lf 891813892698193962) (lf 3288473609)) (node (lf 1062946280693907596) (lf 954857687458938924) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130306155323589) (lf 1103492968507588616) (lf 130306155323589) (lf 130306155323589)) (node (lf 2040053) (lf 828755799320117260) (lf 2040053) (lf 2040053))) (node (node (lf 10268893331) (lf 123153758814219) (lf 10268893331) (lf 10268893331)) (node (lf 99517816152213) (lf 8486340043499488362550) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 134702523875376) (lf 1744981) (lf 1744981)) (node (lf 3227925) (lf 7453277320681902964756) (lf 3227925) (lf 3227925))) (node (node (lf 6375596059) (lf 8412580072309605793816) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244527) (lf 954868679756546112) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101321423) (lf 6125012661583527231496) (lf 15101321423) (lf 15101321423)) (node (lf 3342687) (lf 7305793441184017317910) (lf 3342687) (lf 3342687)))) (node (node (node (lf 42334217805837) (lf 136350984929291) (lf 891820483057057824) (lf 42334217805837)) (node (lf 1450151) (lf 8412670146501176623132) (lf 1450151) (lf 1450151)) (node (lf 12027628456416746422278) (lf 8486511196778003169364) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16040681643) (lf 6124985642184786214924) (lf 16040681643) (lf 16040681643))) (node (node (lf 5570207763) (lf 123154362794056) (lf 7305766433879904206896) (lf 5570207763)) (node (lf 12819243183) (lf 8043618184630142189620) (lf 12819243183) (lf 12819243183)) (node (lf 7449731147) (lf 1103473178103300116) (lf 7449731147) (lf 7449731147)) (node (lf 2040055) (lf 7305793435686459179020) (lf 2040055) (lf 2040055))) (node (node (lf 12416393367) (lf 16644104318) (lf 12416393367) (lf 12416393367)) (node (lf 135802505339063) (lf 8265096208204882935862) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023623) (lf 1103490773108179006) (lf 2023623) (lf 2023623)) (node (lf 3244321) (lf 7674737328758622568468) (lf 3244321) (lf 3244321))) (node (node (lf 53328528777241) (lf 918817894384107544) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691372703) (lf 8412697187890150195264) (lf 106115691372703) (lf 106115691372703)) (node (lf 1859683) (lf 909801896485847048) (lf 1859683) (lf 1859683)) (node (lf 16644104203) (lf 882790193923620890) (lf 16644104203) (lf 16644104203)))))) (node (node (node (node (node (lf 286725) (lf 810731504870522904) (lf 6272640667264605274138) (lf 286725)) (node (lf 87046200935750735069642768) (lf 8486457120597125791768) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 864796144299327646) (lf 8486511185782886891584) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15504023779) (lf 6493992579054663139336) (lf 15504023779) (lf 15504023779))) (node (node (lf 95118293082253) (lf 98965106786356) (lf 936857579513495584) (lf 95118293082253)) (node (lf 11879620745) (lf 8265123215508996046876) (lf 11879620745) (lf 11879620745)) (node (lf 13893165251) (lf 1117018066141347924) (lf 13893165251) (lf 13893165251)) (node (lf 129757540335786) (lf 7231790286609372577804) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 10403094675) (lf 9060614216) (lf 7674737344151785357360) (lf 10403094675)) (node (lf 12819226791) (lf 8043645206227906461748) (lf 12819226791) (lf 12819226791)) (node (lf 14027448519) (lf 1103490770289606676) (lf 14027448519) (lf 14027448519)) (node (lf 2105589) (lf 8781559983183671934988) (lf 2105589) (lf 2105589))) (node (node (lf 1269787) (lf 702645109585575960) (lf 1269787) (lf 1269787)) (node (lf 7010591510958326464662) (lf 8412697182392592056374) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14161600663) (lf 1103492972668338246) (lf 14161600663) (lf 14161600663)) (node (lf 3227941) (lf 693636808134836246) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335443) (lf 83571944325144) (lf 909828290133966874) (lf 1335443)) (node (lf 12013887651) (lf 1117018062114816024) (lf 12013887651) (lf 12013887651)) (node (lf 140750441922736) (lf 136353132675144) (lf 140750441922736) (lf 140750441922736)) (node (lf 15369789605) (lf 7674593206973476683784) (lf 15369789605) (lf 15369789605))) (node (node (lf 647179) (lf 954863185889493046) (lf 7305793448880598712356) (lf 647179)) (node (lf 10994520702000933650442) (lf 136349911859228) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12175256455500821782538) (lf 8486529217773582450784) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 110621361578709332299202606) (lf 6125012663782550487052) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 46732801187861) (lf 136353133191244) (lf 999913478834339920) (lf 46732801187861)) (node (lf 12953460909) (lf 8043735278220454035508) (lf 12953460909) (lf 12953460909)) (node (lf 62127843418129) (lf 134701985955872) (lf 62127843418129) (lf 62127843418129)) (node (lf 3227907) (lf 7010456383720266088468) (lf 3227907) (lf 3227907))) (node (node (lf 6862900449933387776138) (lf 774702707247513624) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526453) (lf 1116998273186922554) (lf 12953526453) (lf 12953526453)) (node (lf 1794139) (lf 8190984947447971807240) (lf 1794139) (lf 1794139)) (node (lf 3244337) (lf 7231862349700968775702) (lf 3244337) (lf 3244337)))) (node (node (node (lf 188423) (lf 918820090991050763) (lf 792724797103849504) (lf 188423)) (node (lf 125906229436579) (lf 810733703289798684) (lf 125906229436579) (lf 125906229436579)) (node (lf 8338874188302428700867) (lf 136354743484488) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007367) (lf 855785093397463048) (lf 15504007367) (lf 15504007367))) (node (node (lf 1695879) (lf 981886979388424203) (lf 999900283486847014) (lf 1695879)) (node (lf 26391299309580) (lf 918828887084433452) (lf 26391299309580) (lf 26391299309580)) (node (lf 44535388872717) (lf 1103458883646619656) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023669) (lf 891789696731185164) (lf 2023669) (lf 2023669))) (node (node (lf 810733705035423890) (lf 136354072313867) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12282388643) (lf 1117018063993864244) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 1103478676869480486) (lf 1728595) (lf 1728595)) (node (lf 3260685) (lf 7305649324896429572116) (lf 3260685) (lf 3260685))) (node (node (lf 10537353364) (lf 1116992773347000344) (lf 10537353364) (lf 10537353364)) (node (lf 105015911276715) (lf 8412724206189379584058) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825498701915) (lf 6051207670890045292552) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195211) (lf 8781442895090918227990) (lf 3195211) (lf 3195211)))) (node (node (node (lf 106507) (lf 837764098019508268) (lf 107764488110112) (lf 106507)) (node (lf 15503515811) (lf 864776897878818844) (lf 15503515811) (lf 15503515811)) (node (lf 125907840311491) (lf 1117018065604477004) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892581) (lf 8191237149027105013768) (lf 1892581) (lf 1892581))) (node (node (lf 9731940489) (lf 1008911876090232843) (lf 7674701312056231444522) (lf 9731940489)) (node (lf 3288719399) (lf 1117012565898772524) (lf 3288719399) (lf 3288719399)) (node (lf 936861435992506508) (lf 134699569905676) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523800679) (lf 828759097855049740) (lf 8523800679) (lf 8523800679))) (node (node (lf 12282224791) (lf 136354743484427) (lf 12282224791) (lf 12282224791)) (node (lf 1098979476296204436) (lf 8412580088802280210486) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 5704810516) (lf 1103496269726875696) (lf 5704810516) (lf 5704810516)) (node (lf 3227927) (lf 909828289731313684) (lf 3227927) (lf 3227927))) (node (node (lf 12819095707) (lf 918817891968155672) (lf 12819095707) (lf 12819095707)) (node (lf 69823350956079) (lf 7822338327135587500096) (lf 69823350956079) (lf 69823350956079)) (node (lf 1843297) (lf 7305604282303086018568) (lf 1843297) (lf 1843297)) (node (lf 3252619) (lf 8191246163922941165590) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548875) (lf 837753102903230488) (lf 6494019610548032061466) (lf 548875)) (node (lf 1335331) (lf 8265123213309972791320) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 1026926275673751616) (lf 1581121) (lf 1581121)) (node (lf 1892579) (lf 7305649318299359805448) (lf 1892579) (lf 1892579))) (node (node (lf 774704907479523466) (lf 954862086377865268) (lf 999913472794427424) (lf 774704907479523466)) (node (lf 1351817) (lf 1117012564825030684) (lf 1351817) (lf 1351817)) (node (lf 44535120453701) (lf 136353669955668) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941677) (lf 8191020978444014092300) (lf 1941677) (lf 1941677))) (node (node (lf 12013723795) (lf 8456306699) (lf 936853188446388286) (lf 12013723795)) (node (lf 35737416622125) (lf 1116998272784269364) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966972619) (lf 1103473178237517846) (lf 14966972619) (lf 14966972619)) (node (lf 69826438225983) (lf 6124994653782087483412) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85231410240267290920763402) (lf 8412417942723020161048) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653869361651826838) (lf 1117015865104793654) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577519767) (lf 1103512764146368586) (lf 16577519767) (lf 16577519767)) (node (lf 3211559) (lf 7010456384819777716246) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 136349643530264) (lf 7453376403172240179226) (lf 872488965)) (node (lf 29140078338083) (lf 136349643423768) (lf 29140078338083) (lf 29140078338083)) (node (lf 5033730115) (lf 1035944469373550664) (lf 5033730115) (lf 5033730115)) (node (lf 15369543845) (lf 7231889363602151653384) (lf 15369543845) (lf 15369543845))) (node (node (lf 647215) (lf 1008906381418037302) (lf 8191246171619522560036) (lf 647215)) (node (lf 11611234467) (lf 1116991675177533484) (lf 11611234467) (lf 11611234467)) (node (lf 13893214411) (lf 1117019166458298464) (lf 13893214411) (lf 13893214411)) (node (lf 62129856716849) (lf 7231817308207136849932) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 83418980840614172431630340) (lf 1026937272333533268) (lf 7453376422963449479230) (lf 83418980840614172431630340)) (node (lf 864788446912544912) (lf 954862084565925940) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 101553310987325458780586000) (lf 134704133701664) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3318163) (lf 738671705165398036) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539877081226) (lf 8412526029114077249560) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622837) (lf 102262098165818) (lf 16711622837) (lf 16711622837)) (node (lf 51683154018330) (lf 6051198663690790535176) (lf 51683154018330) (lf 51683154018330)) (node (lf 3309887) (lf 828753600967917590) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1237127) (lf 981870490002604060) (lf 891803990382395424) (lf 1237127)) (node (lf 125906229502117) (lf 8264961085922410414108) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412128323) (lf 8456634440) (lf 46734412128323) (lf 46734412128323)) (node (lf 16040911015) (lf 936849886690279432) (lf 16040911015) (lf 16040911015))) (node (node (lf 7600842271574581133446) (lf 102263910432826) (lf 7674701309857208188966) (lf 7600842271574581133446)) (node (lf 95119232770189) (lf 1035922479140896812) (lf 95119232770189) (lf 95119232770189)) (node (lf 43985633050636) (lf 1103472077786349576) (lf 43985633050636) (lf 43985633050636)) (node (lf 2023651) (lf 1071933684510359564) (lf 2023651) (lf 2023651))) (node (node (lf 954862087519273109) (lf 1026943867054456843) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 6863008549520194945170) (lf 1035926878798266420) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916739) (lf 1103490771497566246) (lf 14295916739) (lf 14295916739)) (node (lf 3211535) (lf 7305658332095684329492) (lf 3211535) (lf 3211535))) (node (node (lf 1302559) (lf 7822257240352062128152) (lf 1302559) (lf 1302559)) (node (lf 104466155454634) (lf 1026922978078392378) (lf 104466155454634) (lf 104466155454634)) (node (lf 12913153249393756454942) (lf 7231799291609604079624) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244369) (lf 909828289865531414) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1155211) (lf 918828887084204043) (lf 122058139484192) (lf 1155211)) (node (lf 127005875298467) (lf 1008892084880998428) (lf 127005875298467) (lf 127005875298467)) (node (lf 125358017388738) (lf 136353133084748) (lf 125358017388738) (lf 125358017388738)) (node (lf 16040960227) (lf 7674755336560062316552) (lf 16040960227) (lf 16040960227))) (node (node (lf 14026940553) (lf 105561572507659) (lf 882806693846089776) (lf 14026940553)) (node (lf 4228243499) (lf 136350985486380) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 134702523580428) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 882806691430170636) (lf 16712130791) (lf 16712130791))) (node (node (lf 13745439023113) (lf 136354877718535) (lf 13745439023113) (lf 13745439023113)) (node (lf 531458844581576742) (lf 1026920777310076982) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1098995421161226388) (lf 134703329247300) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3162395) (lf 7231979442191768993812) (lf 3162395) (lf 3162395))) (node (node (lf 14966841503) (lf 1035911484024619032) (lf 14966841503) (lf 14966841503)) (node (lf 69823216672815) (lf 8265096213702441074752) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332622835744) (lf 747672307484590088) (lf 53332622835744) (lf 53332622835744)) (node (lf 105562176487435) (lf 8191291199919214952470) (lf 105562176487435) (lf 105562176487435))))) (node (node (node (node (lf 77978150488493595035746308) (lf 918817895927611416) (lf 7674611231267590848538) (lf 77978150488493595035746308)) (node (lf 3422904355) (lf 1117012564556595224) (lf 3422904355) (lf 3422904355)) (node (lf 4362469408) (lf 1117019164310814784) (lf 4362469408) (lf 4362469408)) (node (lf 1859747) (lf 8781388844198808289288) (lf 1859747) (lf 1859747))) (node (node (lf 918828892453707914) (lf 136351521865735) (lf 828755800930730020) (lf 918828892453707914)) (node (lf 1515657) (lf 1117015863359963164) (lf 1515657) (lf 1515657)) (node (lf 43985364631620) (lf 1117015867520712794) (lf 43985364631620) (lf 43985364631620)) (node (lf 1957999) (lf 6124994649384040972300) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 981896878281670732) (lf 936856486981271620) (lf 7748434236364146507923)) (node (lf 62125695672337) (lf 1026919677798449204) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040845519) (lf 1103490770423824406) (lf 16040845519) (lf 16040845519)) (node (lf 69826371108926) (lf 7305586274501646270484) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 102815008792731) (lf 702645113209454616) (lf 102815008792731) (lf 102815008792731)) (node (lf 101717107974297) (lf 1035927978309894198) (lf 101717107974297) (lf 101717107974297)) (node (lf 1745049) (lf 630578716770140168) (lf 1745049) (lf 1745049)) (node (lf 3326247) (lf 101165136347158) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 774704900767711243) (lf 747687700647411744) (lf 1409392645)) (node (lf 10773132750418740527108) (lf 774704905331245084) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13624713411) (lf 1026940568519524424) (lf 13624713411) (lf 13624713411)) (node (lf 56631493189671) (lf 828759097586614280) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1302673) (lf 136351656796214) (lf 828759099599880230) (lf 1302673)) (node (lf 12550758563) (lf 819749698637578284) (lf 12550758563) (lf 12550758563)) (node (lf 13893198019) (lf 1117019166726733924) (lf 13893198019) (lf 13893198019)) (node (lf 7583957040) (lf 8191048000041778364428) (lf 7583957040) (lf 7583957040))) (node (node (lf 99516071190675) (lf 136353670029396) (lf 8191246189211708604484) (lf 99516071190675)) (node (lf 3557187619) (lf 8486484157588052852788) (lf 3557187619) (lf 3557187619)) (node (lf 123709085573325) (lf 134702523777060) (lf 123709085573325) (lf 123709085573325)) (node (lf 3211529) (lf 101165002129428) (lf 3211529) (lf 3211529))) (node (node (lf 15944730714125) (lf 810731504266543128) (lf 15944730714125) (lf 15944730714125)) (node (lf 9150449853405433594008) (lf 918836586081779770) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 120410684874907) (lf 7010429355525432049672) (lf 120410684874907) (lf 120410684874907)) (node (lf 3342661) (lf 8781397859094644441110) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40133852209157) (lf 1035913685531148316) (lf 855777391849848864) (lf 40133852209157)) (node (lf 56628540137507) (lf 8043618171436002656284) (lf 56628540137507) (lf 56628540137507)) (node (lf 55530505183301) (lf 8412670172889455689804) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526567) (lf 7305766411889671651336) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3288473613) (lf 102263037575179) (lf 7674737338654227218470) (lf 3288473613)) (node (lf 130303739076749) (lf 1117004869317263404) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 1103486371437723656) (lf 130305886871749) (lf 130305886871749)) (node (lf 1859763) (lf 828753600296828940) (lf 1859763) (lf 1859763))) (node (node (lf 10256524826167014998022) (lf 136354475335776) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 29140413874196) (lf 837769591081353270) (lf 29140413874196) (lf 29140413874196)) (node (lf 1728659) (lf 1103512761730449446) (lf 1728659) (lf 1728659)) (node (lf 3326223) (lf 8191120062033862934548) (lf 3326223) (lf 3326223))) (node (node (lf 6375612447) (lf 864774696171208728) (lf 6375612447) (lf 6375612447)) (node (lf 855786745484361882) (lf 102263038017594) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101321435) (lf 8781325793804024987656) (lf 15101321435) (lf 15101321435)) (node (lf 3244383) (lf 7305766419586253045782) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1155085) (lf 1035922479140667403) (lf 936853181466918944) (lf 1155085)) (node (lf 1368229) (lf 8412634117704157593628) (lf 1368229) (lf 1368229)) (node (lf 1630279) (lf 1117012568583127124) (lf 1630279) (lf 1630279)) (node (lf 15906463915) (lf 5682263784414951669772) (lf 15906463915) (lf 15906463915))) (node (node (lf 1543675923) (lf 116557561364552) (lf 999900284157935664) (lf 1543675923)) (node (lf 7449600047) (lf 8264961099116549947444) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 1103512759985618956) (lf 7449747535) (lf 7449747535)) (node (lf 16577781943) (lf 7231979437793722482700) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094462613) (lf 16644104304) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107957911) (lf 100064014434358) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827015) (lf 134705074077790) (lf 1827015) (lf 1827015)) (node (lf 3326235) (lf 7674728321559367811092) (lf 3326235) (lf 3326235))) (node (node (lf 35736342749209) (lf 7822338305145354944536) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691405487) (lf 1117009268706017344) (lf 106115691405487) (lf 106115691405487)) (node (lf 141302345490641) (lf 855758700152094728) (lf 141302345490641) (lf 141302345490641)) (node (lf 123154362793995) (lf 765696601867157530) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 1597575) (lf 1008889888475185176) (lf 8781442897289941483546) (lf 1597575)) (node (lf 15235063971) (lf 1008889886931681304) (lf 15235063971) (lf 15235063971)) (node (lf 141300197695665) (lf 954875276826345544) (lf 141300197695665) (lf 141300197695665)) (node (lf 55531914428452) (lf 7010510420318724866056) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 647185) (lf 837769590141796363) (lf 891813892295540772) (lf 647185)) (node (lf 32438747504683) (lf 1117018062383251484) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033081294923) (lf 1026940570264436826) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826438291535) (lf 7305586270103599759372) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 29139004497941) (lf 1026932871938015243) (lf 936857586492899398) (lf 29139004497941)) (node (lf 11216124835161333678096) (lf 98964502806580) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62128917192783) (lf 1103478676064174106) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303889002688) (lf 6125012668180596998164) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 120409073885339) (lf 8043555118842196099096) (lf 120409073885339) (lf 120409073885339)) (node (lf 136902151184567) (lf 7822284280641524072506) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711950549) (lf 7231754255613330292744) (lf 16711950549) (lf 16711950549)) (node (lf 3260715) (lf 909809593067241494) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630683653) (lf 819740903416971292) (lf 855774093314916384) (lf 4630683653)) (node (lf 12148056227) (lf 8412526031313100505116) (lf 12148056227) (lf 12148056227)) (node (lf 14161600707) (lf 123152819290184) (lf 14161600707) (lf 14161600707)) (node (lf 531485236082262054) (lf 7453277314084833198088) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 1433739) (lf 102263641669690) (lf 882806693175001126) (lf 1433739)) (node (lf 26941055131661) (lf 7822284272944942678060) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 136354743697508) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 792710503452639244) (lf 811091) (lf 811091))) (node (node (lf 117110136283283) (lf 1008926169741606923) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550840499) (lf 8486511179185817124916) (lf 12550840499) (lf 12550840499)) (node (lf 114912791199888) (lf 1103492970386636836) (lf 114912791199888) (lf 114912791199888)) (node (lf 3326217) (lf 936830091722489876) (lf 3326217) (lf 3326217))) (node (node (lf 15944663597068) (lf 7527091320773662916632) (lf 15944663597068) (lf 15944663597068)) (node (lf 34088820293658) (lf 954865384040333370) (lf 34088820293658) (lf 34088820293658)) (node (lf 120410617757850) (lf 7674512142180183867400) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260743) (lf 7231916392896497319958) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740205138888510980100) (lf 136349911056395) (lf 882802288551657504) (lf 9740205138888510980100)) (node (lf 10847144912193109417990) (lf 8043645193033766928412) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 97926090784102505085681668) (lf 8412697194487219961932) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 8781505937789120135176) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5435957257) (lf 918839882200645643) (lf 909828291207708714) (lf 5435957257)) (node (lf 1062944631225090188) (lf 8265123224305089069100) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 1103496267042521096) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007269) (lf 7010528436916257636364) (lf 2007269) (lf 2007269))) (node (node (lf 100615985504407) (lf 1035953265466703883) (lf 100615985504407) (lf 100615985504407)) (node (lf 101716973625493) (lf 1116994974383554614) (lf 101716973625493) (lf 101716973625493)) (node (lf 46734814781461) (lf 1103486374122078256) (lf 46734814781461) (lf 46734814781461)) (node (lf 3277077) (lf 7674638249566820237332) (lf 3277077) (lf 3277077))) (node (node (lf 4228112407) (lf 8486367048604578218008) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244511) (lf 1026926274868215872) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101321375) (lf 6493947543058389352456) (lf 15101321375) (lf 15101321375)) (node (lf 3162467) (lf 7674728322658879438870) (lf 3162467) (lf 3162467)))) (node (node (node (lf 80999653353768227677749252) (lf 136350985707564) (lf 909834881834975264) (lf 80999653353768227677749252)) (node (lf 12416508041) (lf 8486457122796149047324) (lf 12416508041) (lf 12416508041)) (node (lf 98531217785703672605851654) (lf 1008922872280514644) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15235375275) (lf 6272559594774731063308) (lf 15235375275) (lf 15235375275))) (node (node (lf 1812127763) (lf 123154631229512) (lf 7453340386469849055280) (lf 1812127763)) (node (lf 16040468655) (lf 8264979113515059462196) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 1103478675661520916) (lf 6375989319) (lf 6375989319)) (node (lf 2105593) (lf 7453376395475658784780) (lf 2105593) (lf 2105593))) (node (node (lf 10268876937) (lf 16644030475) (lf 10268876937) (lf 10268876937)) (node (lf 101717107859607) (lf 954863184077553718) (lf 101717107859607) (lf 101717107859607)) (node (lf 1630359) (lf 1103490773510832196) (lf 1630359) (lf 1630359)) (node (lf 3277089) (lf 8191246162823429537812) (lf 3277089) (lf 3277089))) (node (node (lf 53330676293661) (lf 1117004867975086104) (lf 53330676293661) (lf 53330676293661)) (node (lf 105015911309487) (lf 8486484164185122619456) (lf 105015911309487) (lf 105015911309487)) (node (lf 6913040483) (lf 936823494652723208) (lf 6913040483) (lf 6913040483)) (node (lf 702645113813434392) (lf 891797393312579610) (lf 702645113813434392) (lf 702645113813434392)))))))
set_option maxRecDepth 524288 in
private def p39684 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x464a25ec0750979025e0378096812701bc04943658dc60d928a5c051229509c60288270857301cc15c514f80e6453a246c053091905a60278168812301bc048409580de0252318c6df0c6115be370856e86c71b8c1b143678dc60d9a1b0c6e306c1451e0389146835301c40d441a780e2069a0d6c071035948ce0bb9232a2f31b8c8bc513f80a244fa94fc30b242d4a7637586c4a5371a443865231a462016a94cc57f22094a5e03480f90366063a94ac61500594a4e38f870ca407037490152918d2a0b6a3d2c2e901c2104418d479b8f4a1e6a947c1db245a48a410252838d2a1392916c1db00920dac916474da50613d42f4874d0fd21de43e5820b062a14ca946c5e52517154c2df52898d1e0b723d7c7db0f5d1f263d887c88edf1fa43b7479580ce035c161803900fd1cb600b872d0f294a1e07b816d02a9482e03881e924f946de90582a6816302c435791b6a50b144c331425d80920972031c04d00c54a0e07284f501614a0602692808ea71d4c05852818b36018a93fc0f10a0e033a93ec0f124f714240674a55a3ca020a524ca4907ca295293cc325019d1d7e3f0875ea4ef1abc298527580d61ca2939c7b90e6949c63b887baa4df12fc29f526da452082a935c431095147a68f480b0a3770bb48dd526781e2499a934c7bb0f8f1fac3e3526780e60be4067524d808a02c43a687e90e6a017c00392488f7b18e4926475181621d343a887e90fce1cd43de805d001211f2930c0b10e9a1d443f487e70e6a1ef4930847ca4cb014417d80cea4c71254297525d83b601a492e52618012017a92fc36b2391497607f925b86d61ca292cc02f0105495e2f385d28f3b1ce43ce5255808a124c23f47578eae02c22eac70f0ba9494e058874d0fd21cd402f5251808a05c40ab51678bd2459a927c7390f9d49363998482a4971d3405851b7a36e0c7a924d1bd04b9490e0229242a48f1ce43d3524581b601860228060a48700cc02d524182e2036c17391c8a47f01148f0523d88220c7a8f8c5e90a69472602291f10fb61e5412d8011000e47228f8c0450e7a1dac8f851e9a3d2097a91dc04502e205628e7c0b1239e082a91cd1eb0ee5475600b80b123aa1c923d0c7db0f4148de0668542a46b086c16e5233820a48423e1c7b10f8547968f280b08e9f1d3c05851d78162475c0c75167816214d48b3874ca463481c102522f8e721d12916c0ff02a90a8e03582a2a4570f842095229a3d61df2913c7d30f621d2a3a4c7a10fb61d22047c06f01d20b4c047472f8e5e1f4a396c7db0e591d563aa80b0a44b0cd41aa5223851a0b82910c3350785487e1498388a43b079c206521b8b8e17b290cc33b07da0efa90bc50b019d485628b85e4a427039c3c65211809e07ac1bd8168a41f0cd41a9520d854a482e05891d50f351e663f48798a41302c48f491ba8f231f9c3c852078efa1ce63f38738a4070124901476782e20812394c04701621d44394876702b5481614682daa40700c402d47438fd61d0a8fac06b009208548fa82a524031e3c8ffc7eb0f3547a68f48790a3fb01248fa51fb83a206d4058808123cb1d343f487408f1b01bc04747338f861cbe05887330ead1c8e3c687950e461cbc39a87c123c947e63a880b0a3cb479402f51f78fce1ef28fac21504b947ce2188484a3e3016c0028154a3df01fc18d87430f4b1fac3d251ed80ea141406751e7a3ce02c28f5c7e70ecd47a63f38750a3cf1d4c8be81548f571cbc3d551e5801211fa3b1c7e90ec5473602391cca3c7011c01980db02e2478602d91b5816246d439a47758fc21dd28e2d1c50f19477e0ec8154a3bb0c1c1c651db8fd21e323b8c7eb0ee11ee63f487b8a3b302c43a887290f7a11f28ebc77123ab1fac3a751d38ef2081a8e8c0e1040a02c48e7d1b50ef106ae03881aaa39b03fc8e5c0b10ea21ca43b381568ed31da43f08792a393055402d91c78ec647163f48734a3871dec3adc7eb0eb547063978794a37f038c10251bd8f2a02c43978754835f01c40d751bb842a096a0d7c10d035d46e618d80b1236f1e8c8dac7e90e9946ce05b80b9081946c63738712a35f09348c3440780e206ba202c407019210128d6c0cb081146ae0b1838ca353022427651a7831206ea8d1c6e3234546961868412a3470cf41b151a1a2ea00b28cfc5490b5946763748714a33704641aa519983fe10528cbc489088d465604481c8a3270c0c15c51918d2211ac27245458d1a12d4272453b8a7602ec2a2518f8dd20f941b7518d805211b28c5c58b0b06045a8c4c35d0212051a8b1c43d22c5461e37183a706c146163c687e90f45460e05b80bb0bc91eb63f487aca303014c37a848ca2ff1efc8bec7e10ed145ee24686470ca21b6a8bcc33f06c145de06080c7005945d610e821f0db545ce28b80cea2e313c429947d58fd21f528b7c105029145b62848542a2d714bc8b4c7b922cf1fa43e5516585fe1ab28b1c0750a1a12f22fbc5f70e1945862848543016e17928afc71d0e19455603a843722a94576283915b80a610d424651598a0e150a8abc04d01de018a8aac4d10a0a12f28a9c5550aae1b64365836122a3091c016514f84420ae28a6c6950e19452e32f913ea293042c08a81c6a28f04540d451458a9e15440165143862a1ada8a0c33b07b60ef289fc221060209c289ec31505893196291852918c9) (ReplayFast.packedGroup 6 0x4abc3a2540da45e01faa05c0730606033aa04c68d0d05501e1e48404a80b03dc07f8e76a8070bf420554018226101a9ffc7250e6d4ff6018805aa397011c8e5479d8f3a0a8a9fdc2bf27f3085415153f783b24a8c3b9818ea7eb184437b86daa7e70cac34a808b05b91e6e172831b0f360a8a9f8c2e504260af415253d18a1a4f429f7c1e707960c0c20153ed8796464a9f5c3d905360f3a9f4c59308d94f9e1fa8345079d4f9604681cca7c70bf420653e18a2e45929efc5ff0c394f760a0836292e709241b0496d8e361c324afc107034d23a60368069273d21de4b986dd10ee1c3437f897291230c0c205487792be1a3c43b870912da25cc033806b05920b1c119830d062a224447483ab08514f6e28b86aca7b303ac2a053d1887a12324afd3d112bd4f5e0758092a7ab13649e9c43708d94f463358972a79f0ccc1a953cd8dae18c29e5c4b526914f26036806708b613329e3c6c10c354f1619f83d4a78715342b753c187c20f029dfc06700d64e229dec24f06c94eee19f8364a7731a5c38853b788d615ba9dac16327671be42c853b18df20e2a9d7c24d06cd4eb619983e506e14eae2358630a7531be40b1838aa74f0ac41ea53a58c121a029d1c4b50b714e860cf85baa73f171c2d7539d80d201b49b8539b8d860f0a9ccc30308114e5e36f929aa72b080c2f853938c1a182c01653918a9a16e29c7c19f271b154c2dd538b828a0d929c4c315058d4e1e09381bea70b0ac434153838dbe1c329c0c181038d4dfe370870ca6fb0ac41e7537b80da019c9bb5379864e108a9bbc52509954dd6034806726e707fc0de53718a9216c290ec303079648729b7c0490f8247dc8e091f9001a09729b6c06d09fa1f6a9b5c47f26d349cc02f535fa6be38e417b8e44a6cf011c8f9917f02b54d963b18740a6c706e403f43f185d210441f853618c1e1a029afc2eb05d2397a9aed27300b94d6e78386391dfd4d662f093578aa616e29aac1e5021a069a9a9c69509d54d4605d860f25b54d3e089833f034d05de0bb8168a69b10440ea9230a697077c1b58154a693154c2eb85b8a68f036401d84c701054bee34592faa68b069c0d581150b711cb6396825ca68702340e453418066017a94ac6172529196e32a865b0db54cfe17e832ea67b110421f86daa6771f0c23e51b780d60bbc1dd91b6a67347fc15351c5a38a0972916c36b245a1da412d53378a0e123299ac2d525914cce14a8e4ca66315242d5532f8422490c8e2825aa65b0cf41b0532b87721032994c4f50fb54c9e02781eb019d4c960178495098e01749178080a64707b40b453218d1a1a1a8e9c76323a54b5e176821500d601248fc87550f221e8496b531f8bfe187a98ec0d3005e016a98dc0cd0a794c6638285a4a62f102498ac40b26270d141ea531187f2033a987c2fd03de49f2986c1ef22e54c2e0a4814f02120d82984c6ad260f183c3435305885a11f294fc1eb009e4a7a981c20701021d0c3bd5301a54211c297fc51725b54bf61c283810db545ce1859172a5f71824343475d8eba1d1297cc57f22394bde90382068e930b043a452f5898e0202979c15722fa1caa978c5070a794bbe19a83bca5db106c38652eb886a11b2974c02b08dd4b9e19d83bea45348a40ab52e58fb6474a971c02704a14b8609d92df847e00b296ec1b102994b6e18586aca5b30aec04952d784b60a9c1b492d58772100a969d17504a14b4639c805ea59f14548ad52cd8dc61b741db52cb885a11fa964c4e101254b1e34782daa58b07ac961c10502d14b060ec80ff02ad4afe1858408a57b45f40ab52bb8d1a1c3295cc027021e0d8c12852b787b2105295ac62f08e14ace1dc840f08054ac600392af8e72016a956c1d1036600c491852ab81d6137c04952a9886a11c2953c05b254b1cd43b187e68e9300e4109807f0e920a92951d1eb02ad4a8621d84390db54a1e0ee87daa4ff0c2c205526b85ce498e06b8039058647ba92ec523099149663c9917d02b549560b891de871f1e4412d4387870e1b4c1c7525181fe056a3a6c0e50e9947be03391ee94ab019c52a5249809249228f4c04923d147ee06a91faa2f7014c8bd472380961c8a8f1c1d323c5492e06f9262a3e313d48f8523d85d248f2920c06d24d5175628185d4a3eb0bcc92e51f389f647ca3f5c1d3250d1fa6029927e8fcf074c92847e583a649023f1c4f324a91f8603392588fbf0bb48fa405f808a017a02dc04500b50176022805c831f01a40c7425b8092096a041c06701050a9603582a4832301a40c8419380d2064a240c04b090111fe025847e80ff019c03f44a580da129223ec04b08f9121602584848907012c24142618092098212fc04904bd056e023815a82af011c0ab4159808e05620aac04702a9128e03684a2894f01b4253408180ce0202042c06701091f7629284c8854f01ac15344a980da12a2393c7e70e4d1e1e3f387868ebb1f9c3ae46ed8fd21bb2302c7e90c091f6e3f4924a8e431fa439047c58fd21f123d8c7b10fb91f4e3d887d28f6f1ec43db47d98fb61f8a3c5c7db0f151ed63f087d88eff1f843bf47258fd61c923c2c7eb0f691cc63f587848ddb1f9437646058fbe181200bc731002d1cae39580168e4f1c9c00b47258e4a005a390c721002d48c606d8045246146ee02491baa3bf03fc02391dea52f074494b519380e6)) (q (ReplayFast.packedGroup 6 0x41b2a47c5eb103d52363358470a917031ca44c0b50a85521e39d87bf092611f4004805c87e307541f85485a38e0562a41c2e726dd520617392488e471c8c12e547f8daa1b64115547d868a0f42a3dc21128f30bd412e52d18a5e4b443e7547781ce018aa3ad177091951ce28a848ca8e3183c344546fa09e124c828546d89b251ae21b84bca8d310ac21684bd09b23992a33c2eb01ae47e22d9c5b3080d51962d48192a8c701ac0348e35079637aa928c1d924a1518602381e10ea911162aa84450db5517e05a80b3278f10dc01653078b6a458a8e2c2ed04c142860ef815aa13712b49ac4b2b811a1a542744a7d839207340838406947f07ec20a488d87361092424c0870391201e4038849131e048c53e4849823e049c5024807935e28fc0908b2a8fff1ffc40c8127100d20ee446883b02462122446c121023e22324c1c99900fa260a802c54b1e731be436d4f338d820d5a78dc6bb0ac5256e1cb91a2925b154c2dc93d10b21246e22b861a922f024c0e44915896a13aa47fc5ff0c3523ee03e84ce91ef4f1c1aa48cf8e1212bc27448c1868604fc1b248af8b8e16aa433c695011a0b72429c3e5082920fe03a8073260d1fee211849f861a1aca1b9d11b1ca6124489142a19c3a42fc24890c0831b063403c429f80de01cc349824f05bd06360378073064e092416c407b84920d9a03cc07900f623520c5d1c500bd01ee03c88f10b32219c46788cb018202cc46085430a5201bc0398ef521c20afc16090f50512428a03cc0790b32512441f88f110fe218403d807500e64bec34686870c1e19b203dc07500de01cc038892700fa4bec03d88f7129101ee4b48927017e02f40378025103624ec239840d1302116c1f68ef680f30dcc4788853115e249c40d894910fe1fec03a806f00ca01cc011807125f625a447d88610396051444d82510466401476890a1212e062c0c6807b00f20a7c150849e91f7249c037807100fa23de0c48eaa915f0304059807500de1a34a28488f84660b12429c373107e0cec49d8853111e01d4039868d0d0e17f430786c50dd625d2447c07500e2151c2a485bf1291214e1b988f110a5216e1618edc90a7249c49d895b018202cc012909b12150dce2ca944d115e0dcc49688ff1282246c422c54908aa15821b9c8f106e621142ca8025115e11b406080b30a7a5134429885b1e723c6c48b485b9e3623ea429c8f7122a14842f548458b2a0dcc44788530bd62114294885a911f3ccc41f85c1017e02f4010859d029210344474373a89a1c6c36e83730e19517622d8620a8b7148c35854598bfe1b121b9c5c30de2170406080bf004a01cc33486ad091a0dcc36a8590a8af01d403885bca88714a43584f33817e008c3348270916f14942f548af818202cc03a806f004a229c23888ab8a86139a453c0c1016601d4037869128a120fe45b8f33107e5134455483f8b2a22bc41f8f1b114d426e29e846d1e73148422a91169e3701bc03881cb023250fa457c8af004201c40d881890b2a1674453880b029207f40908f1a9e67166445b4f259f9a37342498fd09d2701d403992fb00de00943468e929e47116c30d4f218d5a1a2278fc6970e253ba679b8f25036a3a0a478c3b311e13a4e23884ea911f223c79c83bb1d253b4e199811f06a93af6199835489431a9c3ec8754893f127c25091d49d2701bc0388e931e713a9e16082bd1dd122ee76982bf2135223e03988bb111e06d40db8f32911f22ec03780731cfe06cc75e484b8232072a40dc07500e23a9a404c84b111e2024093881a911f048408f888e9097200441e8123109523c646a88f11e3e21840c4944d12913c7e45b833b00de01c41d3889b2336072a78ec5490246158a478c06f00e223c40e488609e1308b49074ea78a9a16fa478c8f11d4e06c4037802100e601c41d883a7105e051c44d811f1cee3c741608f209d4f06c4037802100e601c41d88285074e20bc0a3889b023e39dc79182bf1e4123c643f806f00e623c443f806f00e60a149444e939d4e0dac7848f8703723a4a478c32705b1170647894492886008405e81690b823c7aa2ac6450db517062ce886106760efc0c4894900ea01c42a985c11302514e2e1919c9e3f008405e81690b3a22da753c06f00e23fd478f81b91d4d23c6a218021017a05a42ce88f0a877146435848f1916e0fb44c048bb80de01cc0388ea91fee06e479048a391e222ec1f088a29e7301bc0388f279e4e50ec79c81b71d8523c61ed83ed11e13c9e7938ffaa8a3150c274544f8b8e16b2a26c07500e24a2aa25c6e30e195126037944780e20722a22c06f00e2072aa21c021017a05a42ce88d49d6b06e40d98eb4a8830c3435a543f8a92158aa1ec5190d6d3c9e79381b91d5950ee0d981b51d0923262e388c8a873089c11486daa86f01ac1728754a86b13e4218848524d212a2a19c04904221c82a18c4fd086218e4242542f8c72120aa16c06d09f61f6aa15c2f303c647e2a14c0d701c2365aa13c211046d509607482cd0125508e0f394218796069aa0fc4d70e1950767b484951ec5506e10d82b8923b1a6462648f3a83623cc22c891ca837116c22a8900a8330c54209535da6ba11f21b9c6890d1a12f21b6c36d0d7a0dcaa0bc02f282b130c04054138cbe09c2a08c7750e8e02020c7c1d901fe063a703c28d1c0d3ede13c8fb6a81f) (q (ReplayFast.packedGroup 6 0x14fc34888249eab014c027801b26d63f940c0814b0292421c1af81b101b605c40e98f7f215934167bc83a9291a014c00f8f550be617d468281810b42429c23894b92705427e00f84710c32036c0298051009e006c2498fcd2182074c8e6909f0066084492187370e761cc43bf823b040e0d4496e4d059ef252341d48f550bea17cc029801f1a0a531c853d4bf222d34161d48f79291a3d542f985f5215e34142c980db00a6013c00d814b02921b8c1af81b10e1a52e485484931fba532485350a981b6013c7ef90a92993074c7bf50af80a6007c84790b10ada11c42368181215d42c6836849320d1423e83e849321013d56029801f211e3d5484190b1298f15b423890af08d942c60c0906e9eab17e47aa50af8d2218ea847cd0500a6013c00d80db211e44dc8908fe70ada06040e9814b02920d7c0d88f7f215d423e6828493211e17e42c980c7016a42c46c194078e1a44e6346853ea163007c238939708d9423e06d804f003644e48938fef0ada06040e991cd029242c40d88f7fa5ee490a682c053009e007c682856d08e211b436f86910e1a17e42fa8f5502e23f9c2498fee9eab423c24990889a0b014c0278d0509263d52682cd051fbe05c48404d058be63f840b89082904f038408043a9904e3414029804d1b76013c78b948d0752207c0b88f3c875352346828053280e3df47b288270b2e05ac029804d1b76037c296804f1e2e01447a7801f239a11c431283a90a3a254a413cd0500a6501c7be852d1a0e3dfc2fa88270b42530a413c04d00a636ec0278f171e7a05c47b287051055205e296801f08da168440b8523104d501e0298d051efe17cc7bcd48d02a2255a6e0c54b0add34166e0948d1a0a522c249804f1e323da47bc881f02e23cfa7bcd48307620a4ca038f5e9a0b370424884931a0a164ca638f831ef217e4a6154c78b2634142f98f77297217d43864dc19b8216640a84dc1a91a01346e0804d1992255c2c985f30bea36fc29694c3a9721c32a60c04d00a236c417394bb852636caa57c7bf23ee45f48fc800b02ad52362f3948c8c77006ca25814a8c6f0a4c720410185ce010c3a794810e4a18ec31b810102061b128fdc06923f552a60b8882aa93f0bcc92f548d92ee17aaa41c28d1e91501e0288f5105ce0374108804f1e32030c79f883b03a61f94921925f06d21cd47b991db24fe097431c8f849a0b007c37086df08e234129fec02f23c14ede7e5817120cd4dae88f92b58922445a8e6c01f25694376a41800f09093ffe86e82bf21e107e60dc81f89d633ac47ff81b71d8d3ac60dc81b31d613d567ee817120f93976029804f1f3a05bc79e43a98dbe186402983a91cba0aec7aa80530e6a1cdc3b1873102ae001400880f704723d1a72ec0531cba1cd47aad24327fa3d1a72ec053008600743b1815702b2002c07b80ff06d61f6c7958f7105da4fb47aa43a980a6006c00e80ab03be07640e9907320863ffc84485790ae24cbc36d83690792501c1d4834e9c1b152c9db4db9896a1a026d5c5b50bc9365634a808d09d91cce399848492ef14a40a8897692c319b4149828d0c6638ec706894d84225202499c181125715b42d24907818a030c1b4840b1cb9241631c8970920310c425148db83b2473245fc5490ac122961b591e6910f204c6d68d91036a36aa409c8131b2e06dc6ec4813837206cc6ca47f1846618823aec62b08dd07e6040875d02590546a4f870502a21654029804d003e07e4725948d297d07e6026801f0926123c0fc47bda97e392a0a8c8130dfa1c14028804f08a604640a894af071a0d1445f9225110d0546061815102d61c14a4f805300a2013c02680430fe2236c4529069209237d47cb84f306d6037c0a9906524fe41c417a87bc91eb0054003936a902716744094151a93e05442ce94b3102507e6a468e4882a31c6ca4f86dd00a6013c026801b02d61c140a894af0b2a052c0fc870d297214b447a8901091e392a480c04d1c9123d624a816f1f9514b6029852d092612547ba452d80a6013422ecdbb091e36e2229c04f009a52a20fcc01b02d6052c027804d11ea221c0918f131b6905462ca8705009a007ca5d866b03f211c40a888fd125611744a64151803e527c33584710e0a013c02680430cd224cc3f888a511ea2404482825904ae241c296851f1b9a39240a9815108a524ce294804d1266258422ec4591c91114e22e845323a907e6a4f80df297619ac382804f003e11c4a6087f111fa22943348905120e096428f94c3008600d402f87350fb607e42f654c582a605448ea54c39f9605c42f654c180a652fe2498495222552ee38294bb00a2013c7d78171209152f639a87b908f952ee028804d1c3952e600f862b08e152de349870ca96b048c2b354b3903e14a441354b1a4861cd412c87daa95f1bcc1cc9492a95b1b9ca51c6990e21527ea51949ea9533c4ca548db5009e0134a55c16d1b9952a60278f13294f01346fa4f13a94e05c40b98f12a94f3cdc0b78f96a4b3496413054a59ba605b46df54a38e0a031c05a8543292152860b8906e9cbb013c0268dd506d63972a4fc59d291d52761f2919ca937067c0e348db91fa204c10188daa93303dc8e5483b82e205cc78c47ff90761ffaa4bc053009e01347e68e4b292b05c483453cda79a0d82a49c051009e0cf41c65491809e01347e88e4f02e2) (ReplayFast.packedGroup 6 0x1fe617386390ff2492240bc3a90b86014c027801f04ae11b42b485910da615b4237862f06c9188e028804d1b6218e46e1425782b2095c0c0856d003e11c41d4870512661d3431187fd102e36f46d789709b7b013c02681d703c237126d7c2570ada056400f84710e0a24cc3fe88171eca1d343338da9018e031402686ad120a39cc0718e029b5301440268e2701c637ba4b8c71d0526179c00d814b06be13fc06380c500a201340218da90eae1ec42e986670d5a0e54a4689711b5e18e43878e1e9b5f0144027804d1c56375c70b8e451c06397c1088e189b53006c0a58da9072a52326d4c293018e0314026935f0cce1ab240bc74d0926056412b801b0ada06040a5835f003e11c41d4870512660a4c7b283510c3213fc028804f0086205c06d81d71056015c0b88fb51f8a3eac173821123f21e1c11d481787521d3425f82570ada006c0ac8181029206c40a5835f0e0a24cc2f38f650526205c24984ff00a601440278fa128de3b2c83181e109b20404218908a902f124c27f805300a2013c0218067005e034c04087410e8e1dfc40b8fa128de418c822893783c2259240bc051009e010c0eb82070fb605c47da82e71f89095e40b8449093605641d4874d102e095c0f084ff00a20a4c49b8da909be13647a88f5f1f0201b421881009b5301440218e8d1cfa3a042688e8b1cf201b40b89382926f13fc25f825703c20a4c028804300ce034c49b84d1051a36bc7a58f351e8636a40b89243296252126d7c0d3005e019c02880431b5e05c49c1805b1e821cdc1618743010536be02880431e6225947974da980863cd47ae8f4302e247cc9399242926f24dc7af4257897e013c78c84df1cea3c2c0eb825705263c4212bc04f009a36a4069802f00a23c3c0218965051a3c32080c2e701ba010c9c191f900ae47dc08084850022095c3944dad883e1c3249bc0d3005e01447a8804312ca520a40bc3a90e9a13fc0ac804d092624dc40b804d1b7a18bc6d794c1009e36a40f084bf008636b439780e529751cbe39785329b5b14ac6d64dbd80ce01b46c884d91b7936b602680511b620844a60804f1b52078402187570f62174c92480c7018a013431986990d5a370a49bc74d0926056402694c10e0a0ea40278da903c201446d884bf09fe24dc6d6852b0cda18cc146936f1b5e1214108800f249136b602694c1009e36a40f080c7008636b407185330f961f54a1687db0b9e36f403385a728da364249bc74d009a124c1d488178bd236b23a6c1590752014ca4889371efa1d342f48f3c8e9b014c0268dbb299e1c140278f1703c213d406f80511e9e010c3a694cd23f21e4440b866d0c660a3412e82111e8d205e3178f4723c63cf23a6c053009a36eca6784f5009e3c5c00f8f3d02e21d3423788170c5e1fdc7add1e31e8d1d36029804f1e2e01346dd8171299e078406f85c3008612fc3a68e8909b23dec2dc942d0a9a1cd48e692431e8d1d36029804f1e2e01346dd8171299e078427a80df0086019c0178a550e9a3d6aa6ac75729a71ec42e754d18422096aa67c05100a63d3c1738f5b85263d6aa66c0c700a6019c0368e8928da3deaa65c053009e1b54a64c6cf0b2124de0ac856d0302188c38184490ace24daa4bc69907ca46c2a48d48b104a3dfc84f4159904a031c05a81591efe429e2a1909f8bf21c327b2c5f90b36429a0acc053009a05642b68db51eca124c7b44159809a0ea4028804f0086427c27f94971c9e3f4486281e1239a428ca48906d0066036c02d87350f721d8c0ac87e70016004ca588484a92f0ea484f804d0b86014c027801b092636d48e68df50bd2525c2cd94c90295525ea5c88250e1a1bfc4ab509f8752014c7b2911f20d217a402680531c96525c84f9068a9930d84a63c6d929871b4c2c8548d818a030c38e840aa707037417392dd8fb6472c39a800500b547f66c484951afd46f610a9248a15f08cc1ac508985da47f27bfc0c7016a137429f4f7981ba014c02890951db200cc721c2c3281e1f82714c1df24bd386617381d300860dac208825b0fde46f270ac0b5018e14fa4b2c2e704220b0c52a808308f61d143c8825c920f014402682e705ca3862412c01f0dc21b7c23843a99ef220941d485f30bf2031c05a853f009a338495d46238ada429a1d4c8251ef20ea4028804f009a010c4b286231ce239447148dd5091e13cc0c08e670ada3dfc146863b1c2a1c7410889071c02074c07182931c860b9c12d87930f2245f48fc800b02b5188e1d48f79104a259402685f50c46123c84481810b423354a618e48a113013400f90af2112531c72450af80a2013400f94c71c41429e7bf863aa113013c0268d051efe373c6fc81d301c61c14279804d211238bc035868b12c14226026868b0cee25840368e629eff15b4a5c492f80361b8c4974d05a896006c9bf814a925f1b840a54623904a01341d48f791c9e164c3114913833e51f2311c04d0302337c2fa801b02961c341ad85790ae252e436d8e650c461a34479c8f31226115c4974965809a20940298e6d0ae2209402680531c961c147bc8e6d0bea0ea40c08cdb0036164c2bc814b126e1c341ad94b90db63984311845912c920967bc83a9291a34142c988249eab031c05a84d30a7d209624884950892031c05a8053009e3d542f985f922423f9c8448d8b030205c440c870d08b2)))) (q (q (ReplayFast.packedGroup 6 0x37440e980f702da055c8f5877d0eda1ec466d80c3016a006c0718207036206e40d98da11bce02443c681a90d2a169c38685f51cda13d42e74e03809a014c0278dd100ae37ec0e980f702da055c8f5877d291639ac0718977040e06c40dc8e031b4125de2f489769c07038c0268053009e37440e980f702da055c3b587ab22fa014471180b500861e3415d8e0f1c62380c16685290a3a38f43fb82e70ea5383e071804d00a6013c6e881d301ee05b40ab91eb0efa1d948ff80511c46030c00d806b05da08548e582a30a360ee410381a70366379a701c0b50f1a0aec0288053009a388c1668e3d05ce038418e456b837215aa4a8c0b5059e1e32482c06b042a1c9231dc0370ad70354040452d83724c0a1d4c6d50add05666e085a480af031c31d80b50a86015c0ac8053009a0ea47258e49091e393a1d4c15900ae18ec1d48053009a1c146dd852d1cd617a44ab452d82b2015c29681810e0a0ea42e18053009e18ec2d2856b0b221bd47018dbb00a20134482848f0bd23884734863912a12416028804d1c4e24147394e03818e03143564dbb80a601346d8cdf91bfe123c6fd4d9f891e389a6c9cda5091e367a413ce3b091e390231dc05702b20ea4029804d0c76209c6d88dfb009a37e40268d93052637ca6c9cdbb0e0a17e46c98d058e1a0b9c0268dbd09fe170c0218db31a0a3d54a1486331bfa4dbc8f94dbb891e01346ff4db1904e015ca5348278c76015c0ac83a900a601340eb882719aa392c72484ff091e10b472788dd1b62370c6ce4db18e96031c05a804d0086006c03380d500761d5c17982ed0a7e391c71684bf010206c40da8921a846378246ec04d00a6392c27f80c7018a1f0c24286330c721ab472948278c76015c0ac83a900a601346c988271b7636c42e188dd0bf2040246ec04d00a6368473085fb1cd61c2438e84c7051a13b4149892111ba0b8471e831510d936c60268053009e37442e180c50186370c2fd8e6b0e3a13d4071828d0526383c71e821105ce386472b948d08120da41ca83b904b636c43c781b10ee2070c0c78de69b8717e43868db3818e02d4270853e904f0ea42e188270e1217ec3468e14904f056402b8d930e1a17e44138daf809e01346e78961891e374a413c3a90b86532c0ac80571b2618ec38685f90a5a006c0c0859302960d7c318870309fe075c4b0882711e525860268e65052619b407189611c7618cc86e48278752170ca65815900ae364c31d870d0bf214b400d81810b26052c1af863102921c7438184ff03ae031c06280b5009a13b43fe84e51b2a070c197938d12c23994a348e131c820844020882692c3123c07189608a5b01342968dbe9b27013400d86e30dc233240c0814a9a0b031c05a87090bf614fc348866c92d7031c05a804f009a010c6e78d93091e00ec06a8dd30a7e0a3414984bf1b8e25946e5463b80ae05640298051009a388c710848f1c4e17e4026805119a2040606380b5280d015e06380b500a6014402780570202125431d90c11f66435c6a7948b0bf2413c0b8870d0a7e0a3414984bf09c23de485c463b80ae014c31d896b1b5e17e46828d710e1936c600d814d0b42051a682c5f900a63414683870c9a0b06046824daf818e52244b5c63b0202125402b81590752170c029804f223e3df47f2818103c21c141468293220e25ac2d2856b2996164431886f50cd925c61b587e492d70b9c06e804f00a63f9406280c3210e17ec0b887e50e3a497c1b4840b226120c60b88819a5ee016a31dc101092a015c1d488190c76014c0278f171efa3d54a678f7b1e7a01b427d828d1eb52066080849502b2031c05a805322724daa40bc593029118ee0c08101092a015c1d480c7016a0a4c89c87090b86014c02780431fca441c84385fb03c205c43f6881f2706172441842578586020a080c05702b20ea402991131eea040412b863b20f91d36319866c8c77014c8898f750302013c7ee81711265095e02991350302013c7ee908f0bd205c440f410180ae146424b405782b2013c248874d276e20643a6816b092612440ac82570e9a12440ac804f00ae3c540b88f3a80af20642fc88170e9a016402b816b092205641d4896b0202164c31d4101892205643a6817100a241341d481e109fe3d5483f806d08620a4c080905e92d712fc028804f00863ec47cd81d71a0a138474e828d05263e9c4b28fbe90331d34249849102b2013c40c817129163f7a40cd48b21011d362498159018e02d4029874d26d6150c2cd89328e9b056424884930e9a06042cd881884af095c7bb4819a9163dda3a6c1590922124c06380b51266150c7bb815909220ea42e194cb10321d32499c599105524be2e787b10ed920664978053009e1bd42c8856b0302006c0a5881906b6532c37a85650a8e1b6a40bc4930922056406380b500a624cc40b81810b3614f49b54933818e02d429f8f76902f124c2488159009e385488b8fdf0e0a52a4840474d8e0a19b414686238d1618c212bc493092205640278fdf222e006c2f385930292052c0d8835f210205c48544159803e095c2368597003e095c237862b0c5e0564382804d08da15b42b4874d104a0ea42e180c7018a02d4029804f0b26164429e86f50df2205c1db8dad0d5a24cc6df8db31b86188c357896a926713fc028804f09263c647a88f491ebe3e140f0821101ba) (q (ReplayFast.packedGroup 6 0x31c05a801f0a7a16842364e41a4061cdc3a180311c82020a23cc03101ee3afc23c828d2075390607b92030e6a1d8c9a587370e8600c400d847901020afc0d881b7051a40fc81c94231fe538ae3ce808f0922015c018845302d603dc7628479051a41023cec05702d61e723b0c08f00ae114c0b5879d0922124c01880f700a6014484790510ec23b2c146847920891d863b0828d20891d8602890510062010c108876109b20a4c845906300da10c49ff920288f3084403380d324861cd43b191db2866055c23c80ab04b91e7607b879c92430b9c28dc0e12395114e02b811908a6146a46ec5932971146e28d804d11ba393c04784f300ae013c6e680f7023206146fa87ed03a6038c4bb92a3009a013c6e681d300a23874021801b0efa47e410382f305da06c40d98e47124238b246ec04d0a36014470e808f1c5639242168e410eda522c2f988dd1ca13906026851b00ae013c6e680f71bea074c0ab4e31806e019c07b81d30ad603543a2874123d61c9c3ed825502a938ae70a84bf00ae013428d878b1b3a00dc0278dcd01ee37d46d0c1d30ad6254e95187448f17031c05a84df0a7d146e28d80db01a6023c24880c7016a1e2c29f8ec109be419a3c5c0530a36036c8584761816a007c237809312a6186415d87610f1608e228dc0570062016c6d0851b00ae013c39a8763011e124c8368fd11c53074c70cc0f702ad146e02680570232013c0c288250e6e1d0c04784930062031c05a8f7f213e14f425f84df1c32146c2e1948e9c333e5c2b58e988a37015c39a876301ee146c8378e1783c2055a28dc51b00ad368639a8763011e124402b804f1f9603dc3f3906692a702d400f809108da06c44a94d218586084417392631062103c3a287870f22509c12d835106d20eda418c2c300fd20660f081548ad30b9c06e8e28841b0c5420b408f80a6023c834820d05264182225c1df293d083602b8053009e023c7ce80f700a2413c83481191b423974061801b24060b9c39a87990ec64d2c839820d0362112c7638eb12846069c82c83b927f5112e02b8da1011e014c834820d0362013c7ce80f702323974028904f24061cd43b1934b0e7a1eac17380dd016a1e3415d841506350836029804f1f3a03dc08c8e5d00a2413c90187350ec64d2c83987370e621d6c3a180dd006204b42ae820d210e15a483e845508960204763828d208650cc03687f309aa42122b4c053003e11b425f84df01023b1a106c05100a6413c06e80b5003e007428c8495211e47342368471208612fc30c8211010208e476382bb057a1e3482c93ed038d023e02b8da10062014c028804f01b605cc690808f106215a405681d31f9a3ecc7f28fc1092a25dc9018fdd0e6e1cec39f87050e621dfc3e9820d1032255c2d0882a9033013c02980511f66007c8e6846d08e23ea425f8619042214cc18a82388ad3368402b817300a60144027881921ae3f9488380f70ad120666d0805702e6036c01889771031254e2ae812c9063023c6d080db00ae00c4029804f12a625dc14988311f9925de2f3897692a734846d08057009e014c7f2895181ee05cc3cec0db00624a9a28dc0f72549023e6908da100ae05cc06d80c3016a014c028804f003606c40dc81b30a36435c7f28f012062074c3c681a705760ee44a8808f059a42b4876924304220bb43ce49518036030c0d383b9009e014c7f2805121ae441c718920324be1cd4898879928464fe4876451b80ae06e40d88da102e6036c02980b500a2013c02184951c32146c7e68fb31d3e3f74048878d09b20aec1498fe31f8238c403684f124061cd439e87db0f5607d418d451b803606c406180571b42125470c81a70372014c05a80510a36430476c90d101221e3414984d909c642e486a806d09e2254c4a883cb212a433417491e292a70a4c902451b80ae03dc0d88da1092a38640dc817300a6146c77882931dd615a695292028a37030c00d81a91a423684029804d00ae046405a804f01221e3434a851b011e0a4c1b38d71030a385ca5f870d0ffe17d426c85690b71146e28d8e31016a02443c686950186006c0d481d3092a05cc06d805309b216d48fe9103226e1c343f285e909ea497c1b48e2b225652343fb451b9c6202d4048878d0d2a030c00d81d3034e05cc06d805309ca20943868e411c5613d428d84f10a3a44ec2fa89529c8301ac03690eb0796497c8974e3180a6006c17382f305da43f4a1190da9c57074c0b980db0062010c8f04e19836606c40b980db00a602d4028804f00863ac480690251f2240b404881d309b240bc149806d09e2407490182e7236920c60e988309c2f34846d0805702e60464029804f009a447c0c28977103d384e0e98e0f81b620c2690cd2103a6013c02981d71fce380e2f9948a9a43031c05a8d210a85379e91792029a43368402b817301b600c469092af0ef934862f38da100ae05cc06d820700a6015c6d08d210372013c74f80f700a23b64778817301b600c46f38f7f1dfa1c147aa828d1dfe016c76a87fd085e50cc39a4de780a633cc84f4d21836606c406180b50036024426a8d21269206a2690c0531a42370a6d0c053009a015c0278cdb1ba203dc6fd816d03a6055c8f5877d1c06379c7358e0f01aa3682707c5e7009a014c0278dd103a605b466d8207037236866e18da09bcf179c0268053009e) (ReplayFast.packedGroup 6 0xda41a8840f076d005e0fc808f08a6015c00f93e90926013400b803d0fe9005e02684931b2e13646fe843100a237bc382851901ee0e3c8c8801687e31e3c12d438f80da01340288def052637cc1738255809a01446f780430cda18cc14682551bd907e6047810100ae114c01b81f9071e164c02684931bfa130c14984d71be50e3e02b808f08a6040401b847907e212fc06c849305260a340268df300a237bc03b80431bda0b841c744d7892601340288def01b2010ca59815382a61fd21f8c47907e2023c2298493003e11bc03b804d0c5e0a4c6f682e11be60b0c439852110d911e600f84d70eb90fc602b808f08a604042c981f8871f0b0c401815384220b9c12b89650e8a054c1c741f981b200dc03b8493104a01440268043003e11b425f81f9263247346f78ded283e17d41498e01126e37ca0fcd4b9003e11b428c84e88203023c02b845308f204041f881f909e61464028804d0c6e36a46f78e2512ee01b431d82931c3518ee02680511bde074c0b580f70036055c8e591eb05d2241c3be8e1f040e06c40d994231bb918de2cd808f00ae114c23c810107e207e42cb859d002e25dc4ab4017803e11b425f84f301ee01340218dfd00da10c48e68ded007a084400b87c909490956108872c83f305ac07b8051009a010c00f863700ce00dc0fc8e6f1c4e37fc27c843103a606e406a863b097e11b42ae812d29321d643b1872104aa1faa0fcc637089205ac72284bf052600dc07b8051009a1d846f78e2501aa15ac27c843103f21d043e288bf09451d8603b804d0c7637cc6fe942905ce13e4218876103c2380c7004761808618ec01b807700ce03dc026801b23ce1d841b58743120a37dc0408df10362508c409463b806e03dc6d0463782d603dc028804d0c6e1e2c6d18d971b3201b427c82930fde366a31bc04d1bfe18dc0268e6f09f201b40288e2702d603dc3f743f18202007c1f8859708d90fc63ce810109b20fc423c804d0c76019c6d28d9712ee166c3fb463b8202136425f83f108f2114c04780570232030c026801b0c7637fc6f98d9709e603943f981e103b238046ec85b5039a06a23f9c037009a01446f782e70086295416187f48c77040426c84bf07e211e40b5805701ee023c028804d0c7636946cc8d9b09e61fbe173851a8e4f16d40d4463b83a605ac02b80f70c750fc62688e44820311e402b808f0f3a0fc40808727291518ee0dc89530c751ebe36586c70b211c9e0b587af0e4e03dc2f385f30fe610b401f8e1503a6013425f84d50fde027c27f852d1b4d1fbe028804d00861fbc70d8e311b351fbe0e980f700a20134070852d1b321fbc6d347f383a601440268e211c76399c17380e109fe472a393c04d199a3d5406380b5214d0406047847907e21ebc3ce845302d6015c07b8051009a010c08087f309f210c43938e211bf238ec72a82e703a60384452472781ee01440268043007e1c9c6f78df726961d9439282110feb0a346f64727807e03dc028804d00861c9c71c8e1b26961d9439282111c0d1c9e01f80f700a201343938e1f05d2146a393c0e103a603dc026804305ce47e48f3872706d608441468e0a8fe701346fe8e3f1cb2074c07084112452082c2f3948a8203023c23c83f10f5e1e740b5805701ee0314028804d008600740808dfd1c4a398c71f81d3085a00fc07087610ee21d0c3928905042238cc70887f327da0ae46f483b90366063a3f9c2bb059e4d8c6d1451b83a6146a080c08f08f20fc43d7879d02d6015c3f9948b0bf21684080804d0e161b7c66c84eb11e51fce27c80f700a20134a4585f31b8633846668cd119a61fbe0f089208f5f1ebc03680c7016a01343f784d519ba370c2a147ef818e02d4026853d0fe616846e187f508aa33623d7c06d00ce031c05a804d198e368c7aa90a68ec31d940ab43f1811e11e4026879d104e114c6dd80e103a605ac02b80f71b260fc44bb922904150fc63b082e71b7603840e9816b01ee030c026801b0fde4d2c1b5876b23d61ebc3be83f1040a0ee40d881b3034e37aa3f7c04d1cca00fc2168dbb0ec205ac72d83b103a603dc02680430fde48a41028e5f1c5638d4482874e9b27013423c879d011e209c2298dbb081e10446c984f31c56396a6c9c04d08f21e74047882708a636ec2088e411b261d8417380e103a605ac02b80c3016a010c00d8e43091e25dc72a8e69040e06c40d9878d1bca0aec0d39423077238bc10a82a30f4250da734c1d301ee48a2730c36927dd390e6dd84110ec20b9c07081d302d6013472d8e432931397e026801b036206cca118dea9c87103c06280c3009a518c1d084029c83023c23c8761009a1e7441382e708a636ec07081d302d6015c07b804300ce00dc0dc9229040e08144bb840f0822399472d842d1c561f6c718875908aa04b2715c04d19be0314061850109fe39cc73893db24fe192c32283751b3f15c436d479d8526114a3b0c051009a367c710447988a605ac047805709221d843ce84790f1638ac149905e9c5701443c5904d01ee031c05a92030e6a1d8c70b8e5d210511e63ce8761011e124402b803108a605ac0288479209a3aec1468e4501a640dc25f82931c86411a23cc45305261e743b08453011e015c715847901a6037475f44799c8a12fc0b580f7018e02d423c92030e6a1d8c70b8e411d9a39762f985429c8b))) (q (ReplayFast.packedGroup 6 0x102274ec11924493a660c392209ce700a40a54e71804e101a737c33306ad39b636e8e6b8e321c32734c5550059399e37483e50e2539960cb81c89cc71bd43314e5f8312488272cc127244939161ec87129c870e2c720c1e5021a06a271fc5491bf138ee22485649c7307fc0e04dc5864e371271ac6f10db538ae2ce8e2a9c6750746da4e3196060f945794e2fa1ea41742f490f6876b0ed42124997824e048c4cb4e2b888600a436e86f10b2211141a281689c4b00b41a68e1b8aae1b6a70ac549115d38462a4944e9c0f0cac170496d8dba25b2701c3e11799380619382e09bfb049c75e4df9824e158a6f9cf611eda1c3c7b54df1954a049c6464de98d3246c26f3c22d06b1379609383549bbf048c093898c9baf049c1ac4dd5849618c26e5c6fb0db5372619384209b8b092c17049dd83fa27726e1c1270acd242600b89089b7b14a42f84dbb83fe306a6d9c5631b5f1b0c1aa4dab81be4b426d4c1db236d369e08292b89b4b035c8f741f981c207e26d1c0df290d22ee75388ba9b43019ca334d9b88ae23fa6ccc0492855365e0f093669b270bcc916478780de1e1a063c68f018d095e01c82569a0b0774a3249778dc240124b5c033284d2596280942e92bf036497a495b81fe4fda4abc03726c5254e06c9324926f05cc956493381c647c2498c0e12479248627c92408bab078c2ea491f809647ca396c4f10e59114e0f484528e4f07a439340b581d202d22b5c0370ad5241e1849412920b07bc93f4903874e4eba47ac0eb26691fae02387ea8fc3034c3f048f38d164e922d9c1e90b6523760a0895a90270c048a7480390261a2c4b188030d1e21e4119806700d60b2443c48a58c721c8a445c19f0b7922260cf88738b761b641ea487180d201ac910486d8a2e209e18280ce9027200c413881326f621b2409c803104e164c43888730d1601b40338813120521ce9e4882690e3019c035868f0d1621c4415893090db019c035868f0d1621d4415894e906304641ac48278d16209c346891e904f20c43478826906301ac033882b84660b22413c68d10dd20961a28388903f0c342144803900601b403388891126204e29184ca90071a3444547518ea2000c007935c8fff1f6c3fec00f08f91fe60b8949e8fef471c02e47f582e600c49a647f3867e0f4204ac0eb01291e9615e87a48e4723d439147ef8a2e07bc2f247ed842a47123cec45b11f51e2e58b8c2d024e29c23c4cc8908b631a2296c02f0a5916ce08a85b28f0f013407391728f0705eca3b476d81ce02423b0c54d0b751d7e0f4895e8ebb184c016472d885e1304251463b87aa103231bc64d28e514b6069940d00b5135e08a85b7080d11e61bd921c88a7143c6d5438f821a484212ac68d0c2a12cc3404177820a0ddc0bb413183d6102a063c2b105b5031691c819281871cc43c740b5859a1e32047c42d09e64d1c3a28057a3ee11f2021c3330d89007e31c9478802f013c0268017011e031400f8dc5018e02d42a18493009e3e8200fc0c5009e005c229808f00ae014412a8031092605cc00f84bf0086522c7da8ea3052615ac6f38fc48087007c06380b50a8612fc0b980db0926013c06380c300a2010c0988fb509b20a4c7f58fc500da13e421882e724061cd43e287db0946075c2d385e51fdd007e0b980db092600c402780c7016a014400f853d02623ed423786190c5e0a4c7d58fc50422490c39b87430e6207e411c92d91d4509560268017009e0314229948b1ba625dc382895683f306e441840c5802e023c02b80c503f2124412a80310be617e42f3804f018e02d43868dc31efe3e6c7f08e9d01b605cc0eb926f0a59095602788251a2907e6062804f009a005c229808f1996427c2f9804f009a37546de8dc500a237247bf8db312d5031600b808f026223740278017009a07e46e98453011e04c441287050526372c0288dc9051a371c108870d01ca13cc026804f00a237242fa8dd51b7a031431987fd29010316026804f00a2372406380c50d5a1fe46eb41f9811e005c098804f08a6015c08c801f0062124c3828fa11076036c41585a108da473425f8fab24861cd439b87c50e8615ac75193d51fd613e40a9c431094904c60278daf0922124c7ef41018dc21b742d240178202015c00b84530232095402b815302de04c20a9c0170202015c229808f00a201340fc816d0e0a054c1c785f90be6380466682931bde34146f9438f80ae005c0fc816d1b750956382815883f3005c080845300ae04c40a9d31902323702098c1011265005e080845300ae1c1400b816d1055005e2298705002e040404780571056209406380b500a20134021816f1bde37fc7bf878b0526365c6f980372852427c29e84bf02a5005e0808057003e005c0b68977103e4fa422984bf0202015c00b816d0fda25dc07181d3011e13cc24980f70232030c026813108d618bc0ab91cb0eda47ac3e9877d0a66081c10581b103660c4414987ff1bbe4d3c1b2413180ae005c0b6810112ee207c00f859308e1005e04784930202015c07b8453023201340fc80171b2e1c1414985a51be61574072813109b238346fe806d08621fd40478493009a01446f782e708a61c1402b80f7007a0952098c04d00a237bc17380b5003e11bc04980910c3218bc15d81b11bda00f410882390f061e243c391db0ebe1e9c12d81310636) (q (ReplayFast.packedGroup 6 0x3c4e7898df5295636d2a9fc29b030e0f02a9ec4690a9e15ba70dc6f51c3554ee038802ca12f01c403983d490b7436442d90969ce339c415c5539880e07229e3c075278d54de2f284532a6b07bc1e84ab187ca0f84558553387c20efaa98d4f91e7154be2e1938c9bab06746ea4f398aa63ce2a96d28d0b7954ae17c82ff0d0554a617c82b8a62b02dc98a5527991e549645f8ca492bf00ec4af5523867e0d8aa90c1e5021a05a2a8fc1e7080d547622184bc91671824459551b87b24ec29d6c6e9275954665ec83db1735545e1f08414aa2b0cf479c50b1a16237d2a89c1990b75544609e950f8336071a8a8d1512a02543aa7ac6f729f21b6aa71d4e329e9543e09d836296af0f845ab550d886a5402a85c38d02221b6aa84c0b9016e1022a83c5710af245d2a82c6f91c35540e09d802caa030d041a1802ca9df11a4a7754f9868e53e2a7fc3770db553eea7d818502c2101aa7ec5810aea1b6aa7dc15d030922ce4598682a9f30d2401654f78a1214f29c1c049270553be0a294eea9eb2e9c1f68b6aa9e706742df54f187c21c52a77c8c106ca0d0401654ed8a42133aa75c14506cd53a637c855706921b6a0f8c16103e146ae37c91aaa9cf058c1c354e582820d9a9dad3b50b4927561ed89d48ea3012c3a84b9f973e0fb45b154e387ca0f845af54e18b5250d2a6fc167276553761f083bc98db313c2908c6ca9b7042408586daa9b350d489854d7874a0e22459c6090d1e1a1c288824b1165533e38291169b5308546d454cd87c237a2a65c5230d6d453e067808714f937562ad85ba92fb177c0b3859091670b6c333916490e7182434782b10d0622cc4be819f10e60f4c18581ef262d25f64be8dd496472c8c2908b1a92fb1a3c158808d04960b7a459c6090d1e0ac4341868700ea1a5c9f394b92996067c43983d312da170c986897d229e22caa65cdd50dbe52ec15886090d1e1a1c34185112972023416f862f0a8613b26eac2b10c121a3c34386830a22375425e531187ee4c42a60c19707a552ee347915ea973021c19582dc9fbf0a241b04fdd89a61c326e7cfdf1b9e124c7ee54b3833e16fa397c6af0e5d52a605c80b70815529e5768233169936ae2608daa911b1c741fa888ca9234b7c1b0548f8aaa1114223546988b651a2a46c11928c9522e2eb938ea44f489c299548995de08cc5a8548784ee0e32a41c3ab084951e6116861ea8df0f94a0c546988b2309a610c45b08b23082a33c5390a6e033aa32c0770399465e2329196a8c70cc41aa545d8dea1b6c3aec6110eb95146232856ea85f067ca17938ea89f08cca19c35906a6046436093730add50be2f18890a857122c33152298df248a2a14c5550c223f9aa13c55527e9507e2e38a16a83b1ba481d5413a44e14baa06c4a50f8a1d02612c45b08b23092a03c5c30e294ffe0c381c6a7f7080c42953f98d7616b29fbc5250be14f6e2f48416a793048c6d953af87b250629d2c31524094dce224861ea337466c0e3536ba7ae07229b3c669159d4d8e119935f86a61b0430e53358a5217aa992c1231d794c660a581c69c7715241b28631023238ea98ac0cb0a79132e2f484caa607080c4cf52f78aaa1b6a97ac1871c214b6618a86b4a5a3080c2f652b98a4a148461852af8a424e52956c3311e8522461ea889107a14a9e189830f0ea54a8e0918354a53b048c1ac526f85f20f3a92fd14f15f148f63848428a45b14948a15229874246aa902c203082d480e09189f2a3e71154a5a51f18a8e1582866c3f5219947be2338630a39b1ba438951c580de01d405980c128a1470e0388019227546de89a83cea36318341208630a32301dc26751738a4a14a4588514f8dd21c4289dc3d107a601cc89a513980e201cc1e951378a46133a89ac34b069a00b2897c60d04553b367668590a22713ac0758542a20f111c0165103825a470c10350fd8b2a1c7a87bc2890c61437629286b0a1b719ac65150d58b8e17aa866c6f9104942b60a181cca15319946494f919f220d4a853c7090849379e08c8de6a12b1b041a950838d721c4a840c5fd0c3941fe18a8f76909701dc425507d87b251f2831c52500fa132a82fc5250d6d416634b86b2a09f1a64826c3150d65411e1618358a08b171ca565043830e3d52820c4491b8140fe0b48590a077171c38a503983fa06ea81bcae91ebe2e3a816cebd171d4036074878ca00b1b5c1e74ff3868a25da7f7c11f1f7d3fae03e93729fcf1bd436d4fe387423d427f0c2670c2608aa7e5c34507fe0f3a7dfc597144d3ece070894c9f630f942094fab88160f3a7d4c34507ad3e9e22c85609ea309b47a84f9b8d7a0d4a7c8c331079d3e162a48f8188b615824dbc121136d3cc60d48f3107a53dfe379839f07113df6199929c9eef105c7bb82ca9ef30f648d24f7783720d627bac6f707193dae2db86da9ecb08cc6eb4f5f84664f3a7aec23328b93d6e0cf870d0d9616ea7aac34507ea0f427a8c6f710493d3e03e82c89e9701f42664f4986663d0a7a0c1271e813d1e07580909e8708b41a94f4188b6159a79ac5210991375621b8dd49e6306a498a4f2f868a10041e74f1987aa3c461e781e703513c3e208870f11dd3c3628285429e1707fc0fd8a1a9e0307f42f84efd83fa17b24eec9dd14c53bae065840a9db308b43104ed587360e1a766c0cb02d13afe1818ea783ce) (ReplayFast.packedGroup 6 0x26de4dc89ba932f265c4db8a46acf71b5c33d863aacf308b406356778bca54b406756758226069a5abc3e516ad2efe5c18bbf07b62fe2b39c2032a2d59c60158470acdf152c7f3566d828a5112b35c69108d6559a6e2c6931b894de605f80bd081a4de200cc81b003201bc012802100460524a9d814aacd301bc0399288aa5b030405e807500e254b20c6d271031951c603a807328e1599e9848684accb41940b88fc8acc705bc7b0531383fe105a7ffc07300e24c4a795cfff1de13ac67588f2aa6f323c49bc566182fe0522b2fc0c1017e01d40398f20acbb06d4103565b8ada11c2b2cc431278b13e4242537980de01cc89c8079064e4de438482dc91e301cc038839b07a623c2938c07300e24f1248fc91f24e23412b2bd3d1266e13a2b2ac02b00520d3ab29c24929c90ea623583a92755594601485592b9b16fcae685b8ac9f0b3417e83d503ce033ab26d64d055a46dab26c02d034a44eab25c4ad0bb216e2b24c60900520ac41a6938525f60f5428881a50979591e039807525f5591615880c705be03a4048564384920b6ab20c33902360d52b1fc6df0d921b1c36e866d04fa198ab1ec30b0d0558ee28892daa45f288429289fe8fc348bc3f0562fac5e2cc2b1cc4931a7958de2e193a2ac6b1b7c36e826d0cd958ce331866cac6313cc3a8562f88b62c92b16c0df01ba359a939d2732b2958ae26a80eb0a0a14fab14c23327bd589e15893e6953309f42114a6194c22a62b12c2f505ce35aab11c2112c430b9c12e561f802a0972b0ec28d19a9586e3dc87b2ac331364239561789be0242b0ac2710531584e0ef8e18aae3037cab85611952e049c640560f8dbe1b84954560d87360e22b05c9b50466289ab04ca8302462912b03ca2b02462d32b02c0e9039902c607280b0ac071bdc1c856018dd20fb438955ff8d1e57f63078682abf70ecc9bc55f9a9b600b23afc5bf0ebe16e2afbc2ad07a957d606e9242abe700b409e8096a62f4c5c01655f1896a222aa9ac1e92a693e8e0ec81d103ba3e8aaf5c0dd01c203946ff42098bd20822931c04501ba0b943a9524788220ba4931401d8056008c00e91b6a207491c9214f6b81ee074c8814eab87da0cec1de4ba59ed60f52228cba52bd63aaa11cc2c3002a00243c787430e62095c11c860108a2186a60cc39526592e960dc8eaa84bf0bcc12f4b6998322e941f68b68914b140445255ef81a6017a7fec5c727f21c42762cffd036e06cc7624ffd9d5e06e47fe4f2b9e563a22af6c29508513cae79e81b51e553aae76081b31d5557ae0db8ff8abd300cc02e47a98efe1ea2af3c02508dd01fe017807eabcb50e415c55e38a1e16d4a3555e183ce0f2c9a255df8a1e51aaaeec5a70351576e3178250abb350e48c95247a48e0c6a8e7c2e9239d3e3e0ea8f8eabaf0bcc3ed55d5886213e423f55d3805e0172ae8c0b7019614faae7c07d134957360f481a6ab9701ac0348ea8ab931dc43bd40b185d602c23cdc213057a1e6aae3c02908dd49b60158029069e4a820aac1d32b8a49b40aa55c582da3a0aae1c633042209723dbc7b70e952a4e3478e6c94cb2a4c4c8820314c929b653a8a6f0b8e29b2ae0c00f2b7f005492455bd8a0613dc2f5558d8d165632addc4232b731c2416d55b7a8ee0a62adac4b50b7d14c62788530ab67536c0a555b1aa0200b409b8362ab5f143c25e55418dc65502ad6c68d12d956ae14d92eeab470ff42104a61ab462982ad4c327018d569e126959eab4b12ec2dc55a3952a2a5c3348a930d32127cad147fb87b21feaad1ca970cd20ecc38d8a9308460f646f48a94ab430e7421043938726468aacfc3932659567607284f523714f6626a93d8a3af01a4000800523ad566e1e886cd257549de0729276ab33070c0d45253808a494aacbc1e11c3104be3b2875b025d49ee077804d03de49eaacac4f9086211f2ac9c0f903a20642ac8c2b904521a02ac7c10d0e4d56363048682ab1714942f7558981ba017aac3c3dd0825561606d87eb00621fdaa50c60f27093f4e7e994a11ca1560e24e86808207040c07b8562ab030cd41df520781b60814903805ca9271be41ca9492aaff1b5c367838caafb387431c8e4a91fb005c47e557b86760f6c1b755798d260ea43185577a70a0ac480253858d1e4e121dac71b076907e601b81f89c5305b47145353811a4d4aabac71d0bf54eae34893aa8f0f07bc3c3425781ae095a48ac68d1229255e06a89569a43034c69054b1809252c2a62c0472989479e02391e6aae70bfc19754af808e52baab8c495006a01729aec7930e76016c003825c9b4705c46d1849322fa1f9c009800526b955be03488daa08f411c20b556d86560c8c067556b8a9255a609085629c0f021c703556780de01d4275556580e201d42df5563a7a24cdc272556182ca0e32aafc4fb0b52240298bd4f92a091b4636886d3022d470e0388073017a02fc98b91c282bb44d401681350336155c0ae555d81ce024aaadc3e115f55566132822aaaaf1dc439b465d8cba1b6aaaac5490ac926e61f089b8aaa707bc20455518b7216fc9ac81e9019d553e9cc81e703915446a88802caa9b07340e481070295552e1a48406aa33546460e5549805a066c89d55478aaa111a0aec15d022d55161a291aaaa874c542f252f78df24bdaa9dc1cd039204eca9d5541867a4fd2a55c5d72719))))) (q (q (q (ReplayFast.packedGroup 6 0x44d417a8e91004e339433d832b1d1e155c712858d022d0cae73e82ed1cfe0bd4748867d1d160bcc7428155079639dc1dc801b1cf2499c74680af015603d42f485a91a0a534c3bb41559cfa0b9c740818300420b8c0aa82f31d0a006c06782ed1cfe0bd4748802719ca464c33d832b29d2100a0aac01b1cfa499c74682ed1cfe0b9c74082f31d0a0bd4748809d05c603d40c18ce50a2e3a3cb6b840d08120da41a48e79081e106433d85e92a160e140aa8e74adaf0bd474885111d16145474484310a2e3a3c1768e7f05e63a1405780f507720f2c73b85a91a0a1ddc3e484a8a4cf0bd474881830a16499a13cc2e3030633941c7837b242239dc07a810f0aae15fc2c08e890db6124c13c8e8b2b2a1eec3b8932ba656341213cd6d71d0219e474882f504f239f2b6bc2eb05ca3a44b69c67d1cfd459e0eb9166ac3f13dc17b91f8a95f140431c847ea65f14bc25f916324ab169c2e7521785fe485a926d4af08f91fde8e087ec83075b2c0c1932f1d1a471cb718e892a3239f406584951d0e456c2bb86330c9a15fc7478e911cea5b64b0f82f504c255bc74281e71ced060e9978e8d030613d474796e304b315dc744418384b236440c182591b2202dc03142599cf24cbc74691c72a3239f412c80690006002c73b81e503ce39d474281710fee4d2a12cce79265e3a348e382592a3239f40e796d3249a3a3c17982e70bd23a14b6b80610e761dfc209820aa38f037cb654259ad9618ccb718e89039e032c12c848d27a210d47458e8700da5baa12cd5191cfa0bcc12c8e852dae471c92a56eb806a494ab71d5191cfa5b8c73a81eb1d0a0bcc9978e8d1cf2038cb758d91092613cc39186391d22032c06496e0add75b8c73a80b72dd305ec03156e7891e4c12b72c2972b895b8e9978e8d1cf213cc0718da32d955b8631986acadb313fcb708e88a65f5b2c9978e8503d6079c73c8e75280a5b64b6ed17d0fcd5b669978e8503de3a3cb6b81e71cf2036cb6e8e892dc239dc03495191cfa01240e7873b248639ecb6c8752adc3140c27d8e912dbe3a2ab6cd5191cfa0b9cb6c56dda65e3a140f38e7700d239e406d81ef1d1e07ac73a94052dae546473e81cf09fe385c9c1917d1d021cec92196dca65f4cbc92c56df887a18da997d6df1cf2036c0e780cb016e1044997820b2da3179c2a1532fadbe4cbc73a8e7901b6079473b806903da3a3ca8c8e7d05e601240e787790efe1f6c9ae84ff0c665b4474456dfa65e39d473c80db03ca39dc03481ed1d1e546473e82f30a3201240e7961f1d0615fc74484ff0fb61e8c1498e810d6224c2997d32f2db705c473c532faa3239f41b582f31cf2036c4b8932f2db55b761448e7aadb739ecb6cc2891d01471e8e38060adaf07acb6ace7902e239d2b69d5191cfa073c0f681ef1cea3a143fcc7f91cf15b4627d96cfa7a23a2ab66c0dd2d9549560f581e71cf2495473a437986f23a12b65cc571b215b263da87beac3f39e4741961f2d8f0a0473e561fad7205c473a857f1d12036c0e7804503d63a1417b81e51cee01a48fc879123ee5b1cb0f8484ad8f18e4b62c57f1d11495692a8e76ad8709e474156c189e210bc25256bf84fa3a0292cce81230b0a4c74146a79d221abc27b80e50c660b8c2bf8e75008e077c1308e7d060239fca1b87d90d4e1c3cb5b426183be011c1b5800d23f21ca43c8801104c10036005800d24b10c7635780e505c60c1c1818e7d1cfe0a2c73d9089230a0c72b5ec06b042a5202928c2e305f60bf473e8e85042a0dac130876924a15aee74896b98a02140c74496b78aee3a3ab5ad2b304155a3e0788e8d09e613d4b478e88ad67106448252b382d605c40b48e74a2070b9415e910325660a8aa82c30719ca009c08996b30db6541437a8270ad67009c183865706f209c28b3c4f522cd09ce74182731cf55ac6008825cad5f013407680cead5b075417487daad5701ac17791f8a4cf0b9c1768e8124ce39fab54d2a100595a9e741837f1ce95a9605d818300c549ee27f927b1d1d5a8e008825aad43037c02f431d857a0c72b4fc37f1d055a762808482ad3705ec8ab437986f23a0a8dec06b23795a6673f93ef1ced5a5e2bd8e7485175a4c1455695802a007a0c1c1831d055a4e07282f509262292b48c2bd0fbd49ee27c84f31d163a3403a927a851736441458e82ad1f162c747418b800600340c5568da4723a0ab45c2731d055a2674082eb01ca124c452967b9cfa54661408e82a8ab05f47415257861659ea91cce7903a239dc774c17d2a41380e00f8e8898af0a5c7414bd38c7210b42808484979f162c74785430a061c3c0f1925697470b4c9554b97a4a248e40c7464b8c9651525c9c08703992da62f4905494ef27ec53b8c5f2ad6315a228c4511dd12d9e7018c1096bb2da45e983db172d2d6e5c98c1307b62f3a55dcabb16ce0fb45d14abb87ca0f845ad4ab196d20f941f08b5c93cb15f42b986da93ab2ac455b83db157527264db89d513c926de4db89c8a9c7538ca8c476781b61d9ab43cbf714d2049c58756859bfa2e6ab41c99714195a062c786daacff53e49d853b58e0e1b7437086cb0bf64ed295ec6df0dc24af2298c4c10a6259f63e696198f8e129295ec4372c3114c626085309b27076495e4a478422364a520d1cb295e26ee009847c93730f540f383ce9323264453f81231481) (ReplayFast.packedGroup 6 0x10c4201847c86f30b6473a8ce50306061c368801f1d223a041bc83bb06d2546473e836b1d0a008400d8029004e495c3cd43bb9d020de4a8c8e7d0b1a3a2416c8e7507763a142c7927b1b221f9473c458f9d025b342c743bb86f25b34a8c8e7d05b239d48fa858d1d120b6473a801b0042060c27784f3019e3a340778d9112e239e21bcd6cd003e3a44a8c8e7d05b239d40ec858d1d12055407a818306160c147428e7f06d60eec1bc858f032613fc27985a71d1e3a342f99214803f546473e82d91cea07642c68e8902aa18e4280801f0c923a04b66865d06d61dcc7424649803e163474495191cfa18e416c8e7505f2494473f401f8b1a3a24a8c8e7d0c720b6473a80f5003600840c1865b003e03448e396cd0c92033c7468e8106d614242828e851d063a3c745841925aa247a00fc58d1d121404a8c8e7d0c720b6473a81d900d2011c0aa87550eae47043e1801e8cbb1634744850105b239d40ec815500d2546473e863923d1196e2c68e890a02546473e863905b239d40ec806902aa0da48f486498b1a3a2416c8e7501ea006c010818301a2471c0678e8d0a1214147478d971d15163e16c8e7500d2076407a81550e511636324865b05b239d40148ce50b1e07840ec8e8f1cee144c2c6458f82aa1974324863305b239d42c7836b1d0a1dcc32486510c8e163c1b4802900360084013818319ca1e6e712840c8ee70bf41818e811cfe5b348de465dad960b6473a96db013e02b4324863305b239d40aa80f50cba055a351ce85281639fa330c2d91cea006c0108183261e03c4742926506d639f2324c029091a0b6473a815501ea02ec27785130a1a141c7478e8b1d1a078403691c7239605ac03196db1b21163e16c8e7502aa03d42c784ef0a2614342838e8f1d163a340f0806d238e1ca22c7d6cb0b1e3a040148557091a0b6473a80f50aee3a3c0f0815b22fa5b6cb66863305b239d40aa8ce526ba39f4324865f02263a4473b85032add19768be935d0cb7194c73e458f8cb63a3400d80210306163c07892172d75196eb5b91c700521234319855705b239d40aa80f519ca078427a872900d2003473b8e7d022619222eac05f000e096a2c7c2d91cea03d4014858f05f60bf417c8e7d1d0a39fc246863321421da43f6458f85b239d40aa80f50052006c010818319ca033cb5780d11b2239e40b881d323ce01a473b858d822604548bd447fad8639f21ebc5130a1a3a3c2d48e8a86f31dcc3c8821506d6096a16cc37908fe3a441848e7d0b1a0c1473f82ff1d020c2c74291bb1d060da40868e7707765b3408783d7051a39ec16c82bd13aa1e6a2c6c37908fe3a441848e7d021a39dc1858e85060a39fc1dd821502aa163a23fc37908fe3a0417c82fb1cfe39f42c6878f0baa18cc84445d58b1a1e3c1bc847f1d020bec73e82f91cfe08547018379019a00a4246458d821a39dc1bc847f1d020bf474282f91cfe0eec17d8e7d042a055499c447f88fe39f40868e7706f20c1c74283011cfe0eec2c684111cf11636b66879b04e511feb66857b1d1e140c23f8049021a39dc034815523f247dc3aa91c10baa3a2431c801f8b1a007a2eac379019a0444087802919ca45ea23fc10d070b39dc0ee84a686f35b141c28e910042006c0c1847f019e03441bc8e7d021a39dc03481550c72140473c81d126de19722c6c01509090e1623f86ad19ca060c086810f0222163474283851d1618cc32d85d51d110e1633c867d070a1b6a2eac0210036060c23f80cf01a2163474283791cfa043473b815501ea13e4253804900d207748f4875306d21dd49954385870a18ea254d1f72b2911fe23f8c571b22037492c447f8b1a3a1423f8e8306f648e223fc4ef06f239f4024810d1cee01a40aa875523f21d5c8e091f70f921754748847f0a1a14147448e8d0c725a5405d87e32dd2364223fc10d1cee01a40aa84ef06f239f402487570f92175423f44a78af63a3a23fce8b1d2213bc034815500921d5c3e491f923ee1d543ec88f3094e16a474785130a123a24746863908621a8c23f85230949129e27780290952129c21784bf08de3a1a2eac4ef0a2a145c2888e891d1e3a2c2d492408b1f4ce43c7458d8baa163c32c810d1cee0de473e810f0222462c0248ce50b1a1b6c33d8da88b1f175432c810d1cee01a40aa81db06f239f4024810f0222462c3ab87c90cc21dd407a8ce51d1e499c74585a91a0a0eec73f867b0db612a4218858f1d11499e73b80490cfa36a66d48e7ea31733948c58e8f09fe13ec7448e8b0cf25a028c5cce50b163a248c584f91d15462e33c858d0db51986014810f022217540868e7703b601a40aa83791cfa012432c875309de1e4c3308e8909f23a2c356863321125b4a330cce50cb651ca32cc01b0042060c06891c7019e142c74645d5821a39dc1bc8e7d003600840c18e910cb203448e380cf1d1a141c28485051d123a3c74585a928625b242ea46599d22043473b81db06f239f4024806902aa19648fc91f70afe3a2431c865dab7e121232cc10f021a140c2808e8f23163a221bcd69f06f1195e13e96888c93196433086da86f30444087802704e2339437a86490db5055617186571d22009c0aa83790c9e09c21bcc1552d863a0417483788caf055417596be8807124cb65432b8cae19720aace7d05da39fc1798e8502aa0f2c01480210036)) (q (ReplayFast.packedGroup 6 0xddc741458b85163a24283801f00a64964a8c8e7d2d9a060ca058e7f27a218ccb5e83018afe09662bb8e7503c23a3a00fc3011cea0a2c744805324b2315c6c881832d723a4412c8e8f09ea13ec7468e8b23da007c73c425985160962180c28b1d12162cb6c8e8e85170a2c1808e750af6188c747430186020a2a1c2c63900163a42145d2592a3239f417396cd05163a44280865a85170a2c0058e8c851711dc92c95191cfa0b9c62b8d912d9a060cb49828b092613cc74887230c660e1473f8073060a033c0278e750da21ca4036858e8da3077c3b58e84870b546473e8c571b22496417384f32d9a124c39186332d263a4423b828b0da23a1418587570ed639d4993807107091dae0f092ff1d1d1d5ea8c8e7d00d613cc62b8d910926496417396cd0e53011493046d1aa3239f410a806b09e6315c6c8849324b20b9cb66804524c213cc62b8d9109264964a8c8e7d05ce1b4412d879723b61cd4ac4800926751b460ef8e7506d25a32330c4bf09491976268853e8cb3124cb504657a56639e2324c16b02d1175617591f888074874210431d89e6123c965428b9d1239f41458e7b0c923a44b4996ca85170b9c02591c709de0a2c74885110a2e3a2c747806d0862100c8ec801b0306078473a8c571b2256543e087c323821cfc03085d502d60c72324c2e70a223a2c28b8e8f080601b48e384ef2d4a364401992530c47075c73c458d82e25a9a2c4c0d100bd0c761b4816885b31824318400ba30a3a0474182d9050239f414680ef1b2239ec73c850b0e0a0c74195800b1d110cae326915b0c6e19b4220862280171c1417396cd0036060c672832b0c6619b430483bb1cea05c48f1924300164a921ddc17d02d215d42c094fe8657084417396cd0036060c12e91db0e6a490c0b892b31cea0dec74281d506f10c76b6c8e8f01365a5a16cce832d8e46147408e83052e0a346c88e7b00660b9c73c96cd0a16006c2a185e70be63a3cb6c81d705b239d44b891e31c1e3a140358069036239fc184d4231ced0b6628585430a7e012400d818319ca013c0be816906120ddc2ba8e7f0c960c1416c430980d6006c0c1857b02d23a3c1b496d903ae482217fc4350c6d0b6606796471d26167c33642918862121213fc1d728590556208820a818b03c490b409b9cf236440b8809f015a02bc0628051013639f47408e8302aa3a14b5983692391055604f80ad00a2527c73e40c5818a060c0aa82ff24f9031600d8023004a01d474584f91d121934a3a409b803e05c404f80ad0036060c02880531cfa3a243f2897109f2005c1b48e851d160184482873b081e026c206877f280a39dc1dc96b50bce03120aace791b223a0400f84ef02aa39f432786ac82ab007c0b8809f015a02bc00d81830fca25c474183691d0a2414206840f08360ee40aa94051cee03142f396b525fe1dfc319935c818b02b43f785a7018a1f9a0aac01b19ca0f2404d8e8b09f23a242c185890db619bc386409b839a1c9a00fc309061639f44b88e848037060c010801b00520b6473a858d1d12007c73b809b09de140427f84f909e63a447478e8b1d1a16d425e84531cf2519c18482ff061639f47408e8518ae25c46c8409b803e39dc16c8e7502aa03d400d802103060a44747809b04fe3a443248517019e0c74746920b01de39e47408d9102e2146a18ec09b05223a3c13f8e910c920eec2c68e8905b239d40aa80f51cf2074c6d191cb2dca364213fc58d1d1209fc73e863905223a3c04d83bb05b239d40aa83790603074c73c409b84fe39f42c68e8905b239d40aa830101360cac748863904c23a1417e83031d0239fc18e90891d1a1e5c3e1943117a63a2c8aa8e868137033413f8e7d05223a3c2c68e8905b239d407a809b238e5b347468e810cc20bfc17c815b1d2239fc3b586390fed0cae13f8e7d05b239d40aa80f506160c147428e7f03be0dac93a430184fe39f41488e8f003e39dc16c8e7502aa03d42da8e8b00da0c041958e9106163a140ef925a8657007c73b82911d1e16d474585a704fe39f42c68e890c7250d2180c0cd05223a3c16c8e7501ea026c8e396cd1d1a3a04330815b0eca1f1c32b427f86560c0473f806b02aa0bec74096cd05b239d402383071d0a077c8fc91eb01ea39e48e587e72b8a09fc6c84657803e39dc2c68e890b4e16d44908e8a86570a44747801f1cee045408982d91cea055407a802719ca0eec32b8e910656192413883690e52077ca828e848caf19641418d910b1a195c744465985223a3c1dd82d91cea006c01081831d1a142473c80cf03a603bc6c8817105223a3c00f8e770b1a3a2416c8e7502aa03d48e5875100da12447458e870b6a45521ddc01b0042060c06891c7019e14247464291acf639e41dd8e810b1a3a2432c8e910c720b6473a81551d06197406d82908cbb07841bc46598c9239e41dd8e8105fe196416c8e7503c2055407a91cb02e25714148c2911b210eee1dd96ca8cb718e41bc43bbad9a0b6473a81e10b1a3a240aa83790c723a441dd864980d601b473f858f8cfa3a2a1ddc2d91cea05540f080f52db6472a1bcd36f2b82121200fc379003e3a4416c8e7500d216347448155003600840c182ff0cb20eec06796af01e2364473c8e8d02e213cc46d43bb803e3a4416c8e7503b201a42c68e89008e055427785110a161d5c7458e8d0f86) (q (ReplayFast.packedGroup 6 0x24860d381ad03d216e246dce7308e11ffe03b82bf10b51fe601381488fef04ec3ae47ed86be052a3f1c9910fc6048409389b08fc7281c08f8b2c8fb30f6c1f68be48f93141425e47b58cb213cca5e47a5a6d256523d0c04505ce47823cdc26523551dde0858e6884d30e8413483fb29cd1dce158964910e63c623b8c68f12d906a608381a887330e648d1476b8d0e0b7c288946c8ed31a346dc475780560ae418282548ea3185c1844729807603540da941103211c8e0bf91568da30eb4a7246a78d1e0ac416f46a5aa020d921cbc33d072e46aa351c69505c1196e01481468caf195c09081231485195e540811f165d19263248a7b023e2c9a324c121024628f2311caef15d2149456b45d5954a047c5a845d38e12108a2c7cfd11ed205bc727458d83d2101a2c5c3452a95161e38e84248a8b078cace44a78c1e182433644a38e362a647bf448581e245b2240c34302764ef223fc6930c610f5e34b958c870b112476c431f8d1e0ac43434309896a4c82180c78d01d61512145c4e509d609e6075878c84e713d40f187da84bf041cacc425981c217520c9c9b713920f941f689ca830706e492340b186d61fac3b4825e801313d406c84c30b5206443bb87750f921d1c2518009010102b6071932881371ab42888686803f01bcaa4401b895e00563469360800f13640494005acf63a0c00282e705263a02002c01b18ae096400380f301363a2c73c80b11d12005473a8d91003e39f400287350ec6476c9e886332d621f9a04dc0151cea315c27e84fb0135001673c801f1cfa005473a8c571b2205c412c800701e602b400d80b11d12034402d8193000a3a1c8ae86332dba4d7200fc273002a39d462b8d9102e2096474080ad000e034405c818324861cd439e87990f5609e473f87a5003e3a1213cc0ad003602c47448653227d096600d800701e2096474640ad80360da40568e7d04b2005473a800718ae364474680f11cf21f9474040ad86d202b400a8e75000e034462b8d912d1639ec73c8171290a490a12cc0b11d1213d4b5b40b1802a39d462b84f30a0213fc746809b9d22026c747401b803659ea00fc2132205006e05880151cea001c06880b918ae364400d8183051639ec10883010e6a1cec3cc91db0efe096c1b4801f04b23a048818e7f04f2103c73c81d30ece478c0d88069061109e662b8d9103060a2c73d8211000e034405c80b106021cd48ed825b06d2007c3cc82591d02440c73f825d002a39d413c93ef2962076473b4301851639ec62b8d910066005473a800701a25b6c02d428b851a3a0a13cc0151cea001c0688c571b2201ac03480a31cfe39dc73091c884b302c400a8e75000e034462b8d911cf2074c8e48e8306d2106412c806b00d25a6212cc0151cea001c73c81d301a2315c6c8804525b9064e62b8d91006a001c0688c571b22006c0c1865700b502c6b3d80151cea3a140ef800701a2315c3fc8d90803f315c6c896d5002b001c0688c571b22011400d8183002a03c47468e79003e1ee40c980b1256616347418e7d06f615fc7428e8903aa0bcc24987fe8327001cb478014831717a42e940b1802a11fcb62801f0f72001c00a8e7901e23a340688c571b22124c27989652b2a3a44745867d1cfe0bb43a881d7094d007e00a847f0e6a001c00a8e7901e23a340688c571b2215fc2bd8e891d1e124c27981d700c202c40b582f31d0609e47424015ad8a3a040c58e7d05ce064c39a87b923b6007c12c838504ba0054240425998ae03cc003401f83261cd4740818b1cfa0b9c62b8d9109263a341c2857b003e3a3a0c9ce81031639f425382e709fe188c058c00701a2315c6c8804506f20e1474684930161062e00d818328aa5a7c0b440b1a4c2000c32c401f89fe1ee400380d118ae36440228485001e188c3ed4007800e0a2c744825905165b12003c0071d1a007c1458e8924b2546473e82e718ae3644b6680b11d0e00d424a9253031601b431996ce816302c473f8073000e3a3400f828b1d12014c92c95191cfa0b9c62b8d912d9a01140c18435032647e40368e8b0a1a502c0678e85060a1a9c1458e8900da3a2c286915a832702c473f8073000e3a341458e8900a649640c18193091a502c0678e85060a1a9a0c9c79118ae364402292592d9a007ca8c8e7d05ce0a2c744850d1d1601b43a787710a263a3ca1687a3000e3a3428a8e910d5e0c7c20780cd016239fc0c183011d0a102c9cc836907720f2c12d8e7700220f5c0c94301a4b2546473e82e72d9a315c6c8804505163a242868e8b0a263a3ca1687a3000e3a3428a8e910d5e24c473c40b1800e3a3400f828b1d124964a8c8e7d05ce315c6c896cd008a060c0358215237a50dc8fc86330f421f6439c800b1d0e10d4a39848d1d22033435780b1054e1a9420783e125ae3a12005c035092a5a82003c00b05163a2418085871d1601b41458e890a0e007c02992592a3239f417396cd0306162c8de80070d45162e92c95191cfa0b9cb6685871d1601b462b8d91008a007c1458e890c66457474380350afe5b548f04007803e4964a8c8e7d05ce315c6c896cd008a006c0c1924923d2001c1b4836b23c2192473a458785163a249e886331d22162c742828b1d12007c92c96cd2a3239f417382611cea161c21e850718ae3644672917b0b1e4d743da8bce8b1f006c0c1816b02d2) (ReplayFast.packedGroup 6 0xb82682c68d1a09545611693deaa271c7421454b1a9620d92a86c14529624e2aa85cdf51ca217a47274e7b8b8e39eaa82c68f0d0553fe2489086a9cf05142b754d389e611f2a5bc5a709793e4e03680691f2552c636c856e925b175c49646a3811a1a8aa4fc1d7040d524e0b585a4a90b05142b786d906c5520e3b486d5274551d615b83d4a8db0ac49d383d30dae0d140f7927f2709515636d83cd2bc9511e1d8864aa87b09dcb194bb78d021a1c18295e497532edc5d48525175d2ede2908529176d4a0e94181b7036a3cfa941c00503663b2a909c76d2506484aa1bc7070851493664e85c719553b4615e8ed094832904007924c9d67019c0368eb28b17162c1e78406a86302f49388408a85b45142b7541188b6133a98bd2f7262d3fee36d8f998ab61564016453589ee1abc29a4f8f863e14449c24e758c124b72176ca2d17aa306c73a8cc4842b085417682a49f0f4284aab934a83b71a3c30b82af0d0507660ed81d903a6077c7fd41db9f0e07440ed8f989f0f3e3c7c3540bacc6391aa02c2b125114ffe0b78da290db01cc436528780d24a1a9fec1e7079259d28f0c0dd008a0bac28091e094b7034c4524a49816e032c2a149ad949226b452d404d809a57e29f7c233241d468ea9191a308094f666f48aec9367195c4c9812713654dbe202913511214d7606084b90b7a16fc98686d50d114d460f58168a69700c406d817300b54cee03582e523f14ce60788542a4d324049349594a6571b642a7855125be4e2a994c78d09d14b76125847ea5af0abc30b9558a5ab12d400a52cb8c2e08aa959c66b19214a9622c88fea54712342c8527d82c60e849d8527b96ae2eca93bd4f9005a185c4bb526381b2498a93ac5110979265e4cb9683150a047c599526782ca045a932c6ab26c1294e529877c949702fca7c8a4aa3bb18bc9544a49935a2922535c23d00591ea6070831b0f52082a529d1eb258126b652989ad14d5292e37c91dd2cfd26b61f68a4a8c93192450081271359498e26184f114a94986323915a82434984b048121023e2cc2930ca0b132a049c4da46bd87c21c5435e95328bab1754516525b81b6112a92cc3db25cd294e1f083db14a5494e0ff95169b5f047c6d79568a4a30cd495152479ec241940b68fc8a48319fc36d523bab8e15ba91ccb25023e29e290bc2f305de42d26ddca1f13c207fc4c94a6f996636ec5524a5d930e29741018a6e86eb0dd4202520d8366545a5adc57b26aa4e3255dcabb16b5482e1f09580a413044c0d651f587da467276ac1d11da947a60e9923aa3cf1b84b3751d9896259423b3c1d30ecd47260359262a38f13dc93b490189f224028e1c4c12d8146f60788238a35713ccb73518b82fe018a8c2c0f12ae545761d69652a283034cae95107805e57ba881c50527b142860d99592a11300948e14fd580ce572a0d7c1e5035d3dfe07596169e3f01348d0408f891e023a78cc50f2a6d3b662a995509c5710f4715497d8df225f221fc435087e15ba497c92f1c31209e34086870a2a209a76ac0d52cb93a4ea3b859727a93a468f587912d464d2a03fc2bf00fd1976282865c9ce30f2c05b80b92a3e39c40838b929d1f079ca054e8d883a1c32250c1e30e1e12823dec7bd223d3a2e188869b0d653a26186943c9d0f1164742c5610d7e186a741c70520d93a061c58e4107a139fe0c485ac9cfb1a549bf4e7b8a9250fc2d68e7982324ffa73bc16b18b139d60fd95169cd309b476a4e618a3217ea707c6df296d1f7eabd87df2281380e09381ba9b7359947234da9a0e23f540b88e529b47019c02280d327f908e62858542846f084402482c30072019c3c782390e861cc439287952c8208da6cfc5e32a25365e34386811b230c143564d058e3a512a672c6990d6131662b688da98af01ac9064c25856e08aa5e9c59515912f3e8248faf02e23872597c299165b0c1c1384b2783ce102a54cc6ff0e19290e2ff8f2293ab0fd41a293a885b31a2c16c499187da2ae23dbd497156916162a993a2878b00ec22f87b7010109be2fe86b91e3e1a0a028c3c50e0e1b8438586e304de264418581ef039201440e6810700e2145c2c289d508a64c24274921d029603c41ce842893ab1b7c370870b0dc6519c2cd88db09d916161e287070e1609bc4c88051039a0c2c0e485170b0a114c984921d0736192a2c2c6e10e161b8c08381ef0616145c2eb840707964c244d884bc878b09bc4c8830b03de07241e2840d07924bfc37a8584936f3094618845718b1192e1968428878b072402881cd020e0fd4a8f85d70b6a16cc13789910232061c03883d90d2e4bfc9a8864d0c9654541988347136e052c2ce802d088e11244ea829b14860f145d894431795290e2b38c8c93ab0c2497d8474936f15b4883426f921219a497f4051861607bc0e489050812067c0cd81cd0fde09bc2c980512926052a028c30b03de102413789050df2013c1a2805107420e32137d2ff132224140f7830b08121be41a2826f0e1616169a88d9e84df0c2c0f781c90812067c3f789050a2e07341e5819b068a01c430789770d0e26dca3384ed278e09bc115858507421fb24e5c4f31b4527260e982068b0b1be41a2838d2a8a16140a586e30c9526dea8e84bd2a8226c62cd8e729323511c98643018c120c2434882d9122a0b3c18049718e36520a4b2c0532a19)))) (q (q (ReplayFast.packedGroup 6 0x54229ac0e50a6901fe069807e801b0294006418b89ea062a104c0e30411272e06d89ca848f53bcb36824680a7079c02954518e3657ea759c0691d65364e2a794508ed71dac34144a3873e128a298c4f10a6134860178d208f4303743d0432b8a2a0caa07fc0ff1b2557ce03796169e6b115479a47b589261ed23ffc30d0ffd0036051800c84c30384b5640ad83ae02b20c5c1d70315077617982608013077400451b78d1e59128a8c06f2be5229617a88a48413075c10448b38d1e22ca548d1392c11298e89c91b68c034544b75444d889a180430d498f94c6263c1018a90ae0f148c8a154efacda53ba7d5c9b91f555bfe37a86d72dfe5402061c0c304b95c1622c845713ed2ed622c845717695c0ea3385faae0349c419f9523027e59daa18c0bf28615bfe2448662a89b51342a9945cadfb0cf437b839504da0e343718165284e4b7ab7dc6e312ca5172b7cc08903995b6693896d8adef5a9c96f836684cf0eb4a8096f68457099c11556bb816e5aeab7bd5b1004e5242123c1452a1a091c2b756f58bae367a115c2ad04555bce08c93c2ade30c9cb4556ef83ce49fa888c197056a033a7b0d021221a391c88890651ec22d762d48f86923f03fc48f41a383462d742de86d92a692d760d185be95632ac45ae56c78daa5b1c9c956edadd608fcb734d9f9b3e154c6ea903eadd754041b056e9809e0d92b73c04f137f54041b14983930626fa250c50309415b967bf82e0adc711542b34247848e4512b6ec46900591b4612686d0ad7311a41a096a6acef1b84b3b56758a9616e42df96b90bc659d2b6dc40d084d5b661d686e3067e45e4a91823f026e1d747f356d7a2fa3862b6ad4db02915b4e7cc85b8ad9f093460c56cd8d26457ab65c241005954663499518ad93182c30696a6ad33119cb4c56c7827a15bab62c6df0c1253a257fcaff07c22c220afc39d07fa057c1c34a1d94ca07ec0ff8a1ca57f079c95f56c381220b72b60d33709cd268e4c789fb00fa268ab5fd43905b55af62a58590ad77066448b4d9f8aa6367aac8d5910d091d7e2a6875ead731b842a686daad6f1b848a294f4ad6b0ffc20080cead67047c0fd8f36ad633f440b88e4ead5f4c042724e43868a0fd47218f54ad5353e4ab08146ad4f04fc01656a587ea10922ecc5d9097216e2b51c13d00595a8609e8016ad3f0fd41cd8f5084e70ba41395699a9f24c5a915c31524555a5e7af8ad0a30f0e9ca91833f230e08fc371860f1fcf1ddc7f356958aaa5172615c1070291307e6158c1ead2712ec18f568f87621692b46d311236d5a2e1d89512ad1307ec4294f6b82da3daab41c60f23cd50be19f942ead030fb4a0e532bacda4caa709ce1316ea31445d89683187246761f6919d0b865a04973568397620fb4374859320763102b40c1870ec159fe19395b71c0157be38e8426aa5f0e9c03d4e139c2631445ba8bb107da1ba490c927b830e54bc38a4e1398a230cc5ba8bb118721ba419d83ed0a921b142fe8713077a1a5c14d86830d1a57ba5b0c60f28112d5e35486ab019d1f665ab87d916c12e760198e128fb32d5c3ec8b9c96af49ec1ed8b5716ed59ee7af8aceacef152ca2e4117822e00b2b37c3210652033aab6c1972ad9598eb319665acca130c2608eeeaccb44542638ef2acc73bd489284c5222d3fce3078ff29d133a246ca526da4da11bab2ec1eb0b21594e0768062aca354840e3564fa8ee0732accc1e72b3217ec27081c8a85b079c0e34c21984230da93cc32d24f1005e00b942c90db005c4364ffb802e3fea7ccc0171f314c5e00b9316a4ef005c93b51a1802e4682995c017265529ae00b8a6aa6bb005c9ae4a4b802e292a9b7c01726dd209e00b88269d1f005c74746a5802e1a923bbc0170eed1d7600b875ca8bb005ca2e47f7802e1fda00fc017003d47b600b91ecac9b005cb5440c5802e0312b20c0172cfd585e00b964eac13005cb2654f5802e53d29c9c017272557e600b96769c4b005c7125279802e49e2af9c0172be546de00b91b6aadb005cab655b1802e56c2aa4c0172a91057600b815c9db3005c76c5511802e54429e3c017278d54c600b9530aa77005ca9d5151802e4542988c0172621540600b9500a9df005ca775467802e519aa7cc01729f1453e00b914ea5bf005c96f5135802e44d289dc01722754b8600b92e0a61b005c986530f802e4c3a8a9c01722a5033e00b80ce805b005c0165145802e4512af7d4690ac1578633489eeaba7116c4f355cb9d7a04649f255c5a52a4e12ae0cc4d17c656fea0c8ad2a6270c5498955a5a68a16f2accd5d10bf5564e34a896cab1339e4ac0557b8d2a023416f52b9821e4842615d2b9185555be2ce89ec920b1b5c1a289050d0540161589005063d5566074832eaaaf0eb48bc52ffa5fe0f2cada528d8a2e4a3297fc68d096a0c24342860f25fd55469d195f10daa12d418495e10b7951a66199469188d3d6e00b8f992b4a00b2445c88b1eb619dc444554ba52a1b6aaa0c34d067e051aa81c1ff13d54a5600b9294a923005ca4853a188b62f72486c08728090f5e14d83d692130c3447ec3b1084123e614d82c683571a3c3864151802e22249d082ad1f31014e1e581aa809f540c00bc9090b32005c48481510b8623f4029804f0de216442a988f90b8e2432869c49121a5296e17a8a5aaa6f10b422f5519849e) (q (ReplayFast.packedGroup 6 0x1e41d3833f075605040c28421039a05842bd81c7081a5404a7d80b926ae12c404943ab937e0e5c1d585a48847108c2d249bf872e0e9cb988079290a259419f859506825c8ca7586d70da650f433686ab28350e5e144839692e3502c7e4458f983e163c4f448ab936e22ac22b84590a52163c4fb4397874e01e41b0973129d653948bc96eb0b4a0d04a9486d70cd20c941cb8487087a3c82455c45708b231521cbc3a700f20d8436994eb29ca45e41b385a50db225c4962859103de22aa03cc0790e3a0e9c214828900f20e9ca8983a700f20e5c192871d1a0a5ce4ae885df0bf50e5e1d3858700f301e438d83970dc64aea455d1530755184625992fa8ba720fc6d8426780de01d405980c1115501e613380792d9e19b214fc68d238a4a52133c079072e569cacf822d2dfa01bc03a80b30182150c27384490c4225a203cc079165a0e5c3088267074e12244df826700f20e9c135c6e302b20d7411f86471e790566329829880f30e5c0ac82671c4601e413585d280f301bc03a927100f2139c14f92a88ba74f441928327201a174c12692a909ce29243f445d3a7a20e9c1b085d312ca5b02135c3a71fbe099c244950084cf05640c6826b072e1694133912b0ba70e9c869866c84d705641cb83a704d608fc2e983630dae54048c3824926a31d5c533c4b32641174e371835d26a109ae33391871c261bd41d3836706c21b6436b83430682169413396f723b2458413583272a525c9c3de426b8532108413585d28c2349c49f1807882b318441cb854b0b2e0e9c371818d2e3215f40ac813f28ba299c8d0835d26795176244945ca7c71a548e24611872e18448958a6794ce19b2308c397074e0634b8c854b28ba184425984468ba707bc2064397874e174cacf833d0df20e5c2ce859522de521a1cbc5d3074e5b3c336833d04da0e5c7ba968322dd454e9f189708ba7454c2e982890755454e1d385d30b2a1674b844dd1a58616422e9cdd10ba60c9c192818d074e1b8c144866d22f20d848a986d306860d04af29728adef05e42c84dd18ba60e9c6e8818d051209f419596ff06c1517630891e706860d04b7b4dd1a8ba461c29d83a70cce11d46e8545d8ba60a241d391870a760d9c2b686671ba1174e2e98b2d965a44ae126866c965b0e9c1b0829906822cb22e9c18d0ba614ec1d3918722560d8c48184751c26540424487bca2570634371912b06ba08fc9a8c77728ba04dc2d2512b8dea0e9c1b082990db209ac32984210b4a05e42c881ef2e71174e1d3912b120619b41b3818d047e54bc13b836306861b5c36995230a96165c3718dc1278e59d49a885d3176d4d46a80834326a25cea895c3a722560d041ae82992e7e2cb65968420ae7f44ac19f83a7031a540429d86670912384c2b687bca25704fc0c691af2cee19b27ddc6f50eba198a794c6e302760d6c9c986da801303e40044e578c8e27926dfcdbf1cae124424a91309b7f44b472a84932255117622e89609b63183c79e445d9b7e36c40b6845c9e2f3ac444384911d8a001478b81b51e513cf670d969500593cee9e8947311e53c56a358d969d473a8c7dd82bf1f8904be07b812f1c3136fe0b78f151e2d117622e8dbe9e2f3cec2488f3c9e2b05cc0b88f1509223c5ab9ec02908e15cee36996ff09121fbcb5e5739ab3e45e4206559983de5662b8bd66d028a5c5ab9bcc4d184e1494620573593e2279c29289eaae671b642a796a706c9395e72b848f1cb5506ea0d923d0d0d5c8e03a84372e2527f6327829893f327f450f852313f1373e22386710cc52cbeb918e1c92c3373c5978960ae6349c403c4dd18f7a384a4b0c9611ba15c4ea80971293fb148429489fcae5f01d42598266ae5711d423884370d1a095401486150d0e0c14b95572d8d1e3802b95c2b90292548ab92c9f113de27d434c972488471c6c3348422ae530b649e392faae4f11d49e39320ae4b27344de960113e95c8e860849321895c8604d8682ae3f0c1415c571dae1e459404d861522ed5c3e341868500ea4a521d5c3ab279b1c6c21450ef88ea1ef286bd70f20d9434687890ef092238da710d0d11c41434e34884672799388e28393389c43389c710848f1c454346869849509264342869d0d321ad5c6e018802f000952fe06d820a965f12542488fe488472cbc21152b58e3a192a3dec7bd297e4ad472757198ada5c5e23289beae2b084411b96208c231b5c30886132e275a9c1b157118a4231aaa5fd4bf091e3922b87c49520cd45be8b78362ae1b596cb85c02902915c269858366ad9353e44bb47eb88221fac7d64733acd611acb634433809610cc399520da416483491256ad8d2e413209cd66b07524eac09c9392ad470fb46f45645845a0ea28e8c52521ba4fdc45b86b72b7a0bac0eb91d08d4b01cc03782de849f093c34a83650d4a1b5c8f746a5849e0a7c35253a188ae4e8296ed39325b9555e1269556ac2f02cc05f832eac130a7c9de953d2a0157ee1ea89b9035156de30391e6aaf307ec4ee54efa90a59b42348600a9cf061c1e14e899b2a4f1c5954a099d121a8a4d9c42d0f69195e4d9865714112bfe57f8b4498c714a46314f0ba656539a23fc693049611fcabc91b10c165a8a123c24d048d2a5616d82e1227e56da533d3ab2cd65b241d449dd94ce080c54a498f931e3c2c4ee8c04a30f49c48c34151a8ae) (ReplayFast.packedGroup 6 0x1d4b768437290a14442d286690d5a032425d92148ac71b4c00c80752dda10dca428443005200ac33c859102d2032433885a50cd2269a09bc6150ac6159ca1f8547088e12ec61040198032167409b49a18de2523a451cc2f186230d45ee949716d904de00c81372aae19b400c96d9026f00642ce80190b3604da41ac8351146321a09bc13711971a3c02688c98e3e512a40bcbbf173e0f841f28b58826f00642cd81368f3b1f6455d879d156104de09b859d003104de00c8817026e08b411f824d1c262684465853b08ea2322465c5fd0c2a18744b495b091930134a71840500321b8c4658137009a538c202801906ba0a3c46449a1847e5cbc34688d90c2a4714ad848d98d1a4c84b8f868091970d8c4f2817f1b7d23266df857f0309228e22a845918cd20d622b845918b504de00c836706c20d0436b86d30db204dc37188a3106922ae6329736906b006440b83610db21b4c36b804d29c61014709883506ce05fc1b08341009a11d429d8dbf0cda12240ac96172b61228e16c868b278e2eda41ac6e32e5e1a345db4823a42a50f240bc5970031203e0fe81fb1815202e2e085e52306033473845c1819202dc738426b944207fc4f14019803217041479708803300642cc826b067e45e4126823f24e21b8c6d8866c9003111c3ae866c8ebf2f8c5ba83e518a109ae00c826b0042013420288170ebd09ae2e0826b04925c22135c0190b3209ac1b1834306ce08fc01686d70db209342e08019009a1b8c709880b2e562002405c3630da61b642028f130326202c9048757012e3c9c4ca480b8bae4d2421e8590900354842bf8169088e02dc3c689ad213e134cae8426b84d6166400c479d8bfe186c6cd8459176a2de41ed8be684d71704135824d2e1109ae2e0970d1c261e7400c86e30d1a427c3de84ed09ca403413593d08f3b1704709879d009a384c08c840529c636e450596e313fd1e7602684050afe4b0ca7195d11b7d17062c9801880f312448344019809a01e405992712862018c3af80190b82030405e85e50f3a36e47e988a31196232446c479d9016208c41a880f2d0220723afc5c100de01c478981931e4e20022c7d50313ad052614196fe80f301e4124807b261601e4347804d21fa512a03cc75f0b1e1d5c1b1807922de093411f972b009a1b8c0a4810b020e56d4014868d0b4a1bc46d889a3080a1e742c891612306018c3de87d91b725c923abc33f2a021d5c4fb458f8ebe093429d804d1342025c03c823f2e5608b437186f114ba163ca80802d06c636c42ab810729b617f44d1840511561f644f39021082a315477649e797be2f6c9d0861e934722440659535254522ae1268097045a0a3c29d87bd0aee4f442de861d2cc629da3cec48d28e64f4406695908b1f0934014814911560a3c29d8f130b1e5cd44ce89ed13ce1e744c348ab809a00a40a491a32a46025c126823f2e560a3c29d8f13032627e48968efb1156268a52ed52122de369c2bd857f0dae0cfc1ae950102d22664aa380b70976018c4d687d91e4e29b452e907898ab06d452e49a180f216924c9d0d71be9261601489a080f301343af823f2e2618548a2824d0dc601e419f97011f9106b606480b7065d01e6b898029045a3f7c1b18d930da6025c78b81ad00f23c4c03180b9016e02ec15c8c54835b185425d967480f3064c20281ad00f23c9c4c28987132627e48a14f17ae26364c04b853b005205a4a909323016e018c2bf84050b2a384c4d693c71ec226b42248621157526b62028f17135a36fa7efd7130c2a4514371835d1b623f2636d86f10cd93c8650e89de8ebf1d7cb844e71865e5852682c64f0d051d7e1b083670ebe5ae416c4b2d82d21794b5e475f86c20d9c084917906825a9c3af8b2d017202dc05d82b902d231562f286d70da65af421e84891e412cb61b3806306c20d04b53804d165a122460fc5950cd92cb68bc83670dc616542b68e130e3e1c34346853b0f791d7e25d875e93ef1b5c5339500937f4764a96802c934f0ae4b90499b994a266c64749a1897657324cdd56b154d266636986d903de59724b9d65f262d240e30a970f22ee1ab2258c50f0d09108e30a8688874f12e49ac4397832e0fe43f9418d8a4a32d203cc999133626844cf9681134d01361d38079009a0a3cacf404d809a01e40c6828f29c906360c696ed005201e4a3b8063017202dc196842908421c2420681c9230e067c73892952e4101361cb80790dc606348d7824d12061b4c36b8341009a05fcb6a806308d20cb491e8630872f108c371818d049225cca9786d30dae12c41cb442380f20a3c371836706c21b4c36b8423096316742ca96d488475cc41cbc36100f20d9c8bc8283052a19b4b7f84210616103405b918a80f30e9c03c839728920cf437196ed0c2a4bda1cbc079072e0e9c2c3871d0dc6457cacc8079074e0e5ca89858705fa166ca2496ed256a108c0148555019e46bc0b485dd090e530a211c079074e0e5ca89858705fa166c2c994492dda4ad40148555019e05a42ee84872aea1644a3391ed0d9e11d4aa34397831a0e5c03c915d08460e5a121d6eb04865b9a211c079074e5bb41248327005653ac2114397872e19ac1cb890300f20e9c1cb94ef028216921cbc079074e0e5c1b1813b06c25cc437183ab0de24b842aa86150db50eae371866d2d2a5bb21cbc3972e62))) (q (ReplayFast.packedGroup 6 0x30ea7188351caa429486590fb12d6084417380c28687006404a819304920d6c37192710fee08ac7f3426b81e24cfc937832e832709ac04a8019075a0ebc026828d0502064c1b294450eae29720c9d3bb080a177c1a18dbf0326071ca90845c86870d94a22864d2dfd09ae1a18095027600641ad835f007a1b8c140826b289a17e495d8360868700641ad835f009a0ebc371828104d6384c2028e5729c636fa135c60f0dc649c46128fe6812b02542c9803c812b013400c83af051a0eac9dd8e13080a0a04149803d075a1b8ca71836504d6427c346868f08ea20d4ae880951ede432c72a90fb214a4d3c77b8ec51a4109ae0268019075e0eb401e828d05020eac1b286d72776384ca7184050686398c6df869708ea4f2ca71866f06ea09aa337ca27190e3274ab58a9e8687006414683ab06ca19342448343068251c4016437586ea266a1d5c019050200f402683af075a164c1ad86e32e1a19bc2028e1329c6395c6df85f9213e538c37a835b0dc6183c95d868f0db6398c2a98697075519be1ad92710ff21b8c6d843ab906a19bca9383758e263a1c3748b8084d728bc8e689c6807b00641d7803d0cd904be1358994807b006414b8019075e01344d08019075e0eb42d2803d00320ebc465403d80320a3429d8281009a0ebc1d6880b028a4cac9dd8e13102e05149dd938b06ea071c0a286e30e3e4e2c38686d70da65944a8684492cda23041a896fb0aba18cc33196bd075619c435485c303d22cb42d38971007a32ec7df8cab02da36f201ec621114600f40b681d3025d228e20a85ed1815205e0a293bb29c5202e40588c91182205c97495e7012e5ccc2248e13080a183c37a968306b6538c451866308ee125c63289f9154a28fc60d48a38d2e19c44908f27154a31943584817a9620d6cb41480b867e5a0a400c9e92ba627b21b1c61706c51e7630788131a091b4655d8459102d19be6338cbb15d65c1c60843ab9ee23dcc2498db686cf3c342754363a52a19bc039970e8293515c7cc85ba80f71b440e640799bea01e48334019803245e40a4807b049a1664336401980f6166400c4361aba2101c9b5401980322a5400c836706c20d8c09d8025049a0eaa2faca2b0d3228ba1b3c01902921b5cb2f86d30db201ec1b3879d29ca006403d86d90da60d9c2cc81490dae597cb7683430dc619b416c868b21a610d43868f150bea3b323cec35d04921d7e1a181cd0eae071c368c093016e101a2efc75f2b81052600c86e3029249c419f95232dda04ecb4a4149803205241b1813b06c208fc333807b0b320eac012879c86cf55949a485d72dda10f42cd8d9e829301ec2cd85df00320524a3896ec8293177c03d85990cce164c36b86d90dea00942448149287a0d9c12a85991c2611d43de85f32ba237422efc6670dea01ec00c864d0c9e202c2ef859b2de9177e2cd80250b320d0c36c86f50b261b8c36888a30b2217d42ef944b080e072427184db1001228e1a186d90dc654840b481c901920234af289f690170d04b76879d80de54ea368c4750b32384c36b86d90dea373c84f870d0bea1644a9081c928ee1ef20a0c19f0ab212ec2df407b80f6006419f92712dda18543718563028117060668eea8ac7155471a414180f645e41269271067e006411f96ed0c2a19b43718f3c80f7006403d8a94826f55740e6407b80f6050412a407b8032050403d8563088200a4012802b0d02108c34782b90172032404995390aee3d6a03dc0290056050400c861500f623cc34084230d1e0ae405c80c9012654e42ac84470da2050430a807b0d021a3c211881311e619b401480251f7501ee4f3853b0cd210dc5588019290a12ec221804d0052101437e880b0b8201ec08c879d1b7e04dc451480b80320a3ca728063016e460c81f45c193ce167437189e70dfa111433480190976110c02685c106ba071cb2889ac8b8300a401585c1101640fa4f3c019086e2ac40a0866d086e1854a4286670dea50f4a7285a4828300640a0856313ce5124b76843514ed279e00c89e7152b5124b7649e7828200ac4838019152a11042b185150dc6122448191651b2e1a3c2ce86f10126018c99e89e705312a560a08435152a2ac612682d8952b05044d1c64d0cd9158e03a843d2dd905062b181410032268c3358a772e2e11c40158029087623641248e89237a1a8a53bc68d2ace4d4cb768a6d8c2a4d424d1c04d02822686371871f2575158e0a0801900ea12ccb7641418ac619ac0a086d18b2a11d20a0c5630cd205043688018920702e405d86ac8da31b8c368836106c608fc09d866f2cbe2684b76466fa52a19ec33780bf12051b4636c86d714ed158e00c856329ca1b4453689a294ef111cb2f96ec94db165c23a49e786ba07322b1c01928925bb42b180190b4a091c33649719fb250d47eb4563809a00a40a080190b4a1bd429d8247028a53ac9958e13038e59442c8851703d22cb42d38633080a0a3ca71897113f253648994141803201d428896ed0052158c0a089e70cd21ab406484bb080e071a4f3c04d0032158c9ee86d30282457436880752dda10dc22184051c26538c4f38dbf14bb4f5c0e649e7aaba05ec0e289ad88a616424d1c53b1c260a3c3de45638ac6092428889a322ca1a3c54a49a38cd2232c2b1c6e30cf2006403a96ed0ac610dca4285a5086e26822b1c5630032) (q (ReplayFast.packedGroup 6 0x1092806c34704ca45d4a1c92ca888f183c24484b3088d3f9e34683412b6a06741b1444788ca111a7efc4b326a53f5e1a2937c94b737dc761904b20e6296c83d48ab915632ccb888c4c9fa708f496b4fc98d1a4e8c25a824c9ef314a46724f758aa617627b9c26d1ee91e6e1a3879a93370d144cd4f71ac0a0cba7b7d61b2a6d3d9e1578b669ec3155c9334f5b80e601bc16e4f3d804a11c4ab34f3394ce119425982cf09d5151617985449e535594b2580ce9e4f1b6498b4e07833a381a78bcc251e1b1a3423284b309c93c2e23895629df70abcabd4ef798b20732776c68d09d21a04990808910d93bae0cd83d494db05045364ecd8daa4a540ce95b4849b09343404ec5896600b2748c19b2e1d39c6a0282890d4d366e6cf86d51b35090e346956726a612cc1214b679baa2d9a731c08d2a993956799861c9c771a3406684af1b9e5642712c19b1c0f04d40e34dd1839a072409a951e9b9f1a34257850b09c908e6481823886831a341a045319ec63d647b48f671eda373c35785309b9f039406e8e4e9b73038c9474a7d94fa50126dbc25528120adc0164da78dae425c30b86152a91367e25a94b29b3712d43b495f1033e068c9464d21a9724c42682c3b108513196ac49224984b3094aa44c63a4660e3c0e34c55866208b45df4c2b85623eaa612c2b714c52d6e25a831f200a1b545ad4c2185624df47c793f32621306615894a10d563eaa309c34b0c25159622d8564977f4df47bc80c6976b183ca7a4b71acf62dc25cfd1912e5928162ff86990c7d27ee4fd8a0508aa27b2400d7051001158e36e85628c27185c612422b8c2608aa596c36b1659299e30a8a66822f364c08b4b7980324b4a250c2f709412db607191668a6310bc298422b869608aa50ec40f143924161e3890496cf515c7ad4b5ba5fe55425acc0bb26b919260d88648965b0bcc7484b1580e244d2394c1d10e512aee07495f295631a3c06386a71c0e01bc53e93111f1e1b5c94a819b274d2a5637094ba919302e44644a7d856240141e995770a2255b253bc68f05624e144dc8b572e41297624e9376947f1a64a2d49f988b6115c61a472f85d61cba40dc81b0a9a53d24fbd3c72da527a6a2d925d13cf1a5cac149a1ac8e0b6430484692d91266e1328c24925b1be45ad892c92e303348d6496b868a49f2497c09314f9248679e802d0db212242c848d98d161b7c8af48cb805a15b4a8748c9816e5b6a219c4ff0865230607682e09177148c8b98b14914712d43b4831f1b2e145c06595a48ed70ac43b547e18fc24c723d4c2e908221ea241dc6f51c4920d625a87691b2e240c40bc50b2651202e24e880a901f05f42c8480b8d2e23ca3fccc5b00fa2b6a3fbc1e1125d1ede34785d2842b46ec90082148ebf0a6c24e92fa8eaf32ac54f81ff18210e5603e8c60847f03c429e401980320e5419e823f04da1bd41c4804d286208fc19e86e3072a09b47ba942702ca524203dc07b038d19bea3384e88cb30ac4afd45f98166018a2fac52318c5177e2fa8a2c890320d4a34445d96ce32fa1d7c6d50c2a11bc2b743ad8a9648ea1d5c83b29490dd634186850c2a12f21b0c9f92e6909260198658847f0d8400c824906ea08fc19e804d0dc61be44b9838d071218540b2943125bd0dd613b836086cb4a549a8802c86c3306400c435b84a6093e2ff863e849b145c6cb4249872a0062085c80f0216080c54b42478aa658da085c9e3101e29a204acbe318a2214c5ba403da11e1254a7f4019807a09340268019075e0eb45588293021610141248a2d18362e6466294e317aa0ceca8b81fb154a091c1278aef012a0d0e14d94dc849f093c14d88bb27aa4bea127c33b29b90926026810b00320a4c1d794e304922f6460e8b9b06765064578809505360ef2124c04d00320ebc08594e3007a199c558824d05260eb41ad8249048e15b4b04834284930d6ca7186090d16030cb23824f06ca546424086a327aa11b44798d9708721a5c065851702d209241b08f2886cb50649ec424f86b6538c30486e3068654649ea88f30d2e240c048824f2daa0d86372871286875064576836114710d0684d84b51b2d0926a6193bc821700f45588449009a00641d783ad021628b460d8b99198a5a24552942f048e328c45f8c8c821700f4558824d27760134304833f06821124b238019075e0eb4124810b278e00b42348439191e5c2ca5995248217112409f810b020e463464795b52a49092600c83af007a199c12483650686413400c83af007a199c12483650f6e2bb21a1c69906850d960268019075e0eb401e866715620934304833f0682591c3458c170dce1a641b2942f048e300c71d8bf686cb4eec19f871307b20f4408396dd18550d86a4b89c7156a07ec106435b982e2dacb518ba686872e54a378aec84930cfc02682490562031c1908faa8683309415b82631f55064e03e82c6807b00641d7803d0cd904ee2b6970c81874f449678680812b1a3cb21403d80320a5c01e80950276092400c80c305261a8c2c984748277030c01e809500320a3409d93bb06ca164c23a83410dae511446c84b50ebd04ee371835b028a04ec23880252d29030e0268019075e064c12483432776384c202809505763c2c319835105260a0435180c28687025402680190326092415d8f0b0c660ebc1a8829305021a8c1a184051c26) (ReplayFast.packedGroup 6 0x41421b5c04500c21cec39c877f040a412c8288ff52322414a01ec03d0aee0ebc1b58fd11f5e3f3406f82f32c610dae1b590c12092272c86243afa13a00cc1d7436b86d62dd201ec0550aee00f4710896124b636fa1a0c295081e06c41d880750a1e49e40e781ef03d207b42c381c9220609f40b58341090637342988dd91bc637748df8b2d0ef914c652991bf1bee291c6f744839c4e396c6e98a471bd50d061d880750a1e49e40f6840f03de07a42c381c9220609f40b58e4f03620a247058e051b8e376c6dc8dec81870d04b2380970736030a1a0c66b0d161824b2386df012e2b4424186f92d8a14c44d096cb0aaa0d045db4531890619ac04b82411341120e345860907362b44134879b0cce269a1a0cad12c8e0d9433393d1278e0e6c04b866b0cce268429d828f0f7a0d0462043fda60a120c88d8639217d0ebe88591091366443a04bcbaf07fa0ebc2cc85f9065a49e4298866d075e00642fc839b064e025a2fcc39b2a2514c637c860f04da41e21d7c59b00320084a249647028e20e4b348ad1175e5124b2380190b3600840a3883900460fec1cd8251107a1a3442a807500e61a2401081472c8e030405980250bf211bc29f83af101214c242ac0c107361ab42fc89fc907b030403a80732612564241cc06f00e20e6c00c832708a2215441e883904664f7c430866910ad249eb31892697c3031428b85fa975f0e6c2c34ad187ea0e6c568842096e723cc33647a5a1e21e948794b1ba1f62aba568c27d2199298ea0f8a2e93e31a449c991ef2a91184630486df16b60ac49c2831f0c22298c89a963b274e30844dc8c19228e2ed24dbcc4d0b3a27c44db804d16362b445d784a325a62dca568c59d13e2013458d92cf244926de2cc8c3f0b3a27c45f08203082a19ac6228c4f136e2dcc1f28be1009a2c6cb4b8c4f136e2dcc1f292ca936f0f644db8baf0b2a30c456889f100324f2458d4ad1868a0e949d449b78cd6311462783e117c2013458d859d13e216546188123215e159c5689593136d1dae349860910e60ac416c876b061246da967c123259d4b4e99292cf8b2a30c2965c3d928a22f8248ec91d1895469e08f81fd234d4ad61d18f50a5475064947d3eb05894a36522920f14b117de2fb9542a50b31445f183e117613cc61588f30a507556c5815277848a00b240cc0f7103126464c88ab4a4e31b6c8ba8113278d49be025806d09f247e2933c2e729a1497607082c30f2a07ec18d44ed8e1213b2604d32d0295299661e820317bd28760b58a65143a07f460349dd93ba07f4abc8c08a4971b845da4eed9c9a39442d48de09657086c00c8250914712d4a1d8b2a8347068c6cd48358d1a228c41a4d9fa74e1b5c18f43438d820d0c13741a38d1a12d46cf95f103461b2c36a85f71dd948be119922ea47708cc98f522f80322be216bd3d705ae17da8b5c4c722d60c7290ac4932215035e06b933aa41313c4260924aa4070f241a751b587925002838d06d0422006417f907105ea46d4319865104ba476c39a857f240546d62be906d01be08b400c804500aa15dc9e8906f20d613d403692090afe3e5c90181e123694826129829905ea41c428a9164a407037c02a8d290016490c833816b1e2631642b686252b6526ee3b187b909fe26ec70b4c29806a0174ab880db20a127e662489f918513bc622284bc9ddf02e498d4dff9e7e37fc0b78fa09b3b3bc46ce84911ddd48066f09029092640928e2cbe314e627ccb598b1ca35f01140258e4aa35b140c2809120a1370b9c84d51a38cb65aa28c8c0692c3d461e28586aca2f31a2c8b7509b846e53425cecb9d1a251fa6b0589a48cc71fa433150218a2e4a12719d0c109fe431a298ce330a61400e32b89970d321f8a7b0c2ad225d3ce628785e49e5b48bc5164eb5a506400c9418eb51e591836349860d048a18c2496c24b0d260c9c79c967f1c860a643cd939312593ce613286df1ec1030e34986670df2408479c81630f36165c30496c51cea030c23693c70aaa09342c849a193421692810c6df1e721e6c7b04f398cd63ce42d24f618c125a6473a4f3984962682721c6f9213524be1a48f60925b1a4401684670ff30a3c318439598962bb4660970718d1025e36f892f0b321be433385930b3604840a78f75012e0d1479c8e42812f0e544968096872b29cc5518aa5154e28fc53c4097872a025c00243958ff240842a4839515cd4086810807d2ad227fa810d56913493dd636f869122bd24be38e95130c964084b52832524f23dd42ee892f28ce55d247ec71d0e221c4c2e183d90bf623f428c9440a2ef112411682d8868318246288c4b0dce313434c871119ca171c4558341187145be3049720a2cf12d4ae65161a77223ca786cf0d24ed0c066cd83009e73182479c48278a1a209a8aec6252d8d454e62485c7186d44ce23394f8a25b54acb8e46598c2a5a4c32c512b893a1a1a87ecc89024e2a8a87dcadb024e28e286bc49d1c290d9e1b3853a94ef1a5c96a490d8aea4bf2194c34526fa4e9c1ff90d314ee0ca448650d383364a52865ca39023e26920c4c189167542969018b1ca1370d24ab04817817612bc40b95908f6b5c6c3da44a3868a0fd4251508f8cb6364a83dcae9134a07f451c4fd3868e3f4a83ccb5728553dd638e8f74a07f1a3405d84af0a6e4ca27bad51320423dd493c502187fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c541e945418906091c1c98bd1083a1a3c1589577200a144448191652d85120e660841d048e120c19195ef195e0e4c5e882a910ce31a429283d3033e328406680b90a820f3c36b86d90192006421084271986179438485c705ba070c78a856f1f060ec4b038c88890710741c98bd1048e1a3c9be82b10dae5c8220ec39317a2091c1fb841d196e1a4c158916e883b0e4c5e883f7048e1a3c158841d21025c821c9c24707262e542418ca100322d343228a2b19865a046578a95264a3222322ccc3090632841238393172a5a04b788cae8907120c6448cc3072646745ca448387d6330c3228393172a120c73c921889070e4c5ca833b0906091a322c55d07262e5419d824721fa330c241c35709063aaa1fac3ed2075091e322824715460e4c5ca8019169a3b4c1fa464587d6091c87e83931d7a2e52123c24707d514c62c98788848f091c2fc824707262e542cd932514550efe2e38e1513ce1c42123caed00322d341c98b95077e330400c8b4d048e31a41c98b950d1618249e7822d05b211244f48c4a877f3d7c65b4247995e0e4c5ca897519861ba41238bd11b363284a0e85c707b21c4434b82551849091e37483ed20761c541238ca087270efc5688bd10a620e4c46e8b4d241e529c0618cb6877f2b445e88531072623745a68335064e466cad0818707b20efa1c9c3eb07262b449128bd08727330c6258645195e0e4c65085c70bd614a466043938c8a32bc08c83932c0e32249e184490d1231a43b3807729da312a3b3c119039a14c2344c1190726581c644854d1fce14c2322c1190726581c2fcc593191114c600c8b4d15a22f4419a8aa306aa43f408f83f489070a6c20ec22d064e4b1a1fac59714550fae00c8b4c876b3a740e343af81b64b921b5c83f16ad0d0637586e717350bd63178474853b29440938b8084c738c458f41ed8b6a56ba0c8c1b7006e03e4034804b0a020bac3a9874f0eea1d0c0c880810b4e12fc25e415f8e8e13ec03680d512ae1d4c102822f053a4a9c162414382fe04d62b6814a813f098c1118faa807b0ec4196809f02be00f4144827d052a264c858903d1bea41c4824403d852a0cb40f681d90aee0ec4196809f02be1ef401e8327026a024c85682f4826b027c1d88325065a057cb1f81ed026a0fd43de803d1d1a138c0e48dd100e23b6209ac09f07620cb40af87bd03da107401e8019289215ec98681852c7e04d40a182f525363a34b2d84e300560724901857925410bd6479847483db0cb41d8809f02be05ac0d8840f03da13bc289851705ea011406d834103aa0814918877900061f6c17b836a86830bd40f6851307620cb404f815f242a443a17ac3b11c8e07b4289840f076200f428b834101c605ac0d881d5237e1de48d78e531c9a0bd49b6434187620cb40af8e4e85eb0bd417b827d1c3d07b6192832d0762027c0af803d084a1c2419385872bf207a40f6871b0ae215e40e38135017a15dc383816b0362480413e834106d64f843228bb70772256c792436ba252394c249912286831a5c7dd8b72813f0ec4196809f02bf057c2c3916c82bf5124987409f82be027c1d882951be9057e04f83b102be0a542bb8e4a831f1e1c028415f82be027c01e83b1065a0c940c78341052a394c31c827d1c390d06192832d076200f40af818f013e05ac0d8840f2baa1efc3e0877f23820d048df81d3052a15ec6e643419c9e44a413d8287218a51ec851418fa7c218ccaea87bb0f8e063c0ecd30d00de01420c7d3e10a2e13e421884250e1220fc5ab9309094a07a425f94250391057e04f803d07624cca04fc57b031e00f4193832d02be027c06d80d301be422c765806f012649e425f85130a2e421c848843103b258643dd41d9a95e09f4828415f876201540c2818f007a05ac0d8832d00c21cdc3a1815f03b20d0403881c324f24c341b5851320d60ebca0b906c875f3b1c452827d1d750d060e481d902d6018439a8763031e00f4037927909de144c1a0900125823e7a1a0c32707620cb4049816b00c21cd43e29069097e054a0ecc16b00c21cec3bf83b10362103c102876703a23e340b580610e761dfc0d8840f0ece057c39b8743076201540c2818f007a0cb403881c324f24c342898fcf03b23a9474f88a504fa3a5a0ecc02f0102130c7e8415f82d6018439d877f0e6e1d0c1d88055030a063c01e81b1065a0c9420785872bf2144c28b815f03b2070c1a0876703aa3a6c7ec94171fb50d061a081df1f3e3e84a0b8e948683015413e8a5a82bf0ec4192818f065a161cafc85170a2613bc0b580610e761dfc39b87430e6a1f1402a8185007a06c4207820502be070c1b5834120ea41cc83b8ec30862130c252436ba11a3b3c017941521210d0602282f71b464db4764415f82d606c420783b1064a063c19685872bf2145c289803d02be09f41b5418f807a0ec40b581b1081e032c0e781ef03d207b42bb834100c21cec3bf820520ca103c030873b0efe081439a87b90e720114192818f1f3e3e4c7d08f9d2c3e5754b708fa4831f103c030873b0efe081439a876f0ec61ce4834906b1ff249bc8ef83eb031d057e0af834181b6037c836415f80c21cec39c877f040a4194179844b1f3e49bc7ce403d876205ac193832d00ea143c93c81cf03de07a40f68587076a0724003910306820a2413e815f00790dae1b580db01be) (ReplayFast.packedGroup 6 0x27720a9c0ed216e01fc86284f32092039c76b81f90e821f143cc890d0452054c861422981da42dc33e90b504521e649f8490d80fe431425f84c3218618de21b867d08de42d431793f1212507e625284bf0986430c21b81f908da15b47a644a584ae08a6147909283f326240fc862f2125081617281f58cfa42d206bc7c5094901fe07580ef1dae3874114931d045207d486480ef1c3a41240758ed701e242dc28c80d10e6a1cdc39c87c50e8608144f3807f1e9a243486380d705fe42fc326863727a210ac86184c509f6129206bce1d008a00bc03382a11c6615b413080d7217a42d44ab909304ae1e5425f81b1036a4634a11900a92af0bd431784bf16560aec041490d9c3a00bc2f98577054214ec25f82570106424c15d82bf0c5e2cac85a47ab85fe4302393c64d1205081682489e70f56243486182050e4d243682481f52192279cb6f87aa840b41240fa90c913ce034428c80f1216e03ac76b80ef1c3a08a403f8f4d0e761dfc39a8045016e09fc17482e5217a42d44868205036206d480581072841243607890b7062226da03fc73b0efe1cdc3a18735008a06e44ab8207040a01fc18790b50cfa17ac13f90c28f57430439a8763045207d486480ef1c3a01140758ed701e242dc3d584f91c66430c2f9857b1f5e4b04229900a8f571cd43dc873901ae42d4323d5950b1319f4861422981de387402280eb1dae00bc033904901e242dc05b80b31a9205ac5e7817312c23d34082857f0af6430471990c703ae191c2c487350e721ee413080d708fa42f485a842b121a08a4016464781de38748248bcf02d605cc7a6857f020a0a842b68019029507d60778e1d01d63b5c01780d11342191c863896f054207d402e873d8af62f3a0fac96f2182140432390c701e242dc17580ef1c3a01140758ed700ce4124068873503ea1f6c0e8900a8e4f15dc8634647934203c485b82eb0d2e03bc70e804501d63b5c01780672092034428181d71b4247dc39c83fd054248fc07784fd8afe2f3a1fece1d22822f3c2bf83fd218107d639b87430e6a268485f80f1216e0bac0778e1d008a03ac76b802f00ce412406881f504c21f6c85e81d31f5e043427e84c5218616d4ac781af036201fc2c1c3cb216913f60418081057e06c4a1190b483eb034407880ef01d63b5c82489a1217e07d439b8743017602cc6a4850109fa4304861843d260e12fc2b593d123023d342c1864729b646820fac73d0f561cdc3a18739216e0bac70e8045212607e412b879505863d3426281b1036a0c6c861900b03ea041c6d087270a06431a4d0d0491342279e0eb89dd83a6431c4d9c57b1f5d26864b790c10a0203c485b82eb01de387402280eb1dae00bc033904901a202dc0598d491b421d3c3ed87390e861e8c91f934b02d62f3c4b0925d1e9a15d42c08165212615b48ba964d06ba052a4c4c46f2cb612fc4bac56b1e9925be07890b705d603bc70e80eb1dae00bc033904901a215dc2bf90c7179e140c0eb923e92d738748628b2f092a456c85f4961a09238745e7817325863d32452ca0303fe2622444c3ed2c021a5ca29948290c319a463e4857811a245441c876903b61b5c36486cf2c9921560e5829b1d310c4e0cf82b1062520f67cc94f3005920e60ce855b2b69202637994d68f8308f45b347bf9ece4b1a25ec0292b8e4f0c25e464593ba36ea308ca1d1e4110766f88b5087d74d0c9f2810707d6591c93b8efb00590fae2338fde84df21cc308424787d6091c13790fd083a2a8c1d48c88883b09bc1238c89196e00645a690fd0ace116462543958b261c7a123ccc3048e0e5460b826f154610745e88593195e07fc8cc885307b219122f7c70f0bdd1eeea9596c28f131544535439584de2a8c5768395191200645a690fd1eca32dc1d4c56722ee375a1cac247182e2bb41ca831519810e5600c8b4d15da091c60b826f15460e5465b94a71eed0e561ca8c6900322d344ba869108d646c41d4822d1062005a1d4c39518d200645a68aed048e305c1378aa302720ea451581190bf307ec1f3d04703810e561238c17097e0e52137c41d17a209bc1238c1719822bb418a83e7196e00645a694a7111e104c298c29b07b23e42189d46d111109be189853104de31a46608caf083a2f444ba85f9063e434c6cf45f9893a1f72189c019169a17e41898c888bf3091c137871f1cf914c61f38cb70a6231a21f3ccc1083a2f444398aed048e305c36f826f195e1c7c95d922d18d10c4e123841d17a2305c3b393c92b960f64515896b172909be1f58cc1083a2f4413783d9048e305c66183e5172a0d141e783d1030e0fa41f38789194217e42d685b10e1e17341898cb710e6413457645f98a9217e219cc68b0e190c4e1238c1705360d4420e8bd112de21dc1588aed294e223c415835306b20c4c01b86c1066e0ce48ea842f0c3d1e261ec841d17a2091c60b8913172a0f94661426f84de3302298c457189509be1238c170f121eec65b8413061a5064576826f048e305ca0c868f15d909be20e8bd1198614c415880c704de51e23ddc247182e10745e88cc1283221cc5764789848e305c660941915da1d9e209830d27ca379c35146899d3a4f9220eccc307d6091c60b83e118ca1072322cfd717291506841861a883b2a8c123920d182d0e4e22c94b4848f0e4c5e88247083a15049be82b114ce)) (q (ReplayFast.packedGroup 6 0x103485f85cf0fae1ec48f587811c52081c7a68143179d1036263941312bd07d60a990c703ae01fc86285e9075e3b5c06883c5040e082420890b701da38745e7857f03ea43021e2c153218e075c03f90c50bd2019c27a81f901a21de43c087d50fa61744297870f09864324861867d242e08a43ed804b21810ebe03f90c502a6431c27a800f01a202dc07490b7209217a40eb81a9043642f420882090ef21f542e7421b821e075c1c081690b9e05ac3d88781040d06a603f90c502a6431c82485e901ce03447d78bcf13921df439c81a8840b430c036826082a710340a9818f8aee43020a9c153217e039c0c78ed682a701fc862815309ee13cc3d590c8835338740fc924482a701fc86285770af63ebc0a98e1d022e41220a9c1a9218207e406880ed216e41240e98a4105d6054a0d4c00f0e7a41240b68f4d028700640848142822f15dc10d90c080af06a4805400f801e015c86083af1dae128408b818f217d06468fb91aa831f01fc86284c701da42dc0fc818f2192471c3e687430949063e025807f218a13cc2638191217a07e4068818f0fde179c0f6c52f22d246aa0c8d04901da42dc03382610e8212920c7c07f218a131c21684f3009607e42d3818f201616d493490c2831f00ec03f90c5098e412407690b703f203440da91fb0e520f1417480f501f2157485e8f4d031e598208bc4a1209203b485b83af1dae019c03f90c500ae4304279804b001e034405d8117097e130c86184372bbe07b423685a7201615b40e88f4d214206443ba90c9040a1d4a08bc4a101da42dc1d78ed700fe431402b90c103f2045c84982570e961f4c8e3815382a6432208bc4a1001e07e405d80b7016635242bc857b0ae2541c950838d1e3e1b6c314930108de596c2c981170b2a17940d28e128943003c206c0572182412470e807f043643121fed00b2bc6430a1d7c07f218a003c02b90c101ce3874824821b8af6272c7d740578aee003e007807f218a431c029c5e92091003e86380532182003c76b904900ae019c025807f218a13d40fc80d103ae086c05691f90e9e1f2c0c591ff0a5e387425f84c3098e03b486190bf0c6e42da10dc05700fe431427a81f903ea387407690b705ca42d410d87cf23ee191a10dc1f900fe4314068852f098616220fac1d700fe431427a81f901a202ec0c587cf0fae14bc25f84c3098e430c85f925528d5062e02a81f900fe431405b80b31a9247dc39c914102d62f3c0b989611e9a041437c85752356534c85f842b0ada4684604405780fe431427a81f901a2015c8618431098659f42974057a192015c85b80ed2092012c0fc807f218a07d41d789330f9e1f2c10d87d50d42062a1d7d04903ae01fc86284f503f2034405d869b0d3a45ac85f821b0f9e1f5c29785d1097e169ca35421b83f247dcb4e41f59c3a41240eb806700fe431427a81f901a202b48fc87350f9647dc8a0852f02e612fc7a683fd0ada4f4a02bc067009601fc86281f905d61abc5b69048801f014c86090c7001e430c0738e1d00fe431486381f903ea015c85f41f589ea00d46d54057a18610c482481d701d242dc025807f218a13d40fc80d103ea42d402b933a83eb430c073807f218a07d410d8249859e18bc595421b9c3a092484941f5886201fc86284f503f252f2055c67d2191003e82481d701d242dc025807f218a13d40fc80d1015614bc29a84bf219219f485a82e52676003c8fb81f4801f03a485b804b01a2003c216874f217e47fc31b41f583f201fc86284f508f902ae824804b00fe431427a81f90f9e1f2c8fb81f50ffa02b2029d0c7081a014c86180ab1dae07d607481f48157431c2068053218602ac70e80ed03eb42dc17582e503ea4322055c053218602ac03f90c509ea07e4068821b0e6a1cfc3ea87d3265d086e02a81f90435014e03f90c509ea07e41d787cf0f9a1ce43e3874300a642dc07480ed1dae387410dc4fd2281014e03f90c51a920ba417582e5217a432485a84a11dae130c12b90930436014c85f865112ea4122029c72d12be169c2d481b100a6402a328c0bb016610d4016848d23021954a6d44a181ce3874864807f218a0bfc00590be875f07e403f90c501a214bc26184c11dae42fc07490b705d60eba206d0c704523b5c07380e9216e103470e904900fe43140fc80d109fa01143e787cb0e7202b4001805c881b07e403f90c50a6a1c9c864422980fe431486384f503f20344033857f1f5e011c0f08228875f0bfc86442298fb653543e585a70a5e12fc2619163218507e6114807f218a02ec0fc82ff0c9a42fc4b593d101da039c8619665216e3b5c25287410f8a470a0fcc22900fe431406880bb0166352486484f7121a431c4ab90bf22b610d493086331cae19442bf8faf008e07840fc8e1d094242dc0748ed720922f3c03385e912de3d342b694db2dfe10340a690bd03620bdc1d7496f8372474c714440d816e02e4059913529f21032250c047218e432403f90c501a202dc05c80b3061a1abc89a94f92092103421090bd1e1e12820fcc07f218a13dc06880ed01ce42dc76b904905d6019c8f281f892af2434863807f218a13dc06884951c3a03b407390b71dae412435784c7094a17a4913490d8aee08a603f90c501a22cbc86080ed01ce012c279848f216e3b5c82490bf00ce07e43a0874302a64324175874f015a) (q (ReplayFast.packedGroup 6 0x15a01dc0850bce003c00081b100763b5c0e190492016074406b90bf0286431407182070efa1ce4ab880ec8287035c85f803b1dae41240e1900b03a202140d885e7001e00046a487231c3a00d406d82070efa1ce402e82a10a0e14fc270909e81af00ec76b90490386402c0e881b1010a000406b84df028603b42f3800f1a92036c103877d0efe1ce40a990932bea42dc47a909e82a74aac26f8d4917460b3c16b90b7216a38cc8e440d780763b5c82481c3201607440d880850bce003c86280e3040e1df439c80d702a63874597924481af0004076803b1dae41240e1900b03a202142f3800f0362431407182070efe15b48ee81a8807702140d885e7007642fc0a98e1d2092055c8058071020e07e486280d3165e10d4b2d86010b3604d2069c0d3001e450406b873b218e1dfca4f41f9807642fc0428d490ada427c26e862b08e9055e03b81870391054e000918a807700ec06a90488077021400081571f5e462c01d84490362179c00780011c3a254c862904902a627220abc03b089202140d885e7001e00042bd90c7231638744a990c52092075c10381538efa1dec39c87432282020415084bf0287141c29f40ff8f721d8c23e801302ad035e071800f005e450439b873b0e861dfc04094171daa12fc1fe4085a09200048c58153001e035c042804d0286167407f41438b1e261a042c0d701fe02142ce814e81af00048c58e1d01fe035c85f800f036207e4862814312a63b5a0a1c143036200040e1900b00d207444db918b01c6003c0008d491c3a011401a9571240e1cd439d840f0efe081c28f87db05c60c4485b832f05aa2a620fcc0010e46387406d81f92016082410d87350f8a45b429d85432206431c28390c3218212fcaaf421b81ae42fc3918e1d006a003c0a9805c841307240fcc0d7217e1c8c70e80350362003c0e18ed703f202043a2873902a645020fcc001097e131498a8eef23da430a0c5c35d029903fe06b90bf010a16940bf8e1d006a412406d81791f5e0464007815300ba1cd43b191e9003203fa0a9c0d7217e00040a182a122b2431207fcebd1639035e07f90c10002462c70e80d702a605e48248faf139614ec86241538002462c06b800f0a76045e1b090c481af03fc8608e1d022e431470e800f09be3b5c26890c309f210c425f931d01ae1cd208bc0ff2182003c2499049022e272c8638faf0bd205e44f540ff810a352495480ff02a604240c586071c35062e21a8f3a81ff021421a846d2552229c07f8085255218946a4857d29b503fe04292a9086a180401693930296062c805800f000235248c581791c3a3ebc82480ff035208744f241a98e76036c00792432125062e04292a9020e10d4236869102a6070c333965682a700640a640ada35600ec2638f6e810b021486281530b2a165c05641538b2e0214862856d217e050c2ae800f000227ac0318e1d006a55c439a87370ec61e14a9b845f2182004c2bb89f50afe431c2e581571f5d050e000849501db462c70e40ad8ada42fc00784c71dae51dc70e849513e5021629d84bf0aba15b485f87231c3a0004824808522b20a82042c0db006a003c02e87350e6e1d8c3c2953708be4304009857f0fce3eba007c00f209101fe0828134801f05ac0078e1d0002018a007c055179e15fc00740578032053a007c0550e7a38cc86081731e9a2f3c08280db02d6006409a90bf054200d49b49304800302cc05b800f0da641240008ed701ce387402b81b100fe05ac0b989611e9a0cf48d1407f80023b5c0738e1d008a03a485b8153218e41240eb807f218a17a407684f5001e07e406880b7015a42d404282bb248a1ea439a873b0e7e42f43bf87d3236a082c499900b06224a1a056c04503ae13d499d8739248902160008ed701ce387402280e9216e054c863904903ae01fc86285e909ea003c36b86d30db2034405c8d49044e0ae4a2a83c7201642f40348411239d015e0008ed701d242dc0738e1d02a6431c82481d700fe431427a81f901a2015c3be877f0e72472485a8085185257a485f82492125021600780011dae039c70e80e9216e01fc8628153218e13d482481d700ae1dfc8e490b5044e06a408780b7017205ac0b989611e9a0d1419e82b9010e051a02bc0011dae06a407490b701ce054c863904903ae01fc86285e9001e034405b8209040e10440b590bd07022582000c153218e412403f90c50bd213d40fc80d100ce050c29787cd0f961f443a1877f00ae08240408001007200bc05690931c3a0a1c85b830f0109015e0c58f4d209203b405b81b1036a015a0a1c07f218a131c0a190be831701fc8628153218e41242f484f503f2034401b81b9081a42fc0a194130101050e076807f218a02ec25f84c328d6430a076c153001e1b642d385bb028606c403f90c502a6431c27a800f016e044c9fe81a7217a0f341a281e3216a03b476b80e701d2387485b9049239217a4208877f297e05ac4b040ed801e050c0d893fd217a044c05b81a7079a485c85a8153218e078c03f90c509ea034410d90b701da412470e85e9008a08a4b55818b2181086e00781430362044c05b81a727fa42f40a990c703c601fc86280d1209217a41e284110372082c7a6816b2a81050e0a1904883eb15fc7d74143875e3b5c03f90c502a6431c27a800f03f2034405b85e903ae07d485e821b1f5e) (ReplayFast.packedGroup 6 0x10c48fb803f29a6431204ec03f01023b5c02590bf00de02ac86285e901c6075c2e18053218600ec7a6800f00021df43e78207041645c40d881b306221e3480590b7059a0b4c0868e4113ee51fc2dc405d807e020476b80ab218a17a407181d7001e017485b809d23d61df4103820b036202d490b8412813b00ec7148f4c810b0b8c01f80811dae012c85f80011a920bdc17890bd216a509416684e31d1a0cba02ec03b1e9a02ac01f90c50bd2038c02990c309f6017429981f50f9d017601d8f4d01ee02ac01f90c50bd2038c0eb800f0622082c3be91eb1c2d012e01f80811dae02ac86285e901c6014c86184fb03ae01b400784c1010a3874a3b804b091e43040bd8295051e3ebc85b80470e5e43242ce832a80971124071852f0fa21dfc10381b1242500fe06990bf0156014c861803b1e9a00fc76b84c50ad61d143a191eb009603fc860403f80ba034c05581d700a6430c01d8f4d007e43040c8926f015247ac04e82a0807f017402990c301a642fc217803b1e9a00fc05584fb03ae01b4007857f01fe3ebc3b2917d008e03dc3e387530e56146c06d90b702a63872054c05d0156075c02990c3032212a4937404b80ba014c86180ab09f6075c036804b03221d3a04ec7830409017604e803b1e9a034c85f803f00a6430c00780a91f5e03b470e857f21820a8402e40ed81523ebc08b800105d20b9417590bd216a4324039929e815302a402990c301a642fc217803b1e9a00fc05584fb03ae01b400780f71c524bcc3b287c701da38740af8ed702a603e485b415380a6430c1439093042642d4330942481f3014c861800105d20b9417590bd216a43240a9850b2da103b68be873b0305034e01d8f4d01a63ebc714917d0e7603b49a58e1c81db03b4069c053218602ac27d81d700da00ec7a6800f2d36387401880db01f2402c0f280d30b4e06bc91f807100020b8c067850b21920bdc17885832179034e2bf90c12d36387406d803b1e9a034c02990c326961cd439d87c50efe24040d484bf0a7503e670e803b1e9a014c8618b5d015503b602990c30002082476b84df250214ea069c03b1e9a06c40dc8f7f1dad02ae8638053218601b401d8f4d001e15dc860804b09f202ac07c90c501022cbc2478ed701a642fca3b8295051e05ec85b90931f5e03dc07690bd0f0e4324175851a81db038c02990c300da03b4294893104c21e8a07cd0c70002142472e40ab8156431a040c03b1e9a06e404040d383a626ca055c5772182014c861803b1e9a15ecaca82b91f5d014e0298ed7209200ec7a681b9010214140ab81f880a7412405590c703ae092426a90c5209202ac86385e90452038c26d8053217e003c0008d490416103c06987352ae23874a3b92810b3a4a4a055c18f2092092426a90c5097e00ec7a68053217e003c16b900b00d203e40e881b3063a07b416a807500020b8c06781ef217a0bdc0559216863b123c279842d0096038c01f87db23f247543ac87b323ee04ac230831d04624f7a16bc1ed05aa092426a90c500a642fc24784f32092038c03a800f000207a406782e30af63ebc0e98a4083db092426a90c500a642fc24784f32092038c25f90c70bd207b216ac24909aa431402990bf091e13cc82480e3097e00ec7a6800f0a1e12b4863822903ae17a4103852f036206cc3e5900b137639047d7424983f243148248053217e00ec7a682490aee15ec8608faf09e6123c98282b9a2fe38a2124d04903f243140718053217e003c86381d70bd208a410381b10eda3874ab880d30e6908a63bc80d380a642fc3dc8763235643042bb80ff218d014e06980531dad086e1a693a70f19064606d80e11c3a045e14a90b680bb49cc02e4081a18a036401d8f4d006e003c0408e1d022e430ca079416822f014c0c840818322431401d8f4d0002018c824817b1f5e045c06c80370101064686290bf0322086c860419192be06443a24081898638a49b280808437036401d8f4d006e003c2bb857f218e3ebc07f80f70eca1d0c3ad895f010204b485f84bf0aba4baa08bc053218503fe01d8f4d001e15fc0a140d389b210dc00793e927aa165cb15811680a7014c06990c509a207e2069c00101a6387407f859700c5034e10d90c104523ebc2bd90c7209200ec7a681b90bd2034a114c9cb209103fe9ea8ed7043610dc86084f30002018c23684bf00763d34007817b20923ebc2b581d301fe1d0210dc4370a3200ec7a68001165e3a4c031859708da3b5c824817b097e15ac7d7874503eb47ac71440538aee431c00081f522c6169c029865d2189014e01d8f4d001e13d42bf8faf00a61fda0fac4bf09b23b5c0fa803b1e9a003c0f08e190eca1d0c2b5904884133ebc0afc1d300763d3407b80470372035401b806d001e0004714896f0eca47ac8be85e70e861d6c3be856b025a04ac25f84c50aba42fc23694f70856431c0af872a82af00ec7a6800109aa055c76b874701aa06e43bf81a90a8508167148fae83f31414000853e8353003c2f385f3040e075c863418380764d2c7a6415780763d3425f84d50ad63b5a0a9c00100e64c34863803b1e9a003c28590491d1e03840eb900b036616a410395c92141050eacb8fae81db00ec7a6800f0002060c20887a91dae082c15d8007040a1de206bc4bf08d90216ab8924f2411015e00c81468077021401d859b0b26)))) (q (q (ReplayFast.packedGroup 6 0xd1400c843f07060ddc2ca81b300010856210871e836708b41b482bb042a4a3422882cf1ea641540d99010887f173c1a38349005a1be42a5843f0b2113f613b84fc8c0f173c1a483470a9601c4016860703d2537c21a856e8c0f173c1a38349068a1b5c34781a7080e2d9c2da8687059e0732300c5930dc21c7c0d545d1987210bc58e8bb11882469c53945cf92ee1654253412fa41e0742085c10b025d173636f91330c524c5a2dbc60b2a8d163e09083548b1353f49d845839a021c322b8d0cb155d158e98883d08a7302e491b45358a523c02299c0492bad14be1ea92b907a5147e307864d22c61a02284c4dd0a7514163fd871289fb0a341c344db80322d42263c0c10eba4082262cfb50c723f92260c8a513b112b6304950522de240c3dd44a983ae140c12c44a5894a27444e98595085e3a1c4e744a58cd6274a22fc68f05590ede00c83b6885f26dc4f9866b0dba117c38d81ab133a01340e8842f05651286b14847d8cd60aca22fc9d708be27d4334949713dd117e22f899d0032074415c842f846610ba22fc9bd13ae00644fa845f139a0f8434781d108c3104c907830d045a56ac16d445f902a3f5c19483d9130e46642cc89ea888f171c38b442fa7be5782206c6090ac63cea16bc3e51f62105418c82d6880701340e840b5ac8e02d2056c48f01590ff60b795848287425c0a143c78d2a3cca1e2c61713350ebe2a68984831704240c5439d87421e6a11ec39d13a908ae11e822a80371aa400d43818dea24821b7c80f0b490bb61768aa486c700cc91f43438dc2206a19ec60f06c50cae31a836e863b0a6c89e42e587c20d0a15cc2b905ca0aca178cbe3062a2b4a172c2e50cd6199cb62964715a218241a286df25ee5b2c3b589b718a22f8c569891d20990b9633582e50b262ec46288c33066a26dc1a88355214a199c123891d0dce533447e8be285cb030c38f89b717c64a1470795be85ab48345f142b9856619ac5ba42b385662f7c0268b1705722dbc62384a3175a0cd41aa82b317be013458b8c4705aa30b4091956e85ab165462342b9988e16541598bdf009a2c5c6168c470b3a4c944f642b385aa30f415c8c4718922dbc159801905ca29c4a4e85c3271e454a172cb1703623af42ca878a85730b5415c42b3975a0acc17242b9987a103c62482e5068a0ae41788a6503fe27b4538891307a230dc0c38e110b2e30b2178c9b705720d14106937d15990b965d68c4907c2103c20a8a652ade311a15cc3d9189226dc6f482b918850b5e1998e67293a4f3c8c7850303ae253216ac599188d0ace4db8c49056648ac56642b98cd2311a159ca93188d0a8604b8e1284932d0c124877105410ab648d84570bfa27a2151d6b51fad0a865a182a10cd22cfa150cb4516122d04a4b8de915ee09241ec8fd715fd09261508b091682092459f8aad209e2d12150cb4104922cfc5a195ad164222ec6728b44849319a45a142458dc2152c2238bb484870e6c136868f2cfd085e35e95332782173410b8c56846b08cc83f40b5816a1daa107cbcb0cd6083a114ca0927ca112408c88f6841f2f2c5e38bab0cd22f242ca92a50075082e23a94ce84132694557812315b50816291845711f507e6b3c8352822f045c55a41f5823e2a5a0f6d391093a1d840c3854d274627fc9fb87dd244211242b7958126ee046417780d50e920d620e8c9b50b2a26a40f681d1135d07b633589b483a33a1c4d5409d922a15349e1809d2b6906a60d48dfb01c238f20d4c0dd01b641820c8c0191639063e14e8af88307182c318417f93fe573c4ca417987f2109a0afcab915e20f84562415785663f2a0a9cebd172101fe0bc807e82874c441e74117a45e2e4207fc597211d03e6adc82ad005903b65ab94a081c716dc8a340d784961daa069c6df2d9902d6304831f048a592425d802c815714e48d440a9830e41f204ec1070386051a042c08d03920ec4193840310cd02069a984b304860d7c77d804e80bb023442a957a8047008c039807504a21a3c343404b8056094201fd57d1ca500ee640803f17de19a4335803b18f500fe640886119020064594840f18fe00fc025405387ae0b12025c66b18f500fe5f7935f045a08cc56c803f16fa012c5dd8345177d012ea668c82807f4d7c11a8233045a0ccc3758ebd007e2eec1ed92e7082610541b8831903663daa01fcad9177e031c36b830d20b24e1201dcc7d190631fc01f8ad90076320201fc0192c522ca201dcc7d0d321b9c7229450801f05fc2b6801911b619ac2d24001a09200ec7a6800f000202ac0eb803f218a020407185e91dae017425f80910362081c3be91eb009602a40a1404b8156075c01f90c50bd2003c07180811dae012c85f800100ba12fc04881b1040e1df48f5809300de170c029803b1e9a10d406b846f2722071c10281af021a44d446592771ec1017601f80811dae017402380451f5e1e0c70e405d815600fc86285e901c6014c86184fb03ae01b401d8f4d001e01748fc874f25ca47fc0d881b320160214054809c810b00fc02590bf218a038c02990c3015613ec0eb806d00763d340078435010a0276a4c8fae810b000401f80811dae1e3415d806f021a39049aa802d15220ee41e5820f054642d202ec04b217e01747d7809d01520bfc86482eb010a42da054c03f01023b5c86080a90f062cba054c0532186) (q (ReplayFast.packedGroup 6 0x1a4035937b11d625ec9e088cc88df1b740d5443180320fba1e3c66b12c50eae1d58599078d0fbe4018e6c878f10c41d584bd078e217c1d5871d00d2019c9c3944b11310f1e1d5806500d201ac1e3846f00322264a5d86c907de13f67c784c78d1e0ac469044bd8b2624e2237c87d075623644b38019012e22647af88b4878f0eacaf7832710fa0eacaf7830d00ce01ac16343ab88de0f1c1d58483928e01a4036939f12fd11fe401870c88df0f1c4ac843f927e16549ce803a878f0eac1e3443b90064dfa218c01910050f1e1e3885f12b210c40d1892526f625e2218c019113221c446943c7878e107e00c8898878f01a4033841f10fa4e1c49c81bf078e5bca20fc95900da019c4bc9377124a01a40358b5b07df488446943c7889201b4033806b1056259c7a5846b12490eae00c880312d90d26158868f200a367cb778684864715442a6854f05a600b215cc68d075e1392139d5210a5d04ee37085a481b31a6428240ad903e417a04ac07300ea02fc0609666811f0ae458e400980460d240044083a05a0922004c0090136164c2cb810a801300241918023012a164c760809b00460aec29d906d010641a404790670b2e04ea041d06d01b2019c041906713264d1c3a0918b0afe15dc14a94a91f2e41bc82e9065008e09ca041c43508dd0026011809b0b26165c1db810b1e6e0c8c760800920d202b4835843109f200dc15d853b20da0364261940d010502b6011809b0b26165c08583b7064600248348ec10aba0f1c1d580292b8e1f2483380ad20d90eae2a583ab0add0f1e9e183ad07574ba49e340098136164c011854b05761b842bf857d0aee002403a850d22c64f4425e96830c1e4f0c3b0896525d249c48db834e80133e5c83781e11e6e03dc760806720d613ec00492f101a203c4a5480ef20ba419478982e9239500268358f9720de078479b80f7008e3b0401b800920da036493184c305c6020c3a291eb1c32056c1d58b27248d0eae1f783e317d900262288f3720da41bc7608ff9001241aa191c09b0eda008c1918f47078e165c2b685930216264c1d543c780460d22191c02306460d262cb83b68647164c04d80230b2e1db4191810b0692384ca9191c48693264c03c80eb25e10c8e3b6806f2b8e4ba47bf8091005a02dc21a81691e2610bc08590b081370c8c04d81c686470c8c2c9813d0b2a026c370868f03560cf418f82b11f1e1c7c03a83d310924c42191c02306460d242024323868e0c8c3848327084d0c8e0a2813d00460c8c1e3832708750f1e9bc875c864715b42ca802326f20c8a1a4c56d028a04f42ca80230d1e0cf4a24843f1c260d2421d83228693164c2b6809b10921a3c20f86e12892165c1a48dad078d10fe0a2813d0b2a008c370860d005a0d3ca1483228877008c2a586e10dea479c1a7821d2d7d107e04683671b290f1e34785930b2a026c29d87bd0aee0c8c9c6851e875710bc5f18c5118824fec5ba434980c6039c0e4409b8b2a026a191c47f0cd9026e1a481c30dc21a3c0d585930e3e026c20f922281370d2409e8071252a1b840d5868f0386165c01195210a961c7c1d592890d0e0b7cb87832308a6026c37a917507010eae37081ab0e3e008c90e8dc88693152c2b78349087610d42348d9300520d1c02685930b2e008ca9086e107560f1c37a96bd03d2479c93683c9033e0f342f284c7064e0a04add43c78692152c2b78469183d0eae2a5856f069210ec21a84691b260d1c02685950b26008c33685972a421b8437a96bd03d249b40cf882286930d1c2a5856f0b2a164c2cb8023069211bc125853b0d2654841e388ab0cce120c1c1842f145e28847bc8a2c87070eac6ff4349868e0c9c04686950b2a01c4170802d02260facb41866c868f1654300418983122c02170d23505c10b4e01582ab8d1e185c15781b2842b2e446558c9d197e5a045e641d9805a44d4afb41479e121292011c2ab0b9e0d1c1a4843f0032008c03a802d087a165c0a3868f0a9612ec1c186d70dc2072416780870d06085437c92fd03b2164210ac5cf0d1e0aac2a5843f068e0d2403a802d087a12ec1c180190046165c0a381c905a616549bf859309fa0ddc10a44fd89fa0aae2a585cf069200640118347087e01d4016843d0b2e051c2ca868f26fe12ec1c184b70b261b5c2c68683055617441cd871e8ba317441708087019e568c38f45d1859a07222c6c67d258e0c9c38f443f804615b42e7834706921a3c36b868700e600b4aa384890b2a39d433643af80ea3b120d9c68324ea1a1a011c5cf06920d1c36b868f0a96008c352802d1b824f1c21a8687055606cc5c98ed9038e0e0e1a483450b1a537c20341b38b9e0d1c1a4868f00461a940168dc1086a16542cb86d7278e1a046c98593068a00641d781b30ba2042c1c141b38b9e0d1c1a4868f00461a940168dc10b2e1b5c9e386811b2606ca1c1c68f087e0f1c34b90b10e0a06cc1c1443fa37a5b921e3d4771182018a1c1c8ab0d620bb20d9c2432e5a240c04840238b9e1b5c00c81b32c8e008a0d9c54b0ade1a3c2e786d7068e0d249e38687059e06cc2c9802d068a181c1c183af0d02145c00c84350b2e0f1c215822d0dc216542fb918300c64a344438eb50f6a3ac21c1c68f0a9615bc1c181ca8367173c1a483470dae1a3c2a581b30ade07341c1d3c7059e1a1a0d9c5cf0c0e) (ReplayFast.packedGroup 6 0xf6440683a51012406c11395288147000c477888100ce01ac050d38912f5026692c88b8801b013c229806900d6003447788d70142101445c83db20250036027845300d201ac0068099117a01a4035840511420fb4809400d809e114c034806b001a0284202889f07ca404a006c5c300d201aca7883e10dce1ba4809840503de10241839011200e0dec0068f88809f06cc0358195009e028c0338ee320b606bc47780a7040643a441981cb080906be0358195009e416c0d788bd040620340e58405113e0f9487441cb874a438a0d7c06b009e065405180671dc6070c7ab81af0b2a23840e5840511420fb487441cb873216744428123102106be0278151a9e21b9c0a8419990ea21a4101859d1009013e0278150814f070c0cc404f832a028c03581af009e029c16681b30396440c1d181e6814f028c02781c3032a0b3c20280a6859f1b74035839910061c3488181b30e06079e5b490e0809f028c0ca81af0c66019c035804f1dbe10140f382cf09ae3b741c793d12765013e166804f03950b361f283ed1179072e45083e1113d013e033806b009d06be033806b059a072c1688edf009e06ba168c06700d6013c20242cd91ae01a403581c303320f020e5c8d711de019c0358ee5257e3b7c1ed804f1171066647788d707b622e41cc8198814f01ac82b9103014e439a0d7c70f11de235c1ed88b8833b13549eb40a38146065633b86dd1531028e05186dd003211fa0a8c66910ed028e034806b0e064042050c06b00d202661d19010809f0e8c76e4003832a000c0278eb300ce01b40358ee1059a026477c95091d1d0266036804f00ce000c04c8f0702a20b341688f050e1e028204cc0a3032a05441668003009e3acc0d782d100da019c78292bf1df21bc404c85910aae101c98a8ec91e06029e2f481b2813301b40338eb3035e3a840358ee11b220264053806d00ce18cc32f81dd1db5028e036804f00ce000c0a882cd1d6606bc168806b1dc20fac34a84e926a6553c77c80a31e0e0c148c386ef0c6601b40338ea10dba0264053859503ba3b6c32f94c72601028e001806d00ce013c166806b1dc2553c77c82d11e0a054438780a2832b05441668003009e3acc16880cb080e06541f593530b2a5cf20cac06700da01ac77080cd1d66032c203811528021b747538ef9032a19ec71a419580da019c7828f070e1e16744ae88ef1252243c9578832809f0b441668151009e0334065851108120674257850c809f0b4416681510006013c7ea806505a655ec433966f032a072a169c50d1fa9072e2598a6a81472574051894a809f1bc416681510cfa1b740279399033a500426b9240833b0b440a8800300d201b40338eb71d723ab438780a58b2a0292027c2d1059a19f4001806500d2019c0ed82d304aa553c16f8eb71d72072c756870f009e067216fc25503b601940ca802c85a70b4416681510dba54748b1946b1de2143416882cd000601a4033866b1d5e01a403385951332537c75686d10fb10b4600182d103d20722168c151059a000c79c86f10dba3acca0085b30db61794033806d0a2e144c307887726b63b6c1408ef2859f019c03583a51db90b3600182cd00ca0ac47c790d31fa90b36032940505623f540cb966e82a30c4c0a8419d91ae0666438889c82a30544001869500ca01b4033806b096a215c2748ee1060a19a48c34151800601a4033806b0a5e06640a88ea92a9e3ab40ce937b0af906764bd83e1119905460ce8150833301a4035819912b906762da80030dba06ac03680670e063bca0a8c3a70aa6000c0ce80650b7212ec34786dd16ce0b8415781db22ca0b7c37791a0814b252c9b8893c814302944ae4003811a01a40358151059a028400180a50332239a050c51f12b9000e0508151010e0b3c0468919010e06c404c800300ca01a403593a70d1e367c169887305621b5c1a2834d067e4f1c4a7970f07a640547c788ad0492116c18593271fee3af47b58f88859f0194034806b274e1a3c6cf82b1069a440cb87901707a64c347fb85e920310b36034806d12aa25ec9cf894482a30284046833d0aa20b34475892312f626dc290815107b20f941f088b128fa23320a8c551010e01a4036806b2066405c81583030a0a054428781ef2bf10b36046806900d60c4c29782d10b1a405c81582cf059a0c0caa987be8b1b01a4035852512524f0446142d1811a0b44292857d92520f8446142d18dba01a4035901705a21c3438090288aa3440c945452f80d201ac45e922100322212237d37b11bd0cf618981b392ba239c034806b03334f0410740a188de1c240d980a103320674043833d0d021a1c157886d16cd147e9bd8928842f01a403593c081430aec28f80a1014b01a403580a311c6252c9e088c6814701a4036806b273e16c49cd88d68143026405080a3014a01a4473895d127e085c107451f836611bc384819b06d70cf418f41b38366114c3e08453011a0dac229850d835e458c36e86f1298e164477880cb09ad0dae04682d300ca065c0cd8e2b005906ce237870900ca06cc155c087011a0c4c0cb819b0562031c07682d3067a44b20d9c46f03661bec25d81af087a110c4d641b380ca11bc2298709011a1434adc82ab16ce00b48b181af03664524a6442ab810e023415581db033212e41b591648a1b1b74157867f005a45240898dca8a0b))) (q (ReplayFast.packedGroup 6 0x6be0d88a2d003207442f585c314c6222c0f684a4832b00640e8812f0d1e18643f4805313c6025c9e789c681db0ac430780ed09fa5302097ca2d055a10ba051cf5f138d0266b14824680a7028c336805313fe28b404c89d301ae2694b83842e814706cc0298a2d0032074430c89ff26be10bc22f87e8813300640e88099241e1fa4347846107c228ba04cc05313fe182434580a3045a0b642248a2d13d227ca029c053094a28b404c8a2e8147006409740998032074404c86890145026600c809903a1014e0298a2c80fb4f7c1234053832a1a3403e8a170032014c50581af037a398c4d241bda8320f641e983cf030e1b5c8959370835f065400c882f05360ac44d28315058a506411687e907b20b642338c2480a720bc0d78053144d06be346937f081e1c7c0d789a5003218643f481d1105e4f3c4e381bd056e4514a2741bd868a06544178f2f1f960f54a33819b1e1906be0ca82b12af6299c116801903a220bc3c49432832b00640e8882f132a06545058a2d035e091c0de8a27046a4f7c4d2822d00ca2efa0deca2d032a282c41780538c1209bc9d589a5045a0c54029904c835f06bc0d9c667144d06be3078a2d00320654505908f132a0744207882f046a2694032822b2d6e30620cac995003207440ca8a271eca26940cccde518aa375a0cac01903a2049c1d4407d80fa28ba05acde50d8637e2052c11900b901f600c81d1014a289c51680b5132a08d44d2807d13a62d6c4ff8f4114161534a19822d236d02d6207807d13a6067c052801903a20c4c3f48831038d029620786df014a1c7c19c40a5814a01f4a4589d2814b01f44e9882f014a09bc03e89d3016a029651689a5003207444ca80a50b26282c09083a882a345dc2b340a5881e042c10640a3a4562692050c667048d01f600c81d100fa0266906899480fb0f8400c8c6503a101ae5928a4500fa2aba034c13d226a51d401640678d1a12bc6e7868080cb0cc41aa81191b2644d2027c0b50ee50036158826f0959000e00c800300ca01a2001c003009e019c006937510e900362cc800c80cf0264006806700d64efc41583c6813300649df889280db3d9415940038756000c421804f106e4efc42c406980060eac0348067108622149c388e080cb1654006404f80ca013c006843f15260032032c04f000601a4036806510c64e7c4264065809e0034034806d014a4dd402783ab00d201b49cf88e2809f013c0328099009e00341d588ef01421c649ba895c8143013c1d588ef01320d4403480a112ba07fc21d8e03127902861a883ef00190266027800310c5019600c889c809f003436e80030756019402788eb01322d6c25a855325164e8c8b381130b86009c6d894ad10ed026602783ab11d611bc04c404f81324dd404c800300da019c0278b5b108e4ddc42c40998d1e003436e83ab013239ac47340998d1e0034001809916b602d47368919129e2144034806d00ce13340df844908b604649e1803a81331a3c0068003042e210410787192896220c0348067270e167c462404f80060eac034806b10824f04421400d875623b4001885f00d2019c0de937503f6256441685a112724e1c20f40038006013c43e83ab0019013e04c83ab0626000c02789468133000c04c88d2809f013c001806900da4dc425e4099800600644388898809f000c20f800312b2013c43e800310e2234c1d583130905013e1d58003001b23b4033806b271225e2001c3ab0862003404c804f000622a44a5866910ee525c4a24003809e000c033806b014221d49c489548143019c03588e901422202006c6dd001a0d140ca81510cfe028c1e583a30b1106560a8800d01460f2c0ca82b5009e000c0368f7107464434835841121e5028e034806d0146066436e800d068a1bcc2228151056e01940164199832a00340cd892e832b003404c8195074601a40368067204e3bcc0cb825e832b00340a882b7068a1bcc36e8065088a19fca6d802c82a30034001809900320e8c1a283d5033601b4033806b21be3b7478c81c321c6054403586dd068a1bcc03690df088a01941e2802c82a301ac7a986dd068a1bcc03690df088a019c76e8065033a00b40f38219049255142ca8821014f048c01d4099801a1b7405386f307460262053c00d0006068c02780a712ba21d44aa946f1159029e053886f26f621e2053c06d00ce01ac9c4897b1162248c1f286e90e2a132c429404f801a239c02788e30346237c9bd88ea809f013c4734099868a0194034806d033e409c1ea82b70cfe3fea027c06900da4e7c477400d809e0e8c04c804f001a01a403680671de6409c0e1839903290266027800d01320e8c034806d00ce01ac779902721be3afc88683e1014d026602786f3001a000c036806b041e02641ec83a321be204c83583890822089ca9490f281470e8c813409980d201b40519027074a026480040a380da01ac0518ebf0746437a051c06d221a0e9483a809984061292027c00d000601b4033806b080a013c04c886511ae227c1f290e51df2233418a90ff05f2556204cc04f00d2026410b804f80d222f40a888ee801b01a4051800d009e22f40a8d2191141013e02785c3014600340a8949d113d003605180030032065400688650332545a0cac8bd10e22212006c1b30146000c0068813009e114c2e1806902a2233418a8413240a) (q (ReplayFast.packedGroup 6 0x40d208ec045037214b40eb803724624d2c39a87370eb61d0c2b580d50e761dfc10385e9002613ec79a813303da13bc079817f0bce12fc0a3823f21f103ee0d7823f206a3ba47f84013800605fc0eb81b901aa4d2c39d877f040e1cdc3a1856b0e621d6c39a91db0a5a00dc9188739023a04ac0998013002203dc07e80fb1f0208ec0bc8413061e48fc27f85c9037a0dc41b686eb04b906f68ed825b037905e60eb923123b61e64022934d058a5aac27f85c902f20f6c8dd81bd837a190c35c8640837b181437686c482f30bbc153411d83ae06e406a934b0e761dfc10385e902f203cc0bf87370e8615ac3ad87850e6a1eb4296803724621ce402281ed082606fc4a881bd023a0b0417796ab241e4f3c2e483f2823b223c162822f023906f62f484c904fe0bcc0d78fb702fa10ba0d7d01f1f8e06bc85d411d837a004c08e8462837b000c0de812c83db000c06a81b9006e0b0c18781e706a609fc08e8337099206f6227872081e7000c0eb81b901aa4d2c39d877f040e17a439b87430ad612fc3ad87350ec614b401b9231008a015403b81bd061a0b0c15f87f5061e48fc13f84ef09fe17147148f8703ce3cd40bc85e70a7603cc0f6857f1fb63a8c7478f9483db44c47f290ed08f240c20f3c12d026603ec1a941bd83ae06e406a934b0e761dfc10385e90bce1cdc3a1856b097e06f40f2c53b028d06f601b81b903ae48c42098293037e075c0dc80d526961cec3bf82070bd2179c39b87430ad612fc39a8763006e48c439c81bd03ce13fc27d8e2903da07947c541ed83da072c33c929883cf000c3b180451b4614ccb5583e32166403c40c81af1f7106fe00181d7037203549a5873b0efe081c39a876f006e48c494b90a107ba171491f41bd800619ec9a581d701aa1cd402281bd05e614cc225827f09fe06fc0e581e58afe40720e5c10d03ca0eec2bf8d62837f19f47e141bd83ae06e49a587350ec614b415d80372462072c27f8e29037a06fc1b4914b0afe3eb20e5c1d7037203549a5873b0efe081c2f485e70e6e1d0c2b584bf0e6a1d8c29682bb006e48c408c8da307c620640f3867b039612fc0d781ed8a763f120f3c077038a3e2c804837f02fa260a0dfc1bf0afe3e2a0dfc67b037e072e3f58d470387079408683ba837f19ec1108813120e0f341bf8d1113c906f685c8fc1203a06be1bf8ee882ff000c0eb81b9269600dc9188739008a140c25481af1b4505e60a381d7037214b401b923102f20c3c0bf81af85ee104a0bfc30f01aa00dc0bf90f908260f8c17783fd21b23ef433e857f0f4905fe171840f057603c419741798006051c0eb81b901aa4d2c39d877f040e1cd401b92310a5a011408c923f04fe140c27f85c51f0e01540bf857f223a103c0bc417f830a10ba0bcc2bb00ee16042bf85751ae2448c81291850cf23cac1829454828f075c0dc80d526961cec3bf820726961cd43b78763037214b40eb803724620aec2e18179061e38bc0a3841282f3000c9a587350ec6035401b81d7247e13fc88f8e290afe3f420a3cd7505e60f8c1ee82ef05ee000440c929721c244a41108fd1205254a433d83cd29f904be27d84ff1fda4f447f4412587f2065c0bc81c92b3650941e940d79d7a2e62051c449117d014e00c812f028e288402980a3144e0b642248125145a035c235842f13fe05fc89b40d7824a00640e880d7094a065619a858e80a7014c4f18125132a035c252801903a22a5472c8a0a828f028c51382d9089204944ca801903a21824516811b13fe4eac6e18a0a824b028c5138609145a014c4f188d9144204944ff8a2f032a282c2178f790a52091c3588697035d04be0e880d7028d0496516805313c6028c51388d9144200640e880d7094a0cd47a1811b8a4a0b6422487dd10161ac206bc0a3144e1a2c02989e30dbe457c510812f132a028c513811b13fe28b406b8125134a05fc11690630ebe0b22097c11b1e5a288451680a3144e27fc00c81d1024a08b41ac81192936298c2f541258d16182416c844913d210ba08dc05313c6028c5138f751442006408d8301089211ac0d18a0b0242159a08dca2d145e028c5138a63295a0282051ca2f000628b400c81d11052028c4ca812f037e0d640de812502361c4438981e3085e1134358861d0d6614ac28e860305d247520dfc0190c321fa4116805313c60c9c06384a5025e06fcb008243138d04be0518995025e27fc34686190032074434b85df25aa183c50b86830536070c3f482b11cbe12920e1c01903a20d6408c812120821882051c12f13fe1a3430c801903a206540df860f1cc626943f48359023206f405186970d060a6ca3282c8837b00647cd81d0814704bc4ff819500a6278c00c8e63134a06f40e887110b864e8c5318a21012e028a0dfc003145a00640e880531052091c2ef8de90bfe1b9c672863f295a58a42a286b2837b151c09789ff032a282c7d389f2835f1a3496a868121ae285a0cac54b145a014c4f1868d0dc2457c510882f0032027453194ad048e183c50b81950d2e0954340924b093a271c2d791f5283a061c4e983d92275065651694ad048e20bc38886e9048a271a04ec4b5013a20e42a68465053e3f24b3b883d044e0c22097c12f0d1e26945168195132a08144f94195832a00640e8812f0d1e18643f48709097e288479681af1416116c0d9d0950c3d) (ReplayFast.packedGroup 6 0x19a49b18acf148601b4565859f159104e6292868f00da1ac434c936326cd02b6347806d009a1c241d989b7027256b458882a1015a0922150c59900d904e609c806d0cd205e41598b7102f20acc03695ad2c522b1c47f845b17a506660bc82b2832319a403641798cd601b209cc097136e1a2c159806d0d1e56b41cf870902724d8c56380ad159504e6026806d136e56b41cf8709049202b45884087810e3f5c1a296b5274e434c7c7408f82fe0922036c19100da2f8c4db890b011e29cc62881390d1e000c5ba83290541000ea4b8002827301b44db817905662b4c1788233027105e60368be302f21a4c0cc82a197624a142304199811e29cc439817995a601b44db82f1027208b416f8be2827326dc0368be3241e50641628531176100760e681c700ee066c9c482cb053608b400e89f081db4eac23582412d425b2a047c08f18a201b416a408f9762023c15980ed15a60dc45ba834500da2f8c48581991fa62efc619822d228a50ca047c37106a2186404740ed80da2f8c4db823506e20d44047406d809a2c740768a7305422b4c09c8c3300da18640938ebd06fe2dd209cc9b7009a2c740768a7306ee0acc1bf8b751da64f3c029822d02721684613817918810dfe0268369011d0dde0268b1d05424d8c56942a181da29cc0268b1d054230cc0938377244a2ec21bbc04d163a2b4475e8b74854303b4539804d163a008c5ba81a39d7a047c2cb805281db068c159837f1762013458e890b15a22dd40768f5f15a503b61588ab10d1e52e411680ed00f9068e1bf8bb1136e0a84620804d163a030c345860916ea0ccc0bc8c27034630e462886e906aa0efc1bb437f809a2c74150838906fe26dc62080c316ea05e46138c512d02222461c437f86fe2b4a1c4c04d163a0cd44db82a11882242c1938355241e0464116805d2e5a4b1c61388ab00ee0abc08d84cf0892005c24042a1871223641504389809a2c741c48ad3111a2dd446c8f5f05650e261c48c5107b226dc6f4890b048e131c3078f8e8713161c1d8888d16ea013458e842f264a164c619437fa7de0aca1bbd3cf0232591461943719da637f40298597186501ce039807526410db61a5947486c709bc027435f898a3fc20fac1f504910cf65e68233160100de42d80371da23b9a180c28d06010ce634587f8866f1a2c87b4323807a3412187c427084a23c493c430185121082177c21103cd0b7e16f904d0cce091c34c8c5085bf0b7c171d04d0d32028216fc31505be532c63742df85b2112430493ab191e413434b87692a490b5e2f786b081c3399ca4e850307ca0ccc2098415279e463c07081d704750b365fb82cd0cd22fca169c0e509ea07b2166cbf9059a2f72168c6e70d3217fc9ef92670c7d0b365fa8699059a16645fb42cd859a2fd2167cbf516c62f741678bf317ee1b741688bf105a61c645fc869928b62f9c8a68abf00323d7c58242d397ba2fd401d82cf17e63de45fc42d18cd62fda167c66917ed060e2348182859b510c01d42c9840a0fc215fc6c90dbe58ca001c00305ad0af6001872e854f000c1b1429f8006474213fc0030865098600191e084bf000c7d9425d80061e8212cc00304c1091600182588487000c91f423f8006567211dc003129908be001851a8457000c9c1422780065312111c00328c108660019480842f000c6cc420580061c920f6c0030ea9079e001924883cb000c8f141cb800646e20dfc53b08ea22ac2409116837b2ea410741b99e26061402941af97ca29d408f8355244a0cc45df8bb2833b409481184911bc105fe8b98b2282f33d2408d414784e244fc111863a82671a64afe8246825f1674201412d95824c0c56f412b8cd6284208ec66b193504463348b3681f70c8c2b740d59bca31da057cc3b194a16746528a190b2a19ac64f8019167a0e4c63c403790b61ffc1609098804b13ec27f84ef057600942bf867d006e0674057403789fe13bc27d80250afe00dc06a83770cf253f206ac4ff09de13ec012857f006e05f433e86790b020354908816901e619c484f8a4881e71c1c21392cc81ab0aec0878111033a1b6c057ccf31ab20afc6b140378cfa0aec0ce8f2a804b4be42bf9105004a043c08885811b0e0aec36d867b21d60af4855862716f100962bf9105004a02bc2bf91051b0e0aec2ba858101aa00dc87540d58b0215d40be92110afe361c33d83052bca51543f9902f210a24dc7bd9319029d02be2bf8d870aea16042c980af21d619ec52483ba815f361c01bc2bf057a3bfc855806f234100960578025005645142bf8d870b02164c01b90eb0cf60eecaa38465262902be2bf8d8702fa15d42c0803721d619ec1dd8673016e427c29e85a50e064aea01bcd8705760afc15e8eff21564aac2db8b7880271fb41af92e2802305cc06a81b9006e075c296934b0e6e1cec3a1875b0efe15ac1038013015e13ec79a81e705820042057c00301e605fc0eb81b901aa4d2c39d877f040e17a42f387370e8615ac25f852d006e48c439a8da3061e104c0df89510a66079414981ae80234d2c39b874303ae06e406a873b0efe081c2b5852d006e48c400980f302fe17a42f384bf0eb61cd48ed87630f5a011427780af09fe172427d85c51c523cd47c3812d0266488400880fd03da104c1f98369023a03ec12e86331efa04bc2fe812b047e072c80f412b9dd2))))) (q (q (q (ReplayFast.packedGroup 6 0x94668971504be331c27780eb2c56150c66e85f309f63382012c28119a9004600881910c6600bc036802501e604e42f385f3006a06140ac8100806b01b438384270d8e1b341408391259a05ac01a80b101ba57d439a873b23b61dfcb118d551a4a352c0f18154816301b46af8d271a8e02c468841398dba1b8429d85a5292612fc0c28281006a04ec2a1916d027104ee019806d01a203ac02d87350e6e1d8c8ed87430276357cb098d108277588c12b8cea8273141c3d740f3823201b436386cd0272194c0ac8391006a03ca09cc06d009204040b5818113fa04e42488d70827301b409d8d63027235fa09dc06d0276357c6938d6b1a22140417b81e482770114afa8735027235ec6958d850a02096209cc6df0dc21b8c23a973d09be05340d895f50e6e1d0c019879519e24d3467341018dba1b842d285f30f5d009637086e302720094082814a804b1b7437081390afe16942f985e70092004403686c7020212446b18d7d1ae206a46968d071b160ba414081d5082205cc3d482bf004a0a9a080c6dd0dc204e42bf85a50be60644319806d0d8e1b2c080828101e60afc4be813b1afe35ec6b08d2b1b06353417480dd03aa13fc1bc413b8d2e01b438384270dba146436f86cd0dc21c2c23a8f3d09be0734a3383050d620f3c1764101832200bc03689fd020235ba09cc049002200cc0c8802f00da05ac0be815913fa04046b884911af635846c28d2b03aa0982080c6df0d921b84385847509a21a02008c191005e1b7c37086e31a7201240808d3d092234ec23a84d109be34fc67484f90272343403f8cfb0af6350c0088d22827301b469a82e90dbe1b8c0ef93ff1b4639dc67d410180da34d406e86531a6615fc686844b02e2348a025ccfd2e2a001201ac16b00da06040be8cc919fe33f4681856919f100be1468277006a35bc66a804500da357406e86df0dc21b8c00082e723ba0bd42388d71097e1344062804b1ae600bc15d84f90fc2295469481f303ee369201accd5006a040413b8001027233540368d5d1af215dc2bf8d771a26140c0f080d904b904e636f86c90d8e1b74a1e410181be33546b880fb8922012206fc6df0dba268a062cd6f09be33ba036c06d0d8e1b3406280df2c1a01b406283fb01f6059c06f81910afe15ec0f693b481f7037c062806d03221b1c366838d0832580a06fd6350189036609c8d12818b09f414a806d064a064402480df0182032c24580c50526036206fc06d0d9a037c0bc927881bf0644024829500da03ec0b583b10b36292406f8d7481f702f414a806d065a0c9438381010bce0a241498d3719aa03ec2128d2903624c9c5ce40fb8e0e1b74370870b0dc6053c07d406d82761b3436e816105260664078826b267e01b206fc2890c6633540008d3701be124c9218d710e6a19348ed947b1af106660c88049052a09f41498161027618cc6ba8cd50002037c24981991ae235b4326857f1af2344c27b81dc833306b4a0141618332064409d823103de07ac149829502c21b746898cd51a5205c4029416180921b7c370859b149205843d78d750912335424a84711add08c6190840a83330a4c0c8813b0dba35b43668c1929c504ee09d816703221b340cc413b8d8e1b3409d82fd05f6487a0d7c4bf0ad504ee0c886cd0dba09b491481ed02761c1c0d785fa83db1b7c370870b01e203140608f3d0a7d031636486c7018a198a0d7c1910d9a15ec0ccc2931ee5064636e86df0cd905e684b9378827333540b88d2881f704842c140d999aa02b66ba84931ae101b6a718d6c80930b54024405d87c21182024c06d00ba01240c88c2f27921674217405d80da006402486691631012606c8049015a2f9409c805d068a2efc0bc95150565017602480ad00322c7c0bc82b3122203645d9833527be23fc1aa822d089204640cc805d01f627e20ccc019163e01b453a81af1bca10bc2d18c34827301245bb804900322c7c19986eb02f20acc47f94591d7a11242af8547023215bc61a400d812a21cc0064049809202b44db86990dce036400c8b03292e1c4c57983d91fae4a0a024c199136e1a6437380d905764f7c67287130e2208c40f1824f0d66012417982c505a6000c8e0825a815b01b4056896c81b305e4159826301b258a456a40d985660a84435826301b203f44db81390d321acc6f48e8b06320b441f491c103d903f637385ff0086399c75e83e5275a10547d880fd0d421a7c0b6822e85430accb14826381b2006458f8aa9209e26da06cc06d04c61c6c02682a1163e1b9c1d980d9136d0b562ca806c854301b423e89b7054221ac56a82c58d321b9c38986b10e22078c12786b305e608fa150c4a100d9098e55e817905660064b148b02827317fc34c86e70c7a13fca5640ad936e006416280ad0e1201b436e92ba815b04e40568b0304c60c543478aa884c71a3c09c8aa9015a2c0c16a93af02722aa458882a104c60d1403686f30dba0f3c1e8829b056a19d40c394550a8e064c51d89130b5a2c4a16ac0ad02722c0c16a870f20990b5609c80ad28322c0a131c0ad02722c0c3478aa904c65062162c139163d0a8634780ad027200645818afb15522c7c1f09419136d04e60cc868f02724d8c56a4139815a04e4150868d17b50a864db81390d1e0a843468ac68543413409c86990d1a01b43348c22827326dc347813900da) (ReplayFast.packedGroup 6 0x356062806d0066300c0578b8b07ca466464b40c580da293400c8a3d0066297c54680ad800602ba036c06d018a2a3c37980ad068a3a02062c3d900da00cc52f80d5018a506451940c5801610041ff83d90066213c0578345274e3cc48a38029176a02c66f48a8a80db002c06a80af00660d1403680b11806239456080d907b20ffc20093a71e62451c0148bb51bd22ffa058c3450162325c37980dd00160354058806d15be250401980af068a0f641ff8401274e3cc48a38029176a37a464940b181aa01b41a280c501623ffc1b140d9868a0f4472086f301b102c65738619016103160ff80af018a2b9c57086f3082a0f641d192b5104a2b8c12986e7140903761e88e4101b30e8c1c5406d815e00cc00c806d04924c4c583406d806603649b1806d2626413c8548c9081b3300c9898c9681ab006459c80d515ca436c9b18c9a81ab00cc6008c95151a03160ff92b71fad02c63358ae0815b0e8c547406d8cd62ff202fc00b229900ce017805f0066006459d8a8f00da2f1419a802301a901b602f962700650186573801927de2cea02fcae700322cec019805f0186327202fc23327be483c123969f178900ce017803317162a3c00c81a31675012e00c8b3b26c62b9a019c02f003200cc59d40459ef202ba01ac049147e0282019ca8f171637f463b402f8b32167402480190b2a00bc1248a870076370c22c92b2805f16540248019006600bc51e81fd1b7a2ce2017c049006a29ec1c9802e806b01240fe80350a6a047201ac0491b7a0e4c63a4033815e01243348a131ef22852017c66b1511009630b8027056e0d2c1b683091e21004607282010be1002e008800b004a0a3c14b817b050635e4000857f005e18e46b840258066004400586c70dba0092019c5770066002c024851900aa1ebc23b84988067002c36f86dd0cda0a5c141828f0c6600440368d371af2344c6bb8d751aba0004175850303c20394177402f801601b4a3b8d371aba0004b8a8cee804b0a0c15f40138076377c124401180220a5c005401180da35740088d7501ca002c36f86dd0cda0a0c14786330c9a000469b8d7105ce5c5410884f319de079ca3b817b1a52074c68940118a16002c077806d1aba1b7c36e853f051e037c3368d371ae20a0c31980012e2a588c67780c50f2e58ac21687c3278a35ca005c0490016009400886df0dba004c66f8cd1005e33640198ccf0cda084431996212e2a1e5c66387c32c1e4af466d8cdd09e60a42019c0132c3900be009961d0022004c66f848f19b61b7c36e866d0c9a338c27b8633001603940128cd1199e15fc11d8ccb03a63332009c00b004a004403686df0dba58b40098d53005e36042488d890cda18cc6ba828d0afe350468c962323b61cd492181711a5d00be0088013005e0a346ba402f8dbe1b74008866d0c66583c6c480251aa6002c6a096232e2a1e5c67a87c3257a59646c64013804a125424980131a9a583c6a7401389261254009828d1ade1b848ee8d708027002c24a8025002201b436f86dd0dc20a64336801300664aa469d40138c660b9c249849500da58b4b11878f0f22476c8e087430e6a490c00991fd0c9a15fc6c285771a2a13dc1118d82802705ac36f86e10dc611d4b9e88db097e095cb078d0719e605bc95e8d171b0e15ec90884f11b16085c6be400b804a004403686df0dba1b846b38cd31a8e58b4005873523b6012424a84931ac2358c8ee82ff0cda34d4b1295c2801701b436f86e10dc6002c6b0802f2682441c02f80611a6a33b4018816b19fe35740098e73029e0234239402f80da002c6b086df0dc2124c9548d62804b064401280110ca60a040174033ac723502017c0ad0091004636f86dd0cda012c05885c3002200d4017806d0c660114a1b82991a6e34a46ae81591af258d4183803301b6075c17591ad02620364121404580da04ec140857f008a34d46938d6b1a8e3444281962503c9011602280dd01e6348c6a28d331a1a075c2818245043205c495840f381e6140c27d8d571b1e5c54b158cf681e703740798d251a16078411d40f381ba075c11d8d571a1e0bac0f2404b8162004401a802f00da142c96d89fd0a164b6c385830b107e18cc2e1806d0d8e1b7437086e30d96037c327836f01e604040be92c5264e318c075812119fe012c67d41018a164b6c319830b00da1b34080816b2d16101420583b91f560f2c0e7867d0272055469e8d2d1a9e361c27d825e82ab037427f81551a1a08ec687415589fe08ac6a8891f1a3904e60368d631a22347c48f8d6481e70e841bd81008163004401a802f01e604e4058413b8d8e1b7414082be82730044017806d0dbe1b7405c80cd06060c1c2a185f30cda350c6b48d551ab618ccb4840f3805e01b436e86e106d258d414c83a106f616942f98d691a6235543f28d1a816301b436f86dd016203cc6a18d691a6219b414086331aaa588c8ed87352bea4d2c0b88d092466346a079c6dd0dc207bc2f9968f081502c603694371aee07bc2054035802200bc66680350be6338401281d70dbe1b743368633005e333c0368cd319a25c5412f8cc709f658ac66e4035999a1b7c36e866d0c66333c0368cd30dc216940b580351996074c012829919a20604b118cc92dae1e4a01ac06d02fa058ca1b8299060e04c2008c011005e333c66b806d19a606443198ccd03aa)) (q (ReplayFast.packedGroup 6 0x2c97641af80164c5a0d6c00b1d1906a600583ba8347002c4f241a180162e920cec00b2bb1066600594e88323002c97b4185801654c20c0c00b29b505f6005915e82f3002ca1c417180164fd20b7c00b25410586005917a82b3002c8ba415580161c320a4c00b0db504ae095835882772d5419a8bd882730ad40a1412d80164a4a095cebd022d047600586d51e4d04463478fff1fae0ac4151930d096101e6005908f08d659ac34884bf00921824146824b0482199c19b82772d960a2c00b956321a20004a6d8107020a12bc3de91af05ce067413c859306ce367405c80d10af201e47d186ad134e06d41b983b9235a475c8fd41038cce03b6235966b2d8e019c34880ed0966365a080c00b16f103ce066881681bf0ec42c34011916e4fdc00881d70395018600594ba808b1d0c0d7402f8bb606840a4401f803e0184017804480c3018406f84bf003e01242ca81010a4214ec079861908ae082a079c01f0b2a037c02480f308aa19ac63840f3803e165406f84bf01e50406030801f0b2a040406f804d009209248f9803a8203007c2ce8101003e1654500410181be12fc00f80490aba1154079c3b30cd611d403080df097e012429d91170a42148c64a40df81be56b400f40ef8f7a012206fc0ef003e01246298e8701bd03be2ca801e81bf19ac62f407b88ea571c2b6807a808b30040778bff009216640228bfa81bb11a4a7c402f8032037401780df166900be00c802e815f0724a9f82dc805f037400f80af167200bc34c8110805f037400f8111015e1b9c1ad80dd005e2bd400f8b39074602bc6f4801f0de603741ec83e1104a2bf2017c01901ba2ce4057802f28de2aaa017c01901ba00bc57e8b39057602bc37494970fbd00be0578369081e00bc07986d7270a1a5c73340f385621a3c1e78fab0b820c2c1ba402f805e0d2c1a68369081e0ebc1a4402f805e02341b4840f18560c84a0240dd803e16740819363023a179c057801f01ba165407940dd8202037408e8203020608345c4411d803e047406e812b025a167c5c2412d825602bc00f80ef0b3e324ca4b8c948257018408e80dd015e03cc5c2411da6c6040e030811d192a04040308103005e026c06f80af01e604ac08e803b024652d41ac845b045a08a462e412b81ba2e1a08ec103005e026c057801f023a31d433480491ef231ca08ed3c90201040e030840f025a2b7c0248dbd15c9040600f812b02024d8c4cf4101805e026c00f8a93015e00bc07989c3103a1a3c194805d094903ce19983e501e64fec50093ad231e104c20a949d05ce1724081822e81e700ec9928a0e81bb037c057802f01ba2b840798bc101fb0f8463240f3805e250c19440dd815e018406e831501be32440778c990dce1a6496c93db0e2103be334801e81bf19ac00f40dd823a007a030c599003f01240308c9d1946007c630845f00322cec00f8c6100c23274573823306a61b0430f808188ae0122030cca3015e007c01a8c6080973394123401f9946007c64e8609005e1a444a4804b0c62019c1168061178a0314040871f015602945c593cf01bd02961a296b5079e44441e84081803e32740578f75192e199c0248f79048d018600f8c9d0d2218240258631045a0372025c00b009200bc00f8c9d07d62b9c34880af089211ac025915f05c6300a025cc77192e14a47bc8dbd0ac21ac435b85eb03ae1a7418b827f092d007e4a4802f003e012c504822d27ca04640408e551675007e00f8bc500c2007c5e2802f070a00640528b3a81bb00649078b3a81ab17f430d401f805e035400f80dd011a2b9c22487f101bf006459d40dd803e03740628709005e252427480df119e03bc15a8e65019d03be05780c50e1200bc00f80dd119e13a406f86a715ce18644a480d9209a300c7328143019e1b5c33686ab0d05037e0628709005e02e406f82b70c2e0d2c7f0972081bf46540cd945e81bb02bc28c91550d62339434b8015048d007e01780af14122b9c06e82b701be1a5c34c8255048e006c00a801f09aa006459d81cd023242ba00fc0c50e12252401784ed2352007cb5a8b8b00323d7c59d40df818a1c244a4802f0d62413428c8c032352139425984af2622309206ec0c50e1202bc4a4802f14ce0364358904d0a32300c8d484e5095e5a3206cc697026503560628709005e1864057894901aa2b9c5958a67184a44d41ec83d51bd2066c123970f0d2e1c4c82686e918065a7c5c540d5818a1c244a4802f011a0ac4a028a67061a44d435993a70d2e3a42052c0a52449031600592ba8067148c024402f805e166c01940b1a9960122017c02f00a604ac017803300a6167c0178a01131600640e88dc3015b116402440a9815206ea017c0b1005e006459d816b015a0064324802f1b6631da058c593006502b60178a8e80db03f4070403380da02b40588bc30066300454681ff2a2e02ba058c0b10066300c019806d003202c45d08a5f160e0cd46f28595059902c6056806d018a295c05783e1151e19a405840c583fe02bc20a80490a520b5a056c019049200cc036820f17f62a1c90680ae80db01b406c8c9500662fec00c80ad049101b606280d901aa01b4019801901be037458340df80660ccc06e8de50b2a0b3a06ed19907ca02ba06cc0c500da2e1400c8af500662d945c481ff23324c4c1ec8ab326fa105c198830d03f1) (q (ReplayFast.packedGroup 6 0x9fca2d8b2484ff082ca21824884f352845808b0f07c2516c59292d5003e111c1248593166211642a04277a89e0192135c233209a1a5c18e95fc84c700645224261a6c2091a017c185005e00b202ec05d14b1097e6478b8107da2ef212dc0ad11fd096619a833316bd095e5578ebd1569086e592823315ad005e012807509b200b400b81070435094e2908048849f0d347754243a1de0122120c6e7014103869b1806480870f94374804301c20ccc195871284771ba438983d91da6037c0294231890e12acaa3422f835a4cfa115cdd5003d07e60fc81e5068a0d92114c54d003d04e61a28148819b033409c41a182923e3c18f951d063e0ac40d040118a4a4e5400842238b0a007a10ac5bd003d05c60b881f6802f559c00b41df8d2a11c42724185855e1d42017c695096a3e64017866f01163ca20a0c49d015f16e400f40ab8622561a052c68d1ffe0d1405580a50a6e12bc0ef40a9873a06ba04ec68f1b2d01ee743804880d31154024406580ca096c032809d00f63044034801f0446166c78e805280f72a7c11180af0b260196655809d182232fc0328069249a02a40244065844601ec0298065030902be0328bcd1cb2321a03dc065179a088c19a807b197e49340248cab01534cd465d407b80f62a7c2cb80ae80cb019400c814080cb00645a380a900a602741298019168e02a40298cbf12d232ac9268243197652b41239683009201942fa85ea815300642cd8cbf249a007c2cb8c870a9202746088b47047a2e443748333003e02746088cbf195640ec2d587110d8a0f6424e86970bfa0ec48538680813b088c04e801f0152321c2a482291bf22a7a054c0a915d608a454f840f042a32ac3ab8fef02a508560548aeb04522a7c10a85a1144d08560fd811f07cd02a610a809d04522a7c2078cbf045649343ab949d1722008c6438127015108ae04e801f045208ac54f4229842a32fc2078231045209849a182588453085465f823119762bac18a840f0826000c1ec8b91068a0f44135825e842b103c22e8bcd18ca32fc9068a9e830b2a7c08f823a82a7411c71c414180f60504655809d18222a7c5a3815300a6047c75e8b91208640e20a9c07b153e2d1c04e8c11030a321c093823d02a506160b58fbe8283164c643809d182201ec54f859b00a601346d78b46813b32fc03d8a9f013a05040c281fb04c50616111809d197e050403d8a9f030a3af45c880a9815210520c2c07b045105060a083e517220d141ec8019168e061464393c924fa289a0c2ccab02820f945c8807b081e2a7c0118aeb049e32ea0a0c07b1956466454f40af9bca321a04ec40f08ba2f3465f809d195652ac0c395810445027603d9253153d01ee0348019168e32fc03d8bcd08ba319203dc0691822522c1184069997e01ec04e80af172201a44b48ecd14da0612057c07b00d2366c4448bcc80f71c7400c80c500d2103c04e859b042901a604e8969195601ec5e6819f02820db400c80691c0e00b204ec0af00320272057c04d015e4f9408c8240815f067c9a1409d968e25a4633809d0aa602bc1178bcc815f01846558cbb064e0ec4210923d07b25604057818700ee29742df409d80a62d1c4b4809b190e048c117823a80d3014c4b48243013a2f340cf81c7028201a204eccab00f6014c121896901390856608821502fa1a345a38b9106661c7402996bb264a0d5464381190a9a526c0e685d9061e46cc0494253842a2e44992825a842b025c608407b80f632fc5c886e907da179c1dc921924f6085203dcc67077209dc513824304a6152c2b7807b04ae32ea13bc8dd168e0e849128119039a55740b181b8846309dc1188aeb283232ea13bc277046225a404391a5280909de5c880190dd208c4655903b0462103c00f949d0aa6170c13b85ba8463103c22e8cab046209e42cb92d1144d09e61ec840f08ba0f945c8834507a2061c489801f195608c48cf8c8682df05bc6124277995630445a3818704ee007c0cf920b179909de2e393f9207509ae0628c110e3e0064a0c8b47197e067c0cb819b12d20f641f28b910b160ad415b94671e2e0ae46438449296a098e2cd8a2684c3097ca45801f0136321c34a808d1822065c0cd818712d200645a395cb0ece2e441ec93710b161274154866e84b3096465d8cbf182209845c88003044509866088709068a0f441ec941903562baa12cd48b003e05f465f8c1104c209641ec83e507a20d145c8426182fa097e65f8cbb1822319ca45801f12d2061c0cd81970b26321c2a485ad26e2127412e8aeb28320c541ec83e50e1e2e4496c858b098623e212ed0d3063d096e2c98c8684b332ec0be8c1128322bac2d3946d0562367c9d383d322c60d141a689990b3605a4a6342578a9a22dc2e19391093a1f74224856f04a704640a29225168d093e9898c108487321c00c93c9168d09065a3823ba44a2f32118c5e70b864e3c926422f833e0ac418983d310922d64988422b8b2638fc6434229953e047c0938a270b42321a111c019168d0866b428c8e842f4f245aa420b8d2a05f20e1d119222a16a48114011916e437482f850305d60042005c00b038508060058fdc83f3002c80641f780162ed20d5c00b035507ce005838083db002c3db41e7801620ea0f2c00b2a95077e00596ae83bb002c4b941d58016174a0e9c00b29f9073e00594288377) (ReplayFast.packedGroup 6 0x1c7a038c16700e2050c15893a707a61b5c1ec938519661a5c223414382ce21cc03280710d1e0ac49d3809507a6036436b833f068a0f6427e800d088e0c22038c071032e066c12e83270d1e0ac45588185297229ac7c7868709fa10f415681430842531c1d8820a84bb06b412e887300ca07cc18442738b8e467c646425d830e01c40b3939f093a0972127c1db04de007a0d6c0190019063615883d282cf059c6378981198a0634158824f0d621a5cae2416785621a3c04680c510ce1c7c0d6816684df09bc13995f8831b063466243118a7622ac178c2f122490c3e0cf8214861332d4605806d171d0c1e06580bb0182209a182c59b012d0c0e57790af16a10bfe9128bb885970d64b3c81e880d7291403581c0812f025c00c85990b260b7406f82cb164a2cc403485668597164c16e859900a60b2c5bd8b8105d301a4a5a42cb81be3af2163cebd173507a612c8354831358a45784113822627ea06fc599031207a400c819301be0b1c58081e90032164c04b818f07da1ba4a0382e8858f07a400c81890326037c0f4812714b207a400c859302425bc458d8097031e0fb475586e905361c4c34b958d00ca06de05687f083272d540938aa681bf00642c981e902425a2c18680df07ee0fe41ec841d15a2063c0c4871d0dd21c5438985c30d2e1a641748247024e51c4b8180b114f106262c981e900320484b788b1b12762a0c59882ff061a0cb420e8c8f03122b4406f818f262208ec34b903f18b600cc0c988fb0536563424041898b2607a400c81212de22c6c6478b3115060bfc186871d177a0c0c0db82cb058e08cc0c482a322c90c0e0f480190b26486404b818e858f2c6c16382cb053608ccac6806485ff00642c981e92d1604820f4c119039a018438e81e90bf603ac964817c83d304640e381e905fe51241cd95130bba49e217fc71d0646006408c81c700c207342c995210b32014c16e955d0be60e0c17e812318b600cc64642fd96a200cc59242fb96aa047c55342f79dea43d416190a285e7047c7af8a5082db3f440b6906c85e3449c2d4902885df26445784257955e432c12b42ed8df204e2174c00d05d22c940ff8b0f155e291417688fb0b262c940348b3085db1c7473042e983fe2c3c16ec68d02f90b565aa8b510d2e1a64123828b002907fe0ff8b5105aa29140fd859b03a10b56006820d155d07fe522824903fe0b5416e8b552436088a16fc1db015d0b765228249001a2abc7f58b2485ab061c16a82d783b6007a16ac249148a07fc90d8b548093125c02442d389360122168c47b00910b3e2498048857f1254024405980b2012215ec52900910ab62d385e48543169c203401f8b76007a148c5bf003d0a2e25a801e84ff12e400f42798976007a139c5e1003d09be2f1801e84cb175c00f41a5834a007a0cfc19f003d08fe2ac801e8443156c00f41db8aa6007a0a3c307028d039607281da8313032c0c4409f8442027a079c68d01e5021e037808684174f9c13941f39ffe0ca2066c0b9019907b6304833883c7153c8cb41df8eba07ca0edc4f7057906260608be0813f099404f418580e2434a039c0731b6d059e89c8a7c82271864400402fac8e09ba006cb5116aa003408980650d1e059c017860f00920ab4592818516b612d48ec86b116021464b0081df06862be20b3c11302ce061445141678d1e00340328b25055a0122089c167003e2d5444d868f03b6044c34c80d9048e0a6c158860f26c22c0424e8eab15f2008c59893310e1e0ef419881ae8227078c1248189161e082c0898b2483132d540b3827f1bd209e41234167805e1a5c0f182490d521aac2c9860f0d1e078c124801f16aa2cc42a482a11602580457c823f0b86059c522818926e21274343829b278207b20b3c60f0332226c8a781671fa607ca11fcb550e2e09fc0f6c061161d078e00f8b551136171ca5682470c1e07b434b84470e220f6413f86bb0dd22c3c150828b15f206640f181671cd107b63478b5526c2528424e8b011c2a5a04598802315f1078e5ab8407109106165aa86970d324b541234113a8b60122017cb55001a019415d8897048e1b9c2ff869919ca18fc6f494ad0d660bcc0f1827f047d0036333802f0d260032069d3d525b900be5808b55005e034c0898b50805f07b40c2802f164a2d4459882490522170c45b4291a6ae127479a804883db06145808b550046467457c418596a22d5400f829104922c040308113961e5334050402f8c120fac5aa889b16a209bc01782490522007c25a8185106a26fc945811303d900be1f5889b04de2c043048a4516aa034c0178b0f003e06241f0859316624dc424e83c105364c82017c68d096a20d48ec9265005d0ace2e185c704450aa699a8048854f2d4412480490a522d54153801f1ef21ac453b8246854f09245aa8b51009214a486a42a38cce0192150c68f05620364150849d0b62061c9d383d3068a0f648e68af885430c7c802860f07b237a4123428b948a171c73f828b16010a461518af905420a2c011829116610a861f58b250542026c59842a38dd20a8c43983f516010a8e145968116010a462a4829107d62c94150c84500910a4658085c71cfe2912145c28b161e171c158868f15a2036492f428b948a07fc2e3958b164a1a5415880d9088e09fe1ec83e11cce2c047eb8af884f3199c032804904f2)))) (q (q (ReplayFast.packedGroup 6 0xc3493c891707b20f2c1e484b70846052434b86e50079009e00585970196512405283b102ba009c30b818d247a0a2413e861281971a3405e40a5833e06141b6815c80170c1400c800b0d1a01d6036806526c6051a005c06d00ca00ac0be800b183a331400c8b5504d60624123400b803201d4096800a80eb0064032809500da01d406580a1036e2d4418a81431f622be41a286f7283202941ec816e819701d4032806d019603a40bb8f5f173105de826826b02671a6412340e9812a2d4457c94971cce091c34b81330c1e095415b81e68197019403a806d1fe6050c7f982472c5201b203ac17d161e01949b1806c801705f4015807503aa01b403280cb04665224587831528323ec41ec8af902863d44136860f0016580a065c17d00da032c5a88b0f062a4a8a065c17d00da42bc1a981190d8203a46358beb019602849b9856f0daa5ab434040e981d206ca096c6d703aa01d41e6868680eb00ac0be807500ca04b436c8331067e05dc05085491f02078a0bbc17700d90756015817d00ea01b4032849d03aa04b436c8331067e07640bb80a083b315240ec81e3964a086c1a941d988b6159442584cc83ab127403a818703aa4dc405041d5803205f40c3849d00ea01b403285b10a8e05da0c6c02d056e5c3c3438511296d05dea27814796a22c3c17e914282872d4409cd04f048d04b6096817d00560f5459583d105360db484b807500ca01b40e481c7122e01dca54882b027218540c84139add245445988f85164904b6384812d00564dac2fd412d87aa19d41b69097038e1ddc2bc814880eb067c01f818506da01d484b83d50cee0a44110802c80eb067c1b681850db20d341488075005903a622d85930141039e00c8b0e80db00ac0368019155e166c2c98209013f36cc56d4099ad9600b489a809f056e44ba01ac03500c9019e0338d96812752dcb334073860a01b601580e715e202640398adb00da024c57440e7805601cc04c868d15ae1a2c0328f8515b50266015803f0d1601940398adb0d1a2b5c22d8623033e076c148849d099101ce01580730c4621fc578808721aa2ba2039c02b00da2bbc5688ab515d21a3401f800715e2171c0cd86e9208a1c4412386970c1e01ca036c71f005603140368697028501b601580c515ae2ba412980c5013200fc9bf80a10a9200ac56b8af1158a039c24e88f300d9039e4578ae8813300ac56b8ac50d16188c036c02b00ca2bc404c8ab500da0064557409980562bc45748aef068a039c04c90452d06091a073c02b15e201945778adb08b6339412386f70c1e47c409c40cb805600fc2a481b71f022b5a05fc5fd0d720efa050c02b15b600645988c8d017e091c065817d059a0c54050806504664f3c5c08345251e00aca0c8ada8143028405fc02b15b6323464786e70d3202fc0be904d0599032e3078c8f007e00ec2e380cb093a1a0434b87110e2e3ff437483d9030e51f45c040cb807e323c01d85c70b564e7c2a386bb030e40ec1768b81000e0f9416640bf807600fc64785c7294502f605e8007025902f60aa871f030e02cc015803f15a202f465a8cb3171e00ec37483330a924c9436285b100a617f424e83b10d021a1c34b82b727da127c21040bd8336061c00c802b007e025405e8cc5191e152410b85b100a612741d892950d0e0adc9f68421061a0af435b40bd830e00fc139803f0b8e2b440c380bd17021ba4388939f0d2e1a6424e8260817b4bd401f40b3803200fc5aa8b310492055438f8093a5ea001a01fc19f016500f6359801b8e263312003cf55005607641b68095000e02ec01e81c9038e245c00d827101260f440dd803f1c4a057494a823108ce19b201fc03f0d9e24ac033403f80a64b143bb801b048e032c05e8149005204f430492571e1651dc01f40bda52a00b40f2843900cd024e00d80950db21b4c36b833f226a0c1c033824d08ce1194b7b88da807b02ec01584af122d001e7aa802b06da02cc04a81b1039200f48818007016e022407394b70c2a10f404983d107aa06ec33e83b903aa074c1238147007e22ac1af895b205100fe6d48001007e18e4a4a8fcc812700ac04a81c9007a440c00380b3011252dc21e8443016e0ab40e38f550da6531cb7b92c2800f0db400380930ac60d3415c403d805602540e381c9016602f415680b7072e0fe4a9a80931b4e30941a68d9703c6052c9c0803d084102f60e381c9017a022405f81bb062202ca05fc0950392071c05e80e9016e0db41e884210dae0d340bb81df1b2d02f6015809503b2033c049856326220e5c36b834d226a365c0f181f1029502ce0c68075016602f405f80c121120c3c0be95f883b30ad41ea83d30dae58f20c6c18506da071c89a802d07aa08ac11082910cfe15e40c04185847e09e4148416795d258a4124414395de188c3584099a892021e0cf822905220db413c951080e30264032406f80de01d4493402b80e2018401581970336021c0f9908924fe5712043d37d00e20cfc0068331005601847a1868f21120aac353402b831a01c40a180710b2600ac0388061211207240e3808711224dbc19f89b08057059c0388061211221cc065840103d650b49a1802b296e0764712813d076e11cc24081c2805701c4030908910e600ac01481df0cd9059e16b807102870184a36407180e2067c1588d9f03560f4c03a827f098e) (q (ReplayFast.packedGroup 6 0x7a417595eb03ea0bec08f85eb2b7a21742e581ca81631654011806500220286029825704660282051c3270595016604b806526be00f202bc59500920064011809b00f2002c0088057012e0164153825906a5016600580a301621d3402c40b18836031202cc097081e014c0328281052e0a4c8678e5b2202588c17380590f221e9c058831a8147045c03282ef04660cf41f68b5480af012403c80190b2a008c03280110a96428c041809700ae026c33686f50146443c05882ee814746cc0ce80630d1a129c341822f13f9015e02b81190b2a006403c80970106004405140b184660a9a051c05303d202861248f011489015e0248f6900f200642ca868d00ae51dc14a8e0105ee15c202bc59500ae014a041c0490b2a0064011800b211e19b43469683012a44d2040c595004619b4084968280f31654011801100f2002c2c980ca80f300442ca83b70161012600c801d8b26012408c801c80df40dc124401d804601e41d68595001600442a5856f25d20d3c224968300390126011859500f2002c2cb806f00ca004404080bd01060074059863315f22abc580833b099e17ac31082c100921324a7083c281072dec5928f5f15ad0206011859500f2002c066806480f31654011859700de019400885930142020c0408078810702f405190af01062c92050c053247215c404082f3010723ec522406f8b2a014c0118011013600242c9808300de48e2041c00d01063af47808a5080f3086c72a8b2480df1654011806501022e7a011c5950046164c70688ab0a7600442a5856f0b2e18bc029806f01960edc04d805728ee0a5417b906d15d2080c562406f8b2a008c2cb80530b263834455853b002201bc04d81c7026e54841c1406f8046165c2ca801100de152c2b7862b0b26383429d88ab0c4a0a5c0dd8667009a014ca9e83832a42074c2c0913b021e0d3c0d4817901925c82037c5950046165c029854b0ade18bc2c98e0d115614ec02b9477052a41b46e282f720f5015e7b48e4f02e641b2011c5970142008c037828f00ae04fc03c40578b2e015c011c06f0d2216540508733000e008c076406f8b2a040c2c988ab0a76040409e814501420044092806f0c4e18b414796cb000e01c4b2a81a2824b0a3405041038c5e0282080c0a10c5e02842cb91890b2a00442c9853b1156032c026865b2d063cec0f6828d00e103a65cc8ed31549037657c8b55293a2c3a065c3b7021641b2058c40529c6443a050c56d05b1008e008854b0dea56dc0c0815906ba0d3a008c0110cd60044061801100460284a22854b0ade037437c915d0291028600880190b2e008c2c98e0d0216014c29d88ab1e7e48e40fa93f70ba9008e00880230d22009a038d1171c9e03ec88f40238022152c011860905d9008e08c85930046165c0298019019601c4587824916a2080c9fb4071a44a2ae41078ba7274a2f52008c0190b2a164c0328011023202c401180710b2e014c06a80a1049103568578ae9158a2ae4b398af0816742bc05940bd95d242bc124407180ca1be4011854b0b2602f4038839b0a7622ac88b810101020352038c071017a152c008813d0b26008c37c826703f1035610d90a2819b0204065c2ff164902f62b68010803b007412340718b2e00442c980530162008c03281190a9602f4a2780710492291478081fd057e05d205ec119155e02ce9128ab88163164c011800b00ca004408c85971fe6091c56883030216059c052c2bd0be101c60528277148a2d5477e82b300e10296032824927de083a050cb55160259cc587407184ee2d5459282530bd6170c2e38141099100462ca80710b26008c03286f90a96165c2b7801900a611240508aaf10fe21ec57482bd014601b455c920f0022086c6c994f901aa0522051c0531e0228e2050c54b0ade11242c9806500e2006401180a104920af405180d505d9028e0328b0101322c94267905f05861882050c54b04ed01c601180650a962bbc00c807081332d445578b55013248ac587409985ba00f2043ceab2c020a6c06c407580161a2c0034067823608b4831875f1e9d010e52c8127177900fe30481a1255a1daa00ec8ff00c9001e003801d02fa02f200ec00b00ea00fc00380a1012a007460d8b6b00322c3c99280531c4a010c5f5806900665554a4684ce8087182404c86670966119c033401d807e001c050801d00ea15240438b990086136a043c00b05c601b200ec075012a002c0368c1d198a2e6c18a801916aa104c75e83d9023200740588c6e80eb002c304834500ea002c333836d03b901d60438345032201d2043c609001501d60cd8197030e001c050803f012a002c03a939715a21c7c9b8849d005a055ca3380a309c901d60cd803f012a0632003c00b0206002c013817d000e066c01f807506960f341e483012e5101d6066860903360254adb9179079606341808182804f0e549bf400b804e0064005807480e3513c5a8400b804e002c38f80c4807b013415340278016006401380cb0a960a9c13b806c804f0064568806d00ca009c0408b7b1ebe2c92013c03d0016009c00c889b04922c945a8808716aa171c45b4027804e002c2d2403d80ca1fc403640278016165ca2480a500da009c30a803d0142001c059818726e2127434383cd039e01c201ec0270aaa00ac00586150b2e032ca2483b10e1248f40929447084a) (ReplayFast.packedGroup 6 0x6404b86890019025e00c809b013e001c55c8007174e2c04050868d012d028609c8bd8813f001c5ec809b07d6019404f82470d324f7c116849f0d45027e0038b01013e20c49f2409f811a001c580808b045a55ecaa786a327ca0464a31826d0dee487a04dc09b1989001e34680068137136c60d807501fa2f52045c07501150246374809102661c4a049c7130d2e4bbc14d958d1eba0192045d4e30126319404540938116024c5ea409784d60a8a049cba716be000c5ec408b811601d400c8b008117006404540918dd21c4c34b8eab05362d82045c00d161e2be45a883db28322aba044c2cd14d239640058ba6810749440294081991e2e04b40803a80fb2b4400b4079a41e010c1ac406f9cb22a92035c06509023a12033c8ab0d61015e1788eed059e013e89090250b524472017cb99005310747374025ab52005e0158017068a4e9c0128107005d009601294050d4e0a1401294050d4e0a1c0dc8017068a4e9c015810d005d00960158017004a00a41a293a705623f2c3478095005e045408681712e4255fc0dc827b04ea031a017c345274e0ac47e58f2f0d1e025494a836b2e42038c0b84025868a4e9c1588fcb0d1e02540838659005a4a5401297210dee0682014c017068a4e9c1588fcb0d1e0254015802f0052069402780910176024a027c68f012a005c0178345274e04547eb837b0562022cb5a8111095e1a1428a93b2805f0ac4015802f004a299c016402f868a3f5c1be92950341005e158868f012a013c00b8341048e3064aff86ab069a0d2c482813103bd005e02794a9005600bc158868f012a019400b80c72d8608b45339135183201f200bc067009e17041ec802b002e0ac400c8abb001a1b5ca82869700ae1c4c10c4067809e00ac00b82b10d4e5014a0189b903d60a1c142818b0371013e0158e71007f0ac41e7834b069a40143478095007e0ebc048403f85620f3c1a683d300ce401200bc2b10d1e025401f86d7069a1a1c02783d31ce2005c033c0b72bba09e489a404f856200fc36b868f0d0e52a473880178d1e005c048403f85621a3c615937d137202e4a01830b2d86501434280178966005a017c1ad06a20034017804f0da600fa02bc0571549017e030800b80ea002a02cc549017e1b12008c15106ad002e0088015173200240058df11d790056008800b06a2002420e800900162b4404f8011001600545528c1b0b3617e40294015954a306c6598a6f02a5004602c8011002a0d14005835100be002c1ac8011002a0d14005822d04660f1403296470c1206ba02fc00902425a1c0b183a12a36506202ccad1002b002c00a8059156a2bc40018ac480b3002c1a8800900b2008c16340598016005402b805900be00245c08f6500c9017e1718b6a80b30d4400480032d0e3af202bcaa714a2000c5344015802a002c004801100ae01641ac822d0466019416c84492aaa2a0c33382470d3252b42e3803b04762e0202ccc8f17365554199844906ae08b411982d900c9015e0058015058e0c140088015001601361ac804b84660194120823300ca012433388ab00950126111828b0b86458201ec06911f50056005800921f6002406f961106a2063c01186e9002a1c442e185c704464374013cc5b024e29e200ac0090d2e1a64123866700ca08cc3f8861d09021afc00a849d115e0a2a011c193191d0046004800b21f6027a005c0190022002c0048a45155e2d54011824903fa014c11e8af90dd200f401385ea807b07f40298b5516a217a42e3804905aa00f447d8b2480931c4c35a83d9121100f65a882d52c5e2c94033806480470c1400540118016004438e80df018a01aa008c249014a2d42005c009161e07fc2e18b31148a2abc5aa949d15f22d449898315283208345a183d904ca467c0c381b511f23ea2004c59500160044026800d001208b4011801da6be0192008c34700170064004802304a2087c10e80230b2a479c3364009803200240058595007a026c00c800d003a00442cb80530092175406b4049857a07d4816403d8b2a007400c8009001600f457782bd15d100f601180190b2a0074004800b01c2009e12482bd16a1002e2d080968013165c01185950016002434a8026801700442ca802300ca00740058593076e01bc08582bd291240f2005c5950046007403280110016164c03782bd29122d449078bd4803b00642cb8011007a16540118057003a164c1db80650e3e042c02f80a1207900f62cb801d0092016434a84dd0b2600f46e040598b2a007402b80ff002201642c98dc12ace046401e800d03d2017c193808101f100f608c80230b2a004401e4059812e012402b801d09be112401185950022380403280a10c41015e00e80490046165c02b805909be3bda02cc0230b2a002c02c809b0b263704524813d00f2022471d854280f3002c27581c905420a2a02cc4dd09c2134c2c98dc1027a292438480230b2a002c008854b03920a840578485119245b202bc5950046026c0088049003a165c2a580530016019402b84dd09c2134c2c98dc11492046409e81c9054202bc2e180d501b9015e2cb804922ae00442cb8595076e008c024809b001619b43ce829901e255cc19782f92bf901262cb8048807b04ac01e4049809200642ca80230022014c03c840f012e015c02c808301620aec34a800d1c0251dc07486b10d6e))) (q (ReplayFast.packedGroup 6 0x1c00c8009153a2a042ce8033815a195c2b3402f800e1c6c2148327000e1c6c2148295000e1674003802f004e1c6c3258019001219ac23a80330296041c48b40338a7600cc78980358afe03ba019c53b00120d840899116805f56b4003402b8b3a001a014c66b000d009e2cc80068047009c3468007003216640478023004f25b40034023800e008c1d9871b084a07ac1ec8027065a0c9418686690af615d400c859904921adc00c889516962d4c06786e7207609fc0574027800e0ecc91e4023800e04bc2cc871b076610a414a8023018a14ea012d0a324d643d2011c0071d061c14b58401f8b8e076a00ec0070de2170c2e3859127a202ba00dc0a70491005e889853a801b00340e14015803219140a78f368023048c0ba400d9dda03ec027400b8cd2001e0048019002a002c0038011002a002c5808b31013201aa003c01900222c040038b55001a030c345808715f100560d680118036004400f8ab9001a0c9c00b820f000e2ef400a8a5900862f6400e822d2e5a01dc0e081fd00a60ec421083d91bd201b200fc00d15a2005c00a801f00762a5c6fe8b8e803f0054006800b15a20d4400382b10d1e007c011829d01b21ba4388871305660f64013803f0a4a5104a02401f801a002c56880a280370aec005801b003b00445de80151bae296200dc011002e001c5de801514b200745dc801b007900760088bbd002e083c00a8043000e2f641a8833d057a435478d8048802f0c140064011866a00441aa8015001a037cb084011802a0d440ca801506a2004401192248023179c1dc801d0022097c0408b812b02076c00b401180222b6c00f800c803b004400a800d1cb228e400e801fa41e08cc0618064803b001c00a80111cb228e42f38a510dd25a041f6804d012602440134011801a0ec4193801f0022019400686951eb60aec003840f003a0af403d822d0d6224d464792910d2e0b1412a82af005e091c08e81f68023003419386951eb60054003833506a2199c4968247057a00bc67281930021007e00385e7004a092c333801f048e31bc34c8066804b179c00683b1037d007e08d8006802b001c006801500c200ac00f820f11aa2f6401283eb1b8a006c86a85eb03b6170c057822b01a5009600a802b003e2ef45ec800d00c2083c0038065004a2ee400d85eb0b8600a42e3849d05bd00a622d87dc804b0054015801f177a235400683270d4608b4012929d00a5009619386a30d2a023417083b1010a4f9421093432b46041c53582a1075e08fc12a8051015d007e7848015001a0c9c963829b2442061c1da4015801a005446c801f066a001c00a81b1001a103c34580c300520af4017801124a204a401285eb0be208b40eb923105b21124169402f800e323c0438b80805332d40438b8e804b483c00fc00700ea06c4006840f177a2ae41078bd911a20af42f590d50b86076c057804b05164a7414f8bb88037083c2928bb8802b0074032823300f62b6a003c01b001601f45cc8015000e0094116801900522d4200dc4db17aa32340378c8d002a331400d8cb3003e39ec111401f97aa136c00d8c8d001a005466285c323ea2e64659833506aa494408c80532df209a473d826e80370034646805f17aa00645a8859b0105005600680150186006a00ac00d003232346358b5100d252d402983b1002a01840df401b801a00646468b51002a0184659868f057633145cc83330dd201640ed801b17aa01cc012822d005d006e90c8017a3ea061c2e1801e802b00645a8800b17aa0cd400a806529120d4a00ac00b17aa00340618b99198a1ba41f68eab07ae006a006c00d09b60054019800d1be2489400b8bd4802b00cc00684db1be248940058bd4801b005401a800d0066022201ac00d06a200cc00a9687244a005c5d340158066003402e8015002e01e200ac05d006a003401980151bae2a9a00ac03300ba003490780350006375c1ac829d002a296202ec0350066003402e800b045a0d440458e591b862ae422482d90679022e5538a59245628e202ec00d0066005c347808b00ba2a9a045c00d016a00d601a800d00662a0c647801715b608d404b4035801a0d445de8035191d0036019826301ce006401981ff0b8600345578b55295a52741238af92832083491583d903f62c047f1805280db091c333807b00c900d61668033150648345984033811600d460e809b191e31bc036803315e101b600b8bd900322d5409d920f244a08b408c806d061a4b1c14d94e7038d01b600b8bd900322d549128119241e494460e8c6507be02ac20b81cd038e01dc0c3922104260a6c15d81b1035622cc152871f00ca1e7c2f394110efe149c1034035803200d4036809515722abc0af8c64812b027c01a806d001a06ac38f8095177a166c1748052812b003407e8094813f025401a806d01162c9407e8bb8812b00d4036809b158a2e9c00c8b0f241e08b491281190d1e071c0c3922105360b6c06c849e806b0aec005809501162fac04d80e7174e483c1198034812f0b8c032409580ea026c045831508260f845dc80338066450a045c09b012e006404f808b161e2d549158aae8117025c050925100a61a3404a80a50116483c11682d92266182405440a5812e027c3468065014a08cc56d8af1158a0b94058c0ad0c35029690780968143027c04b809b191e0b349158ada813f) (q (ReplayFast.packedGroup 6 0x440048029018a010a000c02b0012006400182831c86052c0009477052a00140e68016800b000c1b48f59000a426c7a24017802a00ac00480190026400c0254011802215fc001957f0506001e2209337001e000c2bf848d018251ccabf82250dae15dc00680091b9a3944a858e53008e078400380171c925cf4016401780ce039413e8e36802315cc006800305da004400e801f1c1100462bb857f0006141c28a8011070e0a0c0068e512a16394c723870f002d007e2b9800305da4f442bb857f001a00ac1b4801922b600e4246842b003a39246e68e511b6a010402381e101ee056c3b282050422084c0008e2d013a204a00ec019005600e48ad93d10aee15fc004947700c6455c273890300ca003c1b08023011e06f49238df302460f8402e400d801a007499b853b0a72461c12a401d801a15fc015800f057e007401980c5276e0d8200ec00d001200a4954400d8052003400dc53b00660312006c055001203bc0198024800700cc0148003005654842bd857f004e002400d801d02d25cf4077853b04460804006401d8052000c01595210af615fc013801b019202dc52480ef049e01a402b401b800605eca908019005e51dc0048027038a00548ab800f057a114400c8249007626349928a4e800700a4015801b006a002c0138003008a013401b804e8007006c01a8009004e007c0058003143e0074a4e4003803600640e880350012000c00fc9c500f6270200dc0270012006c01e801f007500f601e80350016080c00e85ec803700f401a800b0dd20f9400d801d0e29006e00c80270012006a01ec0270012002c02e803d00be096c028403d8012017401380350016012400e806b055200fc02993630bfe00f4791806f00b501ae154801480930064035804905660aa2025c2bd0d61006e124801b1d79010e29d8242806b01b401a8027002e010c65e82bd2729010e0138023008600d400b806d040605ac025800900e201bc0398ab7170602b491d40739ebe4c9456e406f801201ba038c0090032053c4cb8f368047005c29d8023001d01be00c8e6280db01b40158a2880db00ac004807b1419012e0218019169217fc00c800901622cca021c00b008600240158a0700f6288a021c00b003232e45a7800900da322a01ac00b00320024015805d006a012c021804500db02b4a5a40358012017412d8034802b0064004802b002901ae00c853b02fe003a00fc07b1719007600f801c80d3002421b847080cf01a4129803a802300444b84007881a001a032c0112a110186379800680bf0044603405d80220b3202dc01117d10166008840880a70044607405180223012027c01113c1013600889da80970044585404980222c32022c01113bd010e0088c0c807f004460a403d80222b0a01ac011182500ce37f800680631c14003400f800e16740038599000e0044836800900663da400c800f0062130401a9117015a19ac40340358892001c008866b0cd2263c47f8610806300ccb27803520da00240198f69001e393c01e8ef5000e036c018866b00b611d40228736807b00d400386ff0cd6002423a84e302a900d683680331ed2593c72780710afe25447e84033800e00640199117006a003c335866927a20024089868d09c900e624680091ce500d608c8019001e074401980ef28ee0a3c14a8ef50506428c87a8001046e3af49334033826a316400386fd0c4a0602007c00f20d900960628474801f00640078e4f02e65ac47b4807f0069003e003801902d600940b68f692ca643d4a3b8ef500c6034405d8009029604242ab80f51ce616647e8804705060a3c00781610002428c88b911f04225c541738039085a0b4411382c8804b001c00c906d02d600bc7b480090b32006ca3b81fd04063bd4141828f052a0094000402f820a00240a54023857a31b200bc009000e19ac01d8cad015a001c33488ff1961005600886570029004600383b3000e00240178023003200ac0a7866b007a195c0088a81153a42bc0568a371ec6564c23a4011800e00f40138009005619ac0118017144a321465481fd1e02004415f8dc2802f0064004802f005600f432b8017004600cc75e8b7e80670064004802f005600cc01ec03f00f6001c013802b0cd6002c0178043007a288c6538f011535010e003802f0056009c335803f0046103c15e8a611b5e286a01ec007007a1a64017802b0e36009c004866b0032201c0a78f691eda46f4214403d800e00fc013802b0cd600bc01e825b145232b455082bd1e0100fe0048027005600bc01d82bd007e28347808a84807f009c004803b057a00ac005802f19ca281c7808a7e807b002c03d8cb8802f00ac00384a3002e19ac004802f0032053c01f8f6900860af401e8049094a2ea45eb81fd056617b2024c03f244a008a021c009007e009c0118db3007500fe0048027001600bc00c80130fc6265c32b8037857a339200bc027000e14ec00b850909a2137c5249593007e4ce401b86650c4a365a01bc421005e0024b9e9671034e464c01b403f800e00bc29d959301e500de224802f00320024b9e9671029a576c2288037146a3a145184017800e1c6caf680070cd200fc2838e2327a248f400b403f949214ec0178043247a134c242803e8087010c1b380f1279a001a021ca490a7600bc270910301d6005c8b68507007f4d140068214807b) (ReplayFast.packedGroup 3 0xc4013800b00020a3c006802b001200640038db5000a003400180071b6a0da4008857f0aee4f446e68e511c9a011c07b81e102b613ec8f5800f1c4614e48c38e371bea0914729400f801a000c0008007288a0044030857302b2004c72483691b6a15fc6e680f70aee39440f0815b0eca1f1c9e88e4d2386003a009c009086a11b42e6847080230004004801b01de0044317973c8023006407782f50c5e59c47448250800f00ac001800d00120da400c814f1ce6052c0d88021033205942ab81072c82292c00393b31b9a37840f7805907722e5a002c0150026400c15e8e530472003a000c0010066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39684 : (runProg 6 (evenMask 217) (s39684,get4 s39684 0) p39684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h66 h80 h84 h94 h100 h107 h108 h110 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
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
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have good : Claims4 f s39684 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3976,(R Z7301 u80 80),(R u1 Z3 1)⟩,⟨Z776,Z4860,Z776,Z776⟩,⟨Z1591,(R Z5629 u120 120),Z1591,Z1591⟩,⟨(R u57 Z2515 57),(R Z6790 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z269,(R Z4251 u127 127),(R Z7463 u80 80),Z269⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5018 u120 120),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1789 u43 43),(R Z5772 u60 60),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6890,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4490 u100 100),Z7700,(R u1 Z401 1)⟩,⟨(R u71 Z1167 71),(R Z5338 u60 60),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),(R Z6130 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z3115 116),Z7017,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u108 Z588 108),(R (R Z4732 u60 60) u127 127),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1379,(R Z5471 u60 60),Z1379,Z1379⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6610,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3475,Z7158,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4023,(R Z7353 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R Z4887 u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5655 u100 100),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z6810,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z307 7),Z4319,(R Z7525 u28 28),(R u7 Z307 7)⟩,⟨Z1028,(R Z5046 u127 127),Z1028,Z1028⟩,⟨Z1876,(R Z5830 u60 60),Z1876,Z1876⟩,⟨Z2843,Z6911,Z2843,Z2843⟩⟩,⟨⟨Z453,(R Z4542 u120 120),(R Z7751 u28 28),Z453⟩,⟨(R u84 Z1209 84),Z5366,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2041,Z6266,Z2041,Z2041⟩,⟨Z3317,Z7056,Z3317,Z3317⟩⟩,⟨⟨Z638,Z4777,Z638,Z638⟩,⟨(R u84 Z1428 84),Z5513,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u108 Z2281 108),Z6724,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3524,(R Z7197 u80 80),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4067,(R Z7403 u80 80),(R u1 Z45 1)⟩,⟨(R u84 Z894 84),Z4947,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1701 65),(R (R Z5691 u60 60) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2636 u52 52) u179 179),Z6834,(R (R Z2636 u52 52) u179 179),(R (R Z2636 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4376 u100 100),(R Z7590 u28 28),(R u71 Z326 71)⟩,⟨Z1082,Z5239,Z1082,Z1082⟩,⟨Z1925,(R (R Z5866 u60 60) u120 120),Z1925,Z1925⟩,⟨(R u57 Z2946 57),(R (R Z6936 u28 28) u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z478,Z4624,Z478,Z478⟩,⟨(R u121 Z1270 121),(R Z5400 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2080 u120 120),Z6382,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3372,Z7082,Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4803,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5560,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R Z2347 u125 125),Z6745,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3649,Z7241,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4116 u60 60),(R Z7437 u80 80),(R Z166 u20 20)⟩,⟨Z943,Z4984,Z943,Z943⟩,⟨Z1735,(R Z5730 u60 60),Z1735,Z1735⟩,⟨Z2659,Z6856,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z342 7),Z4431,(R Z7647 u28 28),(R u7 Z342 7)⟩,⟨(R Z1128 u94 94),Z5286,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1966,Z6018,Z1966,Z1966⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6976,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4682 u120 120),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1336 u94 94),(R Z5431 u100 100),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z6502,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3418,(R Z7128 u28 28),Z3418,Z3418⟩⟩,⟨⟨(R u7 Z723 7),(R Z4835 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1557,(R (R Z5595 u100 100) u120 120),Z1557,Z1557⟩,⟨(R u107 Z2438 107),(R Z6769 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3823,Z7269,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3988,Z7321,(R u1 Z7 1)⟩,⟨Z782,(R Z4865 u120 120),Z782,Z782⟩,⟨(R Z1603 u127 127),(R Z5635 u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6796 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z288,(R Z4267 u100 100),(R Z7471 u80 80),Z288⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5030,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u107 Z1805 107),(R Z5781 u60 60),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6894,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4506 u60 60) u100 100),(R Z7733 u28 28),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),Z5345,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2012 71),Z6158,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3201 126),Z7037,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z609,Z4741,Z609,Z609⟩,⟨Z1389,(R Z5485 u120 120),Z1389,Z1389⟩,⟨(R u107 Z2232 107),Z6634,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3493,Z7176,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4041 u60 60),(R Z7357 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),(R Z4893 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5662 u100 100) u127 127),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2596,Z6815,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z312 7),Z4339,Z7541,(R u7 Z312 7)⟩,⟨Z1051,(R Z5196 u100 100),Z1051,Z1051⟩,⟨(R Z1897 u53 53),(R Z5840 u120 120),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2863 117),Z6920,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z460,(R Z4551 u127 127),(R Z7762 u28 28),Z460⟩,⟨(R u84 Z1220 84),Z5375,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2047,(R (R Z6310 u28 28) u80 80),Z2047,Z2047⟩,⟨Z3322,Z7060,Z3322,Z3322⟩⟩,⟨⟨Z647,(R Z4787 u100 100),Z647,Z647⟩,⟨Z1432,(R Z5521 u100 100),Z1432,Z1432⟩,⟨Z2310,Z6731,Z2310,Z2310⟩,⟨Z3548,Z7208,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4082,(R (R Z7413 u28 28) u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z901 84),Z4952,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1712,(R (R Z5697 u100 100) u127 127),Z1712,Z1712⟩,⟨(R u116 Z2643 116),(R Z6840 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4392,(R Z7596 u28 28),(R u71 Z330 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5248 u100 100),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z5958,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2951 121),(R Z6940 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z488 u66 66),(R Z4644 u60 60),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u121 Z1277 121),(R Z5407 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2089 57),(R Z6410 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3378,Z7090,Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z4812 u127 127),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1485,Z5567,Z1485,Z1485⟩,⟨Z2409,Z6751,Z2409,Z2409⟩,⟨Z3670,(R Z7248 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4203,(R (R Z7446 u28 28) u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z948 84),(R Z4989 u60 60),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1746,(R Z5745 u60 60),Z1746,Z1746⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6862,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4451,Z7657,(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),(R Z5296 u60 60),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1974 u110 110),Z6046,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3031 57),Z6983,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z540,(R Z4688 u60 60),Z540,Z540⟩,⟨Z1341,Z5438,Z1341,Z1341⟩,⟨(R u108 Z2164 108),Z6522,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3427,(R Z7132 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z746 71),(R Z4839 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1563,(R Z5605 u120 120),Z1563,Z1563⟩,⟨Z2463,Z6773,Z2463,Z2463⟩,⟨Z3866,Z7277,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3999,(R Z7333 u28 28),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),Z4877,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1614,(R Z5641 u60 60),Z1614,Z1614⟩,⟨(R u121 Z2547 121),Z6800,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z295 u66 66),Z4295,(R Z7482 u80 80),(R Z295 u66 66)⟩,⟨(R u84 Z1013 84),Z5036,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1822,Z5817,Z1822,Z1822⟩,⟨(R u126 Z2815 126),Z6900,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4512 u100 100) u127 127),(R Z7738 u28 28),(R u65 Z428 65)⟩,⟨Z1191,(R Z5352 u100 100),Z1191,Z1191⟩,⟨(R u71 Z2019 71),Z6190,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z7042,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z621,Z4746,Z621,Z621⟩,⟨Z1393,(R Z5497 u60 60),Z1393,Z1393⟩,⟨(R u107 Z2241 107),Z6713,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3501,Z7181,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4046 u127 127),Z7378,(R u1 Z37 1)⟩,⟨Z873,Z4927,Z873,Z873⟩,⟨(R u1 Z1672 1),(R (R Z5669 u100 100) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2611,Z6822,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z317 7),(R Z4359 u120 120),Z7558,(R u7 Z317 7)⟩,⟨(R u117 Z1058 117),Z5208,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1902,(R Z5846 u127 127),Z1902,Z1902⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z6925,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z465,Z4567,Z7777,Z465⟩,⟨Z1235,(R Z5380 u60 60),Z1235,Z1235⟩,⟨Z2053,(R Z6338 u80 80),Z2053,Z2053⟩,⟨Z3327,(R Z7069 u80 80),Z3327,Z3327⟩⟩,⟨⟨Z652,Z4794,Z652,Z652⟩,⟨(R u84 Z1437 84),(R (R Z5530 u60 60) u100 100),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6735,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3613,Z7219,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4095,(R Z7418 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z915 u66 66),(R Z4964 u60 60),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1718,(R (R (R Z5707 u60 60) u100 100) u127 127),Z1718,Z1718⟩,⟨(R u116 Z2647 116),(R Z6845 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z334,(R Z4413 u60 60),Z7605,Z334⟩,⟨Z1112,(R (R Z5255 u100 100) u120 120),Z1112,Z1112⟩,⟨Z1951,Z5978,Z1951,Z1951⟩,⟨(R u121 Z2956 121),(R Z6949 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z496,Z4654,Z496,Z496⟩,⟨Z1288,(R (R Z5415 u60 60) u120 120),Z1288,Z1288⟩,⟨(R u121 Z2119 121),Z6426,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3385,Z7102,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z707 7),Z4820,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5579 u60 60),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2425,Z6757,Z2425,Z2425⟩,⟨Z3692,(R Z7252 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4215,(R (R Z7452 u28 28) u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨Z969,(R Z4996 u100 100),Z969,Z969⟩,⟨(R (R Z1762 u66 66) u100 100),Z5762,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R u117 Z2748 117),Z6875,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4468 u127 127),(R Z7690 u28 28),(R u71 Z370 71)⟩,⟨(R u7 Z1145 7),(R (R Z5312 u60 60) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1981 7),Z6066,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6994 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z551,(R Z4702 u60 60),Z551,Z551⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5449 u100 100),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6542 u28 28),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3443,Z7138,Z3443,Z3443⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4846 u100 100) u120 120),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1574,Z5611,Z1574,Z1574⟩,⟨(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R Z6781 u80 80),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176)⟩,⟨(R Z3927 u100 100),Z7286,(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4010,Z7340,(R u65 Z24 65)⟩,⟨(R u65 Z840 65),(R Z4882 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1637,(R Z5646 u127 127),Z1637,Z1637⟩,⟨Z2560,Z6806,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z302 7),(R Z4307 u60 60),(R Z7512 u28 28),(R u7 Z302 7)⟩,⟨(R u84 Z1017 84),(R Z5041 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R (R Z1843 u44 44) u52 52) u164 164),Z5823,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z1843 u44 44) u52 52) u164 164)⟩,⟨Z2830,(R Z6907 u28 28),Z2830,Z2830⟩⟩,⟨⟨Z440,Z4527,(R Z7745 u28 28),Z440⟩,⟨Z1202,(R Z5358 u100 100),Z1202,Z1202⟩,⟨Z2030,Z6214,Z2030,Z2030⟩,⟨(R u126 Z3302 126),Z7048,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z629,Z4769,Z629,Z629⟩,⟨Z1424,(R (R Z5506 u60 60) u120 120),Z1424,Z1424⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6718,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3517,(R Z7193 u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4056,(R Z7399 u80 80),(R u1 Z41 1)⟩,⟨(R Z887 u20 20),(R Z4935 u60 60),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1694 65),(R (R Z5685 u60 60) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,Z6830,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z321 71),(R Z4367 u127 127),Z7581,(R u71 Z321 71)⟩,⟨Z1070,(R Z5233 u60 60),Z1070,Z1070⟩,⟨(R u117 Z1911 117),(R Z5856 u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2939 57),Z6931,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z470,(R Z4583 u60 60),Z7809,Z470⟩,⟨(R u57 Z1245 57),(R Z5394 u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2071,Z6366,Z2071,Z2071⟩,⟨Z3353,(R Z7073 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z663,Z4799,Z663,Z663⟩,⟨Z1447,(R Z5540 u60 60),Z1447,Z1447⟩,⟨(R (R Z2342 u110 110) u125 125),Z6740,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3642,Z7227,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z159,(R Z4111 u120 120),(R Z7427 u80 80),Z159⟩,⟨Z935,(R Z4977 u60 60),Z935,Z935⟩,⟨Z1726,(R Z5714 u120 120),Z1726,Z1726⟩,⟨Z2655,Z6850,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z338 7),(R Z4420 u127 127),(R Z7633 u28 28),(R u7 Z338 7)⟩,⟨(R Z1123 u94 94),Z5270,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1957,Z5998,Z1957,Z1957⟩,⟨(R u121 Z2963 121),Z6964,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4667 u60 60),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5421,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2126 121),Z6466,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3412,(R Z7118 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z716 7),Z4828,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,(R (R Z5586 u60 60) u127 127),Z1553,Z1553⟩,⟨Z2429,(R Z6764 u80 80),Z2429,Z2429⟩,⟨Z3754,Z7259,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z263,(R Z4243 u120 120),(R Z7458 u80 80),Z263⟩,⟨(R u84 Z1001 84),(R Z5010 u60 60),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1768,(R Z5767 u127 127),Z1768,Z1768⟩,⟨(R u117 Z2757 117),(R Z6886 u80 80),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4482 u100 100),(R Z7696 u28 28),(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),(R Z5325 u60 60),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1990 7),Z6102,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7003,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u108 Z576 108),(R (R Z4723 u60 60) u120 120),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1372,Z5454,Z1372,Z1372⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6566 u28 28),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3469,Z7149,Z3469,Z3469⟩⟩,⟨⟨Z765,Z4852,Z765,Z765⟩,⟨Z1582,(R Z5616 u127 127),Z1582,Z1582⟩,⟨(R u108 Z2497 108),(R Z6785 u80 80),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3955,(R (R Z7297 u28 28) u80 80),Z3955,Z3955⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3982,(R Z7302 u80 80),(R u1 Z4 1)⟩,⟨Z777,Z4861,Z777,Z777⟩,⟨Z1600,(R Z5630 u60 60),Z1600,Z1600⟩,⟨(R u57 Z2516 57),(R Z6792 u80 80),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z270,Z4259,(R Z7465 u80 80),Z270⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5019 u60 60),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1790 u43 43),(R Z5773 u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6891 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4491 u100 100),Z7705,(R u1 Z402 1)⟩,⟨(R u71 Z1169 71),(R Z5340 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1997 7),Z6134,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u108 Z3116 108),Z7022,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u108 Z592 108),Z4736,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1381,(R Z5472 u127 127),Z1381,Z1381⟩,⟨(R u107 Z2226 107),Z6618,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3488,Z7164,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4024,(R Z7354 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),Z4889,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1654 u94 94),(R Z5658 u100 100),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 Z2587 116),Z6811,(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4320,(R Z7526 u28 28),(R u7 Z308 7)⟩,⟨Z1044,(R Z5049 u60 60),Z1044,Z1044⟩,⟨Z1893,(R (R Z5835 u60 60) u120 120),Z1893,Z1893⟩,⟨(R Z2848 u53 53),Z6912,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z456,(R Z4543 u120 120),(R Z7753 u28 28),Z456⟩,⟨Z1210,(R Z5370 u120 120),Z1210,Z1210⟩,⟨Z2042,(R Z6294 u80 80),Z2042,Z2042⟩,⟨Z3318,Z7057,Z3318,Z3318⟩⟩,⟨⟨Z641,Z4778,Z641,Z641⟩,⟨(R u84 Z1429 84),Z5515,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 Z2284 108),Z6725,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3545,(R Z7199 u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z88,Z4071,(R Z7404 u80 80),Z88⟩,⟨Z895,(R Z4949 u120 120),Z895,Z895⟩,⟨(R u65 Z1703 65),(R Z5693 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2638 u52 52) u179 179),Z6836,(R (R Z2638 u52 52) u179 179),(R (R Z2638 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z327 71),Z4379,(R Z7591 u28 28),(R u71 Z327 71)⟩,⟨Z1088,(R Z5244 u120 120),Z1088,Z1088⟩,⟨Z1928,(R (R Z5868 u60 60) u127 127),Z1928,Z1928⟩,⟨(R u57 Z2947 57),(R Z6937 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z479,Z4628,Z479,Z479⟩,⟨(R u121 Z1271 121),(R Z5401 u60 60),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6390,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3373,Z7084,Z3373,Z3373⟩⟩,⟨⟨Z683,Z4805,Z683,Z683⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5563 u120 120),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2401,Z6747,Z2401,Z2401⟩,⟨Z3651,Z7242,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z4119 u127 127),(R Z7439 u80 80),(R (R Z189 u66 66) u100 100)⟩,⟨(R u84 Z944 84),Z4985,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1736,Z5732,Z1736,Z1736⟩,⟨Z2665,Z6857,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z343 7),Z4439,(R Z7649 u28 28),(R u7 Z343 7)⟩,⟨Z1129,Z5287,Z1129,Z1129⟩,⟨Z1969,Z6026,Z1969,Z1969⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6979,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4683 u120 120),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1337 u94 94),Z5433,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z6506,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3422,(R Z7129 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z725 7),(R Z4836 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1558,(R (R Z5596 u60 60) u100 100),Z1558,Z1558⟩,⟨(R u107 Z2440 107),Z6770,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3824,Z7272,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3992,(R Z7322 u28 28),(R u1 Z12 1)⟩,⟨Z783,(R Z4866 u60 60),Z783,Z783⟩,⟨(R Z1604 u127 127),(R Z5636 u60 60),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2541 121),Z6797,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z289,Z4271,(R Z7474 u80 80),Z289⟩,⟨(R u84 Z1010 84),Z5031,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u107 Z1808 107),(R Z5782 u127 127),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6895,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4508 u60 60) u100 100),(R Z7734 u28 28),(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),Z5347,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2013 71),(R Z6174 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3204 126),(R Z7038 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z615,Z4743,Z615,Z615⟩,⟨Z1390,(R Z5486 u60 60),Z1390,Z1390⟩,⟨(R u107 Z2233 107),Z6642,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3495,Z7177,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4042 u60 60),Z7365,(R u65 Z33 65)⟩,⟨Z859,(R Z4896 u60 60),Z859,Z859⟩,⟨Z1659,(R Z5665 u100 100),Z1659,Z1659⟩,⟨(R u116 Z2598 116),Z6817,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4340,Z7546,(R u7 Z314 7)⟩,⟨(R u117 Z1053 117),Z5200,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1898,(R Z5841 u60 60),Z1898,Z1898⟩,⟨(R u117 Z2864 117),(R Z6922 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z461,Z4562,Z7769,Z461⟩,⟨Z1222,Z5376,Z1222,Z1222⟩,⟨Z2049,(R Z6318 u80 80),Z2049,Z2049⟩,⟨Z3323,Z7061,Z3323,Z3323⟩⟩,⟨⟨Z649,Z4789,Z649,Z649⟩,⟨Z1433,(R Z5525 u100 100),Z1433,Z1433⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6732,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3550,Z7210,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4084,(R Z7414 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z903 84),Z4953,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1714,(R (R Z5700 u60 60) u100 100),Z1714,Z1714⟩,⟨(R u116 Z2644 116),(R Z6841 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4396,Z7597,(R u71 Z331 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5251 u100 100),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z5962,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2952 121),(R Z6941 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z490 u66 66),(R Z4647 u127 127),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R u121 Z1279 121),(R Z5409 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6414,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3380,Z7096,Z3380,Z3380⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4813,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1487,(R Z5570 u60 60),Z1487,Z1487⟩,⟨Z2411,Z6753,Z2411,Z2411⟩,⟨Z3689,(R Z7249 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4205 u100 100),(R (R Z7447 u28 28) u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z950 84),(R Z4990 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1755,(R (R Z5750 u60 60) u120 120),Z1755,Z1755⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6864,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4459 u120 120),Z7667,(R u71 Z364 71)⟩,⟨(R u7 Z1139 7),(R Z5301 u60 60),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1975 u110 110),Z6050,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3033 57),Z6985,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z546,(R Z4698 u120 120),Z546,Z546⟩,⟨Z1358,(R Z5441 u60 60),Z1358,Z1358⟩,⟨(R u108 Z2166 108),Z6530,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3428,(R Z7134 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z748 71),(R Z4842 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1564,(R Z5606 u60 60),Z1564,Z1564⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),Z6774,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,⟨Z3868,Z7278,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4002 u100 100),Z7334,(R u1 Z16 1)⟩,⟨(R u1 Z817 1),Z4878,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5642 u127 127),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2548 121),Z6801,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z296 u66 66),(R Z4303 u120 120),(R Z7491 u28 28),(R Z296 u66 66)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5037,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1825,Z5818,Z1825,Z1825⟩,⟨(R u126 Z2816 126),Z6901,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4514,(R Z7741 u28 28),(R u65 Z430 65)⟩,⟨Z1196,(R Z5355 u100 100),Z1196,Z1196⟩,⟨(R u71 Z2021 71),(R Z6194 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7043 u28 28),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z625,(R Z4748 u120 120),Z625,Z625⟩,⟨Z1421,(R Z5498 u127 127),Z1421,Z1421⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6714,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3503,Z7182,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4047 u127 127),Z7383,(R u1 Z38 1)⟩,⟨Z882,Z4929,Z882,Z882⟩,⟨(R u1 Z1674 1),(R (R Z5670 u60 60) u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2613,Z6823,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z318 71),(R Z4362 u60 60),Z7567,(R u71 Z318 71)⟩,⟨Z1060,Z5214,Z1060,Z1060⟩,⟨(R u117 Z1903 117),(R (R Z5850 u60 60) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z6926,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z466,(R Z4578 u120 120),Z7782,Z466⟩,⟨(R u57 Z1239 57),(R Z5381 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2054,Z6350,Z2054,Z2054⟩,⟨Z3328,(R Z7070 u80 80),Z3328,Z3328⟩⟩,⟨⟨Z653,(R Z4796 u120 120),Z653,Z653⟩,⟨(R u84 Z1438 84),(R (R Z5531 u100 100) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2334,Z6737,Z2334,Z2334⟩,⟨Z3632,Z7220,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4096,(R Z7422 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,(R Z4965 u127 127),Z917,Z917⟩,⟨Z1720,Z5709,Z1720,Z1720⟩,⟨(R u116 Z2649 116),(R Z6847 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4415 u60 60),Z7607,(R u7 Z335 7)⟩,⟨Z1114,(R (R Z5256 u60 60) u100 100),Z1114,Z1114⟩,⟨Z1953,Z5986,Z1953,Z1953⟩,⟨(R u121 Z2957 121),Z6950,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z499,(R Z4662 u120 120),Z499,Z499⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5416 u120 120) u127 127),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6430,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3386,(R Z7108 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z710 7),(R Z4824 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5580 u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2426 u43 43),Z6759,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3696,(R Z7254 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4226,(R Z7454 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z998 84),(R (R Z5000 u60 60) u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1763 u66 66),Z5763,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u117 Z2749 117),Z6877,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4470 u100 100),(R Z7691 u28 28),(R Z386 u80 80)⟩,⟨(R u7 Z1146 7),(R Z5315 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),Z6074,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3048 121),(R Z6995 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z557,(R Z4703 u60 60),Z557,Z557⟩,⟨(R (R Z1366 u28 28) u155 155),(R (R Z5451 u100 100) u120 120),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6546 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3445,Z7140,Z3445,Z3445⟩⟩,⟨⟨Z759,(R (R Z4847 u60 60) u100 100),Z759,Z759⟩,⟨Z1579,Z5612,Z1579,Z1579⟩,⟨(R u108 Z2485 108),(R Z6782 u80 80),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3931,(R Z7293 u80 80),Z3931,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4012,(R Z7343 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),Z4883,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1639,(R (R Z5650 u60 60) u120 120),Z1639,Z1639⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z6807,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4308 u60 60),Z7513,(R u7 Z304 7)⟩,⟨Z1023,Z5042,Z1023,Z1023⟩,⟨(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z5825 u120 120),(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z1844 u44 44) u52 52) u164 164)⟩,⟨Z2832,Z6908,Z2832,Z2832⟩⟩,⟨⟨Z446,Z4528,(R Z7747 u28 28),Z446⟩,⟨(R Z1203 u20 20),(R (R Z5360 u100 100) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2035,Z6222,Z2035,Z2035⟩,⟨(R u126 Z3303 126),(R Z7053 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z631,Z4770,Z631,Z631⟩,⟨(R u84 Z1425 84),(R (R Z5508 u60 60) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6720,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3519,(R Z7194 u80 80),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4058,(R Z7400 u80 80),(R u1 Z42 1)⟩,⟨(R Z888 u20 20),(R Z4940 u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1695 65),(R (R Z5686 u100 100) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2633,Z6831,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z322 71),(R Z4368 u127 127),Z7587,(R u71 Z322 71)⟩,⟨Z1076,(R Z5234 u127 127),Z1076,Z1076⟩,⟨(R u117 Z1914 117),(R (R Z5860 u60 60) u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2940 57),(R Z6933 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z472,(R Z4584 u60 60),Z7820,Z472⟩,⟨(R u57 Z1248 57),(R Z5395 u60 60),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2077 u100 100) u120 120),Z6370,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3355,(R Z7074 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4800,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1461,Z5544,Z1461,Z1461⟩,⟨(R (R Z2344 u110 110) u125 125),Z6741,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3644,Z7233,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4112 u120 120),(R Z7431 u80 80),(R Z162 u20 20)⟩,⟨(R Z938 u20 20),(R Z4978 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1729,(R Z5715 u60 60),Z1729,Z1729⟩,⟨Z2656,Z6851,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z339 7),(R Z4422 u100 100),Z7636,(R u7 Z339 7)⟩,⟨(R Z1124 u94 94),(R Z5275 u60 60),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1960,Z6002,Z1960,Z1960⟩,⟨(R (R u121 Z2964 121) u125 125),Z6965,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4668 u60 60),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1317,Z5425,Z1317,Z1317⟩,⟨(R u121 Z2128 121),Z6482,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3413,Z7121,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z719 7),Z4831,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1554,(R Z5587 u100 100),Z1554,Z1554⟩,⟨Z2431,Z6765,Z2431,Z2431⟩,⟨Z3756,Z7260,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z266,(R Z4245 u60 60),(R Z7460 u80 80),Z266⟩,⟨(R u84 Z1002 84),Z5013,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1771,Z5768,Z1771,Z1771⟩,⟨(R u117 Z2758 117),Z6887,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4484 u100 100),Z7697,(R u1 Z395 1)⟩,⟨(R u71 Z1161 71),(R Z5328 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),Z6114,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z3102 116),Z7004,(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨(R u108 Z581 108),(R (R Z4727 u120 120) u127 127),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1373,(R Z5462 u60 60),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6570,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3470,Z7152,Z3470,Z3470⟩⟩,⟨⟨Z770,Z4853,Z770,Z770⟩,⟨Z1584,Z5625,Z1584,Z1584⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6786 u80 80),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨(R Z3966 u60 60),(R Z7298 u80 80),(R Z3966 u60 60),(R Z3966 u60 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3983,(R Z7310 u28 28),(R u1 Z5 1)⟩,⟨Z779,Z4862,Z779,Z779⟩,⟨(R Z1601 u127 127),Z5632,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2530 u53 53),Z6793,(R Z2530 u53 53),(R Z2530 u53 53)⟩⟩,⟨⟨Z271,Z4263,(R Z7468 u80 80),Z271⟩,⟨(R u84 Z1007 84),(R Z5020 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1791 u43 43),(R Z5776 u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6892,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4494 u100 100),Z7712,(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),Z5342,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2007 71),Z6138,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7024,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R Z593 u80 80),Z4738,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1386,Z5481,Z1386,Z1386⟩,⟨(R u107 Z2228 107),Z6626,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3489,Z7166,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4026,(R Z7355 u28 28),(R u65 Z30 65)⟩,⟨(R u65 Z853 65),(R Z4891 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5660 u100 100) u120 120),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u116 Z2589 116),Z6812,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4322 u100 100),Z7531,(R u7 Z309 7)⟩,⟨(R Z1046 u53 53),(R (R Z5054 u60 60) u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1894 u53 53),(R (R Z5837 u60 60) u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2849 u53 53),Z6916,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z457,(R Z4547 u60 60),(R Z7754 u28 28),Z457⟩,⟨(R u84 Z1213 84),(R Z5371 u60 60),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2044,(R Z6298 u80 80),Z2044,Z2044⟩,⟨Z3319,(R Z7058 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z644,(R Z4782 u60 60),Z644,Z644⟩,⟨Z1430,Z5516,Z1430,Z1430⟩,⟨(R u108 (R Z2294 u100 100) 108),Z6726,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3546,(R Z7201 u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4076 u100 100),(R Z7406 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,(R Z4950 u60 60),Z897,Z897⟩,⟨(R u65 Z1704 65),(R (R Z5695 u100 100) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2640 116),Z6838,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4383,(R Z7592 u28 28),(R u71 Z328 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5245 u60 60),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1931,(R (R (R Z5872 u60 60) u120 120) u127 127),Z1931,Z1931⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z6938 u80 80),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z485,(R Z4639 u120 120),Z485,Z485⟩,⟨(R u121 Z1274 121),(R Z5402 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2082 u100 100) u120 120),Z6398,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3375,(R Z7085 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4807,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R Z1473 u61 61) u157 157),(R Z5564 u60 60),(R (R Z1473 u61 61) u157 157),(R (R Z1473 u61 61) u157 157)⟩,⟨Z2403,(R Z6749 u80 80),Z2403,Z2403⟩,⟨Z3661,Z7243,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z194,Z4199,(R (R Z7444 u28 28) u80 80),Z194⟩,⟨(R u84 Z945 84),Z4986,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1743,(R Z5736 u60 60),Z1743,Z1743⟩,⟨(R u116 Z2694 116),Z6858,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4440,Z7654,(R u7 Z344 7)⟩,⟨(R u7 Z1132 7),(R Z5289 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1971 u110 110),Z6030,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3018,Z6981,Z3018,Z3018⟩⟩,⟨⟨(R u107 Z535 107),(R Z4686 u60 60),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1339 u94 94),Z5435,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6510,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3424,(R Z7130 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z742 71),(R Z4837 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1560,(R (R Z5597 u100 100) u127 127),Z1560,Z1560⟩,⟨(R Z2451 u127 127),Z6771,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3850,Z7273,Z3850,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3995,Z7325,(R u1 Z13 1)⟩,⟨Z784,(R Z4867 u127 127),Z784,Z784⟩,⟨(R Z1605 u127 127),Z5638,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2542 121),Z6798,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z293,Z4274,(R Z7478 u80 80),Z293⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5033 u120 120),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z1814 u100 100),(R (R Z5786 u60 60) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6896,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4510 u100 100) u127 127),(R Z7735 u28 28),(R u65 Z424 65)⟩,⟨Z1182,(R Z5349 u120 120),Z1182,Z1182⟩,⟨(R u71 Z2016 71),Z6178,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z7039,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z618,Z4744,Z618,Z618⟩,⟨Z1391,Z5488,Z1391,Z1391⟩,⟨(R u107 Z2234 107),Z6654,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3498,(R Z7178 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4043 u60 60),Z7370,(R (R u65 Z34 65) u66 66)⟩,⟨Z864,(R (R Z4901 u60 60) u120 120),Z864,Z864⟩,⟨(R u1 Z1663 1),(R Z5666 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2599 116),(R Z6819 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4343,Z7547,(R u7 Z315 7)⟩,⟨Z1054,Z5201,Z1054,Z1054⟩,⟨Z1899,(R Z5842 u127 127),Z1899,Z1899⟩,⟨(R (R Z2876 u120 120) u127 127),Z6923,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z462,Z4564,Z7771,Z462⟩,⟨(R u84 Z1225 84),Z5377,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2050,(R Z6322 u80 80),Z2050,Z2050⟩,⟨Z3325,Z7063,Z3325,Z3325⟩⟩,⟨⟨Z650,Z4791,Z650,Z650⟩,⟨(R u84 Z1434 84),(R Z5526 u100 100),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6733 u80 80),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3606,Z7216,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4091,(R Z7415 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z905 84),Z4958,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1715,(R (R (R Z5705 u60 60) u100 100) u120 120),Z1715,Z1715⟩,⟨(R u116 Z2645 116),(R Z6842 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4411 u120 120),Z7598,(R u71 Z332 71)⟩,⟨Z1105,(R Z5252 u100 100),Z1105,Z1105⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z5970 u80 80),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2953 121),(R Z6943 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z491 u66 66),Z4650,(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u121 Z1280 121),(R Z5410 u60 60),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2115 121),Z6418,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3382,(R Z7097 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z4814 u100 100),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1490,(R Z5575 u60 60),Z1490,Z1490⟩,⟨Z2415,(R Z6754 u28 28),Z2415,Z2415⟩,⟨Z3690,(R Z7250 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4210,(R (R Z7448 u28 28) u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z952 84),(R Z4994 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1760 u66 66) u100 100),(R (R Z5751 u120 120) u127 127),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u120 120),Z6866,(R (R u116 (R Z2713 u100 100) 116) u120 120),(R (R u116 (R Z2713 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4463 u60 60),Z7668,(R u71 Z366 71)⟩,⟨(R u7 Z1141 7),(R Z5305 u60 60),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1976 u110 110),Z6058,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z3043 u43 43) u60 60),(R Z6992 u28 28),(R (R Z3043 u43 43) u60 60),(R (R Z3043 u43 43) u60 60)⟩⟩,⟨⟨Z547,(R Z4699 u120 120),Z547,Z547⟩,⟨(R (R Z1362 u28 28) u155 155),(R Z5444 u100 100),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R u108 Z2177 108),(R Z6534 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3430,(R Z7136 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z749 71),(R Z4843 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1566,(R Z5607 u127 127),Z1566,Z1566⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R Z6779 u80 80),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,⟨Z3895,Z7282,Z3895,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4004 u100 100),Z7335,(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R Z4880 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5644 u120 120),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6803,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z297,(R Z4304 u120 120),Z7494,Z297⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5039 u120 120),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1831,(R Z5820 u120 120),Z1831,Z1831⟩,⟨(R u126 Z2818 126),(R Z6902 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4516,(R Z7742 u28 28),(R u65 Z431 65)⟩,⟨Z1197,(R Z5356 u100 100),Z1197,Z1197⟩,⟨(R u71 Z2022 71),Z6202,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z7045,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z626,(R Z4749 u60 60),Z626,Z626⟩,⟨(R u84 Z1422 84),(R Z5501 u60 60),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6715,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3505,Z7183,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4048 u127 127),Z7391,(R u1 Z39 1)⟩,⟨Z884,Z4931,Z884,Z884⟩,⟨(R u65 Z1689 65),(R (R Z5671 u100 100) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2626,Z6824,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z319 71),(R Z4363 u60 60),(R Z7568 u28 28),(R u71 Z319 71)⟩,⟨(R u117 Z1064 117),(R Z5220 u60 60),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1905 117),(R (R Z5852 u60 60) u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z6927,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z467,(R Z4581 u60 60),Z7798,Z467⟩,⟨(R u57 Z1242 57),Z5391,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2055,Z6358,Z2055,Z2055⟩,⟨Z3351,(R Z7071 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z654,(R Z4797 u60 60),Z654,Z654⟩,⟨Z1439,Z5532,Z1439,Z1439⟩,⟨Z2336,(R Z6738 u28 28),Z2336,Z2336⟩,⟨Z3633,Z7222,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,Z4100,(R (R Z7424 u28 28) u80 80),Z141⟩,⟨Z928,Z4966,Z928,Z928⟩,⟨Z1723,Z5710,Z1723,Z1723⟩,⟨Z2651,Z6848,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z336 7),(R Z4416 u60 60),Z7612,(R u7 Z336 7)⟩,⟨Z1118,(R (R Z5257 u100 100) u127 127),Z1118,Z1118⟩,⟨Z1954,(R Z5990 u28 28),Z1954,Z1954⟩,⟨(R u121 Z2961 121),Z6952,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z514,(R Z4663 u120 120),Z514,Z514⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5417 u60 60) u127 127),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6438,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3388,Z7111,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z713 7),(R Z4825 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5584 u60 60) u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2427 u43 43),Z6761,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3750,(R Z7256 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4227,(R Z7455 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z999 84),(R (R Z5001 u100 100) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1764 u66 66) u100 100),(R Z5765 u120 120),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨(R u117 Z2752 117),Z6884,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z387,(R Z4474 u100 100),(R Z7692 u28 28),Z387⟩,⟨(R u7 Z1148 7),Z5319,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1986 7),Z6082,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6996 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z4704 u60 60),(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z1368,(R (R Z5452 u60 60) u100 100),Z1368,Z1368⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6550 u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3446,Z7145,Z3446,Z3446⟩⟩,⟨⟨Z761,(R (R Z4848 u100 100) u127 127),Z761,Z761⟩,⟨Z1580,(R Z5614 u120 120),Z1580,Z1580⟩,⟨(R u108 Z2486 108),(R (R Z6783 u28 28) u80 80),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3935,(R Z7294 u80 80),Z3935,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4020,Z7346,(R u65 Z26 65)⟩,⟨(R u65 Z845 65),Z4884,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1641,(R (R Z5652 u60 60) u127 127),Z1641,Z1641⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z6808 u28 28),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4311 u127 127),(R Z7522 u28 28),(R u7 Z305 7)⟩,⟨Z1024,(R Z5044 u120 120),Z1024,Z1024⟩,⟨Z1871,(R Z5826 u60 60),Z1871,Z1871⟩,⟨Z2834,Z6909,Z2834,Z2834⟩⟩,⟨⟨Z450,Z4530,(R Z7748 u28 28),Z450⟩,⟨(R Z1205 u20 20),(R (R Z5361 u60 60) u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2036,Z6242,Z2036,Z2036⟩,⟨(R u126 Z3306 126),Z7054,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z632,(R Z4772 u100 100),Z632,Z632⟩,⟨Z1426,(R Z5509 u100 100),Z1426,Z1426⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z6721 u28 28),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3521,(R Z7195 u80 80),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4060,(R (R Z7401 u28 28) u80 80),(R u1 Z43 1)⟩,⟨(R u84 Z891 84),Z4944,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1698 65),(R Z5687 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2634 u52 52) u179 179),Z6832,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z324 71),Z4371,(R Z7588 u28 28),(R u71 Z324 71)⟩,⟨Z1077,(R Z5235 u100 100),Z1077,Z1077⟩,⟨Z1919,(R (R Z5861 u120 120) u127 127),Z1919,Z1919⟩,⟨(R u57 Z2941 57),(R Z6934 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z473,(R Z4587 u127 127),Z473,Z473⟩,⟨(R u121 Z1265 121),(R Z5396 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2078 u100 100),Z6374,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3357,(R Z7075 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z4801 u100 100),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5549 u60 60),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6742,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3645,(R Z7238 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z163,(R Z4113 u60 60),(R (R Z7434 u28 28) u80 80),Z163⟩,⟨(R Z940 u20 20),(R Z4979 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1732,Z5725,Z1732,Z1732⟩,⟨Z2657,Z6853,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z340 7),Z4426,(R Z7645 u28 28),(R u7 Z340 7)⟩,⟨(R Z1126 u94 94),(R Z5276 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1962,Z6006,Z1962,Z1962⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6972 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4671 u127 127),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1322,Z5426,Z1322,Z1322⟩,⟨Z2136,(R Z6494 u28 28),Z2136,Z2136⟩,⟨Z3415,Z7122,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z720 7),Z4832,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1555,(R Z5588 u100 100),Z1555,Z1555⟩,⟨(R u107 Z2432 107),Z6766,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3757,Z7265,Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z267,(R Z4247 u60 60),(R Z7461 u80 80),Z267⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5015,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1787 u43 43),Z5769,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u117 Z2761 117),Z6888,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4486 u100 100),Z7698,(R u1 Z396 1)⟩,⟨(R u71 Z1163 71),Z5332,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1993 7),Z6118,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z7009,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u108 Z582 108),(R (R Z4730 u60 60) u127 127),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1374,Z5466,Z1374,Z1374⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6574,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3471,Z7153,Z3471,Z3471⟩⟩,⟨⟨Z771,(R Z4856 u120 120),Z771,Z771⟩,⟨Z1585,Z5626,Z1585,Z1585⟩,⟨Z2507,(R Z6787 u80 80),Z2507,Z2507⟩,⟨(R Z3967 u60 60),(R Z7299 u80 80),(R Z3967 u60 60),(R Z3967 u60 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3986,Z7320,(R u1 Z6 1)⟩,⟨Z780,Z4863,Z780,Z780⟩,⟨(R Z1602 u127 127),Z5633,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u121 Z2535 121),Z6795,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z287,(R Z4266 u100 100),(R Z7469 u80 80),Z287⟩,⟨(R u84 Z1008 84),Z5029,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u107 Z1802 107),(R Z5777 u60 60),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6893,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4502 u100 100) u120 120),Z7713,(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),Z5344,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2010 71),Z6142,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3200 126),Z7026,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z599,(R Z4739 u100 100),Z599,Z599⟩,⟨Z1388,Z5482,Z1388,Z1388⟩,⟨(R u107 Z2230 107),Z6630,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3491,(R Z7173 u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4038 u120 120),(R Z7356 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),(R Z4892 u60 60),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5661 u60 60) u100 100),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u116 Z2590 116),Z6813,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 Z310 7),Z4332,Z7539,(R u7 Z310 7)⟩,⟨(R Z1049 u53 53),(R (R Z5056 u60 60) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1895 u53 53),Z5838,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2850,Z6919,Z2850,Z2850⟩⟩,⟨⟨Z459,(R Z4548 u60 60),(R Z7760 u28 28),Z459⟩,⟨(R u84 Z1219 84),Z5374,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2046,(R Z6306 u80 80),Z2046,Z2046⟩,⟨Z3321,Z7059,Z3321,Z3321⟩⟩,⟨⟨Z646,(R Z4783 u127 127),Z646,Z646⟩,⟨(R u84 Z1431 84),(R Z5519 u60 60),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2295,Z6728,Z2295,Z2295⟩,⟨Z3547,Z7207,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4079,(R Z7412 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z899,(R Z4951 u127 127),Z899,Z899⟩,⟨Z1706,(R (R Z5696 u60 60) u100 100),Z1706,Z1706⟩,⟨(R u116 Z2642 116),(R Z6839 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4391,(R Z7594 u28 28),(R u71 Z329 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5247 u100 100),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1937,Z5954,Z1937,Z1937⟩,⟨(R u121 Z2949 121),(R Z6939 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z487 u66 66),(R Z4643 u60 60),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u121 Z1276 121),(R Z5406 u60 60),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,Z6406,Z2083,Z2083⟩,⟨Z3376,Z7088,Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z4811 u60 60),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1484,Z5566,Z1484,Z1484⟩,⟨Z2404,Z6750,Z2404,Z2404⟩,⟨Z3663,Z7247,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4200,(R (R Z7445 u28 28) u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z947 84),(R Z4988 u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1744,(R Z5741 u60 60),Z1744,Z1744⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6860,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4443,Z7655,(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),(R Z5290 u60 60),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1972 u110 110),(R Z6042 u80 80),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3029 57),(R Z6982 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4687 u60 60),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1340 u94 94),Z5437,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z6514,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3425,(R Z7131 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z745 71),(R Z4838 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1562,Z5598,Z1562,Z1562⟩,⟨Z2454,Z6772,Z2454,Z2454⟩,⟨Z3854,Z7275,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3996,Z7332,(R u1 Z14 1)⟩,⟨Z811,Z4876,Z811,Z811⟩,⟨Z1606,(R Z5640 u120 120),Z1606,Z1606⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6799,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z294 u66 66),Z4276,(R Z7480 u80 80),(R Z294 u66 66)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5034 u60 60),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1819,(R (R Z5788 u60 60) u127 127),Z1819,Z1819⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6898,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4511 u100 100) u127 127),(R Z7736 u28 28),(R u65 Z427 65)⟩,⟨Z1184,(R Z5350 u60 60),Z1184,Z1184⟩,⟨(R u71 Z2018 71),Z6182,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3231,Z7040,Z3231,Z3231⟩⟩,⟨⟨Z620,Z4745,Z620,Z620⟩,⟨Z1392,(R Z5492 u60 60),Z1392,Z1392⟩,⟨(R u107 Z2235 107),Z6670,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3500,Z7179,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4044 u60 60),Z7377,(R u1 Z36 1)⟩,⟨Z869,(R (R Z4903 u60 60) u127 127),Z869,Z869⟩,⟨(R u1 Z1666 1),(R Z5667 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2602 116),Z6821,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4344,Z7549,(R u7 Z316 7)⟩,⟨(R u117 Z1056 117),(R Z5206 u60 60),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1900 117),(R Z5845 u60 60),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2888,Z6924,Z2888,Z2888⟩⟩,⟨⟨Z464,Z4566,Z7776,Z464⟩,⟨(R Z1232 u120 120),(R Z5379 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2052,(R Z6330 u80 80),Z2052,Z2052⟩,⟨Z3326,(R Z7068 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z651,Z4793,Z651,Z651⟩,⟨(R u84 Z1435 84),(R (R Z5529 u100 100) u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6734,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3611,(R Z7217 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4092,(R Z7416 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨Z908,Z4959,Z908,Z908⟩,⟨Z1717,(R (R (R Z5706 u100 100) u120 120) u127 127),Z1717,Z1717⟩,⟨(R u116 Z2646 116),(R Z6843 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4412 u120 120),Z7600,(R u71 Z333 71)⟩,⟨Z1108,(R Z5253 u100 100),Z1108,Z1108⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z5974,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2955 121),(R Z6945 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z492 u66 66),Z4651,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨Z1282,(R Z5411 u127 127),Z1282,Z1282⟩,⟨(R u121 Z2117 121),Z6422,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3384,Z7100,Z3384,Z3384⟩⟩,⟨⟨Z705,Z4816,Z705,Z705⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5576 u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2423 u43 43),Z6756,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3691,(R Z7251 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4211,(R (R Z7450 u28 28) u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨Z958,(R Z4995 u100 100),Z958,Z958⟩,⟨(R (R Z1761 u66 66) u100 100),(R (R Z5752 u60 60) u127 127),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨(R u117 Z2746 117),Z6869,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4467 u127 127),(R Z7689 u28 28),(R u71 Z367 71)⟩,⟨(R u7 Z1143 7),(R (R Z5310 u60 60) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1977,(R Z6062 u28 28),Z1977,Z1977⟩,⟨(R u121 Z3046 121),(R Z6993 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z548,(R Z4701 u60 60),Z548,Z548⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5448 u100 100),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R Z2187 u110 110),(R Z6538 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3441,Z7137,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z751 71),(R Z4844 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1571,Z5610,Z1571,Z1571⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z6780 u80 80),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z3923,Z7284,Z3923,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4006,Z7338,(R u1 Z18 1)⟩,⟨(R u1 Z828 1),(R Z4881 u60 60),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5645 u60 60),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6805,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z298 u66 66),(R Z4305 u60 60),(R Z7502 u28 28),(R Z298 u66 66)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5040 u60 60),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z5821 u60 60),(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z1839 u44 44) u52 52) u164 164)⟩,⟨Z2825,Z6904,Z2825,Z2825⟩⟩,⟨⟨Z436,Z4524,(R Z7743 u28 28),Z436⟩,⟨Z1198,(R Z5357 u100 100),Z1198,Z1198⟩,⟨(R u71 Z2023 71),Z6206,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z7046,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z628,(R Z4750 u127 127),Z628,Z628⟩,⟨Z1423,(R Z5502 u127 127),Z1423,Z1423⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z6716 u80 80),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3506,(R (R Z7192 u28 28) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4055,(R Z7398 u80 80),(R u1 Z40 1)⟩,⟨(R Z885 u20 20),(R Z4934 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1692 65),(R Z5681 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2629,(R Z6829 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z320 71),(R Z4364 u60 60),(R Z7578 u28 28),(R u71 Z320 71)⟩,⟨(R u117 Z1067 117),(R Z5221 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1909 117),(R Z5855 u60 60),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z6929,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z469,(R Z4582 u60 60),Z7800,Z469⟩,⟨(R u57 Z1244 57),Z5392,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2058,(R Z6362 u28 28),Z2058,Z2058⟩,⟨Z3352,(R (R Z7072 u28 28) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z657,(R Z4798 u127 127),Z657,Z657⟩,⟨Z1443,(R Z5539 u120 120),Z1443,Z1443⟩,⟨Z2339,Z6739,Z2339,Z2339⟩,⟨Z3641,Z7226,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z156,Z4104,(R Z7425 u80 80),Z156⟩,⟨Z932,Z4971,Z932,Z932⟩,⟨Z1724,Z5711,Z1724,Z1724⟩,⟨Z2652,Z6849,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z337 7),(R Z4419 u127 127),Z7613,(R u7 Z337 7)⟩,⟨Z1121,(R Z5266 u60 60),Z1121,Z1121⟩,⟨Z1956,Z5994,Z1956,Z1956⟩,⟨(R u121 Z2962 121),(R Z6961 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4666 u60 60),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5419 u100 100),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6446,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3390,Z7115,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z714 7),(R Z4826 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1499 u125 125),(R (R Z5585 u120 120) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u107 Z2428 107),Z6763,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3753,Z7258,Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z247,Z4235,(R Z7456 u80 80),Z247⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5006,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1765,(R Z5766 u60 60),Z1765,Z1765⟩,⟨(R u117 Z2755 117),Z6885,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4476 u100 100),(R Z7694 u28 28),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),Z5320,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1987 7),Z6098,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3059 121),Z7001,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z575,(R (R Z4722 u60 60) u120 120),Z575,Z575⟩,⟨Z1370,(R (R Z5453 u100 100) u127 127),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6558 u28 28),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3449,Z7147,Z3449,Z3449⟩⟩,⟨⟨Z764,Z4849,Z764,Z764⟩,⟨Z1581,(R Z5615 u60 60),Z1581,Z1581⟩,⟨Z2488,(R Z6784 u80 80),Z2488,Z2488⟩,⟨Z3947,(R Z7295 u80 80),Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4022,Z7352,(R u65 Z27 65)⟩,⟨(R u65 Z847 65),(R Z4886 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1650,(R Z5653 u100 100),Z1650,Z1650⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6809,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z306 7),Z4315,(R Z7524 u28 28),(R u7 Z306 7)⟩,⟨Z1025,(R Z5045 u60 60),Z1025,Z1025⟩,⟨Z1873,(R Z5827 u127 127),Z1873,Z1873⟩,⟨Z2842,Z6910,Z2842,Z2842⟩⟩,⟨⟨Z452,Z4531,(R Z7749 u28 28),Z452⟩,⟨(R Z1207 u20 20),(R (R Z5362 u100 100) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2038,Z6250,Z2038,Z2038⟩,⟨(R (R Z3315 u120 120) u127 127),Z7055,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z635,Z4776,Z635,Z635⟩,⟨Z1427,Z5511,Z1427,Z1427⟩,⟨(R u108 Z2280 108),Z6723,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3522,(R Z7196 u80 80),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4064,(R Z7402 u80 80),(R u1 Z44 1)⟩,⟨(R u84 Z892 84),Z4946,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1700 65),(R (R Z5690 u100 100) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2635 u52 52) u179 179),Z6833,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4374 u100 100),(R Z7589 u28 28),(R u71 Z325 71)⟩,⟨Z1079,Z5237,Z1079,Z1079⟩,⟨Z1924,(R (R Z5862 u60 60) u127 127),Z1924,Z1924⟩,⟨(R u57 Z2945 57),(R Z6935 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z476,Z4623,Z476,Z476⟩,⟨(R u121 Z1268 121),Z5398,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6378,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3359,(R Z7077 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4802,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5550 u127 127),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6743,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3647,Z7240,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4115 u60 60),(R Z7436 u80 80),(R Z164 u20 20)⟩,⟨(R Z942 u20 20),Z4983,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1734,Z5726,Z1734,Z1734⟩,⟨Z2658,Z6855,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z341 7),Z4427,(R Z7646 u28 28),(R u7 Z341 7)⟩,⟨(R Z1127 u94 94),Z5285,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1963,Z6010,Z1963,Z1963⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6973,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z525,Z4675,Z525,Z525⟩,⟨Z1328,(R Z5429 u60 60),Z1328,Z1328⟩,⟨Z2145,Z6498,Z2145,Z2145⟩,⟨Z3417,Z7123,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z722 7),Z4833,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1556,(R Z5592 u100 100),Z1556,Z1556⟩,⟨(R u107 Z2434 107),Z6768,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3765,Z7267,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z268,(R Z4248 u60 60),(R Z7462 u80 80),Z268⟩,⟨(R u84 Z1004 84),Z5016,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1788,(R Z5771 u120 120),Z1788,Z1788⟩,⟨(R u117 Z2764 117),Z6889,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4488 u100 100),Z7699,(R u1 Z398 1)⟩,⟨(R u71 Z1165 71),Z5333,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),Z6126,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 (R u108 Z3114 108) 116),Z7016,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R u108 Z587 108),(R (R Z4731 u60 60) u127 127),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1375,(R Z5470 u120 120),Z1375,Z1375⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6602,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3472,Z7155,Z3472,Z3472⟩⟩,⟨⟨Z774,(R Z4857 u60 60),Z774,Z774⟩,⟨Z1590,Z5627,Z1590,Z1590⟩,⟨(R u57 Z2509 57),(R Z6788 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3974,(R Z7300 u80 80),Z3974,Z3974⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39684 ok39684)
