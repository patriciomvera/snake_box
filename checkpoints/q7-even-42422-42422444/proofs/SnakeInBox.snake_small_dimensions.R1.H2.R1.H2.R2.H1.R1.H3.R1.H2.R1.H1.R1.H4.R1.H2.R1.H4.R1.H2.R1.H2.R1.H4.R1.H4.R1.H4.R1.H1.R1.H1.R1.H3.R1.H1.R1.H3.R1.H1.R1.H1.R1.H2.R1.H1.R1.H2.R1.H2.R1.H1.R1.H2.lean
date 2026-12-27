import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s18159 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8043735291414593568844) (lf 155653) (lf 155653)) (lf 102816082649251) (lf 1745053) (lf 1117015860944044043)) (node (node (lf 81605370723245044590002182) (lf 1117019159479009382) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 12550840499) (lf 60480320978986) (lf 8412697165899917639704)) (node (node (lf 7822230220957683957892) (lf 828744804740546580) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4362584096) (lf 3195139) (lf 1035913683316555804)) (node (node (lf 35736342732825) (lf 7231979452087373643814) (lf 35736342732825) (lf 35736342732825)) (lf 6107603027) (lf 954846689523597323) (lf 8265123228703135580212))) (node (node (node (lf 1335443) (lf 8265123246295321624660) (lf 1335443) (lf 1335443)) (lf 95119165653132) (lf 53332287299617) (lf 7822122132363240767512)) (node (node (lf 5435957257) (lf 828753600028393480) (lf 5435957257) (lf 5435957257)) (lf 828761849185206420) (lf 131957436235950) (lf 6641602571436743295004)) (node (node (lf 48930482233365) (lf 909823891684589588) (lf 48930482233365) (lf 48930482233365)) (lf 11953940565910645915652) (lf 3293461) (lf 8412580083304722071596)) (node (node (lf 1351717) (lf 104465953521726) (lf 1351717) (lf 1351717)) (lf 14295802005) (lf 1116987273641295879) (lf 9150620987438333214772))) (node (node (node (lf 11074183301) (lf 9150621005030519259220) (lf 11074183301) (lf 11074183301)) (lf 12819226795) (lf 1876069) (lf 7822230218754297856024)) (node (node (lf 14161191059) (lf 909808497984700428) (lf 14161191059) (lf 14161191059)) (lf 16711622809) (lf 16175186096) (lf 7084387479601361141788)) (node (node (lf 102814874558611) (lf 101165404782618) (lf 102814874558611) (lf 102814874558611)) (lf 1769668) (lf 3195179) (lf 8265123224305089069100)) (node (lf 125906229502117) (lf 66526963769369) (lf 1116998269764829248) (lf 8855419042361449857082))) (node (node (node (lf 1253513) (lf 8486529217773582450784) (lf 1253513) (lf 1253513)) (lf 16174686383) (lf 61029808136231) (lf 8412580072309605793816)) (node (node (lf 86321931657363) (lf 738667311682322444) (lf 86321931657363) (lf 86321931657363)) (lf 4362592315) (lf 2039929) (lf 8486457122796149047324)) (node (node (lf 86321998758028) (lf 104460584468512) (lf 86321998758028) (lf 86321998758028)) (lf 112713566560397) (lf 3342673) (lf 8486367063997741006900)) (node (lf 12416589989) (lf 6308978770) (lf 1117009264881107028) (lf 9150539929242110165056)))) (node (node (node (node (lf 286731) (lf 954875278302806092) (lf 286731) (lf 286731)) (lf 102266259726498) (lf 6510338127) (lf 1080989262411497483)) (node (node (lf 1695889) (lf 5534689829625983565832) (lf 1695889) (lf 1695889)) (lf 12550824083) (lf 62129856929895) (lf 1008889886529028120)) (node (node (lf 10256524826167014998022) (lf 855765297221861396) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12953567416) (lf 3318163) (lf 1116978477548781596)) (node (node (lf 87045020344130017658339344) (lf 1071967773129556006) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1745107) (lf 1026904284635267083) (lf 9150566944242804670516))) (node (node (node (lf 1089541) (lf 9150566961834990714964) (lf 1089541) (lf 1089541)) (lf 3288719399) (lf 53332220182560) (lf 702645111867277336)) (node (node (lf 9731940489) (lf 101164197412872) (lf 9731940489) (lf 9731940489)) (lf 4161159206) (lf 131407076245678) (lf 8412490002516081475612)) (node (node (lf 101715094462613) (lf 747680004065984534) (lf 101715094462613) (lf 101715094462613)) (lf 125908377182403) (lf 3293463) (lf 8265060173910305767468)) (node (node (lf 55528894341157) (lf 8781532989073698357310) (lf 55528894341157) (lf 55528894341157)) (lf 14967054487) (lf 1008905281637974068) (lf 7822284280641524072506))) (node (node (node (lf 188423) (lf 8486511200076538052698) (lf 188423) (lf 188423)) (lf 16040583343) (lf 57181383442468) (lf 810731502924365848)) (node (node (lf 12013756563) (lf 666609717644263436) (lf 12013756563) (lf 12013756563)) (lf 34088820293674) (lf 679987) (lf 7822284264148849655836)) (node (node (lf 981886983952621714) (lf 8191120065332397817882) (lf 981886983952621714) (lf 981886983952621714)) (lf 1769608) (lf 3244337) (lf 9150593961442522431532)) (node (lf 1368103) (lf 1843417) (lf 112157300195339) (lf 9150593969139103825978))) (node (node (node (lf 42333143932933) (lf 8855473106447699329120) (lf 42333143932933) (lf 42333143932933)) (lf 132504104607917) (lf 135805726941351) (lf 9150449835259330035736)) (node (node (lf 117110136283283) (lf 765688909446594572) (lf 117110136283283) (lf 117110136283283)) (lf 4362592287) (lf 8121024600) (lf 8412697168098940895260)) (node (node (lf 4228128799) (lf 7010555471708161441828) (lf 4228128799) (lf 4228128799)) (lf 6376005711) (lf 3285391) (lf 7822338320538517733428)) (node (lf 828759099600830600) (lf 14967070875) (lf 1026940568519524363) (lf 8486511185782886891584)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150593979034708475980) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 24741897609229) (lf 15101321435) (lf 1117019159478976523)) (node (node (lf 1433759) (lf 675614713043927048) (lf 1433759) (lf 1433759)) (lf 3557179412) (lf 7449960527) (lf 8855464059666025971736)) (node (node (lf 1253401) (lf 6493992585651732906004) (lf 1253401) (lf 1253401)) (lf 5570601027) (lf 3260681) (lf 8264952087519248678956)) (node (node (lf 2886000675) (lf 7231979454286396899370) (lf 2886000675) (lf 2886000675)) (lf 48933972369429) (lf 810733703893778460) (lf 8855446060660679245876))) (node (node (node (lf 2483134469) (lf 8855446078252865290324) (lf 2483134469) (lf 2483134469)) (lf 7449468971) (lf 7181475939) (lf 7084324427007554584600)) (node (node (lf 1204243) (lf 6051198665889813790732) (lf 1204243) (lf 1204243)) (lf 12953526453) (lf 62129856716849) (lf 7527082315773431414812)) (node (node (lf 972878684850667656) (lf 82470351667222) (lf 972878684850667656) (lf 972878684850667656)) (lf 14295801989) (lf 3277089) (lf 9150503889449974857772)) (node (node (lf 125905692565667) (lf 13556842566) (lf 125905692565667) (lf 125905692565667)) (lf 1108007568621060246) (lf 1116991671687872523) (lf 864793390150582330))) (node (node (node (lf 1237127) (lf 8855464095949909688410) (lf 1237127) (lf 1237127)) (lf 62126769446957) (lf 15369781412) (lf 7822257240352062128152)) (node (node (lf 29139004465171) (lf 7010456379322219577356) (lf 29139004465171) (lf 29139004465171)) (lf 105015911276715) (lf 2023603) (lf 864776897476165660)) (node (node (lf 15944730714125) (lf 101166210138144) (lf 15944730714125) (lf 15944730714125)) (lf 119860459299010) (lf 3178821) (lf 9150666019036560490540)) (node (lf 15503581351) (lf 1777817) (lf 981901276059746388) (lf 1116994970223198266))) (node (node (node (lf 112711552966797) (lf 9150666047623862812768) (lf 112711552966797) (lf 112711552966797)) (lf 132504104607889) (lf 135255434215590) (lf 8043735262827291246616)) (node (node (lf 117110136316053) (lf 101164465651724) (lf 117110136316053) (lf 117110136316053)) (lf 105565935583406) (lf 136905708208312) (lf 8486511165991677591580)) (node (node (lf 4228112407) (lf 7231979450987862016036) (lf 4228112407) (lf 4228112407)) (lf 7449862223) (lf 3219847) (lf 9150503893848021368884)) (node (lf 101166882275464) (lf 1843419) (lf 1117012562409111563) (lf 1026926275271098432)))) (node (node (node (node (lf 1597573) (lf 8855473095452583051340) (lf 1597573) (lf 1597573)) (lf 97318390292621) (lf 1843297) (lf 1117024658043895920)) (node (node (lf 1187857) (lf 101164196823048) (lf 1187857) (lf 1187857)) (lf 99517816152213) (lf 110620845065368920025317422) (lf 9150620972045170425880)) (node (node (lf 18143619768329) (lf 828755799856988180) (lf 18143619768329) (lf 18143619768329)) (lf 14161633475) (lf 3244303) (lf 7527136367765052981292)) (node (node (lf 15235063971) (lf 855785096081817648) (lf 15235063971) (lf 15235063971)) (lf 48384216547348) (lf 1116978478555529244) (lf 8855464075059188760628))) (node (node (node (lf 13221568645) (lf 8855464092651374805076) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 15369789635) (lf 8855211858086892765208)) (node (node (lf 1812127763) (lf 828743704692031500) (lf 1812127763) (lf 1812127763)) (lf 136901614280857) (lf 62129789599792) (lf 8486313007608072929308)) (node (node (lf 85231410240267290920763402) (lf 972878684648833046) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1468216364241534982) (lf 3211559) (lf 8486457131592242069548)) (node (lf 15369347237) (lf 1777753) (lf 981890277923356683) (lf 954865382698156090))) (node (node (node (lf 1188959098322862084) (lf 9150621008329054142554) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11216124835161333678096) (lf 1892455) (lf 8855274908481676066840)) (node (node (lf 46732801155093) (lf 855760899175350284) (lf 46732801155093) (lf 46732801155093)) (lf 104466155389082) (lf 135255098540210) (lf 918820093004709916)) (node (node (lf 17594132365324) (lf 118759604551712) (lf 17594132365324) (lf 17594132365324)) (lf 5369339972) (lf 3293511) (lf 9150422829054728552500)) (node (lf 11208532105) (lf 16711950553) (lf 1008922871206674443) (lf 8412670166292385923136))) (node (node (node (lf 918828892453732493) (lf 1080989262411546724) (lf 918828892453732493) (lf 918828892453732493)) (lf 3959857203) (lf 66528037642343) (lf 954846691000483864)) (node (node (lf 6641530511650192507012) (lf 111060070301708) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 105015844126878) (lf 770110) (lf 8486529180390187106332)) (node (node (lf 12819095703) (lf 855785095410728998) (lf 12819095703) (lf 12819095703)) (lf 62128917192781) (lf 810731504870522904) (lf 8486457135990288580660)) (node (lf 58827831894059) (lf 1843413) (lf 123154362876000) (lf 8855473088855513284672))))) (node (node (node (node (node (lf 286725) (lf 8265096220299510841420) (lf 286725) (lf 286725)) (lf 95669055742114) (lf 1679517) (lf 1035953267681312868)) (node (node (lf 1187975) (lf 9150666050922397696102) (lf 1187975) (lf 1187975)) (lf 12148170915) (lf 7382851626) (lf 9150566928849641881624)) (node (node (lf 7822230220957885309060) (lf 7969669061156398088212) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 106115691389105) (lf 3252619) (lf 8855473069064303984668)) (node (node (lf 53328528777241) (lf 855775195645329446) (lf 53328528777241) (lf 53328528777241)) (lf 5704933395) (lf 981868287690473483) (lf 8412697181293080428596))) (node (node (node (lf 1597587) (lf 8412697198885266473044) (lf 1597587) (lf 1597587)) (lf 96768634421388) (lf 53332622901328) (lf 8264843990133075312664)) (node (node (lf 3288604689) (lf 855785093397463048) (lf 3288604689) (lf 3288604689)) (lf 99517749035156) (lf 1080995317645164718) (lf 7084324429206577840156)) (node (node (lf 48929945329673) (lf 855785094202769428) (lf 48929945329673) (lf 48929945329673)) (lf 13758931139) (lf 3162391) (lf 8486367059599694495788)) (node (node (lf 29140078338083) (lf 1071961177267748926) (lf 29140078338083) (lf 29140078338083)) (lf 972894631594852500) (lf 1116987274648551468) (lf 1080962874132480052))) (node (node (node (lf 13221666949) (lf 1080980466318524500) (lf 13221666949) (lf 13221666949)) (lf 16040452267) (lf 57731139264549) (lf 8264952076524132401176)) (node (node (lf 10403111059) (lf 666609716033650700) (lf 10403111059) (lf 10403111059)) (lf 1116998273120764056) (lf 1974448) (lf 8264979100320919928860)) (node (node (lf 120409073885339) (lf 855768595756744730) (lf 120409073885339) (lf 120409073885339)) (lf 14497120392) (lf 3244331) (lf 9150566939844758159404)) (node (lf 125905692565637) (lf 1777877) (lf 1116998268757737483) (lf 9150566947541339553850))) (node (node (node (lf 106507) (lf 1026943867457142880) (lf 106507) (lf 106507)) (lf 132504104607919) (lf 495453140528414790) (lf 8486367048604578218008)) (node (node (lf 99516071190675) (lf 7010528436916257636364) (lf 99516071190675) (lf 99516071190675)) (lf 4362592315) (lf 8121024600) (lf 954848890023739420)) (node (node (lf 1302559) (lf 111063828299808) (lf 1302559) (lf 1302559)) (lf 13758980237) (lf 3318163) (lf 864790091615698996)) (node (lf 11879620745) (lf 51683154083866) (lf 1117009263874179083) (lf 8412697187890150195264)))) (node (node (node (node (lf 548875) (lf 8855392030659290234956) (lf 548875) (lf 548875)) (lf 1417261) (lf 6510338079) (lf 126450951569419)) (node (node (lf 1302663) (lf 666607513789169672) (lf 1302663) (lf 1302663)) (lf 1482805) (lf 7584211051) (lf 8855446045267516456984)) (node (node (lf 10268893331) (lf 972858889278324756) (lf 10268893331) (lf 10268893331)) (lf 12953567408) (lf 3350935) (lf 9150666010240467468316)) (node (node (lf 87046201075363972919787536) (lf 792726999885283370) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 1794259) (lf 1035911484024225803) (lf 8412724202890844700724))) (node (node (node (lf 2483101701) (lf 8412724220483030745172) (lf 2483101701) (lf 2483101701)) (lf 4228259887) (lf 15101313240) (lf 8855139800492854706200)) (node (node (lf 11879456909) (lf 5534689831825006821388) (lf 11879456909) (lf 11879456909)) (lf 4161159190) (lf 1974385) (lf 774704904928591900)) (node (node (lf 101715094462601) (lf 101165136347158) (lf 101715094462601) (lf 101715094462601)) (lf 15369609413) (lf 3195163) (lf 8412634126500250615852)) (node (node (lf 10773132750418740527108) (lf 111063425663038) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 16577667223) (lf 1035926877187244043) (lf 8265006138411358617658))) (node (node (node (lf 319495) (lf 1008926170412744794) (lf 319495) (lf 319495)) (lf 1450033) (lf 55531914428452) (lf 8855247886883911794712)) (node (node (lf 14161240211) (lf 8781316788803793485836) (lf 14161240211) (lf 14161240211)) (lf 34088820293658) (lf 6577340466) (lf 8265006121918684200988)) (node (node (lf 1286173) (lf 909831588668751898) (lf 1286173) (lf 1286173)) (lf 14497120392) (lf 3309873) (lf 9150611975841031946284)) (node (lf 6912598055) (lf 16711950553) (lf 1080976068271767563) (lf 8855464078357723643962))) (node (node (node (lf 42334217805837) (lf 9150621011627589025888) (lf 42334217805837) (lf 42334217805837)) (lf 132503030833297) (lf 135255904018658) (lf 7822338305145354944536)) (node (node (lf 99516339658901) (lf 7010555458514021908492) (lf 99516339658901) (lf 99516339658901)) (lf 516155) (lf 16712122584) (lf 981870487788011548)) (node (node (lf 6375612447) (lf 792723701350400036) (lf 6375612447) (lf 6375612447)) (lf 7449747535) (lf 3309935) (lf 8412634130898297126964)) (node (lf 101166882275492) (lf 14698504347) (lf 1035947767908483083) (lf 1008911876761583680)))) (node (node (node (node (lf 1106053) (lf 8486529206778466173004) (lf 1106053) (lf 1106053)) (lf 26941055082509) (lf 15101321423) (lf 136347495776263)) (node (node (lf 1695903) (lf 828744803935240200) (lf 1695903) (lf 1695903)) (lf 29140413874196) (lf 7449960495) (lf 9150611964845915668504)) (node (node (lf 18143619768341) (lf 828752501322055700) (lf 18143619768341) (lf 18143619768341)) (lf 13624713411) (lf 3326217) (lf 810742498040643628)) (node (node (lf 11208532131) (lf 7969849217236121141290) (lf 11208532131) (lf 11208532131)) (lf 46734814781461) (lf 810733698323546123) (lf 9150593965840568942644))) (node (node (node (lf 2483200005) (lf 9150593983432754987092) (lf 2483200005) (lf 2483200005)) (lf 4228243495) (lf 7181492323) (lf 7527046284777389129752)) (node (node (lf 1543675923) (lf 6124985642184786214924) (lf 1543675923) (lf 1543675923)) (lf 106115288703129) (lf 62129454063665) (lf 7822230220953321111580)) (node (node (lf 972878684850651272) (lf 828753600967917590) (lf 972878684850651272) (lf 972878684850651272)) (lf 15369543813) (lf 3178789) (lf 8043735273822407524396)) (node (node (lf 125906229436579) (lf 130855440597062) (lf 125906229436579) (lf 125906229436579)) (lf 135254427451542) (lf 864793387331960843) (lf 9150449853951027707962))) (node (node (node (lf 1368199) (lf 9150612001129799385178) (lf 1368199) (lf 1368199)) (lf 62126769446929) (lf 125909249589412) (lf 8264979098121896673304)) (node (node (lf 46732801122323) (lf 909811796519632908) (lf 46732801122323) (lf 46732801122323)) (lf 105015911211163) (lf 1859795) (lf 9150449837458353291292)) (node (node (lf 18143888187405) (lf 91264163037216) (lf 18143888187405) (lf 18143888187405)) (lf 119860593516738) (lf 3162439) (lf 7084387492795500675124)) (node (lf 1035923583015338118) (lf 16711884953) (lf 981901273039798283) (lf 9150666026733141884986))) (node (node (node (lf 774704907479523460) (lf 1035953265735155812) (lf 774704907479523460) (lf 774704907479523460)) (lf 8855301943827497320592) (lf 135255904018598) (lf 8265096191712208519192)) (node (node (lf 99516339626117) (lf 101164465848332) (lf 99516339626117) (lf 99516339626117)) (lf 105565935583390) (lf 16711876792) (lf 1008892085552283676)) (node (node (lf 10671579287) (lf 855774093852000292) (lf 10671579287) (lf 10671579287)) (lf 14966972619) (lf 136348502523915) (lf 8043735278220454035508)) (node (lf 101166882259080) (lf 1794261) (lf 1026943867054456843) (lf 8855464081656258527296)))) (node (node (node (node (lf 1204359) (lf 9150621000632472748108) (lf 1204359) (lf 1204359)) (lf 792728653582860428) (lf 53332690018385) (lf 1117024657037197323)) (node (node (lf 3288473613) (lf 74771488571400) (lf 3288473613) (lf 3288473613)) (lf 101716973625493) (lf 132507192058063) (lf 1080947480969691160)) (node (node (lf 48930482233367) (lf 7010528441314304147476) (lf 48930482233367) (lf 48930482233367)) (lf 15235375299) (lf 3293455) (lf 7822284272944942678060)) (node (node (lf 11476983971) (lf 101166881767472) (lf 11476983971) (lf 11476983971)) (lf 46734747664404) (lf 1116978477548142603) (lf 9150611980239078457396))) (node (node (node (lf 10000375941) (lf 9150611997831264501844) (lf 10000375941) (lf 10000375941)) (lf 12819243183) (lf 15369789603) (lf 9150359763266782461976)) (node (node (lf 10134659219) (lf 7010429357724455305228) (lf 10134659219) (lf 10134659219)) (lf 12953526425) (lf 1974510) (lf 810733701947621404)) (node (node (lf 85232590831888008332066826) (lf 999900282413105174) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 12027736546106338197510) (lf 3227943) (lf 954857686116761644)) (node (lf 12148056197) (lf 66526963769429) (lf 1008911876090232843) (lf 8855392020763685584954))) (node (node (node (lf 1188963496839159814) (lf 1080983764853407834) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 11879702701) (lf 61029942616135) (lf 9150422813661565763608)) (node (node (lf 29139004465157) (lf 111060069908492) (lf 29139004465157) (lf 29139004465157)) (lf 102816283967642) (lf 16712130791) (lf 9150503880653881835548)) (node (node (lf 86322065875085) (lf 122058139484192) (lf 86322065875085) (lf 86322065875085)) (lf 5369339916) (lf 3342663) (lf 7822284277342989189172)) (node (lf 12416589991) (lf 15101272217) (lf 1026937269984591883) (lf 8486457142587358347328))) (node (node (node (lf 918828892453707908) (lf 1117018059967381604) (lf 918828892453707908) (lf 918828892453707908)) (lf 483379) (lf 66528037642341) (lf 8855392002071987912728)) (node (node (lf 7822122132367603810436) (lf 972888579582394380) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1581121) (lf 7382745150) (lf 1026906484061798428)) (node (node (lf 14966579351) (lf 101166210400294) (lf 14966579351) (lf 14966579351)) (lf 12396644407632502292496) (lf 864774695634010123) (lf 954862084163272756)) (node (lf 90067113590792198824411146) (lf 1843405) (lf 123152416636939) (lf 9150620994035402981440))))) (node (node (node (node (node (lf 548869) (lf 8412670172889455689804) (lf 548869) (lf 548869)) (lf 102266259734699) (lf 1826911) (lf 1035953265466703883)) (node (node (lf 1302673) (lf 1117024657037197418) (lf 1302673) (lf 1302673)) (lf 12148170899) (lf 7181451306) (lf 8412724187497681911832)) (node (node (lf 1237015) (lf 7010456383720266088468) (lf 1237015) (lf 1237015)) (lf 106115624272048) (lf 3260675) (lf 9150620974244193681436)) (node (node (lf 53330676293661) (lf 111061815050278) (lf 53330676293661) (lf 53330676293661)) (lf 6107586627) (lf 1008889888475185176) (lf 981883681927544884))) (node (node (node (lf 1597603) (lf 8486484175180238897236) (lf 1597603) (lf 1597603)) (lf 1433647) (lf 53332622901280) (lf 8412417942723020161048)) (node (node (lf 5436088337) (lf 972878683709308936) (lf 5436088337) (lf 5436088337)) (lf 101167217803412) (lf 131957436039342) (lf 7822194192156302082076)) (node (node (lf 48930482233353) (lf 101165002719252) (lf 48930482233353) (lf 48930482233353)) (lf 14295802051) (lf 3227927) (lf 9150449846254446313516)) (node (node (lf 55528894275619) (lf 130854232637510) (lf 55528894275619) (lf 55528894275619)) (lf 14564352151) (lf 864790088797028363) (lf 1116991671688314932))) (node (node (node (lf 1105927) (lf 1117009263874359380) (lf 1105927) (lf 1105927)) (lf 12819226791) (lf 57731139018789) (lf 8412526029114077249560)) (node (node (lf 12013723795) (lf 7969660049559096819724) (lf 12013723795) (lf 12013723795)) (lf 1531963) (lf 811091) (lf 837755299711893532)) (node (node (lf 120409073868947) (lf 909820593552310298) (lf 120409073868947) (lf 120409073868947)) (lf 1605768) (lf 3178801) (lf 8486511174787770613804)) (node (lf 125906229436549) (lf 16711885013) (lf 981896874993221643) (lf 8486511182484352008250))) (node (node (node (lf 221195) (lf 8855464099248444571744) (lf 221195) (lf 221195)) (lf 12953460909) (lf 495453140528414758) (lf 864774698452910104)) (node (node (lf 117108257235091) (lf 909820592612786188) (lf 117108257235091) (lf 117108257235091)) (lf 4362592303) (lf 991336) (lf 8855392004271011168284)) (node (node (lf 2214846491) (lf 7010510435711887654948) (lf 2214846491) (lf 2214846491)) (lf 1695823) (lf 3211625) (lf 8855301945472603127860)) (node (lf 12416491657) (lf 6308978714) (lf 1008926172358901850) (lf 9150566950839874437184)))) (node (node (node (node (lf 548883) (lf 9150539935839179931724) (lf 548883) (lf 548883)) (lf 26941055131685) (lf 6376087631) (lf 1080990363466727526)) (node (node (lf 1433735) (lf 828743704423596040) (lf 1433735) (lf 1433735)) (lf 29140480991253) (lf 7584211047) (lf 9150593950447406153752)) (node (node (lf 10671546515) (lf 81370840039444) (lf 10671546515) (lf 10671546515)) (lf 12953518256) (lf 3178761) (lf 7084360466799689891884)) (node (node (lf 2617548835) (lf 855785095679164458) (lf 2617548835) (lf 2617548835)) (lf 1728707) (lf 1116976279532273688) (lf 8486511179185817124916))) (node (node (node (lf 4630585349) (lf 8486511196778003169364) (lf 4630585349) (lf 4630585349)) (lf 7449485359) (lf 1859683) (lf 9150287705672744402968)) (node (node (lf 11879456905) (lf 5682263784414951669772) (lf 11879456905) (lf 11879456905)) (lf 3355754518) (lf 62129856913489) (lf 9150359765465805717532)) (node (node (lf 972861642219094152) (lf 82468069965846) (lf 972861642219094152) (lf 972861642219094152)) (lf 13758931077) (lf 3244315) (lf 8486421102795223040044)) (node (node (lf 12148056227) (lf 104460584534078) (lf 12148056227) (lf 12148056227)) (lf 135254830153938) (lf 98965107064884) (lf 8412580091001303466042))) (node (node (node (lf 581639) (lf 9150593986731289870426) (lf 581639) (lf 581639)) (lf 35737416622125) (lf 57181383196708) (lf 9150395792063801491480)) (node (node (lf 7748434236364146507923) (lf 909809597496344588) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 34088820228122) (lf 2023651) (lf 8412580074508629049372)) (node (node (lf 18143888236565) (lf 855774093314916384) (lf 18143888236565) (lf 18143888236565)) (lf 113263389532354) (lf 3326257) (lf 9150620983040286703660)) (node (lf 10847144907794593103878) (lf 15101272217) (lf 1117004866834595916) (lf 9150611983537613340730))) (node (node (node (lf 80999653353768227677749252) (lf 1080987063388291168) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 16174817457) (lf 1108016365720846502) (lf 8412634115505134338072)) (node (node (lf 117108525703317) (lf 792710507210866700) (lf 117108525703317) (lf 117108525703317)) (lf 516127) (lf 16712122552) (lf 9150566931048665137180)) (node (node (lf 2080595991) (lf 855785095276511268) (lf 2080595991) (lf 2080595991)) (lf 6375989319) (lf 3252619) (lf 8486421107193269551156)) (node (lf 96768164659336) (lf 122610245066907) (lf 1080983764853276683) (lf 9150593972437638709312)))) (node (node (node (node (lf 1204357) (lf 8855464088253328293964) (lf 1204357) (lf 1204357)) (lf 24741830492172) (lf 15101321375) (lf 136348502524010)) (node (node (lf 1695919) (lf 7969669054559328321544) (lf 1695919) (lf 1695919)) (lf 3557064724) (lf 7449927759) (lf 1035911484293300248)) (node (node (lf 13745439023113) (lf 909817294614724628) (lf 13745439023113) (lf 13745439023113)) (lf 14161584323) (lf 3195149) (lf 9150395803058917769260)) (node (node (lf 11476967587) (lf 8191210146121038413866) (lf 11476967587) (lf 11476967587)) (lf 48933972254741) (lf 954848891969896476) (lf 8486529193584326639668))) (node (node (node (lf 9463472261) (lf 8486529211176512684116) (lf 9463472261) (lf 9463472261)) (lf 7449468967) (lf 7181459523) (lf 7822194189957278826520)) (node (node (lf 1812111379) (lf 6272559594774731063308) (lf 1812111379) (lf 1812111379)) (lf 12416622745) (lf 62129789796432) (lf 8264952078723155656732)) (node (node (lf 1269787) (lf 7010528442413815775254) (lf 1269787) (lf 1269787)) (lf 125908377182341) (lf 3227941) (lf 8265096202707324796972)) (node (node (lf 12148121765) (lf 130855440597096) (lf 12148121765) (lf 12148121765)) (lf 135254830153878) (lf 981886979388424203) (lf 9150503897146556252218))) (node (node (node (lf 9739988966106397196292) (lf 1035947768177016922) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11215908654132681342992) (lf 125909249589412) (lf 8412553050711841521688)) (node (node (lf 29139004497941) (lf 693631313797922828) (lf 29139004497941) (lf 29139004497941)) (lf 104466155454634) (lf 1859763) (lf 8412634117704157593628)) (node (node (lf 17594132414476) (lf 855777391849848864) (lf 17594132414476) (lf 17594132414476)) (lf 1679437) (lf 3227975) (lf 8412553066105004310580)) (node (lf 11879637157) (lf 136904298930389) (lf 1008922871206674439) (lf 9150503900445091135552))) (node (node (node (lf 918820095555379332) (lf 8855473108646722584676) (lf 918820095555379332) (lf 918820095555379332)) (lf 1466419) (lf 62129454243941) (lf 8412670144302153367576)) (node (node (lf 117110136348821) (lf 7231979437793722482700) (lf 117110136348821) (lf 117110136348821)) (lf 864796144299262110) (lf 901214) (lf 8855446047466539712540)) (node (node (lf 12819095707) (lf 855774096133701668) (lf 12819095707) (lf 12819095707)) (lf 16040714443) (lf 702645113813434392) (lf 8265096207105371308084)) (node (lf 1400875) (lf 1794253) (lf 1035951068658057312) (lf 9150611986836148224064)))) (node (node (node (node (lf 1335431) (lf 1117004865827848268) (lf 1335431) (lf 1335431)) (lf 96768634470564) (lf 53332690018337) (lf 6346382606463792283672)) (node (node (lf 2214731785) (lf 972852292208558088) (lf 2214731785) (lf 2214731785)) (lf 101167217918116) (lf 132507192058031) (lf 1116976278525526040)) (node (node (lf 48929945346057) (lf 909820593149657108) (lf 48929945346057) (lf 48929945346057)) (lf 1613893) (lf 3326223) (lf 8043645201829859950636)) (node (node (lf 12013887651) (lf 104465953325118) (lf 12013887651) (lf 12013887651)) (lf 48384216432660) (lf 918828891043889196) (lf 1035926877456089140))) (node (node (node (lf 11074117765) (lf 1035944469642133588) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 15504007363) (lf 7084360455804573614104)) (node (node (lf 10403094675) (lf 7231790286609372577804) (lf 10403094675) (lf 10403094675)) (lf 16711688377) (lf 16175186096) (lf 8855247889082935050268)) (node (node (lf 85232590957989897410068490) (lf 101165136936982) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 1468229558850871302) (lf 3260711) (lf 8855392013067104190508)) (node (lf 15369412773) (lf 53332287332377) (lf 1026926274868150283) (lf 9150539925943575281722))) (node (node (node (lf 1122437) (lf 1117012562409242714) (lf 1122437) (lf 1122437)) (lf 132503030849709) (lf 61029942616103) (lf 7822284261949826400280)) (node (node (lf 46732801187861) (lf 7010501415318493364236) (lf 46732801187861) (lf 46732801187861)) (lf 855786745484361882) (lf 2040055) (lf 8265096193911231774748)) (node (node (lf 10537361557) (lf 12348882976) (lf 10537361557) (lf 10537361557)) (lf 5167939596) (lf 3178833) (lf 8043645206227906461748)) (node (lf 11879637129) (lf 136904298930329) (lf 1035944469373550603) (lf 954868681233039424))) (node (node (node (lf 385055) (lf 9150666049822886068324) (lf 385055) (lf 385055)) (lf 417827) (lf 1621357445551800420) (lf 9150539907251877609496)) (node (node (lf 7822230220957885309074) (lf 999910177346666508) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 35738356162593) (lf 3162371) (lf 8855464061865049227292)) (node (node (lf 14966841503) (lf 972878685722574886) (lf 14966841503) (lf 14966841503)) (lf 12396716473473078771728) (lf 918817895927611416) (lf 8855392017465150701620)) (node (lf 102816082665643) (lf 1843357) (lf 1080987063388209163) (lf 1116998268758081600))))) (node (node (node (node (node (lf 155659) (lf 8486457149184428113996) (lf 155659) (lf 155659)) (lf 102266125508770) (lf 6510338139) (lf 1080989263955099748)) (node (node (lf 1433745) (lf 5460866824533992112136) (lf 1433745) (lf 1433745)) (lf 12550824099) (lf 1957999) (lf 8486511163792654336024)) (node (node (lf 2080579607) (lf 101165002129428) (lf 2080579607) (lf 2080579607)) (lf 106115624272048) (lf 3293443) (lf 1080949679992946716)) (node (node (lf 53330676293657) (lf 111061815328806) (lf 53330676293657) (lf 53330676293657)) (lf 6107586579) (lf 1008889885857349643) (lf 8855419039062914973748))) (node (node (node (lf 873787397950718084) (lf 981901274113589332) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719403) (lf 53332622835744) (lf 8486204919017992585240)) (node (node (lf 5436219409) (lf 999900281473581064) (lf 5436219409) (lf 5436219409)) (lf 4228177943) (lf 1080995317645164718) (lf 8264916049926136627228)) (node (node (lf 84122774184073) (lf 8781623037976501747732) (lf 84122774184073) (lf 84122774184073)) (lf 15369543875) (lf 3277079) (lf 7822338316140471222316)) (node (node (lf 29140078338053) (lf 882809985267433534) (lf 29140078338053) (lf 29140078338053)) (lf 16577716441) (lf 954862086109429812) (lf 9150666023434607001652))) (node (node (node (lf 73735) (lf 9150666041026793046100) (lf 73735) (lf 73735)) (lf 16040452263) (lf 57181383442500) (lf 8486313005409049673752)) (node (node (lf 14161207443) (lf 8191020978444014092300) (lf 14161207443) (lf 14161207443)) (lf 34638576050203) (lf 811059) (lf 9150422815860589019164)) (node (node (lf 981871590655615122) (lf 765696604417376282) (lf 981871590655615122) (lf 981871590655615122)) (lf 14497120392) (lf 3211569) (lf 1008900881645305900)) (node (lf 8412526040113556504708) (lf 14564368537) (lf 1008918473160097803) (lf 1008908578226700346))) (node (node (node (lf 352267) (lf 9150612004428334268512) (lf 352267) (lf 352267)) (lf 16174686381) (lf 131407143526567) (lf 8855301930079440338968)) (node (node (lf 99516339626131) (lf 765688907835981836) (lf 99516339626131) (lf 99516339626131)) (lf 532543) (lf 991320) (lf 9150539909450900865052)) (node (node (lf 2214846487) (lf 765702103586127908) (lf 2214846487) (lf 2214846487)) (lf 5436465223) (lf 3309929) (lf 9150449850652492824628)) (node (lf 12416589961) (lf 6107578394) (lf 1008926169741606923) (lf 8412724209487914467392)))) (node (node (node (node (lf 548899) (lf 9150566957436944203852) (lf 548899) (lf 548899)) (lf 26941055131661) (lf 6376087583) (lf 1117019160485757030)) (node (node (lf 1695879) (lf 7969660047360073564168) (lf 1695879) (lf 1695879)) (lf 3557179428) (lf 7449960551) (lf 8486529178191163850776)) (node (node (lf 711652314142883974) (lf 6272631656766815633428) (lf 711652314142883974) (lf 711652314142883974)) (lf 1597507) (lf 3227913) (lf 7822230229749414133804)) (node (node (lf 2885984291) (lf 101166479114282) (lf 2885984291) (lf 2885984291)) (lf 1728659) (lf 810733698323546119) (lf 1008905279691817012))) (node (node (node (lf 1409392645) (lf 1008922871877861460) (lf 1409392645) (lf 1409392645)) (lf 3154468903) (lf 6913040483) (lf 6641602569237720039448)) (node (node (lf 96766755176584) (lf 666609712812425228) (lf 96766755176584) (lf 96766755176584)) (lf 4161060886) (lf 62129856913457) (lf 7084360458003596869660)) (node (node (lf 7969822186296669536392) (lf 972859988789952534) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 15369674949) (lf 3277083) (lf 8855355984270085161004)) (node (node (lf 15369281699) (lf 1071961172301643838) (lf 15369281699) (lf 15369281699)) (lf 122060287918230) (lf 1116991672695062580) (lf 8486367067296275890234))) (node (node (node (lf 1122439) (lf 1026940568922259546) (lf 1122439) (lf 1122439)) (lf 35737416605713) (lf 15369781444) (lf 7084387477402337886232)) (node (node (lf 1220629) (lf 828747003226963980) (lf 1220629) (lf 1220629)) (lf 32438948806682) (lf 2023635) (lf 8486367050803601473564)) (node (node (lf 18143888236557) (lf 90166933094432) (lf 18143888236557) (lf 18143888236557)) (lf 119860593524939) (lf 3350935) (lf 1116987273641803820)) (node (lf 15503515811) (lf 2040025) (lf 981901273039798279) (lf 9150620990736868098106))) (node (node (node (lf 95118293049477) (lf 1117015860944126048) (lf 95118293049477) (lf 95118293049477)) (lf 16174686353) (lf 130857387704486) (lf 9150503878454858579992)) (node (node (lf 117108257235077) (lf 855785093665898508) (lf 117108257235077) (lf 117108257235077)) (lf 864796144299262110) (lf 136905708208312) (lf 8412724189696705167388)) (node (node (lf 6375596059) (lf 101166076461092) (lf 6375596059) (lf 6375596059)) (lf 7449731143) (lf 3187075) (lf 918833287144243252)) (node (lf 101166211170440) (lf 120410684874907) (lf 1117012563415990362) (lf 8486529200181396406336)))) (node (node (node (node (lf 1335429) (lf 9150611993433217990732) (lf 1335429) (lf 1335429)) (lf 26391299260428) (lf 1008928926708908190) (lf 136347495776267)) (node (node (lf 927837191354318982) (lf 747672307484590088) (lf 927837191354318982) (lf 927837191354318982)) (lf 101716973740197) (lf 7449927727) (lf 8855473066865280729112)) (node (node (lf 48929945346069) (lf 6494019607249497178132) (lf 48929945346069) (lf 48929945346069)) (lf 15235326147) (lf 3162383) (lf 9150422824656682041388)) (node (node (lf 12013838499) (lf 111062083567658) (lf 12013838499) (lf 12013838499)) (lf 48384216547396) (lf 1035913683047514123) (lf 1026919678201331764))) (node (node (node (lf 10000343173) (lf 1026937270387376212) (lf 10000343173) (lf 10000343173)) (lf 11879702699) (lf 15504023779) (lf 8264916047727113371672)) (node (node (lf 5570207763) (lf 6493920523659648335884) (lf 5570207763) (lf 5570207763)) (lf 16711622837) (lf 62129789796400) (lf 8412526031313100505116)) (node (node (lf 50031738724379) (lf 855785094336987158) (lf 50031738724379) (lf 50031738724379)) (lf 8412670172895966150788) (lf 3162407) (lf 8412670155297269645356)) (node (lf 11611185285) (lf 135254830104726) (lf 954868683179196480) (lf 8486457139288823463994))) (node (node (node (lf 9739988966106397196292) (lf 8855473103149164445786) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11216124826914795126800) (lf 15369535652) (lf 837753100688637976)) (node (node (lf 46731190542357) (lf 101164465258508) (lf 46731190542357) (lf 46731190542357)) (lf 104466155454618) (lf 1728691) (lf 8486421093999130017820)) (node (node (lf 15944663597068) (lf 104465953177632) (lf 15944663597068) (lf 15944663597068)) (lf 44535388872717) (lf 3260743) (lf 837768493851426868)) (node (lf 12416508069) (lf 14564368537) (lf 1008922873824018516) (lf 8265096213702441074752))) (node (node (node (lf 918828891648401540) (lf 9150621013826612281444) (lf 918828891648401540) (lf 918828891648401540)) (lf 434227) (lf 66527500755045) (lf 8486457120597125791768)) (node (node (lf 117110136283269) (lf 909831587729227788) (lf 117110136283269) (lf 117110136283269)) (lf 105565935485086) (lf 901182) (lf 9150593952646429409308)) (node (node (lf 14966579355) (lf 8781505953182282924068) (lf 14966579355) (lf 14966579355)) (lf 16040845519) (lf 774702707851493400) (lf 8412670159695316156468)) (node (lf 58827831877675) (lf 1794205) (lf 1035951066443415563) (lf 1035933474525855808)))) (node (node (node (node (lf 1597575) (lf 9150666036628746534988) (lf 1597575) (lf 1597575)) (lf 96768634470540) (lf 53332689952801) (lf 6641530511643681980440)) (node (node (lf 3288473609) (lf 74773770272776) (lf 3288473609) (lf 3288473609)) (lf 101167217918100) (lf 131957436235982) (lf 9150666008041444212760)) (node (node (lf 18143619751945) (lf 828759098391920660) (lf 18143619751945) (lf 18143619751945)) (lf 55531042086981) (lf 3178773) (lf 8265006130714777223212)) (node (node (lf 15235113123) (lf 972881985465417790) (lf 15235113123) (lf 15235113123)) (lf 119311307415701) (lf 954857688062918700) (lf 8855473082258443518004))) (node (node (node (lf 13221601413) (lf 8855473099850629562452) (lf 13221601413) (lf 13221601413)) (lf 11745452199) (lf 15504007331) (lf 7527082313574408159256)) (node (node (lf 12013707411) (lf 666609715362562060) (lf 12013707411) (lf 12013707411)) (lf 136902151184537) (lf 16175186096) (lf 9150395794262824747036)) (node (node (lf 102815008792731) (lf 765696601867157530) (lf 102815008792731) (lf 102815008792731)) (lf 12027736546106338197510) (lf 3309863) (lf 9150539918246993887276)) (node (lf 15369281669) (lf 66526426865689) (lf 1035933474257109003) (lf 981886980462428218))) (node (node (node (lf 1187977) (lf 9150666044325327929434) (lf 1187977) (lf 1187977)) (lf 12953460911) (lf 57731273252903) (lf 8265006119719660945432)) (node (node (lf 83418980732527781374738436) (lf 909817294077853708) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1564735) (lf 2023655) (lf 8412670146501176623132)) (node (node (lf 10537361549) (lf 882809985133166624) (lf 10537361549) (lf 10537361549)) (lf 43985633050636) (lf 3244369) (lf 8265006135112823734324)) (node (lf 12416508041) (lf 1794139) (lf 1080980467862077524) (lf 8855392024062220468288))) (node (node (node (lf 647215) (lf 1080990361923174502) (lf 647215) (lf 647215)) (lf 417811) (lf 7382851682) (lf 8265123213309972791320)) (node (node (lf 7822230218758660702340) (lf 675621310113693716) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4362584112) (lf 3187075) (lf 9150611967044938924060)) (node (node (lf 53330676293663) (lf 1071957877524906022) (lf 53330676293663) (lf 53330676293663)) (lf 1728595) (lf 954846692946640920) (lf 9150539922645040398388)) (node (lf 102815948431523) (lf 1745101) (lf 1117015861950873696) (lf 9150666030031676768320))))))
set_option maxRecDepth 524288 in
private def p18159 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd4a017c8f3005e2492545c47909c92a2604a82f6950b01441d74a5b8862112a308c3810731094612882fe879713741e545f792c60ce228cc3670a320cf2275c04101fd0f2e1e584ea8bd702cc05c88ac8a7b012429e45dd831e08440fd4541844e09542a081fa8b7f12c412c42f582ea0b4c17a45ab80d60d7a248c48105be07d416a440d881a124427a459784ca0c322c5c2bd09e50f56075829e857306d414e4103856a0a7a07ec103002a03f20aac48b09ed03b607682b914b617da076c063150a165c032815502ae03b430883d50bee060c54442b980ca0ae41f285dd07e617aa1eaca850b2e03b430883d507ba177406b858a85732a142cb80ed0c220194031815702aa033c06e80d70b7e16ac2c584d105712a160768611150a0fdc54585ea951b0b7c1844a8b81da184453683cb0bed2a261e9858a950f090417b45bf81da184452781830b7e162c15f84ee950b137407684eb0c212a0e0d48214950309dc147460b880e1092076c0ed0c15181618f835c81db03b430242cd85c60b320e0c1c1054529fe13684bc81db298c52d85f701da139c1dd85dd14fb0cbc53dc389074529e61df84e694ef018409940f584ee0b9c15540ed81da17ac067806500c6292c1f381570bba132407a859681db03b41f885f694eb11ec2724a738916120a076c0ed0bba29c61dd84e681db033c032806301da055c2cb40ed81da26fc2c54a6f865e113a536c06507cb101c1f24a6b87a229a6030834a94cf01945254a6584da0c3217ac24105e903d607a82910b5515c621d857084d709741354a638772139a530c0dd02ad297e0de829c94b701941f883f914b5297615d830c94b7177452585ea94b30654101460594a6181252bc06314a12956158819894a7019c5264a5186f20d6a527c06500c606140aa4a4d88621212525c38107cd280612082d314010026025855913e627ac4fa80090399292619f85198a3201624b1c51900ad0d5e46d835712c5291e01a807487db0fb44de4a458112021c2524499895a116c24c4a4387b610aa094c1730252043a520c23b04e528fe1c083e0947b05e417b4a3b82f6043a4e2c17d138928e607d8103017e0a7251bc1cd001e0cfa4e2c249138928d64e58504946709e41644a3181ce06b4013452d82fa27c209dc1090a5a04ea0e3c197038d28be04f805a945b02ec0874a2b82da02e40844a298042031414f81c69437143429185689433143c02c4a13862e0c5426c49f184920bda29ac1ab0a6a150a4f2c09b0062084c03645718872009a2b7c9f1067d01b6031806c8adb012c4f2433b809a0cea2b5c369142515a60b38a1a80b3011c02c4057808e015a09cc065027104ee032813a827b019409e4339809a0ce219fc04d067d0cf6026833c82130124084456786f20d6229ac56d0a6915862b78a1889fb15bc27e454f8a9e15822b1c5630ad514c62b185668a0f15a429845018ae21402008c5070021141628280108a03140400844fd89fa00420e9c05303a5043e028810e944f136c27549b780a626da2a3c3cf138d15062a38540944b008c19b4a23848612a250fc4b306f9073602581cc8d830b9c360455584c2025a056c0ad012d14662a9850c84d709ac04b4517807e01d2040c0810a2e14642b7856d0a1a155450f83389443101427c4a1f800a016201ec03d00f5287612182088a3b14740404a17808e285a50dc047023204222aec41f0ab9140e023850289ff13fc19e4a198a2e020250bc0810a2e15bc286805893cb27940e64055808e015250ac50f0a91016e023805a80ab00ac02a4a13883e0df2508c2eb0b6514b6292852c941f08f42544a0d817627da2adc54f0ab51576040837d0aba145a0d9c327036507ee03381fa9417066c11f820894130e041df83988a37146c0404a0784f20a42502c279059d280e17382fe940305d417c42cb84f60b2a4ffc27b05d60b2a4fec279059527ee1c084ca93f30ddc20b4509815214224fbc05102f2043a29dc56d0a75143e2b6850e831304640c4454584f20a3a29fc09305f114de17c817d076d14562a282568a17012c28a4509806a01ca27fc55b0102142c28e433b8a6e14fc27f85090a1a156419d49f58a320202281c0810a2e146427f85030a1a155419dc33b00b127ce2b6855493e314fc2b185588a2b06440e6406d80da095428a85478ae2151a292c56d0a49152e284854a8677001419d45238ade148a297c5690a5d27be12282f893db15bc29b452b8ae214aa2a9c56f0aa514f604085190a06149408445278a4e15a429e49eb8a1214fa4f4c43108fd279e0be8179076d279629f80810a12146a4f1c2550a8b02042a2856f0a2d0bce0de881885e30bcc04882f093c313241f149df87020f8a4eec18706010ae615c829e93b7061418049d980c20d22138c2d705b20a1c101426384e2098c04b49d7833e090c10149d5847e080a4e9c2e70551274616b82db032a273e120820290330ac414e4815902a206423a847b1035206640f84771031205640b881508f2204a4e6c0850112105a4e5c5690a4d0666140829c832f065c0cc84d893930dcc1a949c789ba13aa4e2c377012d270e05d80fa87b30f64279455d8ade15721dac23d094d0ebe1da84cf075d27060de8456836707140d98026937f0f0427349bd8196051a4ddc3d70c9526e613d82e1059126de0cd823f03a5) (ReplayFast.packedGroup 6 0x21b43dc838101ba0e6448483b908561f1a3dfc3f503fa1efc167486d826e281242ac85509751efe3df86eb104e216e06e8a0690ab0dd412186948eaf2c5c24242cf87ea07f41678195832a082404a83530eab0c6c597419f846e2ca20cac19f032a1142167c1f516461d5c52682cf0eaa1e0c09b86b68eaf1d5c3c286bb109f04dc5254695841200941a941fd83fa2c942a3884f03ea1a5442a885b14e62a2c5bb883c90b729cc4224855920a07d442185cb16d220fa3c3c38f004d1a563c381fd164a0fd42a3884f120a07d458d885b14e621545bb84e7077e2a2c521869490ab2da442a838110da0e6406e86f30e02101c56f486d87762d4a42ac84b10aa0eec23c84e290b7216c4368b7709ce0efc2e58a430d2d21b65bb8b710b962424434485b90b60fec4364b1b83ea2c6c5398b410e112da621b8b08965b0b7c27b4b1b910a172c5bb88828f0f2c940fa8b2d03ea2c942a383f516362da43c38a7316e92dde1958ac096eb139c1df8a430c951e1e53987870f212da60fa8b1b16d2139c1df8a430c912d260b980c3028d2cf60d084549663068418e8454965f0c4c2274a7594e21dea427c547164a0fd40fa83fb109d24161ba84a4909f2d24598884f1086211453a8836909f2cf442d884f0e122cbc37d484f81ba2dcc1dd8611120a213a5b9c90910b92d265a487a50f2e1e8c3c78b2f0ef52dc62e5885696cf0cac5994b3f830a0562598cb3f16ce2cc25b7c42f08ea111a42dc90910b52db61c0839a96d709d416b478792121e1a5b4c78f0ef624243c24b6794e62934484885096cb0e045834b63936e07aa5b0c4db08d526f64de83d316bf0c6401184dd16bb043c1db4b59871e13624dec4dd075a135c4de8b5896b70dd413384be96b30bdc16b4b5790de101c42e4b55880e2b625a9cb410de50f8e1c083e296a309a426144c186ea13025a7c48b09e92d265268b48969b09941114b4b94661b125a4c48309161e621a1c3c906852d1e38580dd108d2d1624684f6968709a42604b4181ba2a7259fca4d14e6219259ec86310de29d44364b3b885a121259cc0dd05292cde0c28b3585c60c02599c1b908ad2cc65268a7310712cbe1dd8904965b1df4539877a9657060c3304b29848612f2593c1850ffd2c9613384c296471ddc526877a96430e6458fc4c905212c7612184a4859f12142638431059e1d5258dc7a714e61e92518c3bb077a19321bdc0a106f528a60dd8a30813702ec514406d813601b258cc375151d23ae23b84e48aaf02842ab48dd91d623722dfc0a70b7d1466050851889330dbc24c4afb80962bea563c48b158d2a461b78a908ad702942b54b0187f22c024f7c17913dd04a6061812889df0a0416a42bf857e13ba1f6c17707d92c5e26283e6962b135c16d4b13804a0d322e5c433090917262e48a730b952c460338a729587136c5614b0f89aa11c219dc28105ad000e001833a90e711ec23c8872961b0c7c52d4a478152291a093c0370176049c07d4a1389b2284c585c43f004d27560cd89d49613137c23544a18326074a24fc49f012a1282583c277099516162c283bb114a1632568c46115a12c1618184c2960714e40e64afd82ce2bf2580c051075e023c0458aff87e6105a57ec0a30a7902ce0b380b302112bee03381910a012be602984df08e12bde0fb89b888c712342314af580a22bce26984cd076d2bc62468aef85ce13da576c4d1076d027e04f822900af158429e850d0002015a575c1a90529142e117850a9437286c02a4ae9886e1142239c4d3099a0eca237c473099a11ba56bc4df15ad2b9e0c68ad294930e041cb4003801e000c5244adb80a2013c56d4ae589ba2b0a570c04f0691229657084dd079e023c0458051114a105a571c05107120eca570c051079e0eba56fc48d09e922961c583b29127229408d889295b7240456d888d00a2013c56ec11311252b6e0288901009e2262480cadb0232047c4804adb920e0454495495b8232256a56cc2e709f1164612581ec8af316442bc4ad780a62b5621b84708aaf14442ab83398672001402b4ad3845215b219dc33b03992b4611a81cc943303fc20080f886f70dec50c855e959f022404384a8873f0e3418d84d88277010c19b839f069102e60b680b9029a044c09d4acd83020c02565c31b069916562ca85a70c4a036436f45a781aa037433a45958c8a1adc06b87768af315d42bf80dd0af116462d3859101b216522d3c0d701aa169a564c431088d2b1e46c8ac5898a11fa1c9c4c50726112a561c2bd09d92b0621b844e957f10bc2234abd850a03a41514abb80e2087a55cc3270666009a512c01514492ade1738300807f00fc03d4ab5819e0a4a559c06103e52ac621984ca955f09ec556c2eb152913ce1e784f29557092c10b4aa984da130a553c48709ed2a9606c8290954703741484aa184ee2a7e06a8290953b09dc148496989be0eca475c211041a23aa46ec8dd041e25a2224c43108912a6e1de861095330e041de80d90731250e16084f291a309ec54a414f829e2342484c38111b3101c1f0414f829e24240a888d891a323444a143e3880e0f8a46ac153029a2352482c47b09c523c61bc806b11e113be26e83d309dd2346482815311a1053e0a6814f11752a5e24784f6952b07dc164419d833a067c26c4a9389b2067c16d4a9188c20cf2547c34d07ea)) (q (ReplayFast.packedGroup 6 0x2341014b79861207841854b7587ce1e025b4cb5f004e2d860a0821e96bf0a1c144802696b7005c03b4b43846e080a58fc28708761362248c433091e124427b4b0596a6114a36cc44f0db2115a575c1f505aa0b7c0aa48d9880e0f9446c8135098a121427c81f5163d28f616b82db048228f23a3cb830e8d283e21b8452939f009c1438a12937b0c4c1a8481389be284a3dcc2e70fc91bae5c187428dd32e1c42c421f85b6273c16b406980d2087c50745a78992236226dc43b035e11420d8c43b03621142260c4df09b101a61f98068843f0ffc0344195970e21aa034c069102626f4260821f0ef620dc201819506372e0c39d421f80d2204c554821f0dd61ba420184c100d22da41a9831b0f72136c5b084ed090e27a436f82c10b4d1ee625d848713d21f645bc8834843f130437480690eee2da41a9831b0f72087c5b047b989821ddc5ba87788dd701a43758069069e0254374809306a20bdc0128b5b04060b5426883188dd32aa437446eb971a0d3a374c0691026177403486e9098220ec1fd8aea8dd313040348b0508621ba43f08b870fb611fc24387b88dd31bac37489e9090e139c1dc84bf08de07741a44b1f85be0b623dcc4df09ce0ee43dc46e98dd223ac5aa882c960b01a426088230fb22d5441546eb90522d5441946e996ea209218cc319163d13060348b0500d21ba426086eb0806283a58fcb5f07a60eb2375c6f312121baa374c4c100d2204c5828a0f0806177437789090dd126f60348a0e8f07123c27a43958806203a146c395051a296a260c06910261e0c03484c1168226f2582cb6907f60d3a4dec785170224241fd878e898301a40a5819506a20d3c04a809306ea2d0c3c18b050982092c4de8a030ff92c16034814b032a2bae1a883130df52b2e0a8835c9557080c16a4a7f921221623c1cb410f05289e1dc83488f0701a450788130bba1e0a507cb69069d271e13a82da90db134426a846a90271d545b483528f071e0c48483fb0f15202624384be900b0b5413b886c8ed3165454e46a980d61aa239bc2e709ce274c17f8ab7055e0efc13f8afc8e030eec3c6406987ea01a22d3c5a715391b8e50784c28db313544e846d78342114236ac3d3138d1b2616f84f88d6706a459c439b852a0a44264839b088a139229ac53515dd1556137855487d729c43c5439397061cfa0cfc391052101a61fb8069033e1acc3718b870dc20e4c36f8755069a0dd45c543938dc62e1c37089e9090e11bc0e48a7f0daa1b220cfcb89164a01a40cf873b101201ac3bd88370352085c12584c2833f2e24034819f164a0e4c36b8b870db20fac3b589e887d720ec41a84db07d613b458282d88db32e1c36c8701035227a4243873700d62aaa39bc807101a2d845b48aca8e0320ec41a87d916d22e5236cc5dd0e6d1b5e2ee877687270e4c36b86d900d60d7418e86fb89ce0ee41a046d99706201236bcb870e6e1ce44f4848708de1b5c53f871a8daf072436ac27713a51aa64f48217090e092c25f43938e1e1da43bb806b13d2121c247877906ba0c7425f846f03ba0d12034c3f7164a01a45c883930db21aac3548b890df51aa60d4831f0d521c2422584c5085e0e5c38083b9144d1aa6226847708961c042628b1f072d0e4e5c48b2507ee01a45c88aeb17221aa436b8393171e1bfc5c38ac30df10e4e36a8813086206a41c98b068daf1b5c5c786cd0dfe2e1c5b486f9172b0d3426d831b08d62e4e2438aee8daf1b6c36a8b6913d22e1c1a684870dae0c6c5b04aeb87ee2e4c5758b8f170e139c58f86f895d71b540d48aeb09ce0e5452d4b9387ee1aa62ee86a897231a8435d8b910eaa0d341ba8b8b170e1ae25c8c6bb0d621adc5c7c31f149a0d741088b0c80d32c940348b4117122e025c6c26d09812e2e5748b7188de075425f4069968201a2409cb8715d6205c5b8881280d301a45c4c75516d20d32555caab097d2e1e219848f08fd17764f48535890e12ea034c19f058a0fac16c82db05be134426a85350bba01a45264535952e1e5429a84f68ed7121c53f45dd8ed627a429ac48708d501a618f89e904620d74586806b00d2063c29a85dc970b121c2374b8383522a0220dc41b0739067e5928b69069a00940cf820297031c4c3cb876f063e2dfe035835c96fb09dc5a94b7b830a2ada5bcc48f15dd1db618f8aec8ed71dac3b68b75891e27a25b8ca2707722c825b4c37509752cee59d845496a706841474b4b948e088a58fc3b907161f1a576c0dd15132c7c1cd49f1863e0e721e6c4e710f50d8e1e6834084d30d0401c834884bb06e410e421f890e27a20cac3f5043e024c1a98319032a09740ba817915da0b6a12ec09306a60c6416a82d909a205cc1db421f832a087c13482d913e20bdc12e84be84d306541fa821f028e008c144835315120b5210fc26906c6087a597c2f705a92986032806314c12cae0c281810d092ca60c184289647101c27c4b1b96561b3258bc09305ed18a60c28628832b100c0ca49058042008c104809506a51a5604880930d2921b616f82a890ab09dc149484f871a009a3e5c1f514991efe26f87b9875a134c58442cf81b228220fec267044506561fa81fd03ea215416787b9032a1efa3e3c4df07591efe5268a7310721bf442787ca8f7307d40ca8a4d14e62142167c1fd059e07d43df87b90d8a0bac5a547b983ea) (ReplayFast.packedGroup 6 0x200409f812908e60ebc4fc846a8287148419d82010bf2044407582a313a2050c52f45f987ee20841df867e8a43139c19d403380661f5a207c63714121cd219dc40104fd080619d8201081e17e41dd8825080e1cec290482591b20802338cb4f0ce11f2e56c871a8e7706a427c82df05ae0a3c09a89e08ce30e5439e465d872a1df22f7c48b1491103e19d840f0bde100453a45ef88020cec2fc83bb0402103c20385ef13aa1e0c27a8b850ef117e6273833a84030cec10083f70802147e5c18a710e65080619d840f07ee080219dc51f080e2a4c19d45df95b21c9228fc40f0a8e147c13f83890a8e0b6c2e881f509be0fcc42c885d091e173a28fc143138d103e200827f14e2103a262c1ad0376009a249c43d08e1103e13f840f0aa2124c4df86788927103c13f849310320684224449388ee11ec40c82b1035a06ec53285df107e1dcc5b4440f87ee09fc27383c10cba0b9c591867087270bdc124824508dd09fe00e854704fe21ec43382af87ee2364429427f8a8e0abc3a4827f17061e4a157c27f0a8e0e4c15787150e9e10c41fb8b650e850e5615d8a6486771b2416b42af8a8e09fc4258547072609fc1fb82af026a0f8c4e342af8a8e0e4c13f83f70862271c1c084070bf109fe1c9833b04fe295414089d1026a151c39d8a4b109909fe2a3833b10de10c43a4828107261fb41fb884d171e124430082e715b22bbc265840d05fe0c04207849304fa09fc1278ad3055e14f4089811b07310cee1c9833b0e76151c1ca885d080e147c27c439587260cec140839514aa13144e843958a8e0e4c19d873b14aa068458683948ee70e3421e84c08e770a0439d433b8a8e0e4c140833b0ffa0b9c412433b86761f2c277433b86760a0416f877313a204d409f82f7049209141f18a9708de21623b9c2810546033c0758773060213e40c38a87880e1a0a3b9c66915361f9219dc28102860cec16d82df03ea293441243938a8e1cfc3b9854710660e4c4148a87152704d41f24a87880e1b2419d439385020e4c39dc14313a220621c9c54710661cec1c9877e8e771f8439d8b5510511cee140814306760b7c39d459185520bfc0e4859094bf09c433f403385020a8c06780eb0065292623d8848938f1bac3c4484b97061e92424c449096e08342e7482783ae11ba412c7fd0602061c138869c90030a042e882db09a62754238465d84e21972338c4e7078209c4338477397061dfa39dc7e10602061c138867c8dd309bc25f46d9880220aa36bc02116c1197e5c187808c2b2e0c39a45f989f2132c16f8b6a8beb061c55b45ef880e1b2416a45e5877a036459045d981b20a52278c4dd079e0adc27845d58916173a2e8ca93043d173e21884808b5306a4147452188021cea09cc0d9153902d60f18344803b0fdc00e40339412197a00ec01d0272138401980b50bf22e1c56b85f4803f139c1df82710d110076200813909c200cc14081c5016a007400f8b8109de0b7c5918a710ba109c615a83d483672b643b141398272151c01985ef016904e62908139006617fc05a4139880209c40d98775070204e22a8c2b307a914862008547006624242f080b483670a0429040b5850207145cb80b5089e06cc228452f86e60d3a290c2b714bd06ce0a081b28a3f0f8c09a82df06751316203813513bd071607981c5054509c614582708883122c5774387886e0e1a21ac2db150e0b5a1cbc33308a50e1e5be84508623101456c42718a8e09c2143c373069909c61fb8032833f07d424040338066067c3c48781040310040d3ca710ee5067e019819f0f4a23643c9419f806610040cf88d914e9067e200877507021e3c1f0840516ea04d426284e70f1a0ee421a41398b522dd409a80b597361b641438289157100ce01980b5027106560cf8ab0827310044148139077209dc0cf885d1562132c42c842d09be11c458489d5090e13dc27a82df080a0e1c16a41398bde217409c837f032a10dc26f84d9163e0a2455c8ac0832b1ba442e413984ee0e5c558831d1582216206fc1cf08e102d605a80df02720ee41c0890908022e741f08135032a101421a413990de18541f18407026a2e4413b84f905be09c416b82d904020a2455c8b0481bf02d4524831d01be2424560819481bf2dcc43740b588022e7c4194033880602d40d38a710802069c40087330b9e174c413814b088209dc4df84e505220a3c01981a1034604e405b80df0a3e148427e853106222e1c2b3847c827317444138ab1099604e441241a78bca212c200882104ee139c148828f0722068455884cb109204e62168138816b100c0d380b4898b10cc2e584cb03ea271a21acb9109be11c41d689d516290e1e26b83ac8273114c26f81388643101427a41a7870209dc265828f085a1b5a05ac0b508022364203827709ce13e414883b907820b9c06786790fba01840b7c2bb026504e6199832708e2073c5b440b58802052c22082c50bb2175439a882f100609dc148828f034e068c05a84c5070a0e1c24284fd04221544190835c816b0f8426583e702de10d405a81388a0b10b45984139827214bc2824b9f91b221125cecb8f07ce21325cdcb9113a211425ccc1bf08ad2e5e21d843916d12e5613b82a89723135421d821e971f21341c08832971b013c02981f097032e045b44b8b886612242404b8988e211ac0e884a49703))) (q (q (ReplayFast.packedGroup 6 0x13c4398846d0e5e11e4396847b0e5610dc2ce87cb071e13640628a63076511b627887310e321cb423b872b0e52136c236859d111a18cc44a872707120cbc19a83b3074602ec50c489589e21cc41df888e911b01841a38ab9071e2232447c4f109ce1cc2394c4f114c61cc238cc4f10e62167438c84d30e52126c24e8a63075a0ecc0bd809700be0d22394c46f09e21cc425f81dd144e139a38cc4f10e6211ac243889d07120f0c19083ac89e30f2c39484f305820af431985f50e3111b623684f10e6111b62ce846d0e5a11dc39581bd111e2702150c2b5054111b644a872b08f61cbc23682af0e322e4c5b8446d88da0abc38c446d89be11b444e838910960f0c1e680e914f511b623684d309aa1334452889d913a1c9a452c59d06622af4509446d913a1c9c26f83310b3a0c942eb8b9308da12fc0ed829c913b139c1df86331003018440048958b3a06f421b8453111f0ccc193832f0bae1c9c14e82b514f218ca446c10b0765212e07883d707450a860de84db1382114415083170086038c013463785520ab40b881088763135c26883b0860f0c1c31b83bb0c691ad639f8749077a18ea183c3c1077e1cd20d7c6cb060e1a9c0d78aa90dea1ad437b84e5151611ec3788ae90ddd1ad656182bd09da1bc426884cd1032114435a86ef035211d44b741af834206bc3788ae50dee23ac37781bd15021ad20d7c5ff15861bdc27284e707722aa437a847b0dde2b041978327035e06fc36e8027077e188c08584df106f0e3c1d9430784ca212c3778307111a1bda183cac3057a1bc418382df168a20da446c4e508f620da425c2650372087441786f709ca114421b86f108f220de26186f4905f2b0c15e8b62904325f4153899e9027014c23745b789ba20dc1dc88210bfe204c1dd882f160216da417c83707720c445424813904220bc1888812906f2084273882f15b2139c20284dd10272a141e18812905f13742e048259276256c453482386de063400648219042023c04583c315fe2a12410c8210bfe208c4128051009e20bc0988a710afd20be53882bb0afd20962ff89bf1047208426e85ff00a2013c2f08823104a16341de811e904b0144027812c90470144027801b002603fc15d81309043137453188138b5e17841e881390b1917fe0278349114a298c2ff45bf95f22bd420285be900b0454089889e8bef09ec17082a88b7f014c237848709e915be1978ac08aaf08b42df40b3822602ca006c4610ade2b42000c1190aae272c2b4800d000217da400c3d106911f5e0dc8ae88f97113c26d8ab88733035c1cc478184be0c12371c6e309751dce048809309490386130849d097d03365af802701c205041c780cc815302a403b432988720ca42274335866a2e62234c46909b11d1e21d8450819b042c06647459202226456e888c8e830e24409473b841a28ca39bc4df16b11cce56784be8db305f416b46d785020a7a33fc1730186043a338c313004d047e08f890b111e0464481411f8ce2225408f892e8ce3044c08a889c8c2b185438a44a9849212a2320c6410e49197e1c780cc8cbb00ac28c458585ce1612320c7b3155e1ff230ac75903ee1e922fcc45109aa10e421d82a30bdf039c01345d785060a1401343a587560e9426c409f8096027a2c3c24703a5161617587b28aa30b8c27c45218fa2123c3e7451f81d60a92224c8a31246047c4ab443f85d61ea205fc0bf01821362207c2bd07b110362028a4287ab137c23643cd876628ec1d6439b88ee11ec3cf433b810e021417b431b8e9a06a43d042af85622992146c75103521e9a13fc3fd003909f61e4834084e3122c4f44105863a0d02019c2e704a1007e23a848910910076290801f003a00cc431827109ae09d426884d505021e2c14886d907720e44558886108e20ecc0e48105055909c62008521003e007401988630a8e219c41583bf0d0a09c43c5849110c2137c13b829107222c1c2168471039227544024033803e151c00e803310f609f41dd8401106d09f600e8547003e0f34019c401003a00cc00f83f709ce0eec46c8822840310cc2404033803e151c00e82ae803f00cc00f828104021d1c3c74201880208045c1801f09a210c401984d508fe2e1c243846b0e8908062188033003e0a0413a877507ee27ec3c04033880200ca0d3c4e70f4900ce0d3801f050209fc01983bb06361dea0d3c40104020fdc0d3833b0a420f041dd8b830c6a1ccc2038670840310040d3833b003e0a0429083c107761c3c32085ef0cb9069e20083f70676069c100851f080e139c1dd87ca8403069c00f82750b51069e00f83f705020cec0d384e707762d543ad401f8802007a0f2c4df09b2050e21e8b0a803f007c10087470402007c13f83f7006610c40a181e50702132c146839a83cb0a2c32f87408287080430a801e81bf10fc06f403389ce09fa00fc401040200cc3c7882f003e0cea019c20100661dd419d8521027f0ee41df89d90c8500ce19d82010dae14840198551056204fc14e40338a420cec10086d700660a741ea813f8342112423b8143077e161409f86868287175c416813f8ee61312019c33b040214840a1803305460ee4094c1e5069100ce1dc80cf01d60a6c207803309ca03ac06783df086211dc09483811412132c2c3827d05ce2adc17f840d15b205ac126824f15a61cda094c82d09be) (ReplayFast.packedGroup 6 0x31c46580c3115a092445d8243116a0b1c00780950162008c09e8538818f059429c8005018e22dc11c88b3046e22d40c8862282cb030c4568005018e22dc11d88bb046e22d4163800f012a02c4011813d8a5604f2063c8bf018e22cc0b28887008e030c4568005048a22ec0cd800f00ca01341b7851b0a9607ec17e88ae83f7066c12c88c882cb030c4568005018e22cc12288bb047e22d416388bb115e0bf40cd854103b222c2063c1fb0336003c02580c3115a01940268208801f030c00788ac800b00140118a8f1181003e0b288ae800b02741b2804d000a0d9406388b30096030c4568065009a146c4fa89eb13e605cc46588bf08c2003c1b2833e827b04f41ef8353118108962a188c2841327d44f988bf08c215b419f40c7917e031c062802103a6030c456804d0412027604e88c2841302b4443826b11960dbc22c8065000a140a026c22f009a232c1168254809b05cc117822500360084000809706ea082445a8227116e09bc026850e84df09bc2514375844a006c1178023002a00845af838f06db074c135c46708d108be112801b004200044598235045208bc46588b7116a0db4101826b09490db6459823506d3232c0b9c3751181058e46089f70046058c45b8b19119608d40ed88b282c708b458c88ca814b05ac1b44001800222fa04ec0a5115d00064618367000222ac0b988ad00ca058c04e88b3009622bc0528179117608cc4fa89f302f6231c049809106d212ac19e8a9108b2129c4654001918622bc0528367013a22cc02581630a4622ec0ba88ad00ca152427f809d116608a445b88c3115e0d9c052800106d9152604e84991165148e04e837d854e22ca1b6c37d110d08ae0ce820882130a9c45d409d915e152408481630232027445588b902f205cc0bd81d703b622ec45688c7116222dc1158065005622fc1b68a168337028c45741099172077c0cd854d0a46058c0bc8175115617ac084454d8a1a15342a44259845a09622a6ca2f04a9066e0cd88ae8a9302b444342558a3222da0cdc519012222dc44388bb05fa08ac04e812b11620954105820d116a066c101451983b622e212cc4af04b112ce0508a1683170de40c582e505fd0bbe0ee8339116d02b60ef88b8809b019c45f804d119202640448085010e146444380ad118622bc45b83670966089c106851504ae05ac2a688c70a9e0bbc4e588c48a870d9c45f4519918600ac22c8519117d14b6181852c86d30da42ae4125824a016a287c8b903ae22c2056c04f01590bbe0b382ee89630ea4462449988be2322205c8b706fb079c45c436b814e287a19cc00b11910bd645a82f511590bbe1d488aa85d30cfc007c00f15a107ee1b588c282d30a9c4554005800a22e2005c1690aae116c11684b1014e0d9c026800b067e15644f985310ac6157c23e849906fa294c0fd89f4801712c411680a708b60d9c026800b067a27cc2af89f506fa07ee174840b09f105a622d83670a9227cc19e400d801a04ae0eb88b8801b232422d865d11610016457816302ca05ac0b488ad118e22ec33f81110256221c45f800513e6143c19c4005940222d433f85430a920014459824503ae076c15d88b1116e0bbc0c7820d058a07ea002ca01116a22fc33f812b110e044402880051196271429682fb060622dc12c84ab148900160068a91000a258a311cad1117d18863108623077618b250ac04101f5284e1df83c11055260613389809413161444988eb0f5b0b9c17587ac91270b9c44949fb894207ca44cc9591132047449549e18b0a23fe173843f07761eae17587aa82470474091812511fd062604e81888d970eec06e86ca8e1f1f8436980dd0ecd1ad654e87148d4b1c6c38f83bb0e490c1e18386b48c6b18d438786a501b21a82387c0d501ae1c3a31ac6350c3a037431749cb86ce10841be49c785b605d416a46b98c4e1b8406c86b893670e2426049b184da07ca4d3c2e1152926260de8ae8922308441078910930f255c08c8936930b1344587412f81ca042c1e3812e844308840558074930306d410e497d87a229da3ccc68d06f219ba3cac4770d2d0e6e1cd879508f21e624b9c6f701ba20ca4b2c37708d5256e17584f8928311e4348493b905a0f0433b42ad822e0ab2497c64d03521a4a491c3bb077e1a1a485c6e701b21afa345c3bb077e1a2a481c83b1203211c23a88408b2309dc1738a810342164246cc1a10a89235e23c847b1069233e41c8477107d229e37a83bb0dc9229638284750e151fde17584f68f5f06a42a247238372114236cc1770db11be639187f703ee1eba12ac25500a902a623d86f8806b00d4054488d85d609ec1644153891612020a8c15302a222320a9c1531119227622f8008912b137c06f8493004d224e17587ae911f223c4c389b108c226d2447c88f130a116c4c4488f88be11744d9488d91ae0534467400d83220dbc006415182a22502397c24909491cb64498125023224e212aca1504a91cae035863a8a83063c10685408e53044c45c47198e32117c4b98445134d1c9e3788627030e1b3a38cc965088a260231bc861106a0eec43b400980120cfc005856d801e15b2319c04900960ab22cecafb160513c61568637009228d2236c4f10e62167423684cd09be1cb423b84790e561cbc22787290f9611441978727111e0efc31984c300c2042c0f0813088db)) (q (ReplayFast.packedGroup 6 0x9a04ec4df0139066e1eb81fc809b137c026419789be124a0c8c3c314f9026e00a809a82ef27ec0f8400b82ee02f40ae800a8317062c0c181870da1062e3148664805306443d284e703161e3c01484070f0a06443d283bb07e61dea014c029036506460148763032e13ca014c19b0ef6069c1dc838903161e3c0e087a515521e8c1ff876f06f206443e3879d005207320e0c1a70772162a0cdc1a703161e3c1dd83bd0335069e57281a68337066c3d2419783161e3c1738ad9032e2774324419783161e3c180841d0582069a0c8c40503161e3c0e086490daa1e9427383bb0ef6064426f80090f3a23ac3cb4191838219240c886d50f4a139c1dc818b0f1e0eec3bd838903fa08241c485ad15b21d8c030826d025e07cc0cb8027064a29aa104cad905761d8a0fec0ef06620e8a0e0c1c103161e3c57289bf0f4907060c5878f0bea1d8a0dbc3ed076506460c887970f46070426f843715aa06dc23541c195be1e720dbc247024906463d18adf0f3a064423d87a5158606ca0cdc2bf0c9106463d18adf0f3a137c0c8842d03161e3c223831d14d62b643248763137e2b0c3d2419192ca2e220c5c19103161e8c272819b0e2606dc0198762836f06dc20286c90612070415d86488383062c27287a3005211ec3cb84e7077207042b7877a83371e8c014847b033507ee26f83890759073624684b4836f290c0db83f90ef506de32483fd07e21aec3c280d7036d07061df858b0f4906de30883bf0a8e1e920cdc7d70f2d064e1ee894283230f2c3d2418b8a8e1e94531842b0976121c190418984ca09720b9c157136e0b520b8c1711106123c442417189161234440416d930e228a0b4c433091e11920b3c06b042d05961d980bb0799058e4a88933023222820abc24503a5050e0ba82f681d703ac4be413d883a0c02095c263061504961bb84a482230cac22b4109802e008407d40cb81e6039c0a140c9853613aa063c6b9018e035c06e8646818f19dc06a8778816307dc5c540af8182213a056ca2309520b5204fc0bd028d01d601d8074813b0f441d94099856a147a03fc379096901f60db81fc80b71f2c26d857115722e6202cc45309aa0a8a02bc437072d01560fa82c8809b10f423540498092035c06c86bc80931b9406a877c808f1d443a483790e6100b6491893a8007000c47688e1041a23a2014c79d08f21e8a007c72d1131003614280e7038100262668a6e800b0b9c175864e8007000c4c5821112d5000e109820f12cd000600088b30a32000a000c8b9000a08cc45d8235119600044618229116e00244558049110e22bc08c807f00fa026400688b10056015428885130a0e153c29688c7083e15ac0c5837a801b001411481e1116d0016112800911560124443813d0009001e14082a2800b001400688b3000e019c03288b5115a0b4c505400d801222ac0248887027a00244558001013201244438047001a0bec014850d0a22141c4578167031215840328156801b001400488ab001a031c007402980020264024805b110d003e00788b7001222ac024809f110d003e00288b90606001c006c06700ca0bd2003c00911560004457816701320124443804700ad001600488ab11760df400488ab117605c40248887008e000404c80070ac2143400788bd001a00a401588b10326000404180050ce22302006c009115622ec0b88049110e011c0008099000e1584286800c801f0124443802d0019001e45d80091156001c45882a7025622ca003c8af0092221c00380091156000404c8119143500360248887001a0002004c003001e22fc004855311860d9c24c833c8013000c007850d000222bc46180990092221c09288c5075222fc463836702d6016c0048111046622e40b188ba8013000404c80088007000402480ae800322fc461804d000222cc1148049110e066c1b384990005002e1f481468003000412388cb009a230c19c88be8003230c029804d0002232404b88bf00160da2026c8b71192003c026845f117d01360248887009a014c04e88b3117e22e40f088b1031a00ac02c850d0aa627b40e6807f06790136007804d119601244438235013a22fc1b78002809b000411e8173012d012620588c3015a232402688ab009222fc114836708be0dac2af89f30a7628da026c229033623244578167117e0d9c44e4049915e107c21084b1118d003604c8058800b22fc0c8809d001a22cc45f800511560134457816700110036006823f116a019c0268239116e066c00288ab0092091445d817113ea149405888af0a7a15a439481df110d003608488ad01960324010800d06da232a006c8c302ca221c00688be82cb0bbc45f400989320022084c1651176042400d8001000a04d4011801505f22d7c32f416582ca22cc0028168821305b44658165116600144558249021105b604e88bf06de05944598461000a22ac0b680650092013428d851d13d6156c1744165804205940fd819b116e08e40e941fb82ca07ec00288ab02da019445f804d0412232c45c81df1192221c22d850284130594010858683f722fc010836f0b0e232a0b2c8bf02ca06461b388c282cb027422c8005115605b403288bf009a22e40ef8503110d02b605688b2827b046445740c782ce22ba007c5191165001645f8005018e232c12388b3048622d40c8804d001e12640e6400f800a) (ReplayFast.packedGroup 6 0x2a040d082770522114c15e40a587d2102c35b837b0d6200a458686b70d620c7c2c9858f0d4212ac23086af05ce2adc17f824d049e13e410980a506bd11860d0826d09ce0efc30f845385762aca205c3e9081610a627383bf0879102e205837b07d2139c1df842900522c341ca863e88170fa427383bf081610f6400864488170dec222840b0853200429a863c88432004321440b94ca0aec31f8b7f0c5d0fa654083e904ee139c1df840b06fa018421081a90b221b32210c5910d45102e1ca8625170618721f4c0dd09ce0ee40828a8886f70ffc1bd43978e3606a43ec437b95520dec27383fb072e0eb21eec0610b210eb63ad813d0ee90e5e1cb8a8086f713841bd8a7909ce0fec4008620872f200413b837d857a0a421bdcb41100229e427383bb07f6190a1bac4df15a90dbe18e8b7e85eb099c59981b905ea088a1b6c277134d0dae41f8a7110d104f656c82e7027902660de809886d303f4000417589de27440ba839286cb2d2c0f640bf817e03ea1a9c02d08f20c0a19fc1bd00b10cf60d0845686730c841df8b8710850c865c3869a859f19643dd82cf0f810c0e3458831078219ea02cc45300b210e421d80f685fb0f241a442f787860eca009c32f07ae004a17ac51701561cca177c1d915a90b963938181030a1a1a143c28700d1004e194844f09a610ec00942d38fde2e1c3f8403f807e00d41a542cb8d0a0eec33a42bf87ae276215ec595035218d2155c49b05550ace4eb846e83cb0cc41a58037074503de07b81e48557127402842a7864a009a0f2c0e9004d0456538883881c70ac436b8281103206b40dd81e5015e0a8408a80cb01d2038c12142a1815e1302135c38d0229090e1408819056206ec120c9d10dae08e605e80fa84370c74104c3790b55079614082b10571072e0c08ab683870bac59141b384ca0c2a0cec19d040d069e158859680eb01d410d416382120a8a0b0c0ab00f1004e0098242813b004c04e412b8026069a091c0130385047e00982388237004c2aa40af802602ba08ac01303c9032e00980ca820f004c09540ff802615c207cc0131129033600982a080b7004c02d40c980260332050c0130e81025e00985f8811b004c2eb408b80261312041c01316bd020600989ce80e7004c55c4053802628a2028c013012d009e0098026809f09ec17085f709ce0aac1df81b2808b09ec265402b84960aec182401b802603cc2f740138056004c15e84f30027013c51380530056004c16580510036011407f82b10611014e009805100a60b2c02282df00e6204c041801b01fe020408340838026014401582cb0036011407f82b1057d0116015804500a6099404580830036004c046807707fa0582046c4030089020604084e280e7014c015826d011901462008045859609042c6802b008a0ac4165804f0036004c56d80fb07860d22022c1150026006c16580f90106014c015826500e601142c685990b5e0354000806b0b9a0ffc09c85e0808b014402282cb00a600ac1328575022a004c00d80f9010601cc2bf857914e200042ff806b07f615f2022c04500a30fe406440458026006c16580f900a2013c2bc8a63008a028208ac01300360b2c07c8053005609942d18577022a02841e483c30bfe29c42cf411587720efc580859e820f014c015826d0c322d1430740c987860822050c051009e047a040c1bd005609b4050808105a6028623b847b0c19023e1598308810300ac13681bd0c0d014e12080530b5e00ac5c6827705761634027834907862a942f040538056014c02782b103e10116091811b05dd00ae1208ae107860b2c57085bf010202842c6826b00a6013c0158045011e045444d889708be2012050c3cf15c102061e7860e80572b841e7802b15c20b2c135858d008b061c022402b95c200ac022c3c90bfd00ae57083b908520b2c1358ae100a601440278045079e16342b9802b12a624a444b83670142041c04082e5060100ae1358051005624b4153830080572b841e785730596058c027801b06ce117c48680c903960bd44a7889f005612ca17acae1079e0b2c2c68051020e24c2047c05300a224a4496845f12610236047808d09490bbe028804f0246224408b888a85d3036454442d388f2180a165c3d115c1058e279824102c61634028804f07a204c2164c8211271058e028804f00a6058c135808d01160b242ff818712560bdc153816c8593014402783c9001d0b0626b829e857f014c02781ee84df122425a426b8a8e1704120ca6315c1070612081c084c70684088425d9416087212cc853080e219a0b0c3f702c1095e035800082c3058400e814884ab018c469424990ce21f443d8ac710a5090e0d383a2813b02741c68786807300e419b423f809218ac06e864a84772444000423985e22d7c21a42378e9a1d4423a874a8387070c0d88ab8826f1d7435781370ea502ce170827b05520aac18082ff09ca045c05980a3045214a42a5825708f206ca11ac13713fd046e08d88888387113c2b881c308ad08ce17586c081af08cc48580d701aa1dfa119c67d0c5a0374326422f93fe1d4a116c7bb08f21eda115c2791549089643883bd108d085e3ed848f0fb908262db8ae28317062c3f586f303021a220fec871164e1c2a0a6c14d1669073617189fc8383134426b822a83670b2c1648a2b0a4e142a0d3c0e501de)))) (q (q (q (ReplayFast.packedGroup 6 0x443c889bf01a104b6050809d02170cbc098409d802207c4085809d09cd042e00884e7114e004427382770522033c1dc830314d20c740508aa3101603b45bf873c81db01840d88073021604b2068c9bb14d2192a050c01101421e444df88010c9502860e280a101a1036e432847710d1034600881af04ee139c0a8847710d221fc07683c108622a7426583f301a2036c5408857034a08c20a8c01104ee21d443288790c1210cc55883c1153a0fcc06880db150221441c2847f090a11740c784f0814307141ff80a081870f5c53440a1838a083c00884e7077209dc5c18a9d1502068422184cb01421bd41e088010c550286067837f07460c940f2801109c2035426f80a106920ecc0618a470216054431c8b4d058508c61c28a4d13d213c4118859c841f004437e8277153e200434841f18efa29c43c840eb900203aa0e2c01109ce200418141af8e0611dc37e409d9502098c04e413184ee047619e828e822b09a427340e184ca297204ec01101c20c0c23b836b09be0272075c6e5027218aa050c0a1004e073c4c2409d94d6037c191832d004e042c04e40e1822a2192065c133017604c205ec4cf09a62e2204cc937023a228a04bc3c314f501f6197845680df032c150405b862a0f32016c06f00f900561338015130100465928010802b26dc0da8364802302f420080bd07fa03ac05e8011045e07140de8096802302640d780eb017a09fc00884e109ce0c1c01680e100b6136c00a820700ee2aa417882c311fe13dc477898d08ba083c1088979133207544b6409981d602f404c81f0845f13541418285042f01cc22741f1817a09fc008821709ce23fc03081f0842f004408341af880602f2075c0bd080202f41fe80eb0022139c0168477046503ae05e80eb017a0ff400e8011072a01840d784e703e313dc13081f1042d06be3d6816388ee224a05ec011017a12ec3718377026f0f2421540cd8fb60efc33140bd8022033427084e70772058c537805b09b60cbc53e801309aa0cfc22b83f3017a068410f820715520b0c0d782a7150204dc11741af85e2224c4c6895705ca1be20b1c4e70022033455481af02c60aac23b8b87048d0aae15e866307821fa20b1c2b502c506be5548011019a0abc1558061035e0af617382e506010abe23b82a705a50aae00880cd09ce2aa40f881af835e1fba0f8c13d0b221e320d7c01107fe1d841be86ce828b21841e0868e81c32b3c37440cd81c2051402d84db019a0a240f840cd80222aa42738145019a038402d8289054e06bc24887dc835f0eec0d742a785ce2bbc130c48f08ba2e5401441af8ebe2d040d740cd80b600b403080cd04d209dc2c882910d961f6a0a2c4e715520384008814508ee091c24784330f0613dc24082df03ea13bc13086ef10562d043c542618776107455b87d8828b1384016863700c2098413482b5028909862708b830b221a920f8c1bd043e02f4003414585021b5c0a181990082024413081ad13a205cc04f814503e2018407d42698e021de2070c4e709c22aa400889e109ee038423b848f08ba091c02d8b95055200a413d80cd0f62195c56686c4848f218c09e87f081c313844f084f7042e03844ed882d009e1f12066c2850199085e3f483bb042d08ce50982ca820f018415d826d03e607c42508247097900460838401002105e61988325011904be0bc81bb035a04ba083c01107fa041a0e3c023071a0f32075c2b501d50636057816482fb135c14283cc820f004400e8107054d05e614e82a501e60232097c01b011a0a7a083c011003a041c273826d077204bc15584be825f0c2c0be8179075d041e043808501120be408340a586460d12008c01113120292070c233060213e420e86a70de62abc36140a58a6a04bc0528011031a03841fc8268831b04bc0528801038e29e41fc818d0e3509a61e482fd068209a41fd81df144a03e2097c0a5002204bc14080e1056a139c1dc824d89be037c10f867f12d20fb41d7412f8a6a029400882a7025e0abc27384f907720932097c2b5025d0abe00289bf0f550a9e27084e70772278427c84f7080a121c3df40e181c2050a0e3c6650c622abc327416380c203c41eb813282870a040cc8163028627420c6c7a9155e1f720b1c2810332296416a40a5855e0042040c28302c500460088ae901022aa405284c303c60bf2052c56f09ce0eb453c83bb084102061c38011814a00440c683f909ce0204386813d0e21020601484e7077202043af824d15b1020627389bf07722abc09e87530c7a137c1c483b3033629ac0858325010104be03084df071204bc0cd8a6b01be0a9a0c6c0a509ce0ee41368809049a13d2008c011014a06340e386cd09ce0fe409e86ee838f2e0c35184e7027a0fe4353418d802202941fc82fb035e063427381a387822004312418d802202941fc82fb035e09b45c186ab086209dc27384cb07820dfc30e819b09be071c2294011814a0dec554827708b212ac1be847d0aca14c414880d501a2036c14783f307f200440c681a3172a0b9c390401184ee18cc00880610b2216f43f187e70a02101c15e437d970611b45c1827705220a3c1f9844507f214d438f871d15960f92008c6850b121a042038011057b0e141f0424d880a07ea052c0a5049a2aa429a875a849f202427b424d814a093413b8a8106fa0f741cb424d84da) (ReplayFast.packedGroup 6 0x2abc3e941a584be134426b81a3806e21b20cdc29d054a031c1e18a38832b134426b83b707ee105a0c6c407104905f637f8853046a1f320abc29d03de0a0c0e9414d856207ca013c73704d6009a0a2c1570609048e0468122827f0b041d1413183ba2612096c12d08ba117c4d2412d92f6116c4bf412994720a92091c0f7053d04560fb873e8217025429f4103853a0a7c02089c281e3137c0be83b3053a0a7c1c78a14813b027415240ed839a053450340eb85d62d12071c7d705e9036e0fa888c81a3272403440c98fae06e45b1821c818f13440be400d801a048a050c0a116562c6c3f340c380ca0952059c2d1038102a626e831881431b3431281870ddd02760218a38811f271c597405f89be0e241e183cc80af0b9c21f404f81ee022c152404589be037c02b403f8022139201cc1d1006f1dcc0928b5c8023004401b8401071200e40cd884b01e20c940468102802300dc027803f006e0044022847908f60e241e184e7028a137c063805e809f100401c403f87f200de2738011006e011423d80a0806f030c008804508f6034440083fd007e0044273804508f6137c1dc80370cea1b7c06f805703961f6201bc3b909be05f423c847b077e037c02b8661009e195412681b5006d015e0be82b110320a7c0dd818c807f0044022847908f620d4022801110e611e423d84e7077e1a3c245815515de0b7c04787ee802300fc2b78010807f2004273809d00221f5c02b803f003a13841838375039202a405989bf0ca22abc33c40b38eea19cc13b82ad153902a61dd83bf0d122abc32940579312004604e8057007e100405480610022011423c809d00ae00fc27383b904d209dc5408a9d0342033c0b780db0fb602cc071883c8167082c0d88723166602cc21c8333019208b2071c4790022007439c836d0459036e1c884cb019b10b422840a98022027406640578022027402b80a9019b0d4c273409d813a030e1fe8038813b0fe411782f3037a015c2738ae9008a11e40668a03095e2bba022c8010089015e0de822f056a0a72022c0450802004402b83fd008b02740088045007202a406184e7077e0ce441f40c3813a0044190869681530cbc19f409d80722624022c045013a0fe400880c2813b027406d80110152072c3f984770ff1036e022803900be0e241e184df018f05f40b281290545017e1c483c300bd030e31589bf0de9027602283f90022027406d89bf01531e54348409d80720ac402284e707720e2402fc4df02ca05f414f405b878607ea022c05b0072004415884e70772017c1df8843107211dc218883f01c6137c3dd817d008a0a7c1bf816480bf00e4008869b0d2211dc34b80e30cb22abc0d3863880b7139c02d805f00220ee401c80a9077e1cf4421883915ee11dc3dd809d107d02a601c80110c721a6c3488af708ee196434b809d8502093202dc01100b6017c01c81b50102139c04e86e5039619ea04ec3b9077e1a4423b8697009e137c32c8037800e0594057803700860d0a02fc0110cce29e43ef405b8022015e18184e6807300e402b803f07f2016c02f84790c8e29e43bc405f8072004402b803f07f203f4014879f0efa192c11f83bf0792127c247892680b700e40088057007e0e6c1fc83630666016c02f8479013a1d8202fc03f0072004402b839b07f20d8c199805b0f3e0a9c3b2405b87b6018402d4057807e015c01c803f00be11ec21483f90eed017e01f83f900bd02762068ad880bf00e4008877d100229e43254049835e11e40544039807e0fe401c804908f2017c2738a9d0772033c063806102de16443ed405f88f229e402f8b410c4d017e23c803f07b601841b1805f153a033c0b785910d9d017e18e8aec8093017c00880490022017c01c84e7077e1a5c04e869a80bf004401c805f16821c1c381809d84ee0654273405f807e004402f405b8576016a02fc27707b6018414880cf02de16443ef405b82de032c0804039807200fc02bc2fd09be0bbc5744051837e015a01cc03908f620043b44039802203ac01f80110072016c191832d1002139c1dc82fd09be017c06f8027071e1f1c1d98413082210545a480c500a207442378b1d0e5e0b7416782791546012633d80491539016e13e803e80731bec01f8801144a0bf41e484df00b600e201fc0ed007e042c197809d08f204543c689bf0186191a08ac03f0ade042e076809d08f61e2c4df843c81db00fc08580ed007e027423d84790022138443083ff09ce20540a280c3063a159a076c0ed0ade00fa076c03f07fe027423d84e701da068c37740ed813a11ec0768a9d01aa200434240ed89ce0ee401f809d08f60f04400866d06f20e240fd84df06920ecc2028a4707e62a745a488d5084d00fe04e847901da045404e80ed08f600fc5bb8130807f04b427380ed013a00fc09f877482630fac3bb40ed813a11ec23c801109c203b409884e707720d4c31b832b14d104c60768b77025903b604e8479002204b4098827709ce2a741dc8353019e29a418e81a5105a1b8440383790b5603b439c41a587762a8c378415180c20f4418e834a826304b404e87d704ee139c01f81310dba200c39a8a8103420dbc507413189c20efc4008aa30c4100fe3eb83b9007e13841dd83c106ea20041a483070c4219ac0ef88f0825b027423d80d189ce02864008232813b028404e832f025a)) (q (ReplayFast.packedGroup 6 0x1c05283c302310296084821f047201740f68b43014a0b5205fc3f3017d046600282b50502001c02280bc821f07444ea808e817b25a41d7847316120ddc05e41038d8e196c56687b281e31b9c3f081cb0cf9029619d8a40813b0b9c3ea403d812a00f45554037806e21f204dc38b0ee602fa026c1950c59003e522809c800b003c1fe8004801f003c14080050572007201ec095162d003e002812f021e003c0da82671302282c0f5400f807a13cc007403d864e2702007c02305e2026c08c804d007e00f4007831d062613dc2908131085e111c22d89aa801f0014011809b021e00fc200803d05e204640128207009a1ba41878019001e029425f81e303ba03c4081871902621482007c2f1007a01dc27b8521025204c4217813f063e111c4c8844b11ea0684007413f8faa1cc457b881c82631d345578880825321142478840821f0464087803f09e602d208cc023007e13cc2c24115908a04543de410f81360132081c9a9088a25da078c9af135a25d44118982807b1f3401e874a813713cc04d409d847a09ca04dc023090e00fc02b409995b21f82046c48b108d00c6110821c801f00fc031858505e20a2c14e897104ea110c0188211031e003c2d081ab0a66132c1c184fc80af161427b4053919e211a027c03f02e22bbc3fd40059002001201ecaaf10f5003e0ab873e800b013c002828103321b5c15c81bb00ad001601e83d9000a014c15c4005800a008c0914005809e00f4002809d00460bc41e481a5007e161400781e3098500160278005037a008c178803d079206940788a09007e127c0a3400f8132267a002c023001e0014027829d02520174152803d079204c451083b0801f013c01e812900ba0a941e48131001d00f62798179037606d4027803d0502090202bc23913a100f60bc81b50046048c01e817900460bc404d81bd009e015c04681e3049d02360b681030532112201ec179036a008c09181790046013c26f803d03b2046201ec179036a008c178804f0376063414f874504ea2614046867f0392029401f803d0b0a053c4e986d2813705e40dd81b5009e008c04d810f0122050a09dc18303021fb2096c4750d3d026e0118179036a048c0bc802305e206f4027809b03b205dc0b181a500ae2684164835302762d1409640578b0a015c1df813e82c70bc41dc813f134226740b1819b09ee12b43e987ff03fa2cd20cdc47708f626fc434413f8b0a04fc271417782f20764011804f09be04664c2846f08e2040c24384d3076e00fc202858509f5026e01182f102f206f40da819b02ee026c08c813f02d906960638102833705e4011804f09be063414f819789ae0a140cd8984831b0bc414c8103029a05b20bcc04f013b02740bc812882c70bc40b1417980ba0d120b1c0a112ad04fe3d681630b09013e0c683c3027e0a7c07481ad009e0c941a0413f853205e409f41958d1a0614334418d853a0f0c063417d807e06fa087c2810dae08e421a409b8136043a0bbc091010a05da0abc845152a1ef20a6c03f0b09051e0b889a28263008c0818a2d053202140f94123807e042e32d827b007e001431d865b152a1a72042c091010a09ca05fc1470869011633f8a0d05ad00de245887a8047200415880370046014c14f4023806e0ff402282b10046078c1864023808a06ec01b83f901f606f405f802306960fec19b40bf879200da022c0371032134426a83f907fa02fc02e814d1032135401b83f909a20ff405f805d04be0ac41e4804502ad014e1e480c6806f0ac453282b100a60a7c1428131036a1b5c0de80c7006e048c085817d021e06520bec4d109ae279a091cb79026100de26884ed09aa135c0c6803705be065c4c28011016b05c427b403789da0ee40d08781006e004458481a7016a0fd440a817d0245063626884ed0772135426b818d032e261427181a702e212dc125830c832f27bc1228536831b13b41dc8781006e2c2427181a702e212dc0bec24b0609014e1588a6500a5059e55787ce807302bc07c84df0072013209dc69910820ef4435412d844a1a7a045c31f108d014e02982b10619014e09881b501160074098808b03c60fdc1a48131037606b404581d500a602bc15881e3053204ec0b384f3032e0ed4008812d062e0d12096c4d9074a0e9c09688590d320634435413b8262022c02982b1053204ec0b3c10b061104ee1dc8131056213cc0ea819703c606f40da83b50276046427481a702e218ec34988490d3904ee1dc83ab073e138c0b889b4823322a44ae8119127902d605a817c8247048c09d84e70e96059c37f413b88ea11ec38281670e99048e273870b02ce1d4205ac47508f61c1442c82350f9d022e09881e306920ee409881a50116030415881b5037a026c0d681bb0246075412f81e3019e0f3c09280b5063a04ec1fa8243034206ba05ac0b5026106be0d784e7073a24040be41af89c60e74226883a824b137c2378125076d069609881e30376008c07d8325068e04c40dd8023078603ea098c2b114ca0ac414e813105060a140f5814509a2135c0cdc1d1034504c60cd82b1053a0694268813104ca092c276822f0332031c1dc83f7035e00440d3824908ea21ac42c8ac71101066e15881a500ba066a0d2c2b113620ac40d281f2837f256c3e841a58562097c14e8285034a055a0d7c4e302e212dc0d3c751110a) (ReplayFast.packedGroup 6 0x1a6201ec0ad01421c14052886b0e9a220c057881b00d60de400287a104ee02fc34c80bd10ee0c6c14980cf007a0d7a05fc0d50306056205ec0a1014a21ac0568883015e206c1bc80050f4209dc3a68705103601ac1af831d15421a6401380cf01de039414980ff167902be1ff80ad813a0284037c06f1539029600280a510ee0c6c3d0827701420fe40378292814b0fc442c80a1000a1e841fc884100de0e0413b8b07052614145b640a187fa1d34440801d02cd027e18e80270d31027600287a0813700fc06b4057800a00a202ac0550f35001e02b800681330aec1844097803a0812048c63b03ee196a047c4df02c9022e497863a810b1e6434f40798c7619bc07e80d700f2095c3164081880e108a03ac70901ba2112037c84101ba1c1202ec73f01ba1ab202bc0010476084c48b40558f4e11d43d04015863a068400a404f843a282c0f4404582820b6a021c0dd052500f618e802680770aec1328ab280730aec1368ab2806f0e2417b4033820204ca016c2650191009e1e38a7a804703fc10b40218116207a00fc31d012d00562258a5b085e2202007c2e10cb5001e11d890e800b008c0028007001e0adc0a6400f801e2c9400a83fd0042007c00282b7000e00fc01182b502062b3438488d10d59008600282b5056e00fc00380230215007e003800f000a0adc011803f0f6609ec00f80551301007e0118005056e001c0134015803e008c00282b7000e00fc2c2800f002a21bc3e488d1005a1d2200ac01f001e0054010802d930207d44dc4021803e008c00282b7000e00fc2c289dd000a0adc15a803f002a1a74557863a802b007c0118005056e001c01f8585056a005200fc023000a0adc003803f001e1ff43d9801f0e4a036c4c0401f8b0a23443d9401593ba196a005c13b005a061c37b40078046007c005800f036a099c1118007050200540ad8020802b007c007800b002a0ffc00f81b5000e003c13382230076002c1408005056a008c11c8021886a0b5c04984a9097d007e13f800b000a0ad4011801f050202b404a8093007a00e401080bf0101007e0058281000a0ad415b8023003e0fe401f8033008612440c58ab6803f0014007801f000e078425f401f80160a040078005056a008c14d810902e600f400f402d8cd204ec369400b8502003c0058037036a00b4022806f000d00de13f800b801e008c00282b5006e06d41338045000e088c01d82810036137c057800b076d00de0078281000a0ad4011810f006e127424d808f14b2275c4d9801e806f008c140810f08dd007e00382810102087c00f8239023604c200fc0910406271a007c005056e008c007803f003e22143ff803700ea1f4c3eb8aaf0ea100de01b8005056e008c01f801f00ea1ffa00fc023000a0adc00f804f001e008c00282b7007e007c2c287d7004e13dc24582510e9d013e01f8585009d007e01f8005056e015c00f805d00eb05c4577405d801e06f4006812e80b307d45c5401f801e06f400f832f00b1007e00f800f037a001c1408005056a0adc011807506660172022c1ff0089010e021869880eb08e416b82df009f2d14027405d9382003a02bc023007e001415b87fd006e1fec219848b050213dc16f82d503ea054a01bc00f037a1f5c08c401f8046001400787d70502043c0de8a0f000e0ad419780a4801f008c00282b7001e00fc0b88057001e008c01f8005056e05c400f804503ea00dc44285cf10f900de0118005056e003c00f804503ea0a0401f8171006e017457885cf11010176220887a808b06d41408023011e096c10e4037807e00ce3fe84910ff5007e01f8171003e2bbc3ff401f806e00fc0198af10ffa007c39240338ff6220c019874c8087072c382401b8cfe28f2005c6d9001610d2007c00f036a137c06f80450546006c021404589be001415a81968087003c0da8043008a0f24002805d03b6097202ec00509be037c0da82b508e211bc2698773148a287451683b7024a27e412d83f500e9011626f80df000a0ad405e81c7018e0a8c07480f7024d010e26f80df001e06d4011803f000a0adc15a8281000e033c022801b017a0ee41e183c900ba021457984050db210d404f804301320fd44f8809c810b137c584873701361362021c045007e2bcc20286d9025210d41c982390086021409d894d12c211144af40858d3a2d3c34f405d807e028455b87f4804f00fc320400f800a009c00781d7004600fc00282b70b0a2a9c2374027800a003c14b81d7037606b40118026807329640474027804e0acc0ba400f801e01740e781d1000a0ad426f801b0546135c14281a28037001415a80f301ce00e400d405d801e261407c82a2801f008c00282b702320ad4042800f078607241dc803f0b0a048c078805d07321c2435686d315ee1b1a02ec4c90551003e4c282a3010a008c00282b702320ad4007805d03ce142423784870ee628b41e1803701f6030401f858505e2137c1db840502fa173c46e85de801f008c0f6800f08dd021600282b5018e0212098c05d03d9021600282b5054602140e781df01d3137c0b28347008602ba042c2a3000a0ad4042813101d2017a098c127017902161518023000a0ad40f68085145a02f208cc12f023100de01f803715de1fd2097c0230502043c00380f981ce03cc07c41298e122d3c385411980460a040878005056a))) (q (q (ReplayFast.packedGroup 6 0x2e34e800b0d26018c2ee869e801b00141fc80d68017002c0068b670cdd003600f868300c61a7c063868d001a100433e8a87147d003600580630d3e0d54071400b80c61a7c34e800505f618ec007866f00d201b431680c116fe0d6c18e8071018e0034346800b06ae2cfc03d833501ad01c631d80050d26022c354406d84fe01a634e80050192041c04880690a8a172c34981a100d72ba401e400f8d3a18ec00280c900d609fc0838279001e2a52035c005019201b4349862d01f601aa036c63b000a0324034827f0c5a1acc035c3ff0cf901a631d800501921ebc083406784ea131c032caeb02a500be0838005005d007e00f869f00c7110434e40538fae00f200fc0530022001417d83f5018e007c13f862d0182002c0ac83f301ad007e00f83f707ea038a00fc3f50cde0014064869307ee18b43b6867d07f2007a029c3f307ee19f400280c904f22a8c316401f8d1a19bc349869d003e19f418f80530ace1a7a00fc6930d3a0a2c218800301160a5422580cf003d014e349828b161a06840458267043a07d440485ce804b1dc435f806b0e29000601f8000801b1d5406840018a8e014c000859b00da170c2f88a4f0c02299c1fc85e28003000403280670c2e1d5c1fb85f0800301b41e58001003a0034032806305e2040c173894b02be23da006c06501d20c440338025001a01a42d982f105ce2652034c067001a009417882eb13290036034800d00e2056c012806500ce0bc44aa891b012619fc49a81130af60b34083409380ce0f4c4c9841d017d01c6012806300ce01a417888e280d30b9c5084025801a000405283ef09ba0672006c001001a025c1038095004a2a3a006c06500ce25240328067128e02fc20f893e8003100c36a83f700d20034031807100020fdc03288db080202a447e80930b06277c2c040a980ca018c03388f9083e179c3ab85fa8127018c0898121119a0ea447d407180e200340ae80c280e30fdc034c34f01260dcc054400d82be01c403280ad08020fdc057800d00d2171c1f285c480d3045c086400d80e20194033800d00d2251410c84c2822f019408b85e7149602d208bc06314da18142e9410d80ca17cc2f483e30bb502be1fb80af017d02b61fb80ac82070194074c0670b66281400285a4817f16ec0328067059a03c2057c06500ce29b42dc82cd0b6902b603380af00e202b45368a570bd902a60548350815f17ec53985fc815b019c2e440a58d2a24140a4406d80da103c30b806d018e2c4430d406d814a01b45728a6d0be1029603686010bce162c1e28a67016901b6572805380a60fdc2cd405380a600142d8405394c20fcc2f1401b80a603ca00ac6db0faa0614408400380060afc2a3805f017e03140368331021a19fc1fc8401064a0054081803f0016029200ac06d07fe000c200805b057e0fe41f989cd0a2e017c05f810d13f22d3441385968007000c00d840100da0cc41ff8031136e09941b2400380da151c001803f0029000e00d8b5100da151c197800307e600fc124400387fe01b400d8547057e0f0c1f88003010700fc01e4003937a127c1a48003111d006e1fc84010a8e00fc03682bf02060cc419283c3001625641d08907015a002c0418103003624ac08b8669027a1a32056c2f1015d029608f8435015d012601f80a50a8e0014036832f063a0afc01e80ad157e012454e40ad96de0402052c547057e01b41978005014a1e6c34982770522035420086fe814b02944328a8b10c1029627383c1014a1392036c3c3068101364338853006b070c3e6402f8a8a0322005c00b0099001e06b8294800707740ec89b7043a00fc09189b7015a07740ef800503b2162c0018aa907fe001c492891f1232244c1068236800f0124074896f133608344c74003824626dc05681dd03be00140ec858b05f600d40038003024a0122001c00311e6266c4c7802f0c761c5411380d500d904960ef8a64800f001c35a412389b607740ef8144815b07740ef830505be283405684f88237151408341198cfe06dc1d7410f818a1cda02ac0050201014e50380f080930294002805501b2014c06a810f08020122087c401114a1bfa029c05311ae240a052c0a50d2e1a3c085c47b007901a603483f70a5d04265c3887a820f151c0084103800a0b0a008c65b0022139432d40f985ce280c180825301f103460688286820300fc3d340fb81ba2ce454481a1063a115a07cc27715de2b6454089d306e205ac57340f784ca06240dc882e81e700fc2a3879281e300fc2a387c881d318ec38a80d90e7d039e0d081a90222214a06fc78915421bb206dc0d50ded03461fa80d08193151c01f864c818f04dc2618413082a046a060c66f0e5618b205fc4df00be0f0c41b40bd81ae0da202ac39b00a902d62a3803f106502be2c28956815b10141d740a5814a250434940a588ee04b204fc2e302a901be5a387a6807b22040378b25110600f422087fa80df029404f800500de1e8204fc3ff0e9a00143d0803d0ff6027c43b833509b602b419480a50e0a206c03d806b000204ac0ac81810d3102b6052870501aa004c34c409f800a1e84052870506360a3c14a84c7019e035404f844a814b0ff4435840110820fdc53f40a18a8a068417f8a33049602760fa821c807b027405081b30079028616f80b4813b2d4401ec09d007a02843828aa1020e) (ReplayFast.packedGroup 6 0xfc3734017807e211a009c03f0026009c00b800b07fa21bc4848090804f00140148277052200fc38480050052004c06a80e1000d005e02b803f07ee01e4009803b07e60fdc0d08057007e211459c8708802700fc00280290e9e004c00881a9004e01c2009c03f004e1f4400280290026031c442801704f20aa45a287f7039200f4243843707a9004e01f8013004e005c01f84f907ee2d5a009c03f004e0014014801300ea281c3e84013802600fc38480270fa2001401482790125009e002803f004e21bc04a87090052025c003813907f2211204bc40114ba02640268b2c812b00fc013886f005200fc04a8aa1000e0fe40268a5c812b00fc27b82df15420264003402780ae00fc20c801d0e12009c5a08844804f00fc13b8419003a1c243a78a9f000e2aa44428027019e03940778293034206a400883ff01fe207410d8454804f00fc01383ff063a082440e4093953e001a048c0031089023601f875109161d3a026c03f000a09b40068089153a033c06c8039000d00360068100807301841e8816e8067122c56283e6805f0fcc005401180220ff437f8033005e00cc01c8093000d0046046804d0022002c37f83f3012d0136026808d811a001404a408d8122001c002879b011a024e55086fe811b00143cd8091000e023400e8867000a1e6c04880070126002a048c00501221bfc054800b0072096451f883a812302943fa83fd01220072054c79b07f200ba052c033021200d2049ca990125025e002802f0f3502561fb86ff0f360fcc0174093800620ea048c3f716a20922046c13907f220ea028c73b0a8901361fb804c80870fdc005403988020f1c37f83ff00061d2c40b810516fd00ce002879a805f2d0441d401785d61f42007c3f50015003624580288017151c01f800b001a217c1338b51097e2e4c3f2400d800a1e2400680010fc90036006802f10a606840058265002e11142298007001600143c482e9001d005e0058017101e00bc4298033063e003a019c02f10a62b2442e402f800a002c592885d10be01ec3f2800b164a217c00087888017002c13f885d0e861f0c002878904f22ab200bc4030015003654080050f11002e01f802f0066003442f800100150036002800d002e00fc0c987888067031c00b400b8016003400b803f03261f92006c033007e005c1e5800c806700fc017800501bd00be1e580178a8e005a016c02f0069005e0058017005a00fc426402d807e1bb400587b913b5005e01f87e480170014572803f0f12005c42986eb000600fc572800500161e2200bcae5007e005c407802d0e8600143c482770dda039c1ff80431051005e01f8ae5005a1d0c37680050f1200e400b884d06f209dc2d5831d0239005e572803f0dda00143c4827701be001c15d83f91052037414981a107b601840f9803303de097c00b805103a500b6572803f000a037c00382bb005900e65728039007e217a005c00b0dd900e601f8039011a2b944298b5115ca1baa01cc08d15ca00fc42f8ae50dda024441480dd1542001c13b8293034200e2048caa10026001a046c00515ca00fc3c4408b88ea042a044c08d1089021e1718b22810b0b8c050402f885e2c1c5778a9d05ce03d41808a03016e125c24a8113005d0006578800080d715140d080b100d501ee3eb818900b200f203cc7091542001a03bc0f3146603c2038c5450fa101b606d80f28067032c0194069892e00ba031c4d50e4500d65778ad906e20b9c13b82ff06022a044e980a302d600d2029c547007e1f82000c00101f100d60008ae6805f000457e401f8002145200cc00113c5004601a8866801f000c414400b968220a2003c00d0d1a002c34f800f0cde001c528800308020302005c00d0d1a1a74005869308620064341848503ea0f94591813505be0b1c16c801080330fcc003400b800e002c2168a6e80171a7400586690ed611fa007c3ff000f001c007869f00162d44334400f801e07d4003869d149a2e2c0298692801f002c3348007001e0684132821c801f001c007800b031219a2007c00b0cd2001c34982650d3a19f400280c9161a19bc14a8abb01ad001e006869d000a032431d800f00320244108800680331a74002801f0032022c06684848033001406480190235007e00280c9001a068400381a1005d003e31d869d001e068400f80910429007e0d08019800a03240068007803a001a007c00f00320014064869d0c76003400e809115061a4c19580690c750066007801f00c600641fb83508033006403b808907ee0d3a031c00d00c61a7400e8091001a002c3348aa9010a239a031c01d012e081c04a8b12803f1a74006800f003a0244002801f11be23940458747040d007e006800f003e1a7400e8091001a002c33489971552021200fc01d012e081c0438b5a801f18ec00280d701fa02f400f800f00f201ec0b0808900320d3448a820d1241003e00280d700c60d8400784570115007e00280bd0c76007c031836100d3085434e80051676022a031c00501fa035c48a81110115007e00280fd01ae01e403d80870112005c00c8203069a2472006c005003e00341fe83f100c618ec06083f901ae03f403c80bd010e022403d80ab069e005c49089150406083448e406380060ff4316800501922d0433e400d88060014064800d1539007e0028b7d0191003e00282950191)) (q (ReplayFast.packedGroup 6 0x1dc007800d01fa281c0008092803f003c03b800d00aa03f450380158016024a006c077001a001401180ce801b003c03b801f004a009c00a80050019005600a807705c613ec2028005010d009e009802709162a8c263847e804f004c04f8074803f003c00f8091000a014c03b802701da032a012c00f003f00040054015800a0332007c005001e031c00a80770049005600f8545003e0b140a68015001e031c4fe8a33140e0c0417f820d015a070c05c80f4803f01dc00a800b005a00fc0484015801e031c016801f002a0ba401e803501e100fe5768074806b053456c8aef153a03d401a8a03060210240698068807b003c00f814d0141005600f800f010a0242007c0c7000a014c01e80e901ce00b417581c312b6003c021801501de106c1ac403d803e002a016c005007a033c02080ab003e03a4016803d008202ac0298403007e037a020c077000a00f4067820b00a601e442d800b01d100f603b803c807f0c7418f8b33002100f65928041018e0c74002803f007a17945358006807b00f40438185080a10941dc8a69146100fe00280f3007e281c00580f080832c940028027019603b40058090806f2a5400940338342151406e82948063216c06b402f86f2173c03f84b903f211144f2835e805b03bc503402b80ea2d04048401b80de215200cc01f0032099400f821d01660c2a00cc005003200a400f8b51000601bc00d40198026006457480110862019200cc013003e0bec014820b01060064008811108ae0ccc02c80308033020c219848b011605540b4826f096e118c0258229014e0d9c1768018803f2c94000c0050002004c00180170882014a000c02900662d0400080d68017030400f8aa900160a2c00182770056017407782e70b5200445be8ae9008900ae54e800a803f007c001800b01fa2a72011c0ef153900060008078803f008c00f80128047002c001828b1002026a00fc0670522002e002800b00921dac0058049165a09b4185400b80160404024803d004603cc00f8183000e040420f800d09ee12e416f802a8047008c080400b8202002c011c137080a007e5a780128017000c01e80f3003e002c00380c91652003c051400b817a101400583d10f8e004c5c38082803f03cc00180cb0c162004518401b953a00ca004c7d703ea0342001c003032229bc03e80090876010401b80bb0045000e00183c30712006c4b4805b02f60fe4017801f00f5006e2a380830802006c2a38005002201241fc802d005e101c3c180128093033c0618a21010d006e554800387f2000c1e183890092200404740038a8e000c1e1819114f6004418e80050036020c217844b16de03fa00dc3c313b20e241e1896909be10042a38003000a06440088a7b063a0fe41ff800700be046408780c5085a1744225805101fe159c036801a81a3034404140dd80ea03740484077808601dc51f840100ee0304048855100a5028e05180f280ef00141fe8043080e030407880e705c603cc03b82ff0142151410680ac81a3004c07c82008147028c08040c981e628c406540c385ce033a060c02904fd0076014801c814b0c7c2b3402987fa010c59280130186029401480110862169c06040c38052004413880128183132c1c08003002d01ce0028032805304145998b2508b203e40098433036201cc0cf8028805b00b407340bf820602dc07d81f701b203c41de8b20817b003427a40a983420014544831d141e004418f805080e302a403840b7816201c41158094813315140484087956e009401e818114860322012c0250132003a012c033007a03cc0c280e1004a05645aa802f013605441ae407b87be105a005c38b0015018e07b807a806700cc59281008067004c0198271002100ce3eb80330026020c0318490806700cc1f880cd01e6021c01e80b702021f5c0758082816f2d4459b80ce810f0fdc019c00b019a00cc5a880c7019e021c0794033801603340808013001a055401982c7090502a60098aaf0199028e1bc80e081332d54079405785d60242028c0e10352038a022c083152e004a014c2890089005600a830101bd007e24d84ba8027004c001801e8027004c061802901a201445bd80bc80a30fe400fc0c1003e015c068401f803e00a6054805100520262028c01f003a004c06182e7003e02fa014c01301860b8c17f800500a200a200fc20b0026030c05b800500520b9c1fe80bd05fe0c0427c84f7000200d4051817f0812125c00f40bf8026030c0548251018e02fa02bcb4100ad04163eb8082807f00fc4b94089807e0222008c03f002101ae01f806a80f700fc03d406d807e01b2012c03f0049001e01f8006802b00fc00a406f807e01ba081c03f0c2903fe01f828c80bb00fc02e40fd807e2d1a010c03f004103ee01f811481f300fc0b84047807e011a077c03f0e1d03a601f87b281cf00fc3f640e5807e2032071c03f0e61038601f877081bf00fc3ea40db807e207a06bc03f0e15035601f86ac81a300fc38440cf807e1d9a066c03f0eb1032e01f877e818700fc3fe40c1807e211205fc03f110902f601f886e816f00fc30940b1807e1cfa057c03f0ea102b601f8748815700fc39240a9807e1d3a052c03f10e1026601f87d0812f00fc3da4095807e1c5a049c03f0fa5024601f87bc80f300fc3694075807e1b1a038c03f0e2900f601f86be804f) (q (ReplayFast.packedGroup 4 0x2c038400780e600060008007001a003c04a8009002609940318011002e17540d0809c801f002c004801300ce2d4c00c40078416002c006800700550036003828b001a026c503400d801a09e4162800f0162015c01b400f800e003442d82c5001e004a006c007058a00cc01d8000800f0024000801507fa00a400380f10122006c20181b9003e00340408042801b0ef4006401b802a00a4003809107fa03c400480110806029404b40078806236400a800107fa00a400d82650296001c15d8061009d001e0098011001212ac00082fb000e08ac2a280b5011200bc072401b800200240318012802b0ff400e828b001212ac00a801b034204440098021000e02dc05f806b01a2024406c80a88043005400d81a10026044400484ab003a000415d806103e6092c02684b9008e007c13c8a8d1529007e0788379012d006e00e8016802b030400a8017802e001c2ec8098802f000413b8ab50071005606080110352025400484ab011a1fda004c00115520022007c0d5155e01d2004c0090016030400c81a1000a006c080400980aa024c00b80310806036c00b801300120044586800f000a03fa007c00501b6004c00b800900222c340d0802100020404174800d8076001a004c013000200340048188801b02bc55780148003003c0068055003e) (ReplayFast.packedGroup 0 0xa8e000c0028001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18159 : (runProg 6 (evenMask 217) (s18159,get4 s18159 0) p18159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h37 h46 h54 h58 h61 h63 h64 h69 h80 h84 h91 h94 h99 h100 h104 h107 h110 h116 h117 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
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
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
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
  have good : Claims4 f s18159 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5709,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1060,(R u126 (R u110 Z2393 110) 126),Z4667⟩,⟨⟨(R u7 Z317 7),(R Z5864 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u121 Z1268 121),(R (R (R Z2741 u54 54) u61 61) u181 181),Z4877⟩,⟨⟨Z491,(R Z7043 u28 28),Z491,Z491⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3319,(R Z5047 u117 117)⟩,⟨⟨Z770,Z7597,Z770,Z770⟩,(R u57 Z2089 57),Z4011,Z5390⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5761,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1127 u94 94) u118 118),Z2472,Z4741⟩,⟨⟨(R u7 Z341 7),(R Z6808 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1338 u122 122),(R (R Z2873 u117 117) u127 127),Z4921⟩,⟨⟨Z559,(R Z7122 u37 37),Z559,Z559⟩,(R Z1736 u36 36),Z3418,Z5241⟩,⟨⟨Z864,(R (R Z7739 u28 28) u116 116),Z864,Z864⟩,(R u110 Z2180 110),Z4245,Z5410⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5781,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1169 71),Z2560,Z4789⟩,⟨⟨(R u65 Z422 65),(R Z6895 u37 37),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u84 Z1440 84),(R (R (R Z2928 u104 104) u118 118) u128 128),Z4966⟩,⟨⟨Z631,(R (R Z7297 u28 28) u80 80),Z631,Z631⟩,(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116),Z3519,Z5285⟩,⟨Z908,Z2261,Z4462,Z5563⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z5838,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,(R u84 Z1215 84),Z2632,Z4832⟩,⟨⟨Z467,(R Z6957 u116 116),Z467,Z467⟩,(R u27 Z1554 27),Z3071,Z5016⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z7459 u80 80) u116 116),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,Z1957,Z3696,Z5347⟩,⟨(R u84 Z1007 84),(R (R (R (R Z2316 u37 37) u46 46) u61 61) u173 173),Z4582,Z5615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5713 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,(R (R Z1075 u69 69) u117 117),(R u63 Z2409 63),Z4683⟩,⟨⟨(R u71 Z322 71),Z6731,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u121 Z1280 121),Z2826,(R Z4885 u117 117)⟩,⟨⟨(R Z515 u43 43),(R Z7073 u80 80),(R Z515 u43 43),(R Z515 u43 43)⟩,(R (R (R Z1655 u80 80) u94 94) u128 128),Z3326,(R Z5052 u117 117)⟩,⟨⟨Z779,(R Z7622 u37 37),Z779,Z779⟩,(R u121 (R u107 Z2112 107) 121),Z4027,Z5395⟩⟩,⟨⟨⟨Z35,Z5766,Z35,Z35⟩,(R u7 Z1135 7),(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z4747 u117 117)⟩,⟨⟨(R u71 Z361 71),(R (R Z6846 u28 28) u116 116),(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R Z2877 u117 117) u127 127),Z4931⟩,⟨⟨Z575,(R Z7189 u80 80),Z575,Z575⟩,Z1746,Z3428,Z5261⟩,⟨⟨Z882,Z7775,Z882,Z882⟩,(R u107 Z2222 107),Z4286,Z5511⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5818,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1175 71),(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4795 u117 117)⟩,⟨⟨(R u65 Z430 65),(R Z6899 u116 116),(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R (R Z1469 u30 30) u61 61) u157 157),(R u57 Z2947 57),Z4981⟩,⟨⟨(R Z651 u69 69),Z7340,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116),Z3547,Z5296⟩,⟨Z917,(R u107 (R u100 Z2273 100) 107),(R Z4539 u117 117),Z5570⟩⟩,⟨⟨⟨Z265,Z5844,Z265,Z265⟩,Z1223,Z2657,Z4836⟩,⟨⟨Z476,(R Z6980 u116 116),Z476,Z476⟩,(R u63 Z1563 63),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z5030⟩,⟨⟨(R u7 Z713 7),Z7513,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u7 Z1986 7),Z3823,Z5363⟩,⟨(R u84 Z1017 84),(R u110 Z2325 110),Z4627,Z5633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5736,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1082,(R u107 Z2428 107),Z4703⟩,⟨⟨(R u71 Z330 71),(R Z6749 u80 80),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u63 Z2839 63),Z4891⟩,⟨⟨Z546,Z7084,Z546,Z546⟩,(R u1 Z1668 1),Z3355,Z5201⟩,⟨⟨(R u1 Z823 1),Z7652,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2140,Z4058,Z5400⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5771,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u7 Z1145 7),(R u57 Z2512 57),Z4771⟩,⟨⟨Z387,Z6887,Z387,Z387⟩,(R u84 Z1431 84),Z2888,Z4941⟩,⟨⟨(R Z597 u80 80),(R (R Z7200 u80 80) u116 116),(R Z597 u80 80),(R Z597 u80 80)⟩,(R u100 Z1753 100),Z3472,Z5266⟩,⟨⟨Z897,(R (R (R Z7821 u37 37) u99 99) u116 116),Z897,Z897⟩,(R u107 Z2238 107),Z4307,(R Z5517 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5825,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1197,(R (R (R Z2608 u116 116) u118 118) u122 122),Z4816⟩,⟨⟨Z446,Z6923,Z446,Z446⟩,Z1484,(R u121 Z2957 121),(R Z4987 u117 117)⟩,⟨⟨Z657,(R (R Z7413 u28 28) u80 80),Z657,Z657⟩,(R (R Z1922 u69 69) u117 117),Z3632,Z5310⟩,⟨(R u84 Z950 84),(R u107 (R u100 Z2277 100) 107),Z4558,(R Z5582 u117 117)⟩⟩,⟨⟨⟨Z293,Z5850,Z293,Z293⟩,Z1228,(R (R Z2663 u99 99) u116 116),Z4860⟩,⟨⟨Z482,(R (R Z6996 u28 28) u104 104),Z482,Z482⟩,(R (R Z1601 u91 91) u127 127),(R (R Z3121 u116 116) u122 122),Z5037⟩,⟨⟨(R u7 Z722 7),Z7531,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u7 Z1997 7),Z3868,Z5371⟩,⟨(R (R u84 Z1021 84) u116 116),(R u126 (R u110 Z2377 110) 126),Z4643,(R Z5639 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5744,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1105,Z2454,Z4722⟩,⟨⟨Z334,(R (R Z6783 u28 28) u80 80),Z334,Z334⟩,Z1322,Z2848,Z4896⟩,⟨⟨Z551,(R Z7108 u28 28),Z551,Z551⟩,(R u65 Z1703 65),Z3385,Z5236⟩,⟨⟨(R u65 Z847 65),(R Z7688 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z4114,Z5405⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5776,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1161 71),(R u121 Z2541 121),Z4781⟩,⟨⟨(R u1 Z398 1),(R Z6891 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1436,(R (R (R Z2902 u54 54) u64 64) u184 184),Z4947⟩,⟨⟨Z620,(R Z7253 u28 28),Z620,Z620⟩,(R (R Z1787 u36 36) u43 43),Z3500,Z5272⟩,⟨(R u84 Z903 84),Z2242,Z4439,(R Z5547 u117 117)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z5830,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R Z1207 u20 20),Z2613,Z4823⟩,⟨⟨Z456,(R Z6937 u80 80),Z456,Z456⟩,(R (R Z1497 u94 94) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5008 u117 117)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z7449 u28 28) u80 80),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,(R (R (R (R Z1945 u37 37) u46 46) u54 54) u166 166),Z3649,Z5338⟩,⟨(R u84 Z999 84),(R u100 Z2285 100),Z4563,Z5611⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z5857 u117 117),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u57 Z1242 57),Z2671,(R Z4864 u117 117)⟩,⟨⟨Z487,(R (R Z7022 u37 37) u104 104),Z487,Z487⟩,(R (R Z1605 u91 91) u127 127),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z5042⟩,⟨⟨(R u71 Z748 71),(R Z7588 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,Z2044,Z3986,Z5377⟩,⟨Z1038,(R u126 (R u110 Z2386 110) 126),(R Z4658 u117 117),Z5644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5710,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1072 u69 69) u117 117),(R u126 (R u110 Z2394 110) 126),Z4674⟩,⟨⟨(R u71 Z319 71),Z5866,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 Z1270 121),(R (R (R (R Z2743 u37 37) u54 54) u61 61) u181 181),Z4881⟩,⟨⟨Z492,Z7049,Z492,Z492⟩,Z1637,Z3322,Z5048⟩,⟨⟨Z771,(R Z7603 u116 116),Z771,Z771⟩,(R u57 Z2093 57),Z4019,Z5391⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5762,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1128 u94 94) u118 118),(R (R (R Z2475 u46 46) u64 64) u176 176),Z4744⟩,⟨⟨(R u7 Z342 7),(R Z6839 u28 28),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1339 u94 94) u122 122),(R Z2874 u117 117),Z4924⟩,⟨⟨Z561,(R Z7128 u28 28),Z561,Z561⟩,(R u100 Z1739 100),Z3422,Z5242⟩,⟨⟨Z869,(R Z7740 u28 28),Z869,Z869⟩,(R Z2186 u122 122),Z4246,(R Z5412 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5783 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1171 71),Z2564,Z4792⟩,⟨⟨(R u65 Z424 65),(R Z6896 u104 104),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1443 u91 91),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),Z4972⟩,⟨⟨Z635,(R Z7298 u80 80),Z635,Z635⟩,(R (R u100 (R Z1866 u99 99) 100) u104 104),Z3521,Z5290⟩,⟨Z909,(R u107 (R u100 Z2270 100) 107),Z4463,Z5564⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5839 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1217,(R (R Z2634 u59 59) u179 179),Z4833⟩,⟨⟨Z469,Z6973,Z469,Z469⟩,(R u63 Z1557 63),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R Z5017 u117 117)⟩,⟨⟨Z705,(R (R Z7462 u37 37) u80 80),Z705,Z705⟩,(R u110 Z1959 110),Z3756,(R Z5348 u117 117)⟩,⟨(R u84 Z1008 84),(R (R (R Z2318 u46 46) u61 61) u173 173),Z4583,Z5626⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5714,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1076,(R u63 Z2411 63),(R Z4695 u117 117)⟩,⟨⟨(R u71 Z327 71),(R Z6733 u80 80),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1288,(R u63 Z2827 63),Z4886⟩,⟨⟨(R u107 Z523 107),(R Z7078 u80 80),(R u107 Z523 107),(R u107 Z523 107)⟩,(R (R (R Z1656 u80 80) u94 94) u128 128),Z3328,Z5054⟩,⟨⟨Z783,(R Z7641 u116 116),Z783,Z783⟩,(R u121 (R u107 Z2121 107) 121),Z4031,Z5397⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5768,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1137 7),(R (R (R Z2505 u80 80) u104 104) u128 128),Z4748⟩,⟨⟨(R u71 Z363 71),Z6884,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2878,(R Z4933 u117 117)⟩,⟨⟨Z580,(R (R Z7192 u28 28) u80 80),Z580,Z580⟩,(R u100 Z1750 100),Z3443,Z5262⟩,⟨⟨(R Z885 u20 20),(R (R Z7776 u37 37) u99 99),(R Z885 u20 20),(R Z885 u20 20)⟩,(R u107 Z2225 107),Z4295,Z5514⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5819 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1182,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4796⟩,⟨⟨(R u65 Z431 65),Z6900,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),Z4984⟩,⟨⟨Z652,(R Z7364 u37 37),Z652,Z652⟩,(R (R (R u100 Z1870 100) u104 104) u116 116),Z3550,Z5301⟩,⟨(R u27 Z935 27),(R u107 Z2274 107),Z4543,Z5574⟩⟩,⟨⟨⟨Z267,Z5845,Z267,Z267⟩,Z1224,(R (R Z2660 u99 99) u116 116),Z4849⟩,⟨⟨Z478,Z6983,Z478,Z478⟩,(R u63 (R u27 Z1566 27) 63),(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z5032 u117 117)⟩,⟨⟨(R u7 Z714 7),(R Z7520 u116 116),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u7 Z1987 7),Z3824,Z5367⟩,⟨(R (R u84 Z1018 84) u116 116),(R u110 Z2330 110),Z4631,(R Z5634 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5738,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1088,(R u107 Z2432 107),(R Z4713 u117 117)⟩,⟨⟨(R u71 Z331 71),(R Z6754 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u63 Z2840 63),Z4892⟩,⟨⟨Z547,(R Z7085 u28 28),Z547,Z547⟩,(R u65 Z1692 65),Z3359,(R Z5204 u117 117)⟩,⟨⟨(R u65 Z840 65),Z7656,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2145,Z4059,Z5401⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5772,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1146 7),(R u57 Z2518 57),Z4773⟩,⟨⟨(R u1 Z389 1),Z6888,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1432,Z2897,Z4942⟩,⟨⟨(R Z598 u80 80),(R Z7217 u28 28),(R Z598 u80 80),(R Z598 u80 80)⟩,(R u100 Z1754 100),Z3488,Z5269⟩,⟨⟨Z899,(R (R Z7822 u37 37) u99 99),Z899,Z899⟩,(R u107 (R Z2239 u99 99) 107),Z4371,Z5519⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5826,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1202,(R (R Z2610 u116 116) u122 122),Z4819⟩,⟨⟨Z450,(R Z6926 u37 37),Z450,Z450⟩,Z1487,(R u121 Z2961 121),Z4989⟩,⟨⟨Z663,(R (R Z7416 u80 80) u99 99),Z663,Z663⟩,(R (R Z1923 u69 69) u117 117),Z3642,Z5327⟩,⟨(R Z969 u91 91),(R u107 Z2278 107),Z4559,Z5584⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z5853 u117 117),(R Z294 u69 69),(R Z294 u69 69)⟩,Z1232,(R (R Z2664 u99 99) u116 116),Z4861⟩,⟨⟨Z483,(R (R Z6999 u28 28) u116 116),Z483,Z483⟩,(R (R Z1602 u91 91) u127 127),(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z5038 u117 117)⟩,⟨⟨(R u71 Z742 71),(R Z7532 u99 99),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u71 Z2018 71),Z3967,Z5374⟩,⟨(R (R u84 Z1022 84) u116 116),(R u126 (R u110 Z2380 110) 126),Z4651,Z5640⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5745,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1123 u94 94),Z2459,Z4723⟩,⟨⟨(R u7 Z337 7),(R (R Z6786 u80 80) u99 99),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1328,Z2857,(R Z4898 u117 117)⟩,⟨⟨Z553,Z7109,Z553,Z553⟩,(R u65 Z1704 65),Z3388,Z5237⟩,⟨⟨(R u65 Z849 65),(R (R Z7695 u28 28) u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z4115,Z5406⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5777,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1163 71),(R u121 Z2542 121),Z4782⟩,⟨⟨(R u65 Z415 65),Z6892,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u84 Z1437 84),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R Z4948 u117 117)⟩,⟨⟨Z621,(R Z7254 u28 28),Z621,Z621⟩,(R Z1788 u36 36),Z3501,(R Z5273 u117 117)⟩,⟨(R u84 Z904 84),Z2254,Z4443,Z5548⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z5832 u117 117),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,(R u84 Z1209 84),Z2619,Z4824⟩,⟨⟨Z457,(R (R Z6940 u37 37) u80 80),Z457,Z457⟩,(R (R Z1498 u94 94) u125 125),(R u121 Z3046 121),Z5010⟩,⟨⟨Z683,(R (R Z7450 u28 28) u80 80),Z683,Z683⟩,(R (R (R (R Z1948 u37 37) u46 46) u54 54) u166 166),Z3651,Z5342⟩,⟨(R u84 Z1001 84),(R u100 Z2286 100),Z4567,Z5612⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5858 u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 (R u27 Z1248 27) 57),Z2677,Z4865⟩,⟨⟨Z488,(R Z7023 u37 37),Z488,Z488⟩,Z1606,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z5043 u117 117)⟩,⟨⟨(R u71 Z749 71),(R (R Z7590 u28 28) u99 99),(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z2052 u36 36),Z3999,(R Z5378 u117 117)⟩,⟨Z1044,(R u126 (R u110 Z2388 110) 126),(R Z4659 u117 117),Z5645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5711,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1073 u69 69) u117 117),Z2401,Z4675⟩,⟨⟨(R u71 Z320 71),(R Z5869 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z1271 121),(R (R (R (R Z2744 u37 37) u54 54) u61 61) u181 181),Z4883⟩,⟨⟨Z493,Z7059,Z493,Z493⟩,(R (R Z1653 u80 80) u94 94),Z3323,Z5049⟩,⟨⟨Z774,(R (R Z7612 u37 37) u99 99),Z774,Z774⟩,(R u57 Z2100 57),Z4022,(R Z5393 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5763,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1129,(R (R (R Z2477 u46 46) u64 64) u176 176),Z4745⟩,⟨⟨(R u7 Z343 7),(R Z6844 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1340 u94 94) u122 122),(R (R Z2875 u117 117) u127 127),Z4927⟩,⟨⟨Z564,(R (R Z7135 u28 28) u116 116),Z564,Z564⟩,(R u100 Z1740 100),Z3425,Z5245⟩,⟨⟨Z873,(R (R Z7753 u28 28) u99 99),Z873,Z873⟩,(R u107 Z2219 107),Z4263,(R Z5413 u117 117)⟩⟩,⟨⟨⟨Z88,(R Z5784 u117 117),Z88,Z88⟩,(R u71 Z1172 71),Z2576,Z4793⟩,⟨⟨(R u65 Z427 65),Z6897,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1447,(R u57 Z2945 57),(R Z4975 u117 117)⟩,⟨⟨Z644,(R Z7337 u37 37),Z644,Z644⟩,(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116),Z3545,Z5293⟩,⟨Z910,(R u107 Z2271 107),Z4523,Z5567⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5840,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u84 Z1219 84),(R (R Z2635 u59 59) u179 179),(R Z4834 u117 117)⟩,⟨⟨Z470,(R Z6976 u37 37),Z470,Z470⟩,(R u27 Z1558 27),(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),Z5018⟩,⟨⟨(R u7 Z707 7),Z7492,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1977,Z3794,Z5349⟩,⟨(R u84 Z1010 84),(R (R (R (R Z2319 u37 37) u46 46) u61 61) u173 173),Z4622,Z5630⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5715,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1077,(R u63 Z2415 63),Z4698⟩,⟨⟨(R u71 Z328 71),(R Z6738 u28 28),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1296,(R u63 Z2830 63),Z4887⟩,⟨⟨(R u107 Z532 107),(R (R Z7080 u80 80) u116 116),(R u107 Z532 107),(R u107 Z532 107)⟩,(R (R (R Z1658 u80 80) u94 94) u128 128),Z3351,Z5195⟩,⟨⟨(R u1 Z814 1),(R Z7643 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u121 (R u107 Z2123 107) 121),Z4042,Z5398⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5769,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1139 7),Z2507,Z4749⟩,⟨⟨(R u71 Z366 71),Z6885,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2884,Z4935⟩,⟨⟨(R Z594 u80 80),(R (R Z7195 u80 80) u99 99),(R Z594 u80 80),(R Z594 u80 80)⟩,(R u100 Z1751 100),Z3445,Z5263⟩,⟨⟨(R u84 Z892 84),(R (R Z7780 u99 99) u116 116),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u107 (R Z2236 u99 99) 107),(R Z4298 u117 117),Z5515⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5821,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1184,(R (R (R Z2586 u54 54) u58 58) u178 178),Z4797⟩,⟨⟨Z436,(R Z6911 u37 37),Z436,Z436⟩,(R (R (R Z1471 u30 30) u61 61) u157 157),(R u121 Z2955 121),Z4985⟩,⟨⟨Z653,(R Z7402 u80 80),Z653,Z653⟩,(R (R Z1920 u69 69) u117 117),Z3551,Z5305⟩,⟨(R Z940 u20 20),(R u107 Z2275 107),Z4546,Z5575⟩⟩,⟨⟨⟨Z268,(R Z5847 u117 117),Z268,Z268⟩,(R u84 Z1226 84),(R Z2661 u116 116),Z4853⟩,⟨⟨Z479,(R Z6990 u116 116),Z479,Z479⟩,(R u63 (R u27 Z1572 27) 63),(R (R (R Z3119 u116 116) u122 122) u128 128),Z5034⟩,⟨⟨(R u7 Z716 7),(R Z7522 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u7 Z1995 7),Z3854,Z5368⟩,⟨(R (R u84 Z1019 84) u116 116),Z2334,Z4639,Z5636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5740,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z1101 u30 30) u54 54) u150 150),(R u107 Z2434 107),(R Z4714 u117 117)⟩,⟨⟨(R u71 Z332 71),Z6760,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u63 Z2842 63),(R Z4894 u117 117)⟩,⟨⟨Z548,(R Z7089 u37 37),Z548,Z548⟩,(R u65 Z1694 65),Z3373,Z5206⟩,⟨⟨(R u65 Z843 65),Z7657,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2151,Z4082,Z5403⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5774,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u7 Z1148 7),(R u57 Z2524 57),Z4774⟩,⟨⟨(R u1 Z392 1),Z6889,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u84 Z1434 84),(R (R (R Z2899 u54 54) u64 64) u184 184),Z4945⟩,⟨⟨Z599,Z7229,Z599,Z599⟩,Z1758,Z3491,Z5270⟩,⟨⟨(R u84 Z901 84),(R (R Z7842 u37 37) u116 116),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u107 (R Z2240 u99 99) 107),Z4391,Z5540⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5828 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1203 u20 20),(R (R Z2611 u118 118) u122 122),Z4820⟩,⟨⟨Z452,(R Z6927 u104 104),Z452,Z452⟩,(R (R Z1495 u94 94) u125 125),(R u121 Z2962 121),Z5006⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z7425 u80 80),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,Z1924,Z3645,Z5334⟩,⟨(R u84 Z997 84),Z2280,Z4561,Z5606⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5854,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1235,Z2667,Z4862⟩,⟨⟨Z485,Z7001,Z485,Z485⟩,(R Z1603 u127 127),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z5039⟩,⟨⟨(R u71 Z745 71),(R Z7537 u116 116),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u71 Z2019 71),Z3974,Z5375⟩,⟨Z1023,(R u126 (R u110 Z2382 110) 126),Z4654,Z5641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5748 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1124 u94 94) u118 118),Z2461,Z4734⟩,⟨⟨(R u7 Z339 7),(R Z6789 u80 80),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1336 u94 94) u122 122),Z2858,(R Z4899 u117 117)⟩,⟨⟨Z555,(R Z7112 u37 37),Z555,Z555⟩,Z1712,Z3390,Z5239⟩,⟨⟨(R u65 Z854 65),(R (R Z7736 u28 28) u104 104),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z4210,(R Z5408 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5779 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1165 71),(R u121 Z2547 121),Z4786⟩,⟨⟨(R u65 Z418 65),Z6893,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u84 Z1438 84),(R (R (R Z2926 u116 116) u118 118) u128 128),Z4949⟩,⟨⟨Z625,(R (R Z7255 u28 28) u116 116),Z625,Z625⟩,(R (R Z1790 u36 36) u43 43),Z3503,Z5274⟩,⟨(R u84 Z905 84),Z2255,Z4447,Z5549⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z5833 u117 117),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,Z1212,Z2620,Z4828⟩,⟨⟨Z459,Z6950,Z459,Z459⟩,(R Z1499 u125 125),(R u121 (R u107 Z3047 107) 121),Z5014⟩,⟨⟨(R u110 Z685 110),(R (R (R Z7451 u28 28) u80 80) u116 116),(R u110 Z685 110),(R u110 Z685 110)⟩,(R (R (R (R Z1949 u37 37) u46 46) u54 54) u166 166),Z3689,Z5344⟩,⟨(R u84 Z1002 84),Z2287,Z4571,(R Z5613 u117 117)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5860,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u57 (R u27 Z1250 27) 57),(R (R Z2689 u20 20) u36 36),Z4866⟩,⟨⟨Z489,(R Z7024 u37 37),Z489,Z489⟩,Z1614,Z3317,Z5044⟩,⟨⟨(R u71 Z751 71),(R Z7593 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z2055 u36 36),Z4006,Z5379⟩,⟨Z1051,(R u126 (R u110 Z2390 110) 126),Z4663,(R Z5648 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5712,(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z1074 u69 69) u117 117),(R u63 Z2404 63),Z4682⟩,⟨⟨(R u71 Z321 71),Z6713,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 Z1279 121),Z2825,Z4884⟩,⟨⟨(R u27 Z499 27),(R (R Z7072 u28 28) u80 80),(R u27 Z499 27),(R u27 Z499 27)⟩,(R (R Z1654 u94 94) u128 128),Z3325,(R Z5051 u117 117)⟩,⟨⟨Z777,(R (R Z7621 u37 37) u116 116),Z777,Z777⟩,(R u57 Z2102 57),Z4023,Z5394⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5764 u117 117),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1132 7),(R (R (R Z2478 u46 46) u64 64) u176 176),Z4746⟩,⟨⟨(R u7 Z344 7),(R Z6845 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u27 Z1358 27),(R Z2876 u127 127),Z4930⟩,⟨⟨Z574,Z7169,Z574,Z574⟩,(R u100 Z1741 100),Z3427,Z5258⟩,⟨⟨Z881,(R Z7769 u99 99),Z881,Z881⟩,(R u107 Z2221 107),Z4274,Z5415⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5786,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1174 71),(R (R (R Z2581 u54 54) u58 58) u178 178),Z4794⟩,⟨⟨(R u65 Z428 65),Z6898,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1461,(R u57 Z2946 57),Z4977⟩,⟨⟨(R Z647 u69 69),(R Z7338 u104 104),(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R u100 (R Z1868 u99 99) 100) u116 116),Z3546,(R Z5294 u117 117)⟩,⟨Z915,(R u107 Z2272 107),Z4527,(R Z5568 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5841,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u84 Z1221 84),Z2652,Z4835⟩,⟨⟨Z472,(R Z6977 u104 104),Z472,Z472⟩,(R u63 (R u27 Z1560 27) 63),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),Z5019⟩,⟨⟨(R u7 Z710 7),(R Z7510 u116 116),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u7 Z1984 7),Z3799,Z5350⟩,⟨(R u84 Z1013 84),(R (R (R (R Z2320 u37 37) u46 46) u61 61) u173 173),Z4623,Z5632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5730,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1079,(R u63 Z2417 63),Z4702⟩,⟨⟨(R u71 Z329 71),Z6744,(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u63 Z2836 63),Z4889⟩,⟨⟨(R Z540 u91 91),Z7083,(R Z540 u91 91),(R Z540 u91 91)⟩,Z1659,Z3353,Z5198⟩,⟨⟨(R u1 Z817 1),(R (R Z7650 u28 28) u116 116),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u121 (R u107 Z2125 107) 121),Z4057,(R Z5399 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5770 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u7 Z1141 7),(R u57 Z2509 57),Z4768⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z6886 u80 80),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2885,Z4939⟩,⟨⟨Z596,(R Z7198 u80 80),Z596,Z596⟩,(R u100 Z1752 100),Z3446,Z5265⟩,⟨⟨(R u84 Z894 84),(R Z7796 u116 116),(R u84 Z894 84),(R u84 Z894 84)⟩,(R u107 (R Z2237 u99 99) 107),Z4306,Z5516⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5824 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1196,(R (R (R Z2607 u116 116) u118 118) u122 122),Z4813⟩,⟨⟨Z440,(R Z6922 u28 28),Z440,Z440⟩,(R (R (R Z1472 u30 30) u61 61) u157 157),(R u121 Z2956 121),Z4986⟩,⟨⟨Z654,(R (R Z7409 u80 80) u116 116),Z654,Z654⟩,(R (R Z1921 u69 69) u117 117),Z3613,(R Z5308 u117 117)⟩,⟨(R u84 Z947 84),(R u107 (R u100 Z2276 100) 107),Z4557,Z5579⟩⟩,⟨⟨⟨Z290,(R Z5848 u117 117),Z290,Z290⟩,(R u84 Z1227 84),(R (R Z2662 u99 99) u116 116),Z4857⟩,⟨⟨Z481,(R Z6992 u28 28),Z481,Z481⟩,(R Z1600 u91 91),(R (R Z3120 u122 122) u128 128),Z5036⟩,⟨⟨(R u7 Z720 7),(R (R Z7529 u28 28) u116 116),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u7 Z1996 7),Z3866,(R Z5369 u117 117)⟩,⟨(R (R u84 Z1020 84) u116 116),Z2339,Z4642,Z5638⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5741,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z2451 u127 127),(R Z4715 u117 117)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z6780 u80 80),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1316,(R u63 Z2843 63),Z4895⟩,⟨⟨Z550,Z7107,Z550,Z550⟩,(R u65 Z1695 65),Z3382,Z5233⟩,⟨⟨(R u65 Z845 65),(R (R Z7673 u37 37) u104 104),(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z4103,(R Z5404 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5775 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1158 71),(R u121 Z2535 121),Z4777⟩,⟨⟨(R u1 Z396 1),Z6890,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u84 Z1435 84),(R (R (R Z2900 u54 54) u64 64) u184 184),Z4946⟩,⟨⟨Z609,(R Z7248 u28 28),Z609,Z609⟩,Z1763,Z3498,Z5271⟩,⟨(R u84 Z902 84),(R u107 (R Z2241 u99 99) 107),Z4430,Z5546⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5829,(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z1205 u20 20),(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z4822 u117 117)⟩,⟨⟨Z453,(R (R Z6936 u28 28) u80 80),Z453,Z453⟩,(R (R Z1496 u94 94) u125 125),(R u121 Z2963 121),Z5007⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z7444 u28 28) u80 80),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,Z1937,Z3647,(R Z5336 u117 117)⟩,⟨(R u84 Z998 84),(R u100 Z2283 100),Z4562,Z5610⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5855,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 (R u27 Z1239 27) 57),Z2668,Z4863⟩,⟨⟨Z486,(R Z7003 u37 37),Z486,Z486⟩,(R (R Z1604 u91 91) u127 127),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z5040⟩,⟨⟨(R u71 Z746 71),Z7538,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u71 Z2023 71),Z3982,Z5376⟩,⟨Z1032,(R u126 (R u110 Z2384 110) 126),Z4655,(R Z5643 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5750,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1126 u94 94) u118 118),Z2463,Z4735⟩,⟨⟨(R u7 Z340 7),(R (R Z6791 u80 80) u116 116),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1337 u94 94) u122 122),(R (R Z2872 u117 117) u127 127),Z4901⟩,⟨⟨Z557,(R Z7118 u28 28),Z557,Z557⟩,Z1729,Z3412,Z5240⟩,⟨⟨(R u65 Z856 65),(R Z7737 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2177,Z4214,Z5409⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5780,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1167 71),(R u121 Z2548 121),Z4788⟩,⟨⟨(R u65 Z421 65),(R Z6894 u99 99),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1439,(R (R (R Z2927 u104 104) u116 116) u118 118),Z4950⟩,⟨⟨Z628,(R Z7295 u80 80),Z628,Z628⟩,(R Z1791 u43 43),Z3505,Z5275⟩,⟨(R u84 Z906 84),Z2258,Z4451,(R Z5562 u117 117)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z5835,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R u84 Z1213 84),Z2623,Z4831⟩,⟨⟨Z462,(R Z6953 u37 37),Z462,Z462⟩,Z1553,(R u121 (R u107 Z3058 107) 121),Z5015⟩,⟨⟨(R u110 Z687 110),(R Z7453 u80 80),(R u110 Z687 110),(R u110 Z687 110)⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),Z3691,Z5345⟩,⟨(R u84 Z1004 84),Z2295,Z4578,Z5614⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z5863 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 (R u27 Z1251 27) 57),(R (R (R (R Z2740 u37 37) u54 54) u61 61) u181 181),Z4876⟩,⟨⟨Z490,(R Z7038 u80 80),Z490,Z490⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3318,Z5045⟩,⟨⟨Z768,(R Z7596 u28 28),Z768,Z768⟩,Z2083,Z4010,Z5380⟩,⟨Z1054,(R u126 (R u110 Z2391 110) 126),Z4666,Z5650⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18159 ok18159)
