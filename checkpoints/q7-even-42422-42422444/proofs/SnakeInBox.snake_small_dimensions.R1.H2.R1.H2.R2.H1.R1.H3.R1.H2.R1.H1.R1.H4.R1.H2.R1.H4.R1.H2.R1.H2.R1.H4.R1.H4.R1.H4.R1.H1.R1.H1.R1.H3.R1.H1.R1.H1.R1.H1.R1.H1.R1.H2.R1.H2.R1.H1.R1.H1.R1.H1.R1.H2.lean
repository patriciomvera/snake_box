import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s24872 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008922873824018516) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 8265096220299510841420) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 891787499989942280) (lf 44535388921925) (lf 44535388921925)) (node (lf 1728691) (lf 96764003221552) (lf 1728691) (lf 1728691))) (node (node (lf 1269899) (lf 116558702215196) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 16643981418) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 909804097522712588) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293455) (lf 1071978764487688286) (lf 3293455) (lf 3293455))) (node (node (lf 14161207443) (lf 131952938975276) (lf 14161207443) (lf 14161207443)) (node (lf 12819259547) (lf 134703462531104) (lf 12819259547) (lf 12819259547)) (node (lf 53332689952801) (lf 855785094336987158) (lf 53332689952801) (lf 53332689952801)) (lf 3342661)) (node (node (lf 2214846491) (lf 954875276826345526) (lf 2214846491) (lf 2214846491)) (node (lf 125908377247941) (lf 134706147213416) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454227529) (lf 12348882976) (lf 62129454227529) (lf 62129454227529)) (lf 3457393))) (node (node (node (lf 1597575) (lf 15033524320) (lf 1597575) (lf 1597575)) (node (lf 12416589989) (lf 1117009263874228308) (lf 12416589989) (lf 12416589989)) (node (lf 129756131000460) (lf 6493920523659648335884) (lf 129756131000460) (lf 129756131000460)) (node (lf 974903) (lf 122058139484240) (lf 974903) (lf 974903))) (node (node (lf 7527046286980976582794) (lf 9150666010240467468316) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62126769446929) (lf 134699301863432) (lf 62126769446929) (lf 62126769446929)) (node (lf 5973385289) (lf 882786895388737556) (lf 5973385289) (lf 5973385289)) (lf 3195173)) (node (node (lf 117110136283269) (lf 8412616116499787612212) (lf 117110136283269) (lf 117110136283269)) (node (lf 1581121) (lf 1103512761596231716) (lf 1581121) (lf 1581121)) (node (lf 7181459523) (lf 7969885235038023893014) (lf 7181459523) (lf 7181459523)) (lf 3375445)) (node (node (lf 53330676293663) (lf 1080989262411497526) (lf 53330676293663) (lf 53330676293663)) (node (lf 127007083520195) (lf 666607518621007880) (lf 127007083520195) (lf 127007083520195)) (node (lf 15906676909) (lf 122052099571744) (lf 15906676909) (lf 15906676909)) (lf 3375485))) (node (node (node (lf 4630814725) (lf 7084324429206577840156) (lf 4630814725) (lf 4630814725)) (node (lf 11745452195) (lf 1117015860944044122) (lf 11745452195) (lf 11745452195)) (node (lf 16040714439) (lf 7231817308207136849932) (lf 16040714439) (lf 16040714439)) (node (lf 3162371) (lf 7969903274725300846660) (lf 3162371) (lf 3162371))) (node (node (lf 1695883) (lf 1116987273641377836) (lf 1695883) (lf 1695883)) (node (lf 8855301943827497320592) (lf 134699570495500) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6510288969) (lf 101165002719252) (lf 6510288969) (lf 6510288969)) (lf 3522861)) (node (node (lf 2214780937) (lf 8855392017465150701620) (lf 2214780937) (lf 2214780937)) (node (lf 13356277955) (lf 1103486374122078256) (lf 13356277955) (lf 13356277955)) (node (lf 1099004218327990436) (lf 84669374922778) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3318163)) (node (node (lf 6644097059) (lf 8855446067257749012544) (lf 6644097059) (lf 6644097059)) (node (lf 48933166964745) (lf 693629114774667272) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407076245678) (lf 828755801064947750) (lf 131407076245678) (lf 131407076245678)) (lf 94565113888779))) (node (node (node (lf 1122439) (lf 8412580074508629049372) (lf 1122439) (lf 1122439)) (node (lf 130303739125901) (lf 9150666047623862812768) (lf 130303739125901) (lf 130303739125901)) (node (lf 745555) (lf 7453250294686092181516) (lf 745555) (lf 745555)) (node (lf 3178761) (lf 8191327255104513048646) (lf 3178761) (lf 3178761))) (node (node (lf 3288604689) (lf 1008900880974168108) (lf 3288604689) (lf 3288604689)) (node (lf 101716973740197) (lf 1103473178237517846) (lf 101716973740197) (lf 101716973740197)) (node (lf 1558297154224209946) (lf 101165136347158) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3522871)) (node (node (lf 10537361555) (lf 125356405981236) (lf 10537361555) (lf 10537361555)) (node (lf 55531042086981) (lf 134703328395332) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941351) (lf 91266444738592) (lf 135805726941351) (lf 135805726941351)) (lf 3228009)) (node (node (lf 11611185315) (lf 9150593976835685220424) (lf 11611185315) (lf 11611185315)) (node (lf 118760746303684) (lf 891813890416492552) (lf 118760746303684) (lf 118760746303684)) (node (lf 958563) (lf 91266445082662) (lf 958563) (lf 958563)) (lf 1105974)))) (node (node (node (node (lf 286731) (lf 14228185172) (lf 286731) (lf 286731)) (node (lf 10847144912192639614982) (lf 13690945612) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1495239061920104516) (lf 999873890375827464) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 958549) (lf 104465953325118) (lf 958549) (lf 958549))) (node (node (lf 42334217805837) (lf 1008892085552283676) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702699) (lf 1103464381204840456) (lf 11879702699) (lf 11879702699)) (node (lf 9002984002601856041108) (lf 675621310113693716) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3490073)) (node (node (lf 29139004465171) (lf 954862082686631988) (lf 29139004465171) (lf 29139004465171)) (node (lf 12752142490) (lf 7852589088) (lf 12752142490) (lf 12752142490)) (node (lf 1585320401054597152) (lf 972878684648833046) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3293511)) (node (node (lf 2080595991) (lf 1008922871206674486) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172896167502018) (lf 6272523563778688778248) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282196222757368004680) (lf 999903577189629984) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3424627))) (node (node (node (lf 1335443) (lf 15436144742) (lf 1335443) (lf 1335443)) (node (lf 828759099600830600) (lf 123159530176596) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6376005711) (lf 7305577262904345001996) (lf 6376005711) (lf 6376005711)) (node (lf 13872496543863466164312) (lf 122058139566174) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 253963) (lf 7527082324569524437036) (lf 253963) (lf 253963)) (node (lf 11879702701) (lf 1103512759717183496) (lf 11879702701) (lf 11879702701)) (node (lf 8120967257) (lf 999880487445200916) (lf 8120967257) (lf 8120967257)) (lf 3211559)) (node (node (lf 954862087049461892) (lf 9150485879449511854132) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 175926222913568) (lf 1103490771497566246) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007363) (lf 909809593470238742) (lf 15504007363) (lf 15504007363)) (lf 3490133)) (node (node (lf 4362346513) (lf 136347495776310) (lf 4362346513) (lf 4362346513)) (node (lf 8486430125394151096454) (lf 828744803935240200) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856929895) (lf 118754235842592) (lf 62129856929895) (lf 62129856929895)) (lf 3473789))) (node (node (node (lf 13221568645) (lf 8855211860285916020764) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 1117019159478976602) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395977) (lf 765688905285763084) (lf 53331750395977) (lf 53331750395977)) (node (lf 3252619) (lf 107759119499332) (lf 3252619) (lf 3252619))) (node (node (lf 1433759) (lf 8265042159511796252716) (lf 1433759) (lf 1433759)) (node (lf 3557187603) (lf 1103473178103300116) (lf 3557187603) (lf 3557187603)) (node (lf 136904298930389) (lf 882786896194338836) (lf 136904298930389) (lf 136904298930389)) (lf 3260721)) (node (node (lf 5972959253) (lf 98963160776756) (lf 5972959253) (lf 5972959253)) (node (lf 13624729795) (lf 134701986218032) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616163) (lf 882806692369694746) (lf 61029942616163) (lf 61029942616163)) (lf 3490145)) (node (node (lf 15235063971) (lf 126456722931776) (lf 15235063971) (lf 15235063971)) (node (lf 44535120437257) (lf 882780298318970888) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856716849) (lf 891813892429758502) (lf 62129856716849) (lf 62129856716849)) (lf 1008905281637974068))) (node (node (node (lf 1122313) (lf 9150449837458353291292) (lf 1122313) (lf 1122313)) (node (lf 792728653582860428) (lf 9150621013826612281444) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916691) (lf 7453277316283856453644) (lf 14295916691) (lf 14295916691)) (node (lf 3293449) (lf 8781650087062056714310) (lf 3293449) (lf 3293449))) (node (node (lf 11879456909) (lf 1008900881645305900) (lf 11879456909) (lf 11879456909)) (node (lf 1098979476296319140) (lf 1103489670912180246) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332690034719) (lf 972859988789952534) (lf 53332690034719) (lf 53332690034719)) (lf 3309887)) (node (node (lf 18143888236557) (lf 1080962874132480052) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926681115941660810297348) (lf 1103500669249847366) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108016365720846502) (lf 891809487940616224) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391851)) (node (node (lf 125906229436579) (lf 9150611991234194735176) (lf 125906229436579) (lf 125906229436579)) (node (lf 118760746287240) (lf 999900281473581064) (lf 118760746287240) (lf 118760746287240)) (node (lf 811091) (lf 1071947978162110502) (lf 811091) (lf 811091)) (lf 1116998269764829248)))) (node (node (node (node (lf 1106053) (lf 1106010) (lf 1106053) (lf 1106053)) (node (lf 15503581351) (lf 125358016593996) (lf 15503581351) (lf 15503581351)) (node (lf 1495239061920055308) (lf 999873891047030792) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2007253) (lf 999906881764573252) (lf 2007253) (lf 2007253))) (node (node (lf 81000834017453136398098442) (lf 8486529180390187106332) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11745452199) (lf 1103473177297993736) (lf 11745452199) (lf 11745452199)) (node (lf 6376071191) (lf 675621313334919188) (lf 6376071191) (lf 6376071191)) (lf 3277083)) (node (node (lf 5704687637) (lf 1080962874132054068) (lf 5704687637) (lf 5704687637)) (node (lf 1564735) (lf 1103475378200330276) (lf 1564735) (lf 1564735)) (node (lf 15101313240) (lf 7231979443291280621590) (lf 15101313240) (lf 15101313240)) (lf 3440973)) (node (node (lf 6375858207) (lf 14227767350) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172895966150788) (lf 5534689829625983565832) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630363545429098570) (lf 999906875724562464) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3408249))) (node (node (node (lf 1089541) (lf 136347495776267) (lf 1089541) (lf 1089541)) (node (lf 101166882275464) (lf 125358553464916) (lf 101166882275464) (lf 101166882275464)) (node (lf 7449731147) (lf 8191020978444014092300) (lf 7449731147) (lf 7449731147)) (node (lf 136905775325369) (lf 972881979022901310) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 81605370723245044590002182) (lf 9150395803058917769260) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460909) (lf 1103472078054785036) (lf 12953460909) (lf 12953460909)) (node (lf 991321) (lf 747678907372978196) (lf 991321) (lf 991321)) (lf 3326247)) (node (node (lf 3691241495) (lf 8855355988668131672116) (lf 3691241495) (lf 3691241495)) (node (lf 12953567408) (lf 134701315325990) (lf 12953567408) (lf 12953567408)) (node (lf 57731139018789) (lf 82470352060438) (lf 57731139018789) (lf 57731139018789)) (lf 3424599)) (node (node (lf 87046201075363972919820304) (lf 16643981366) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1646665) (lf 7453160220494521352200) (lf 1646665) (lf 1646665)) (node (lf 13503516619794991923246) (lf 828753601907441700) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 85770967105564))) (node (node (node (lf 11074183301) (lf 8264952078723155656732) (lf 11074183301) (lf 11074183301)) (node (lf 1351106279510458380) (lf 1117024657037197402) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 101553310987325458780586000) (lf 76971182915596) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3326211) (lf 1071964470836527172) (lf 3326211) (lf 3326211))) (node (node (lf 1187857) (lf 9150503889449974857772) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 1103490770289606676) (lf 12148170899) (lf 12148170899)) (node (lf 123159866671304) (lf 972858889278717972) (lf 123159866671304) (lf 123159866671304)) (lf 3391797)) (node (node (lf 1261056275651919880) (lf 1008905279691817012) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 15235375299) (lf 1103512762401538096) (lf 15235375299) (lf 15235375299)) (node (lf 56631493189671) (lf 84669375315994) (lf 56631493189671) (lf 56631493189671)) (lf 3424613)) (node (node (lf 8338730055520019054755) (lf 918844282260521032) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852041) (lf 999873890375434248) (lf 48933703852041) (lf 48933703852041)) (node (lf 1657386792661942320) (lf 999900283486847014) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 12080021515))) (node (node (node (lf 13490069641) (lf 109961632350236) (lf 13490069641) (lf 13490069641)) (node (lf 1062946280693858444) (lf 9150666049822886068324) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48933972254741) (lf 101164465651724) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244301) (lf 999910174930747466) (lf 3244301) (lf 3244301))) (node (node (lf 1812111379) (lf 8486529189186280128556) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 134700241584150) (lf 34638307581975) (lf 34638307581975)) (node (lf 123160269275294) (lf 828752501456273430) (lf 123160269275294) (lf 123160269275294)) (lf 3473729)) (node (node (lf 1279039888305635340) (lf 131953475846196) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 117111747289283) (lf 134703731245130) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870067985174806694) (lf 1071953475719790624) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539307)) (node (node (lf 12148056197) (lf 126457259802696) (lf 12148056197) (lf 12148056197)) (node (lf 58829979639883) (lf 7453367386077380771848) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023669) (lf 909820588586516522) (lf 2023669) (lf 2023669)) (lf 1026930672914726923)))) (node (node (node (node (lf 1597573) (lf 123152416636939) (lf 1597573) (lf 1597573)) (node (lf 11208532105) (lf 131955086458956) (lf 11208532105) (lf 11208532105)) (node (lf 129756131049668) (lf 666609712812425228) (lf 129756131049668) (lf 129756131049668)) (node (lf 991351) (lf 108864000032838) (lf 991351) (lf 991351))) (node (node (lf 112711552966797) (lf 8855473069064303984668) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452263) (lf 1103486371437723656) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856315781142) (lf 7305604288900155785236) (lf 12618104422856315781142) (lf 12618104422856315781142)) (lf 3522845)) (node (node (lf 117110136283283) (lf 7527172400960118521908) (lf 117110136283283) (lf 117110136283283)) (node (lf 1432179319744348190) (lf 1103490771363348516) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 7181475939) (lf 882787995705966614) (lf 7181475939) (lf 7181475939)) (lf 3211601)) (node (node (lf 12819095703) (lf 123152416636982) (lf 12819095703) (lf 12819095703)) (node (lf 6912811079) (lf 7231790284410349322248) (lf 6912811079) (lf 6912811079)) (node (lf 16175177957) (lf 972886377069330464) (lf 16175177957) (lf 16175177957)) (lf 3506553))) (node (node (node (lf 4630585349) (lf 16643981319) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 14227947604) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 7305586270103599759372) (lf 13893198023) (lf 13893198023)) (node (lf 136905573990584) (lf 1071961172301643838) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1433745) (lf 1008900880973873196) (lf 1433745) (lf 1433745)) (node (lf 132503030833297) (lf 1103489670241091596) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426865737) (lf 792714903646765076) (lf 66526426865737) (lf 66526426865737)) (lf 3309867)) (node (node (lf 10604437638) (lf 8265096207105371308084) (lf 10604437638) (lf 10604437638)) (node (lf 5033730115) (lf 1103490771766001706) (lf 5033730115) (lf 5033730115)) (node (lf 13134604255219358924836) (lf 999881587628425238) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3440987)) (node (node (lf 3422855203) (lf 12885639232) (lf 3422855203) (lf 3422855203)) (node (lf 48933703852103) (lf 675614717875765256) (lf 48933703852103) (lf 48933703852103)) (node (lf 131957436235950) (lf 882795693897973796) (lf 131957436235950) (lf 131957436235950)) (lf 1008900883591462956))) (node (node (node (lf 73735) (lf 9150395794262824747036) (lf 73735) (lf 73735)) (node (lf 97318390292621) (lf 9150612004428334268512) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461164236816) (lf 828753600296828940) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3482023) (lf 972886377069412422) (lf 3482023) (lf 3482023))) (node (node (lf 5435957261) (lf 954857686116761644) (lf 5435957261) (lf 5435957261)) (node (lf 1387172460461703204) (lf 1103512760522489876) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1117015867454554312) (lf 972858890352525332) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3522869)) (node (node (lf 10404098780955983101962) (lf 8486529193584326639668) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 55530505150531) (lf 134704671424600) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407143526599) (lf 101166210138144) (lf 131407143526599) (lf 131407143526599)) (lf 3359079)) (node (node (lf 55528894341157) (lf 9150539933640156676168) (lf 55528894341157) (lf 55528894341157)) (node (lf 119310502125765) (lf 8191102041038283653128) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507124990128) (lf 891803991053746214) (lf 132507124990128) (lf 132507124990128)) (lf 9060433974))) (node (node (node (lf 221195) (lf 8412670146501176623132) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 9150666050922397696102) (lf 4228259887) (lf 4228259887)) (node (lf 12544308434414017740820) (lf 7969876222341210996748) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3162383) (lf 122052770775120) (lf 3162383) (lf 3162383))) (node (node (lf 12013707411) (lf 126455380754476) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184565) (lf 134701985955872) (lf 136902151184565) (lf 136902151184565)) (node (lf 14966964382) (lf 7969741119849947774998) (lf 14966964382) (lf 14966964382)) (lf 3359043)) (node (node (lf 10537353356) (lf 109957203165238) (lf 10537353356) (lf 10537353356)) (node (lf 125907840344261) (lf 134706147213392) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642343) (lf 111063023042592) (lf 66528037642343) (lf 66528037642343)) (lf 3309935)) (node (node (lf 125906229502117) (lf 9150666034429723279432) (lf 125906229502117) (lf 125906229502117)) (node (lf 113263389532298) (lf 882780300735184904) (lf 113263389532298) (lf 113263389532298)) (node (lf 2023635) (lf 101166881570864) (lf 2023635) (lf 2023635)) (lf 112157300195339))))) (node (node (node (node (node (lf 90117) (lf 1008922871206674443) (lf 90117) (lf 90117)) (node (lf 56628540203047) (lf 9150539935839179931724) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921869) (lf 909801896888844296) (lf 44535388921869) (lf 44535388921869)) (node (lf 1108019663920054450) (lf 972874283515314224) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1400971) (lf 10469720092) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 136355548954736) (lf 4228243495) (lf 4228243495)) (node (lf 119311307415701) (lf 8781559983183671934988) (lf 119311307415701) (lf 119311307415701)) (lf 3326223)) (node (node (lf 12013756563) (lf 136350985551916) (lf 12013756563) (lf 12013756563)) (node (lf 12819194011) (lf 7852392480) (lf 12819194011) (lf 12819194011)) (node (lf 53332287299617) (lf 882806692101259286) (lf 53332287299617) (lf 53332287299617)) (lf 3162439)) (node (node (lf 2214846487) (lf 1117004865827602486) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289221) (lf 5460866824533992112136) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500738633) (lf 130854232637472) (lf 66527500738633) (lf 66527500738633)) (lf 3482023))) (node (node (node (lf 1204363) (lf 125351439925259) (lf 1204363) (lf 1204363)) (node (lf 11879620745) (lf 14227816532) (lf 11879620745) (lf 11879620745)) (node (lf 1695823) (lf 828743704692031500) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 12348883024) (lf 16712130791) (lf 16712130791))) (node (node (lf 7527046286980775231620) (lf 131951865233436) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11215908654132681342992) (lf 1103500665089097736) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8120901717) (lf 891794094777696276) (lf 8120901717) (lf 8120901717)) (lf 3227941)) (node (node (lf 810733704834072708) (lf 8486403092794760036404) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35738356162593) (lf 1103478676869480486) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 8191246163922941165590) (lf 15504023779) (lf 15504023779)) (lf 3391829)) (node (node (lf 4362346525) (lf 15301640246) (lf 4362346525) (lf 4362346525)) (node (lf 127007486189767) (lf 5682272789415183171592) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906480301) (lf 6979977248) (lf 15906480301) (lf 15906480301)) (lf 3391869))) (node (node (node (lf 9463472261) (lf 7527046286976412385308) (lf 9463472261) (lf 9463472261)) (node (lf 783720904639398026) (lf 15033172058) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040845519) (lf 7305604284502109274124) (lf 16040845519) (lf 16040845519)) (node (lf 3187075) (lf 909834883848290372) (lf 3187075) (lf 3187075))) (node (node (lf 1302663) (lf 11543167020) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 1103464382010146836) (lf 1466419) (lf 1466419)) (node (lf 8120967257) (lf 1071957876316946452) (lf 8120967257) (lf 8120967257)) (lf 3178801)) (node (node (lf 5972959255) (lf 9150539922645040398388) (lf 5972959255) (lf 5972959255)) (node (lf 13624713411) (lf 1103489672657010736) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 828753601236353050) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375457)) (node (node (lf 11208532131) (lf 9150593972437638709312) (lf 11208532131) (lf 11208532131)) (node (lf 57729259986953) (lf 693629116385280008) (lf 57729259986953) (lf 57729259986953)) (node (lf 1974385) (lf 828759099599880230) (lf 1974385) (lf 1974385)) (lf 1080958476085461003))) (node (node (node (lf 1237127) (lf 8486367050803601473564) (lf 1237127) (lf 1237127)) (node (lf 130304007577765) (lf 131956428636256) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107586627) (lf 765688907835981836) (lf 6107586627) (lf 6107586627)) (node (lf 3211529) (lf 972886378143219782) (lf 3211529) (lf 3211529))) (node (node (lf 5436088337) (lf 1116987273641672748) (lf 5436088337) (lf 5436088337)) (node (lf 101716973740181) (lf 1103478675795738646) (lf 101716973740181) (lf 101716973740181)) (node (lf 1558295504352788506) (lf 855766396733489174) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211583)) (node (node (lf 711654513434574986) (lf 8855473082258443518004) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 46734412128261) (lf 1103500669115629636) (lf 46734412128261) (lf 46734412128261)) (node (lf 131407143297191) (lf 891806189405683744) (lf 131407143297191) (lf 131407143297191)) (lf 3309929)) (node (node (lf 12148056227) (lf 123158724870216) (lf 12148056227) (lf 12148056227)) (node (lf 110514207752328) (lf 909828288926007304) (lf 110514207752328) (lf 110514207752328)) (node (lf 958547) (lf 1071947978161913894) (lf 958547) (lf 958547)) (lf 900825487650652224)))) (node (node (node (node (lf 548875) (lf 9060565082) (lf 548875) (lf 548875)) (node (lf 10847144912193109417990) (lf 9150593979034708475980) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12248998395249496195084) (lf 74773770665992) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 958517) (lf 891820490707484740) (lf 958517) (lf 958517))) (node (node (lf 80999653353768227677749252) (lf 8855446047466539712540) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 1103466580228128776) (lf 11879702695) (lf 11879702695)) (node (lf 1098995421161226388) (lf 6124994653782087483412) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3522841)) (node (node (lf 46732801122323) (lf 98962086740020) (lf 46732801122323) (lf 46732801122323)) (node (lf 12752076954) (lf 16442523680) (lf 12752076954) (lf 12752076954)) (node (lf 15101313240) (lf 999900282413105174) (lf 15101313240) (lf 15101313240)) (lf 3342663)) (node (node (lf 4228112411) (lf 1026937269984591926) (lf 4228112411) (lf 4228112411)) (node (lf 7822338331541218279556) (lf 7231754255613330292744) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282196226605860044872) (lf 891820483057057824) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3506547))) (node (node (node (lf 1597587) (lf 15435874315) (lf 1597587) (lf 1597587)) (node (lf 101166882275492) (lf 1026937270387376212) (lf 101166882275492) (lf 101166882275492)) (node (lf 7449747535) (lf 7453151215494289850380) (lf 7449747535) (lf 7449747535)) (node (lf 1693419988264583272) (lf 130854232637544) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 385035) (lf 810742496966901804) (lf 385035) (lf 385035)) (node (lf 132503030849709) (lf 1103463281961631756) (lf 132503030849709) (lf 132503030849709)) (node (lf 794713) (lf 81370840039444) (lf 794713) (lf 794713)) (lf 3227943)) (node (node (lf 7822230220957683957892) (lf 109963242962996) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115691389105) (lf 134701315129382) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 7969903249436533407766) (lf 15504007331) (lf 15504007331)) (lf 3539285)) (node (node (lf 6509830161) (lf 868406) (lf 6509830161) (lf 6509830161)) (node (lf 1035937878814244998) (lf 7010438362724686807048) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129856929839) (lf 1071975465952673824) (lf 62129856929839) (lf 62129856929839)) (lf 3506557))) (node (node (node (lf 10000375941) (lf 9150359765465805717532) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 15435874394) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843418185) (lf 882782497342226444) (lf 62127843418185) (lf 62127843418185)) (node (lf 3260675) (lf 8191327254005001420868) (lf 3260675) (lf 3260675))) (node (node (lf 1695903) (lf 900814490588217388) (lf 1695903) (lf 1695903)) (node (lf 3691405331) (lf 1103478675661520916) (lf 3691405331) (lf 3691405331)) (node (lf 136903762026697) (lf 891794095449096212) (lf 136903762026697) (lf 136903762026697)) (lf 3309873)) (node (node (lf 5972860937) (lf 1080962874132348980) (lf 5972860937) (lf 5972860937)) (node (lf 14161600707) (lf 1103500667773452336) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616135) (lf 101165405175834) (lf 61029942616135) (lf 61029942616135)) (lf 3514795)) (node (node (lf 11476983971) (lf 12885770304) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745221) (lf 891787497707929608) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129454063665) (lf 909828290939273254) (lf 62129454063665) (lf 62129454063665)) (lf 1008905281906409524))) (node (node (node (lf 9740205138888510980100) (lf 105563585773596) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062946280693907620) (lf 126459138850916) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 116562394103954) (lf 792710507210866700) (lf 116562394103954) (lf 116562394103954)) (node (lf 3326217) (lf 972888576092667978) (lf 3326217) (lf 3326217))) (node (node (lf 11879456905) (lf 8855446056262632734764) (lf 11879456905) (lf 11879456905)) (node (lf 1098979476296319124) (lf 1103490770423824406) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510338127) (lf 999881586956828694) (lf 6510338127) (lf 6510338127)) (lf 3350935)) (node (node (lf 15944730714125) (lf 1116991671688314932) (lf 15944730714125) (lf 15944730714125)) (node (lf 112713432342723) (lf 134703462809670) (lf 112713432342723) (lf 112713432342723)) (node (lf 1071983720075411622) (lf 96762392346656) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3441003)) (node (node (lf 12148121765) (lf 125357748158536) (lf 12148121765) (lf 12148121765)) (node (lf 1663051) (lf 101164197412872) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 792726999885283370) (lf 811059) (lf 811059)) (lf 12886007872)))) (node (node (node (node (lf 1138821) (lf 737291) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 126457528238156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886871749) (lf 1071931485487693832) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007221) (lf 107764488405060) (lf 2007221) (lf 2007221))) (node (node (lf 112711552868493) (lf 8855464061865049227292) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226795) (lf 1103475376321282056) (lf 12819226795) (lf 12819226795)) (node (lf 5973270551) (lf 7969669061156398088212) (lf 5973270551) (lf 5973270551)) (lf 3293467)) (node (node (lf 46732801187861) (lf 1116991671687888948) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356211759) (lf 1103478676735262756) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843416) (lf 855766399552307222) (lf 1843416) (lf 1843416)) (lf 3457357)) (node (node (lf 10671579287) (lf 125351037190198) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172896167501956) (lf 5682263782215928414216) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1630363545429098538) (lf 107759119400992) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3424633))) (node (node (node (lf 872488965) (lf 136348770959466) (lf 872488965) (lf 872488965)) (node (lf 101166882259080) (lf 9150621005030519259220) (lf 101166882259080) (lf 101166882259080)) (node (lf 6375989319) (lf 666609717644263436) (lf 6375989319) (lf 6375989319)) (node (lf 136905708437720) (lf 999903577189777470) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1187979) (lf 98967589650476) (lf 1187979) (lf 1187979)) (node (lf 11879686289) (lf 1103473177566429196) (lf 11879686289) (lf 11879686289)) (node (lf 53332287332425) (lf 7453250299084138692628) (lf 53332287332425) (lf 53332287332425)) (lf 3162411)) (node (node (lf 86871553228934) (lf 9150503893848021368884) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953518256) (lf 1103512761730449446) (lf 12953518256) (lf 12953518256)) (node (lf 13134604255219359170628) (lf 8191327228716233981974) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3490135)) (node (node (lf 1335331) (lf 109964048269376) (lf 1335331) (lf 1335331)) (node (lf 44535120453701) (lf 675614716265152520) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192058063) (lf 7453250307880231714852) (lf 132507192058063) (lf 132507192058063)) (lf 900805696441352220))) (node (node (node (lf 13221666949) (lf 8412526031313100505116) (lf 13221666949) (lf 13221666949)) (node (lf 1351104630041640972) (lf 16107044954) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 101553901283135817486237712) (lf 76972793528332) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3350935) (lf 909835981749305414) (lf 3350935) (lf 3350935))) (node (node (lf 1140957193) (lf 112161729380396) (lf 1140957193) (lf 1140957193)) (node (lf 1466531) (lf 134700107169812) (lf 1466531) (lf 1466531)) (node (lf 136354476007636) (lf 999880487445594132) (lf 136354476007636) (lf 136354476007636)) (lf 3424565)) (node (node (lf 1261056276323024904) (lf 8855446060660679245876) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 8338874188302428700867) (lf 134703329247300) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808136231) (lf 891802890870751264) (lf 61029808136231) (lf 61029808136231)) (lf 3457381)) (node (node (lf 1351717) (lf 9150503904843137646664) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 74773770272776) (lf 57729796874249) (lf 57729796874249)) (node (lf 1657386792259289136) (lf 101166210678822) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 105562176487478))) (node (node (node (lf 900799099506311300) (lf 8265060165114212745244) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 131956697071716) (lf 1433647) (lf 1433647)) (node (lf 12544308436063486623812) (lf 7453340366678639755276) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3260685) (lf 999917870841004112) (lf 3260685) (lf 3260685))) (node (node (lf 1812127763) (lf 9150611975841031946284) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 1103512760656707606) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15034212510) (lf 7010501420816051503126) (lf 15034212510) (lf 15034212510)) (lf 3506497)) (node (node (lf 1279039888305586188) (lf 136351522422836) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125907840311491) (lf 134704670638160) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243941) (lf 104465953177632) (lf 62129454243941) (lf 62129454243941)) (lf 3162479)) (node (node (lf 15369412773) (lf 1080973869248757832) (lf 15369412773) (lf 15369412773)) (node (lf 99739700883462732043010058) (lf 882780299124572168) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007267) (lf 8191264189316566958122) (lf 2007267) (lf 2007267)) (lf 109958276907019)))) (node (node (node (node (lf 1138823) (lf 1117015861950873696) (lf 1138823) (lf 1138823)) (node (lf 12416589991) (lf 136353133035596) (lf 12416589991) (lf 12416589991)) (node (lf 112713499443340) (lf 6051198665889813790732) (lf 112713499443340) (lf 112713499443340)) (node (lf 8121147447) (lf 111063023091786) (lf 8121147447) (lf 8121147447))) (node (node (lf 6346382602072256233604) (lf 9150620974244193681436) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 1103489669972656136) (lf 16040583343) (lf 16040583343)) (node (lf 12618104419557378146326) (lf 693635711844433940) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 3211553)) (node (node (lf 99516339626117) (lf 7822320306140008218676) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953575599) (lf 134701180911652) (lf 12953575599) (lf 12953575599)) (node (lf 6778806339) (lf 7969876227838769135638) (lf 6778806339) (lf 6778806339)) (lf 3244369)) (node (node (lf 14966579351) (lf 1117015860944044086) (lf 14966579351) (lf 14966579351)) (node (lf 6912860231) (lf 7305577260705321746440) (lf 6912860231) (lf 6912860231)) (node (lf 16175177933) (lf 108858631045152) (lf 16175177933) (lf 16175177933)) (lf 3539321))) (node (node (node (lf 1409392645) (lf 16644104312) (lf 1409392645) (lf 1409392645)) (node (lf 10994736874783047434250) (lf 9150666041026793046100) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14966972619) (lf 7453160222693544607756) (lf 14966972619) (lf 14966972619)) (node (lf 3113076) (lf 891820483728162884) (lf 3113076) (lf 3113076))) (node (node (lf 1695889) (lf 1026915279751790636) (lf 1695889) (lf 1695889)) (node (lf 12953460881) (lf 1103490769752735756) (lf 12953460881) (lf 12953460881)) (node (lf 5973385289) (lf 882806691967041556) (lf 5973385289) (lf 5973385289)) (lf 3375405)) (node (node (lf 2214780949) (lf 8412670159695316156468) (lf 2214780949) (lf 2214780949)) (node (lf 5033746499) (lf 134701583564842) (lf 5033746499) (lf 5033746499)) (node (lf 130307497435301) (lf 1071939182069088278) (lf 130307497435301) (lf 130307497435301)) (lf 3473755)) (node (node (lf 6644080675) (lf 8412724209487914467392) (lf 6644080675) (lf 6644080675)) (node (lf 57729796874311) (lf 8781325793804024987656) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080995317645164718) (lf 891802893152731172) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1008900880973791243))) (node (node (node (lf 188423) (lf 98966515908636) (lf 188423) (lf 188423)) (node (lf 130304007577771) (lf 125359358771296) (lf 130304007577771) (lf 130304007577771)) (node (lf 1728595) (lf 7453232280287582666764) (lf 1728595) (lf 1728595)) (node (lf 3514795) (lf 999907975236288582) (lf 3514795) (lf 3514795))) (node (node (lf 2214731785) (lf 8855392013067104190508) (lf 2214731785) (lf 2214731785)) (node (lf 1387172460461703188) (lf 1103466581167652886) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52232909840411) (lf 1071938082557460500) (lf 52232909840411) (lf 52232909840411)) (lf 3359031)) (node (node (lf 85232590831888008332066826) (lf 1026919678201331764) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 46734412161093) (lf 16443179112) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143526567) (lf 891803990382395424) (lf 131407143526567) (lf 131407143526567)) (lf 3408231)) (node (node (lf 55528357404677) (lf 116561655005256) (lf 55528357404677) (lf 55528357404677)) (node (lf 110514274869385) (lf 7453250292487068925960) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507124990128) (lf 7969885243834116915238) (lf 132507124990128) (lf 132507124990128)) (lf 123154362794038))) (node (node (node (lf 352267) (lf 8486457122796149047324) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 131956831289446) (lf 7449485359) (lf 7449485359)) (node (lf 12544308436063486509076) (lf 7453376395475658784780) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3211535) (lf 130849266532432) (lf 3211535) (lf 3211535))) (node (node (lf 14161191059) (lf 1116987273641803820) (lf 14161191059) (lf 14161191059)) (node (lf 16711622837) (lf 16443179040) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 8191102048734865047574) (lf 1843297) (lf 1843297)) (lf 3178821)) (node (node (lf 86321998758028) (lf 109958276907062) (lf 86321998758028) (lf 86321998758028)) (node (lf 125908377215173) (lf 134704670769240) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129454243913) (lf 12348686368) (lf 62129454243913) (lf 62129454243913)) (lf 3342703)) (node (node (lf 125905692565637) (lf 131954818023496) (lf 125905692565637) (lf 125905692565637)) (node (lf 112163810721930) (lf 891787498379329544) (lf 112163810721930) (lf 112163810721930)) (node (lf 2023603) (lf 7969849220534656024624) (lf 2023603) (lf 2023603)) (lf 13691314252))))) (node (node (node (node (node (lf 286725) (lf 1035944471588290644) (lf 286725) (lf 286725)) (node (lf 10846928735012479320070) (lf 116561923440716) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 42336231399437) (lf 909801898499457032) (lf 42336231399437) (lf 42336231399437)) (node (lf 991349) (lf 8781623053369664536624) (lf 991349) (lf 991349))) (node (node (lf 1663115) (lf 8412724189696705167388) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 1103458883646619656) (lf 7449468967) (lf 7449468967)) (node (lf 1098997070630109380) (lf 999876090070286348) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3408153)) (node (node (lf 14161240211) (lf 900818886352879668) (lf 14161240211) (lf 14161240211)) (node (lf 12013887643) (lf 16442327072) (lf 12013887643) (lf 12013887643)) (node (lf 1585320401457315920) (lf 891813891356016662) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211591)) (node (node (lf 4228128799) (lf 13690830902) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311429) (lf 5682227753418909384712) (lf 125907840311429) (lf 125907840311429)) (node (lf 66528037642313) (lf 104458973855776) (lf 66528037642313) (lf 66528037642313)) (lf 3359091))) (node (node (node (lf 1335435) (lf 1080989262411497483) (lf 1335435) (lf 1335435)) (node (lf 12416491657) (lf 1008922871877861460) (lf 12416491657) (lf 12416491657)) (node (lf 5436465227) (lf 7010429357724455305228) (lf 5436465227) (lf 5436465227)) (node (lf 16645021926) (lf 999917876880851032) (lf 16645021926) (lf 16645021926))) (node (node (lf 139275) (lf 136349911810076) (lf 139275) (lf 139275)) (node (lf 11216124826914795126800) (lf 1103503963624030216) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 729173) (lf 81369229426708) (lf 729173) (lf 729173)) (lf 3326245)) (node (node (lf 954848892909928580) (lf 900818888634728500) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 175926223028272) (lf 101166210785318) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789635) (lf 891795196571336726) (lf 15369789635) (lf 15369789635)) (lf 3424597)) (node (node (lf 6509830173) (lf 1080990361923141686) (lf 6509830173) (lf 6509830173)) (node (lf 127007486173379) (lf 675614713043927048) (lf 127007486173379) (lf 127007486173379)) (node (lf 1080994217999302828) (lf 130849266335776) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3416479))) (node (node (node (lf 10000343173) (lf 8264916049926136627228) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 1117018059967332442) (lf 1417261) (lf 1417261)) (node (lf 53331750412365) (lf 7453178237092054122508) (lf 53331750412365) (lf 53331750412365)) (node (lf 3195139) (lf 972885277557784644) (lf 3195139) (lf 3195139))) (node (node (lf 1433735) (lf 8265006130714777223212) (lf 1433735) (lf 1433735)) (node (lf 3691421747) (lf 134700106776596) (lf 3691421747) (lf 3691421747)) (node (lf 8120901705) (lf 855765298430066708) (lf 8120901705) (lf 8120901705)) (lf 3211569)) (node (node (lf 5972877321) (lf 116560312827956) (lf 5972877321) (lf 5972877321)) (node (lf 14161584323) (lf 1103490772168654896) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820014244) (lf 747682207518474266) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3408225)) (node (node (lf 11476967587) (lf 123158187999296) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852101) (lf 101164196823048) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129856913489) (lf 855785095410728998) (lf 62129856913489) (lf 62129856913489)) (lf 11543085067))) (node (node (node (lf 1368199) (lf 864776897476165660) (lf 1368199) (lf 1368199)) (node (lf 130304007577741) (lf 136354475212896) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107586579) (lf 8191120057635816423436) (lf 6107586579) (lf 6107586579)) (node (lf 3227913) (lf 8781623065464292442182) (lf 3227913) (lf 3227913))) (node (node (lf 5436219409) (lf 11543461932) (lf 5436219409) (lf 5436219409)) (node (lf 99517816152213) (lf 101165137043478) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826911) (lf 882787994900365334) (lf 1826911) (lf 1826911)) (lf 3244351)) (node (node (lf 1286173) (lf 9150620987438333214772) (lf 1286173) (lf 1286173)) (node (lf 97926090784102505085681668) (lf 134703328591940) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805189808295) (lf 909820588183601184) (lf 135805189808295) (lf 135805189808295)) (lf 3342697)) (node (node (lf 15369281699) (lf 8486529204579442917448) (lf 15369281699) (lf 15369281699)) (node (lf 972888033719779464) (lf 101164197216264) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 974931) (lf 999890383721447462) (lf 974931) (lf 974931)) (lf 954868683179196480)))) (node (node (node (node (lf 548899) (lf 7114276875) (lf 548899) (lf 548899)) (node (lf 11745419427) (lf 123158993305676) (lf 11745419427) (lf 11745419427)) (node (lf 1495239061920104460) (lf 8191327221019652587528) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2040053) (lf 909834889216999492) (lf 2040053) (lf 2040053))) (node (node (lf 81000833945388945089052676) (lf 9150593952646429409308) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819243183) (lf 134699301470216) (lf 12819243183) (lf 12819243183)) (node (lf 1098997070629994644) (lf 828744804740546580) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3195163)) (node (node (lf 3557007381) (lf 1008905279020384308) (lf 3557007381) (lf 3557007381)) (node (lf 11946770586) (lf 134706147213344) (lf 11946770586) (lf 11946770586)) (node (lf 15101313240) (lf 101165136936982) (lf 15101313240) (lf 15101313240)) (lf 3457353)) (node (node (lf 6375596059) (lf 116555346772022) (lf 6375596059) (lf 6375596059)) (node (lf 8412634141899923931268) (lf 7453115184498247565320) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282196226605860028488) (lf 107757508788256) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3252619))) (node (node (node (lf 1597603) (lf 131948912394251) (lf 1597603) (lf 1597603)) (node (lf 96768164659336) (lf 8855464092651374805076) (lf 96768164659336) (lf 96768164659336)) (node (lf 5302214727) (lf 666609716033650700) (lf 5302214727) (lf 5302214727)) (node (lf 1693419988264583256) (lf 7969885257028256448574) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 647179) (lf 8412526040109193527340) (lf 647179) (lf 647179)) (node (lf 12953460911) (lf 1103464381473275916) (lf 12953460911) (lf 12953460911)) (node (lf 8120901705) (lf 738671708118220820) (lf 8120901705) (lf 8120901705)) (lf 3260711)) (node (node (lf 954862087519248516) (lf 8265060178308352278580) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 106115624272048) (lf 1103500667102363686) (lf 106115624272048) (lf 106115624272048)) (node (lf 1035953273856082082) (lf 972859988790345750) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3359063)) (node (node (lf 6510092321) (lf 1117024657037197366) (lf 6510092321) (lf 6510092321)) (node (lf 1035941177416278150) (lf 7231799291609604079624) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030076833839) (lf 122052770775072) (lf 61030076833839) (lf 61030076833839)) (lf 3539325))) (node (node (node (lf 11074117765) (lf 7084360458003596869660) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 136347495776346) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 891789696731185164) (lf 62128917192781) (lf 62128917192781)) (node (lf 3293443) (lf 972885278631592004) (lf 3293443) (lf 3293443))) (node (node (lf 1695919) (lf 109962706092076) (lf 1695919) (lf 1695919)) (node (lf 1482931) (lf 134702523645972) (lf 1482931) (lf 1482931)) (node (lf 136904298930377) (lf 891794097059708948) (lf 136904298930377) (lf 136904298930377)) (lf 3326257)) (node (node (lf 5972959241) (lf 1116991671688183860) (lf 5972959241) (lf 5972959241)) (node (lf 15235342531) (lf 1103503966308384816) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616103) (lf 882790194729222170) (lf 61029942616103) (lf 61029942616103)) (lf 3375461)) (node (node (lf 12013887651) (lf 136352327729216) (lf 12013887651) (lf 12013887651)) (node (lf 57729259970569) (lf 74772159660040) (lf 57729259970569) (lf 57729259970569)) (node (lf 1657386792662138960) (lf 101166210482214) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 1080962875676033076))) (node (node (node (lf 9731907717) (lf 8265042150715703230492) (lf 9731907717) (lf 9731907717)) (node (lf 1062946280693907596) (lf 1117018059967381604) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1744981) (lf 882806691430170636) (lf 1744981) (lf 1744981)) (node (lf 3178765) (lf 999910174259544138) (lf 3178765) (lf 3178765))) (node (node (lf 96766755176584) (lf 9150593961442522431532) (lf 96766755176584) (lf 96766755176584)) (node (lf 1098977826827436180) (lf 134700241387542) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510338079) (lf 82470351667222) (lf 6510338079) (lf 6510338079)) (lf 3408193)) (node (node (lf 18143888187405) (lf 12080463924) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111478853827) (lf 1103512763877933126) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108012517094375590) (lf 999895880608120864) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3457387)) (node (node (lf 11611185285) (lf 8855473093253559795784) (lf 11611185285) (lf 11611185285)) (node (lf 50033081294923) (lf 1071957875511640072) (lf 50033081294923) (lf 50033081294923)) (node (lf 679987) (lf 8781505956480817807402) (lf 679987) (lf 679987)) (lf 954873081225707592)))) (node (node (node (node (lf 1204357) (lf 1138778) (lf 1204357) (lf 1204357)) (node (lf 11879637157) (lf 13691076684) (lf 11879637157) (lf 11879637157)) (node (lf 112713566560397) (lf 5534689831825006821388) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 108863999836230) (lf 2023543) (lf 2023543))) (node (node (lf 95118293049477) (lf 9150611967044938924060) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 1103478674856214536) (lf 16040452267) (lf 16040452267)) (node (lf 5570617367) (lf 675621314945531924) (lf 5570617367) (lf 5570617367)) (lf 3391773)) (node (node (lf 99516339626131) (lf 12080037940) (lf 99516339626131) (lf 99516339626131)) (node (lf 35738356211743) (lf 134702523777060) (lf 35738356211743) (lf 35738356211743)) (node (lf 1859683) (lf 7305793441184017317910) (lf 1859683) (lf 1859683)) (lf 3490125)) (node (node (lf 12819095707) (lf 136347495645238) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 666607513789169672) (lf 1630279) (lf 1630279)) (node (lf 1630363545428901930) (lf 909835981346619424) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3449251))) (node (node (node (lf 1409359877) (lf 868359) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 126458065109076) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 8781316788803793485836) (lf 7449731143) (lf 7449731143)) (node (lf 136905708437688) (lf 8191327250706466537534) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1187975) (lf 900814488306368556) (lf 1187975) (lf 1187975)) (node (lf 16174686381) (lf 1103475376589717516) (lf 16174686381) (lf 16174686381)) (node (lf 66526963769429) (lf 765693305882492948) (lf 66526963769429) (lf 66526963769429)) (lf 3195179)) (node (node (lf 86871553228934) (lf 112162266251316) (lf 86871553228934) (lf 86871553228934)) (node (lf 1597507) (lf 1103478677137915946) (lf 1597507) (lf 1597507)) (node (lf 13134604255219359170596) (lf 972859989864153110) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3359067)) (node (node (lf 2617548835) (lf 112163071557696) (lf 2617548835) (lf 2617548835)) (node (lf 57729259987013) (lf 7969669054559328321544) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507192058031) (lf 765702103586127908) (lf 132507192058031) (lf 132507192058031)) (lf 864785690750451723))) (node (node (node (lf 13221798021) (lf 8486313007608072929308) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510409228) (lf 16643981402) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 101553901350691461298487312) (lf 7453223273088327909388) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3416479) (lf 8191264204709729747014) (lf 3416479) (lf 3416479))) (node (node (lf 2214731789) (lf 954857685043019820) (lf 2214731789) (lf 2214731789)) (node (lf 1466515) (lf 1103500665894404116) (lf 1466515) (lf 1466515)) (node (lf 136354006204616) (lf 81370840432660) (lf 136354006204616) (lf 136354006204616)) (lf 3473717)) (node (node (lf 1261056276323008520) (lf 9150593965840568942644) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 1613893) (lf 134703463465030) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 90165322481696) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506533)) (node (node (lf 29140078338083) (lf 112163608428616) (lf 29140078338083) (lf 29140078338083)) (node (lf 57730333745161) (lf 738665112659066888) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507192107185) (lf 1071957877524906022) (lf 132507192107185) (lf 132507192107185)) (lf 109960223064118))) (node (node (node (lf 1138699) (lf 8412634117704157593628) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 136354743648356) (lf 3288719403) (lf 3288719403)) (node (lf 12544308436063486623764) (lf 7969849200743446724620) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3293453) (lf 118754235842640) (lf 3293453) (lf 3293453))) (node (node (lf 10134659219) (lf 125355869110316) (lf 10134659219) (lf 10134659219)) (node (lf 11437512780695877238806) (lf 134701180551200) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123160269275294) (lf 828753600967917590) (lf 123160269275294) (lf 123160269275294)) (lf 3522881)) (node (node (lf 86322065875085) (lf 12885426230) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182403) (lf 122053643190352) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755045) (lf 107764488110112) (lf 66527500755045) (lf 66527500755045)) (lf 3244399)) (node (node (lf 15369281669) (lf 1117002666804592712) (lf 15369281669) (lf 15369281669)) (node (lf 927853687049044106) (lf 7969876220142187741192) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007219) (lf 909820590197129258) (lf 2007219) (lf 2007219)) (lf 1117002667811340360)))) (node (node (node (node (lf 1204359) (lf 15033171975) (lf 1204359) (lf 1204359)) (node (lf 11879637129) (lf 1008922871206723668) (lf 11879637129) (lf 11879637129)) (node (lf 129756131049612) (lf 6124985642184786214924) (lf 129756131049612) (lf 129756131049612)) (node (lf 974951) (lf 972888582535184458) (lf 974951) (lf 974951))) (node (node (lf 7526974222789667537028) (lf 126454307012636) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 1103490769484300296) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 693635713455046676) (lf 1777753) (lf 1777753)) (lf 3277089)) (node (node (lf 117108525670533) (lf 900818887560986676) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953575583) (lf 1103500666968145956) (lf 12953575583) (lf 12953575583)) (node (lf 6778806307) (lf 882787997316579350) (lf 6778806307) (lf 6778806307)) (lf 3293521)) (node (node (lf 14966841503) (lf 15033172022) (lf 14966841503) (lf 14966841503)) (node (lf 98531217785703672605851654) (lf 666607517010395144) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177901) (lf 1071965570347876384) (lf 16175177901) (lf 16175177901)) (lf 3187075))) (node (node (node (lf 2483134469) (lf 16643981323) (lf 2483134469) (lf 2483134469)) (node (lf 11745468587) (lf 131955623329876) (lf 11745468587) (lf 11745468587)) (node (lf 16040714443) (lf 675616915288408076) (lf 16040714443) (lf 16040714443)) (node (lf 2007277) (lf 891820485338775620) (lf 2007277) (lf 2007277))) (node (node (lf 1302667) (lf 94565113970732) (lf 1302667) (lf 1302667)) (node (lf 16174817457) (lf 134699570298892) (lf 16174817457) (lf 16174817457)) (node (lf 8120901717) (lf 891813891221798932) (lf 8120901717) (lf 8120901717)) (lf 3457325)) (node (node (lf 1543675913) (lf 8486457135990288580660) (lf 1543675913) (lf 1543675913)) (node (lf 5570617411) (lf 134701583761450) (lf 5570617411) (lf 5570617411)) (node (lf 1099008066820260036) (lf 882790193923620890) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3490139)) (node (node (lf 2886000675) (lf 8486511185782886891584) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 693629111553441800) (lf 44535120453641) (lf 44535120453641)) (node (lf 131957436039342) (lf 90166933454884) (lf 131957436039342) (lf 131957436039342)) (lf 1008900883859898412))) (node (node (node (lf 319495) (lf 1026906483658768412) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 126458870415456) (lf 95119232770189) (lf 95119232770189)) (node (lf 696403) (lf 828755799320117260) (lf 696403) (lf 696403)) (node (lf 3547567) (lf 108858631127110) (lf 3547567) (lf 3547567))) (node (node (lf 3288473609) (lf 9150539918246993887276) (lf 3288473609) (lf 3288473609)) (node (lf 11363716796102272647188) (lf 134700240994326) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1558297154224275530) (lf 747680004065984534) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3408183)) (node (node (lf 10404368998033136959498) (lf 8855464075059188760628) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 55530505183301) (lf 134706147819630) (lf 55530505183301) (lf 55530505183301)) (node (lf 127008828350631) (lf 91264834125856) (lf 127008828350631) (lf 127008828350631)) (lf 3424615)) (node (node (lf 10773132750418740527108) (lf 1008916274136957000) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 119310502125705) (lf 855785093397463048) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175186096) (lf 8191246172719034187814) (lf 16175186096) (lf 16175186096)) (lf 126452897726518))) (node (node (node (lf 614411) (lf 8855392004271011168284) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 136354877866086) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530437) (lf 891789699013197836) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244303) (lf 999917871512141912) (lf 3244303) (lf 3244303))) (node (node (lf 10403111059) (lf 11543593004) (lf 10403111059) (lf 10403111059)) (node (lf 16711688377) (lf 134702925594656) (lf 16711688377) (lf 16711688377)) (node (lf 53332690018385) (lf 747680008495218710) (lf 53332690018385) (lf 53332690018385)) (lf 3195205)) (node (node (lf 10537304204) (lf 1117002666804314166) (lf 10537304204) (lf 10537304204)) (node (lf 117111478853765) (lf 1103512765085892696) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500755017) (lf 118759604551712) (lf 66527500755017) (lf 66527500755017)) (lf 3375473)) (node (node (lf 125906229436549) (lf 136352864600136) (lf 125906229436549) (lf 125906229436549)) (node (lf 113263322349706) (lf 7969885227341442498568) (lf 113263322349706) (lf 113263322349706)) (node (lf 1859795) (lf 891809490222497840) (lf 1859795) (lf 1859795)) (lf 13690830859))))) (node (node (node (node (node (lf 548869) (lf 116555346771979) (lf 548869) (lf 548869)) (node (lf 10847144907794593103878) (lf 112157300310092) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388872717) (lf 972852292208951304) (lf 44535388872717) (lf 44535388872717)) (node (lf 958565) (lf 1071953475720249392) (lf 958565) (lf 958565))) (node (node (lf 1155085) (lf 8486511165991677591580) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 1103463281693196296) (lf 7449600047) (lf 7449600047)) (node (lf 1098997070630109332) (lf 1071933684510949388) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3424537)) (node (node (lf 1220629) (lf 918833285130797108) (lf 1220629) (lf 1220629)) (node (lf 12752142506) (lf 134704670638112) (lf 12752142506) (lf 12752142506)) (node (lf 1585320401457315872) (lf 101165136740374) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3227975)) (node (node (lf 6375612447) (lf 116554273030198) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182341) (lf 630578716770140168) (lf 125908377182341) (lf 125908377182341)) (node (lf 13282160193960349040712) (lf 972881979022753824) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3391859))) (node (node (node (lf 1597579) (lf 15301640203) (lf 1597579) (lf 1597579)) (node (lf 12416589961) (lf 9150593983432754987092) (lf 12416589961) (lf 12416589961)) (node (lf 5436465223) (lf 7231790286609372577804) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 1071975470918910040) (lf 2039929) (lf 2039929))) (node (node (lf 385041) (lf 810742494550982700) (lf 385041) (lf 385041)) (node (lf 11216124835161333678096) (lf 134699302060040) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6510288969) (lf 972858889278324756) (lf 6510288969) (lf 6510288969)) (lf 3162407)) (node (node (lf 954862087519248530) (lf 8855337974269622157364) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 175926223028256) (lf 1103489671985922086) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789603) (lf 8781541974282720559126) (lf 15369789603) (lf 15369789603)) (lf 3473749)) (node (node (lf 53330676293661) (lf 15435874358) (lf 53330676293661) (lf 53330676293661)) (node (lf 927851487757353094) (lf 6493929528659879837704) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1957999) (lf 999917870841004064) (lf 1957999) (lf 1957999)) (lf 3441021))) (node (node (node (lf 11074084997) (lf 8412490002516081475612) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 15301640282) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843434569) (lf 693631315408535564) (lf 62127843434569) (lf 62127843434569)) (node (lf 3227907) (lf 999906875724660804) (lf 3227907) (lf 3227907))) (node (node (lf 1695879) (lf 105564659515436) (lf 1695879) (lf 1695879)) (node (lf 3557187619) (lf 1103472078591655956) (lf 3557187619) (lf 3557187619)) (node (lf 123709622493385) (lf 7453367392674450538516) (lf 123709622493385) (lf 123709622493385)) (lf 3244337)) (node (node (lf 2214764553) (lf 1008905279020679220) (lf 2214764553) (lf 2214764553)) (node (lf 15235326147) (lf 1103492971191943216) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 7453250302382673575962) (lf 1892455) (lf 1892455)) (lf 3440993)) (node (node (lf 12013838499) (lf 125357211287616) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874309) (lf 855758700152094728) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856913457) (lf 882806693175001126) (lf 62129856913457) (lf 62129856913457)) (lf 900818890580885556))) (node (node (node (lf 1630343) (lf 8855301932278463594524) (lf 1630343) (lf 1630343)) (node (lf 130303739076749) (lf 8855473108646722584676) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916739) (lf 765688909446594572) (lf 14295916739) (lf 14295916739)) (node (lf 3260681) (lf 999907975907491910) (lf 3260681) (lf 3260681))) (node (node (lf 9731940489) (lf 8412724198492798189612) (lf 9731940489) (lf 9731940489)) (node (lf 101716973625493) (lf 134702523662358) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510338139) (lf 82468741054486) (lf 6510338139) (lf 6510338139)) (lf 3277119)) (node (node (lf 18143888236565) (lf 126455917625396) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681079912863791333380) (lf 134703462613062) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108016365720846534) (lf 101166881308704) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3359083)) (node (node (lf 125905692565667) (lf 8855464086054305038408) (lf 125905692565667) (lf 125905692565667)) (node (lf 118760746303624) (lf 972878683709308936) (lf 118760746303624) (lf 118760746303624)) (node (lf 974899) (lf 8781650069469870669862) (lf 974899) (lf 974899)) (lf 1026926274868150283)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131948912263179) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 9150611993433217990732) (lf 15503515811) (lf 15503515811)) (node (lf 1495237412451287052) (lf 972852293282758664) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007269) (lf 107764488208452) (lf 2007269) (lf 2007269))) (node (node (lf 81000834017446539126980612) (lf 123155772080156) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 1103472077786349576) (lf 16040468655) (lf 16040468655)) (node (lf 6376071239) (lf 7305586274501646270484) (lf 6376071239) (lf 6376071239)) (lf 3244315)) (node (node (lf 5704491029) (lf 98963160481844) (lf 5704491029) (lf 5704491029)) (node (lf 104465551409306) (lf 1103473179177041956) (lf 104465551409306) (lf 104465551409306)) (node (lf 1843422) (lf 1071957876451164182) (lf 1843422) (lf 1843422)) (lf 3195211)) (node (node (lf 6375596055) (lf 1080980466318344246) (lf 6375596055) (lf 6375596055)) (node (lf 8412670170696942895236) (lf 630578719991365640) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030076604459) (lf 972885277557686304) (lf 61030076604459) (lf 61030076604459)) (lf 3375481))) (node (node (node (lf 7158066364012550996100) (lf 136348502524010) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101166211170440) (lf 9150611997831264501844) (lf 101166211170440) (lf 101166211170440)) (node (lf 6375989323) (lf 7969660049559096819724) (lf 6375989323) (lf 6375989323)) (node (lf 1693419988130267224) (lf 7969903271426765963326) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 647215) (lf 8855247897879028072492) (lf 647215) (lf 647215)) (node (lf 16174686383) (lf 76973665943564) (lf 16174686383) (lf 16174686383)) (node (lf 729161) (lf 828753600833699860) (lf 729161) (lf 729161)) (lf 3309863)) (node (node (lf 450583) (lf 918833287144243252) (lf 450583) (lf 450583)) (node (lf 12953567416) (lf 1103503965637296166) (lf 12953567416) (lf 12953567416)) (node (lf 1876069) (lf 999881586957221910) (lf 1876069) (lf 1876069)) (lf 3408215)) (node (node (lf 53330676293649) (lf 16107044918) (lf 53330676293649) (lf 53330676293649)) (node (lf 1035941177349128326) (lf 7305586267904576503816) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13503521126143398363182) (lf 130849266532384) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 3383707))) (node (node (node (lf 13221601413) (lf 7527082315773431414812) (lf 13221601413) (lf 13221601413)) (node (lf 1351106279510458404) (lf 868442) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62128917192777) (lf 909804095509102604) (lf 62128917192777) (lf 62128917192777)) (node (lf 3318163) (lf 999906876395864132) (lf 3318163) (lf 3318163))) (node (node (lf 7600842271574581133446) (lf 8265060173910305767468) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12148170915) (lf 1103489670777962516) (lf 12148170915) (lf 12148170915)) (node (lf 1117015867454554312) (lf 909808493958610964) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3375413)) (node (node (lf 1261056276323024916) (lf 12080332852) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 14161633475) (lf 134701986414640) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 882790196339834906) (lf 57731273252903) (lf 57731273252903)) (lf 3391845)) (node (node (lf 15235113123) (lf 918844281186779208) (lf 15235113123) (lf 15235113123)) (node (lf 57730333810761) (lf 972852292208558088) (lf 57730333810761) (lf 57730333810761)) (node (lf 1657386792662138928) (lf 972878685722574886) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 12080701492))) (node (node (node (lf 13490004101) (lf 8486403079600620503068) (lf 13490004101) (lf 13490004101)) (node (lf 1062944631225090188) (lf 15301689444) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 46734814781461) (lf 909828289194442764) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195149) (lf 111057654382666) (lf 3195149) (lf 3195149))) (node (node (lf 1204243) (lf 123156845821996) (lf 1204243) (lf 1204243)) (node (lf 1098979476296204436) (lf 1103500666028621846) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15034212558) (lf 1071939182068498454) (lf 15034212558) (lf 15034212558)) (lf 3440961)) (node (node (lf 1279039888305635348) (lf 9150666023434607001652) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125907571876035) (lf 134703731048522) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365720617126) (lf 96764002959392) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3506539)) (node (node (lf 15369347237) (lf 9150620998433449492552) (lf 15369347237) (lf 15369347237)) (node (lf 58829979623499) (lf 7305793433487435923464) (lf 58829979623499) (lf 58829979623499)) (node (lf 13651122103079349665842) (lf 7453367404769078444074) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1008916276754251848)))) (node (node (node (node (lf 1335429) (lf 1026943867054456843) (lf 1335429) (lf 1335429)) (node (lf 12416508069) (lf 9150666036628746534988) (lf 12416508069) (lf 12416508069)) (node (lf 130305886822541) (lf 5682263784414951669772) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147495) (lf 999907981276201030) (lf 8121147495) (lf 8121147495))) (node (node (lf 112710479093893) (lf 125354795368476) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226791) (lf 134702523547656) (lf 12819226791) (lf 12819226791)) (node (lf 6375923735) (lf 7231817312605183361044) (lf 6375923735) (lf 6375923735)) (lf 3490077)) (node (node (lf 117108525670547) (lf 105565196386356) (lf 117108525670547) (lf 117108525670547)) (node (lf 11732417495893667069982) (lf 1103489671851704356) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6913040483) (lf 7453367393773962166294) (lf 6913040483) (lf 6913040483)) (lf 3178833)) (node (node (lf 14966579355) (lf 737334) (lf 14966579355) (lf 14966579355)) (node (lf 4899528771) (lf 828743704423596040) (lf 4899528771) (lf 4899528771)) (node (lf 1630361895557480490) (lf 108857020432416) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3473785))) (node (node (node (lf 2483101701) (lf 1106026) (lf 2483101701) (lf 2483101701)) (node (lf 10994466657705893576714) (lf 1080980466318524500) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449862223) (lf 7231799293808627335180) (lf 7449862223) (lf 7449862223)) (node (lf 1121531563521802424) (lf 972881980096708670) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1302673) (lf 918828887084285996) (lf 1302673) (lf 1302673)) (node (lf 132504104607917) (lf 1103478675124649996) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510288981) (lf 828759098391920660) (lf 6510288981) (lf 6510288981)) (lf 3244331)) (node (node (lf 10134634630) (lf 954862083089530932) (lf 10134634630) (lf 10134634630)) (node (lf 4765294659) (lf 1103489672254357546) (lf 4765294659) (lf 4765294659)) (node (lf 13134604253569890156580) (lf 8781623039076013375510) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3391835)) (node (node (lf 2885984291) (lf 116561118134336) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 8191029983444245594120) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957436235982) (lf 792723701350400036) (lf 131957436235982) (lf 131957436235982)) (lf 94564040146955))) (node (node (node (lf 7231862348606289805445) (lf 8855247889082935050268) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390292645) (lf 1026943867457142880) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901350691461298454544) (lf 738667311682322444) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3449251) (lf 8781560015069509140550) (lf 3449251) (lf 3449251))) (node (node (lf 3288473613) (lf 8265096202707324796972) (lf 3288473613) (lf 3288473613)) (node (lf 1482805) (lf 134700107366420) (lf 1482805) (lf 1482805)) (node (lf 136354476007624) (lf 1071938082557263892) (lf 136354476007624) (lf 136354476007624)) (lf 3506485)) (node (node (lf 1269787) (lf 123157382692916) (lf 1269787) (lf 1269787)) (node (lf 55530236715075) (lf 16443179088) (lf 55530236715075) (lf 55530236715075)) (node (lf 108203214782563847118798886) (lf 90166933094432) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539301)) (node (node (lf 29140078338053) (lf 954873078205808712) (lf 29140078338053) (lf 29140078338053)) (node (lf 99135754527527676485877828) (lf 828753600028393480) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16175186156) (lf 7969849215037097885734) (lf 16175186156) (lf 16175186156)) (lf 116557292929078))) (node (node (node (lf 106507) (lf 8855355975473992138780) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 15435907174) (lf 3288719399) (lf 3288719399)) (node (lf 102762974708232082422267924) (lf 7453367388276404027404) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3326221) (lf 1071975465952673872) (lf 3326221) (lf 3326221))) (node (node (lf 10403094675) (lf 9150620983040286703660) (lf 10403094675) (lf 10403094675)) (node (lf 12953526453) (lf 134701314785312) (lf 12953526453) (lf 12953526453)) (node (lf 123160269275294) (lf 7305658333195195957270) (lf 123160269275294) (lf 123160269275294)) (lf 3547567)) (node (node (lf 10537353364) (lf 954873077803057206) (lf 10537353364) (lf 10537353364)) (node (lf 117111747322053) (lf 16442523728) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273498697) (lf 108863999754272) (lf 57731273498697) (lf 57731273498697)) (lf 3285391)) (node (node (lf 99517413499013) (lf 13422641224) (lf 99517413499013) (lf 99517413499013)) (node (lf 927853687049044106) (lf 8191237149027105013768) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023651) (lf 999892582744703018) (lf 2023651) (lf 2023651)) (lf 13422878792)))) (node (node (node (node (lf 1335431) (lf 15033491552) (lf 1335431) (lf 1335431)) (node (lf 12416508041) (lf 116555346821204) (lf 12416508041) (lf 12416508041)) (node (lf 1062962225558880396) (lf 6272559594774731063308) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986798647) (lf 118759604551760) (lf 7986798647) (lf 7986798647))) (node (node (lf 7527046280383705464964) (lf 10469851164) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446957) (lf 1103492968507588616) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510288981) (lf 101165002129428) (lf 6510288981) (lf 6510288981)) (lf 3178789)) (node (node (lf 117110136348821) (lf 8265042163909842763828) (lf 117110136348821) (lf 117110136348821)) (node (lf 105565935485086) (lf 134701181108260) (lf 105565935485086) (lf 105565935485086)) (node (lf 7181492323) (lf 891795194960723990) (lf 7181492323) (lf 7181492323)) (lf 3342673)) (node (node (lf 4362346527) (lf 1035953265466703926) (lf 4362346527) (lf 4362346527)) (node (lf 113812943986883) (lf 7969660047360073564168) (lf 113812943986883) (lf 113812943986883)) (node (lf 15906676941) (lf 111057654333472) (lf 15906676941) (lf 15906676941)) (lf 3219847))) (node (node (node (lf 4630618117) (lf 16644137080) (lf 4630618117) (lf 4630618117)) (node (lf 11611234467) (lf 136353669906516) (lf 11611234467) (lf 11611234467)) (node (lf 14966972615) (lf 675616916899020812) (lf 14966972615) (lf 14966972615)) (node (lf 1999084) (lf 909834882237677636) (lf 1999084) (lf 1999084))) (node (node (lf 1433739) (lf 1080958476085542956) (lf 1433739) (lf 1433739)) (node (lf 16174686353) (lf 1103500665357533196) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769417) (lf 101165002522644) (lf 66526963769417) (lf 66526963769417)) (lf 3506477)) (node (node (lf 5972877333) (lf 954862084163272756) (lf 5972877333) (lf 5972877333)) (node (lf 97322144410151951708749891) (lf 134702523875376) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1099008066820260004) (lf 891797393312579610) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3539291)) (node (node (lf 3422871587) (lf 1008911876761583680) (lf 3422871587) (lf 3422871587)) (node (lf 57730333745223) (lf 7231817306008113594376) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080995317645164718) (lf 1071946878650482724) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1026915279751708683))) (node (node (node (lf 581639) (lf 1080949679992520732) (lf 581639) (lf 581639)) (node (lf 130303739125925) (lf 15033253984) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107603027) (lf 7305676342096147333132) (lf 6107603027) (lf 6107603027)) (node (lf 3383707) (lf 1071965570347958342) (lf 3383707) (lf 3383707))) (node (node (lf 5435957257) (lf 116559775957036) (lf 5435957257) (lf 5435957257)) (node (lf 1387172460461588500) (lf 1103472078725873686) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1558297154224275482) (lf 792716001010778134) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3424567)) (node (node (lf 10671595675) (lf 9150611980239078457396) (lf 10671595675) (lf 10671595675)) (node (lf 55531042054213) (lf 1103490773510832196) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726941383) (lf 999890383049900064) (lf 135805726941383) (lf 135805726941383)) (lf 3178857)) (node (node (lf 10773348923200854310916) (lf 13422510152) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119310502109321) (lf 882806691161735176) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175169712) (lf 909818391173873702) (lf 16175169712) (lf 16175169712)) (lf 136348502523958))) (node (node (node (lf 1155211) (lf 9150539909450900865052) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 16107044970) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530389) (lf 909804095912099852) (lf 119311307530389) (lf 119311307530389)) (node (lf 3260687) (lf 1071975465952804952) (lf 3260687) (lf 3260687))) (node (node (lf 12013723795) (lf 9150666019036560490540) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261812) (lf 134703328296992) (lf 136352328261812) (lf 136352328261812)) (node (lf 53332690018337) (lf 828759098526138390) (lf 53332690018337) (lf 53332690018337)) (lf 3227973)) (node (node (lf 1302559) (lf 13422362678) (lf 1302559) (lf 1302559)) (node (lf 125907571875973) (lf 130849736343656) (lf 125907571875973) (lf 125907571875973)) (node (lf 66528037642341) (lf 122058139484192) (lf 66528037642341) (lf 66528037642341)) (lf 3408241)) (node (node (lf 8412526040113556504708) (lf 954875277229064268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679437) (lf 8191246156226359771144) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 972874282441506864) (lf 1859763) (lf 1859763)) (lf 1008922871206674439))))))
set_option maxRecDepth 524288 in
private def p24872 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c4e3c187128e1b1e0c38647538f061d4a328c7af0ca10cfe3d7833e8ecf1ebc3b347598f5e1d62375c6eb0ef51d9637587648e3f1bac38f47018dd61c023a0c7410ef11d8e3a087628d3b1ddc34e46458f3e191237ec79f0df91a863cf86a08c771eb431d47858f5618ea37cc7a90c7517be3c585ee8ca31e142f7433f8df20cfa007c651001d1936326800e8c97192c00746478c8e003a322c645001d1906320800e9ed7188c319429181060a4231bc60d0c6d028e03f80a2813f01fc04f453f8c1e14fa176c61305d90fde04283f687f702141fd421380ca084a121c0830485121e30884868753019c1d4407380c201ca04ec07f0139026e03f809a814301fc050413580c604d229ec60f0a79151630785448a83183c2a045438c1e150a246c611091912263088488890b1844242448b8c22122a175c61305d50bbe30982ee85d3184c1744e9181023a420b1c08102c50eae03383aa875b019c1d64f698c463b6a75fc6131d7d3ae61a48eb89d0f01947434f678b3e18fa783c0631e0d3d9607a813780c604da35ec7830d791ad62d1826a840f017435b82070d690a8e13c80e106460a8a7b1c5a308313d867518e84875f019c1d746e98e821ba2355c07701ae093401e808a840f1e343cf86a30d561b140ef82070ae60a927afc02b07213c26016839084773c2411d4f5d8a8e03242dc4f5b852a17027acc53114cd19fe02e8206816319fc0584f5780ba0bc47874f55855a033a7a9c2af019d3d462e484529e9f17142d74f4d8e061982787cf0f01611c3e3cf870e9e97020c14480ce87f302141fc467980b202c433c879d0cc201ac0028efe85730ae406743fd810a0ff27a4c0650516033a7a3c44309f13d163108ea09e87199435b4f3f884a016419d8f3e9e83016479fc3bd07393cf638b84529e7703a42ef46838d0602c279cc0b10cf21e74330806a9e6f14047954649878601643244f358cf202c277fceff040d1e1e3d287870bdd3cce33286c69e630c8c1534f2f8a02115a787cf0f04151b9e3bb86e69e5b018c0cd81348dff1e3437f413381ea04ca33dc67b01613c2e0588f0b02b13ab60588ead08a13cae05884571d5b3ab433c4f2986de3aa2793c46109ce137a11bc07b046d1ae638f86eb0ced19d635c87410ce93c963c986ee8c9f193c38f4f238c561e8e31d87910f4a1e8a316c60508be12f4316465b8cb61ca239bc7a50e6d1e4e3ca87928d031a0405847238f4a1c8a16cc60b05b13a2e745863a9e43117c75046a781ce1a9a099c063033204ca784c0b11e121ad2359c79d0d653c6e3c686aa8ccb1e343324f138d6a3c4c152466f8f3e19ba77ecefd05493a862f7863b1d421e12788cebd0a693c3e78886aa8e17017478d47078162023433c879d0cd91abe06b824d05491a9e03f80430135194e385864f8162194c34146438d4e1abc321864f0cc21c24787467d8cfa02c2324c0b10cf219f432186490cc21c1c787cf0f00d53c7e3c687069e3b1abc3a087089e3706f41034f19833204e603181389e2f022c1518f158cde3c4e3cf86c49e231e3433e46cb8c9e1b2a787c00707391a463bb86909e0b3c143534f0d8f3a1a9a346c79f0d191c0e3ce87029e171a34784c79f0cf53c1e07a81329e0b1e743304eb7810a3ada781c64f0d5d3c0628c85910cbf197c3b347698f4a1da277fc6af0162193c3404efd81621b0c3ce86788f03173c32cc6590f013bee0f98bfc9df310fc28546e18c220ddc242465d8cba1b8277bcef10a09349e6938cf70a9a349231ac60d05fa18d2319c60d099618ca316c4750e5218b432dc65b0f313bd60d285069d4f1e4432ac6550f463a9a368c7a50da13bce14e83248cbf197c3d0c7a10c753bc677287449ddf183431a4ee99dd2141a776c7490cb61bcc1934eeb835a0c9a36dc7af0db51c9630486578e4a195c3d3c7a70c753ba639187a50e893aee16d86d38c763aec3694ee7864e1bb4772c6550f4618ea771c6050c593b8609782f28f131e242f74edf8f2a1c92344c65b0d113b7639087358f5e1cd276dc60d0c653b66390872d8f5e1cb276bc30906160b4c1214ed58f2a1b4a769c621095604bc24c4ed18be618fa0d4c2a103520ca2148c29104853b3e2cf838108313b3630484a108ba11ca765c01500560e2a0e3c1c7038a0c32764c309061a020c0e2829304850fd61a483f49d8f021421c834907f92ff630982f705d10efe1df8c0707762ff21dfcec118160efc5fd4ec5800a000413b82071d870a94353879d0d853b061e783b918010e9e03383a69d7f0b341744ebd8c761d4475dc7950f4d07260e381c90c053ae60338439074d3ade21d83fc9d6b019c3198623075d3ace22180ce9d6303ec23546378c4618da31cc4cd0c713abe30686389d5b1e7438b44f3851e16fa1fac08508720fd2277c4f3019613ba755c63b064a1e8c3d286ec9d5307f40f4802e9d171e9c32b86d30f4619543c88e8a8987186c261862c9d4f181431d4ea587de1374751c63b0e6a3a863d787a09d3f181431585351d3b1e443a7c7a50e9d3a6e31d86bd0f061ea274cc5a30c7d3a5e1f784e29d2b03ec08281769d27181430c84b10c593a4608281629d1f181430d862c9d1b119c234802e9d1718b42f382d89d130a7c2e94e8783960a441094e8589ce118426e4e83853e093a314c6050c51282e225844f1415) (q (ReplayFast.packedGroup 6 0x168c04c826c86df0dbc1bf802e9ebf00547af50b1809e028a7fbc5190a6a09be7fb875680ff01fc04185a103f209ba857c7210e5a1262856c4e7214942ae30f851f1d4142a60838474986f42a461e8401186d42a620184051a31429e3118eeea14b04bc68550a39de2141a850c657202917be2f7909f8e5211ca84ec5990c7d426e1f78e84a13318147dc509789523a3a84ac60521271e8439a8f26a12312d4847c605211b3b943c8908b8c323b8a827cee3209e1e423cdc2db0db21e6c7715089898e1212843c535210b1d4c36a5083858a043416d5081858a0b6a83fc07f010205ea83ed06f05b541ee2d787410d0141e6042807f083941de28c85349fb7181425a87850f4e1ca47ed44c38f46130a83ac3ef09b941ce25b907188be11d2837c10702f53b863108ee0a0db11742528474a0d70fbc2cb506988ea419e16d86d90e55419603f808102f1418e2308e968f031e0437c50618df21d4c2994fa7885a3e9a82fc65f0b253a8e75184dea0bb088c199505b8c2618fa82cc7991d1d415e25a9032a0ab196437c50538cae11ca7e2c6051f894146027809ea09f182c77241cd839a073c301504d8c06073c186504b9d0a12a4824c4e7208f1cdc3a28506a08b01740da8640a08701f4217874a9c970a0c0c8867c9b1f363c27e85031b21363e72585011b1d41060748259013d104e209863ea07f11041d6503d808e01ca4f6c5830afe27b24f3c5790afa15d44f3503b88be137a81cc5190a6d40de2018401184d40d630290338f463a3a818c29f1d553c967928e8ea05f3b7c3b54237848e08da816c5c91e1f163c787502b89b60fca814c3d10792346a813c051025119ce34886730119408e01e9022847309d40db82470471409621a854b0739408e201824d011e408678a82a4a03f172415340fd832603f409a50038872400a80ec311046a0c1a80dc26501d2027a377ced50ddd406604c817ca02f145c29a501588ba127c23a501385620cca808c2fb05d5403e17e8eae825b07ac1744127825a0054093500d8d2a1d12805c485201317f429e50078e6e1d140d68506a00b0a4c18f500386920ea2800c65708e93ffe29987510ed53ff630486571d993fee32b847a8727182c37c4389871200641c94ff9858a3fde36c82d89feb0b341864ff383f20bb22cac7a10ece16527f8c1f305dd3fbe37c8fed8eda165a7f5c3810a853fa62518fe308e93f9e3a285049fcb149c0174fe38e521e647714fe18e723b7c23a4fdf857a0cca7eec7911dc53f6e3c984750bca3b8a7ecc1ad0a113f5e08e848a9fab149c292802e85731e9420642ab85560ae2205c35b08161c4476f8ecc9e4b3c941934fd3823e0bb27e8c7931d253f3e36082529f9b07cc1744fcb86f612127e4c60f0c7d3f1e34c863a9f8b1e8c3144fc38e261cea7e0c2951f7f07141214fb780fa01dc7db4fbd80fa01ec7d94fbb8952181430a8fb98f463b8a7dbc44d081905c60d381709f6b1e4c7714fb38a32165a7d8c45f09c53ebe02e87091e3e3c0c33e80090cfd3eb603e84310e953eae1a083d9074d3ea6027809c9f4f0cec1e18fa5873a3d340354fa380720374374c3cd00d50c5e13c83230d021ba418b4fa181ae101401f808e9f3f320c2a98c7a9f3b02ec05c85bc9e1f091c0db8f0e9f3717c431f4e6d806e01aa729ce6d085210cc7294e6d9cda109c72a455f8ab2157c3014f998c2218fa7cbc28d05813c2e1a6834b0c0509fe03d827f1e1508ee03d827f04753e561bb84189f273c1433f4f9187ba01ca7c7c4290e953e3628b85369f17166c31f4f89863a033a759c19d1d653e1e092812d01f20ba27c2c67f001a0e727c1c43f075d3ace14d8eb29f0310fc1d64f7f86823df621f83a68ceb00cc06986749ef7101c0464f79828e35927bbc341074d3dd6016838c9ee7183431f4ec384ee15342e38ec30cfd3cf63a58f3c9ee30a6c2df4f6f805207fa7b6c6d305b13d0e1a083ae9e83151c1d741c9839207fa79ac44106820ea2798c6130c1a0bfa797c6510d9d3c762988c809e2f153c789c33707393c3e13a8f1304713bfe14d831e9da33af429b4ec186f2167c768853c9d6b0d041c747af9dca1b7233ac08b0cea08e23d6c1650d4d1eae7a1806a868f0d1c1a286028f5306343a5426784ce18fa3cec0d7007a09343ce47a58e2a1e123cfcf1d07391e7603b8f168f2b017477f478d80ba3c3a321c05f0c851e2e2148f2e8f1309e479847838c1a3ad23bdc4271e811de61e88ec08c73183431c406b80b201aa29bc6070a6d056603c8158840b0174102408f80ee023a11cc07b0471056e03c815a82bb01e40ae439d80be0e72045c0770115082602e82088417017410543f380fa0fca046c0770119024603b80908eef113420442dd8c160b7216dc60b05b50b7e30582de88ef182423b447b8c1211ea23cc60908f111d630484748c571814315462f8c0a18ba239c60908e514e630385388a67181c29945358c0e14d23b9c7950f111d763ca875c8e631e5439846df8f2a1b7a343c7950d0d1d463ca87508d2b1e9434a46478f1a191a3b0c78d0ec11a8e3c686a28e971e7479a46418f3a190237bc79d0ee51bd637b86f48db31bdc36c46c18dee1b0234cc6f70d311a2e37b868a8e931d2c3a4473d8e961cf2399c74b0e651ca63a587288e2b1d2c38a46978e961a5a3b6c7830ed9) (ReplayFast.packedGroup 6 0x142a128c7f904a20ae47de87c50b42209a15cc60b0cbd0946305807d00f6165403e807700f63a6c12885c905711fe63fc859f0ff9447674d82508ff31fe441351179f7a07647e787708ff3182c88e91170b461fe288ec07b00ee0764129911b8d82182c31d51178c16445a88cc11120d9445e88a87c08ff31fe488ac65f1f79444e3118634a223132c242910f8bf23b6a886c5ff0ad9442e1668308a21310f414a85ba8c873e94321510786c240e2534c5810af616145344e3d877a385a4f7c9f10b5227da1dfc7d3077d1de63e98c0b0ef2303a3e9ce3d0fa5279e2b985810afe27ba4f2c9e913ce2792882c1b505060812881c603068e4406295802ea1ff12d47e243f3867210041f9429183960a4287ec041078e14c41b350fb887613d22dcc1c3042516de2db80cd0b713cae13c80e50b963caa869c04f0135289e25284ab0962289a712c2c51d41347e2a990d28383018c03081c11a3e38945d94d1f9a3e070403183bd078634c26bbc45f08e507066bb81c121f604f40308bcca1f704ec0e04d77838204ec68f83bd1aed43e6778850898b701dc03e8c5a8de70ca428487490de542be336808c9a3f0704857813d00ce018c68f50f7853e0ca270bce1707920f3472e50f5879a2d7a68fcd1f07a63492879c16d01aa0232878c5f9090d43ae2fe848aa1cf402424550af8382018403380631ecf2ebc09d8bca97f70f1c5fd4d75877635d271dc24d011d385e70b8e3a9dd3166485e47978f2e18ba68cc3bb1741193e3278454970b125c69a41c1970a34640e08e3c9cb306f43ca4539a10a14e271ec3c107860ef473a4d19838234645c24d2f8a9a4352385c27d0e15346603387d2970b07040338061077e30040338061077e303c0338061077e0ee460548018b3a18fa0e0c1c110022e1468c83b11c7a0ecc0308e5917f2120c6974e5980c22a9c31f4e3d838220045c28d1900c2302a5c7cc03080a2e3a68cc3b100c2008400883bb076a34645f94b85900207041d8806700c200840088bfb170a0f1c68c8bee970b20040308067180120065c283b70792019c03188011a3d2e165c281c09c2f0f4c71e4d2f804200441c7859f07153466241838f0716167c6974b85876200840088b8509060e3c1c58d158c1e3d9a5c2c06700c634641de8b851a29346668c81411b192f462f382da8fa71f4c1e883d31cc51f4e72c83d51cb90706033806103822e6c66583d3199907060e083bd17a1070603087d2837f07040df86508fa71f4c5ce4d75876a2fca69fc5230a7d34be00e801120b604a2621c3b71c912f461e18cd48adf15bc2fb856a977b340c0a08d74970f2e1c69f816b18992e1e0b6816718852e160a08d8a8fdf168c04c84208fcb06d486c47e38f221b4416c47db8fb62e545c1816917251f6e3ed8b8702d62ef23edc16d02ce2e123ebc1d90a711f4e033806117420eec5cd46158fde34bc30a812f0fa6132c3ea47d38c2a04bc5e8813d02821fbc24e806700c213441f183550fb61f5c22e8ee908ed18565e88d2f0c2a1fbc24e806700c21f4c70b87e3028e132c1f187e506aa188422e90af08ed385e06380c300c6385a7d2c00d000a3e923e9c0c30c2a031c03187d31c2f13dc6754bd197a2018c03080c3018e13dc5db4bd1825e030c06380611c2e13dc5e84e178c2a1f4a697c6151a5e385c6bb8e25025e1f4a712c06700c601845dc83bb175d385e033806307a60ef469281411b3535de033806117a60eec5e54be7858a42aa5ecc5990a79201628b85328fbb018c03090e68c2b1fbc033806117ce132c1f1835505fa1fbc24e8eef0c2a188c8758e1717b238943ee880508ba04bc6bb4be797ce0bf4697806121d6385c1de83bb18212f9e3ea812f17cd39862d0863e97cf018c17e90eb1a151fbe3f78d2f17ce43ac0338061181a0ef47304be7a1da1fbc0318be705fa1f8c3ea812f19d143be22e84728fdf1fbc876c06700c20f9a799cf3305491fbe25584af0fdd43ae06380c309ed38a6033806300c230345db849317fd38962a78e2897cf031c061806317ce38940a284f71a15389606380c309ee38925f3c0c70186018427b8be897532f9c0a18ba8a1cf32348738b9700c60184874c13b1751439e0318c8d00c22f12646d0e70282051c64650e7993e04f46704de7976604ec5ce4d7f828235fa697c0c3018e13dc0318d2f025e1f825ecc06500c601845ec8cfb0282357a6eed0e71bca37742a58de6a1cf439c733854d1cd1439e2a785531d01385e0338e168fa71f6c0d687d2a1cb1b4416d50dfa1be3b4a3f1c7ef035a1f8a76cc141028e3242400c1411b2d1f9640081ad0fc935de24c8ed908e53416033806300c234145f081411aed438e033806521c3148c2b650df8e5a1d0a86ec45d21b63b6476950db8222405286cc2770f29190e321867ea1af17f430081d0a1ab06d4869c2850cfd434602180e700e5433e1a183f6a19b136c0ae50cb850e0c62864c05b031e1a02863c28b04b2072c12148798eda1cea429c853021a044443c485390a6043c49d50c58c2e18a2861c4cb0dc141a628c85328bcb17942f39068a1830d742c1853288df17a42378536a17f05e40bb804b013d42f6291853ca17715dc28b853308121c543aa50b9811242de37c871308213ffe28c8fff0b211e96168811905d91dde3d28776a16b16a428f8590a167))) (q (ReplayFast.packedGroup 6 0x203e3688723101d2e2627390a2913f0d0c29e48979ee608d41f5889f189e182c413860b112e182c5c44c4f93da313a44fc96d113e28e244bc80d112d37d621e85bc9be7148c6b24df1834e05ca6f7cfc702e536ce28b857320c1363e39a8e849b1b293c51c89ab09ce43726bac4d11d5d359631185669987330c2e48cbe9a8f04bc6874c45988a28a23bcc43d056a17721dfc3bf0ef132ce22f8fb11dba11ca622ca4314ca31144474ca9929e216c63b8972913f293c22f889e9907420437783289903313c4b64c4588be311263fc0e51e7931ee22e8c4498ef069c82545db887a176a639cfe308f531a62bf8e9e98cb12a48464c6387321552627c80d12c1227e44f8113189d318630487850e52446262fca7f089e27da62ec4cd0a1531160898c4498b7044c7ed4c55838a14fa251c4a32119313e5408c458c323fa25edc60b022640025c4c1130c763fbc36c85eb05b527b63028609128520c61c28420905b074c16f416f9f8e05ba3e3c1c10f8d20ae36982de904f203451847b383821eca3f6c1c10fd905be0d3816e900f201c2b74825834e1424806816e90470acc1384819927624fc40bc6071019203e23a85ed05b5203628c8fee900f0a542de47d1893a1f4427e85031b1e11c465447d18fa2391c27f8d8c8ff33b943c887f39d1e24523f8c4b3096a24a23e8c47119a613fc65247c5834e43e213fc18b04fd08ee0c5823a8f870d7485d47c181ca407a3ddc05d1c951ede01e8e3a8f6b0f0c6ba478b831a43323c4c57513d91ab606c8f7a8b2b166c2ef456b81c61e2a206c0e10f110fce21283f28817065c87d425f807643ca128c573202d02ae0ce8efe81530bdc7f840a5859a0c1a03ac59d0b3601d405d840c80eb166c1fc404d9d36094a023c04d03fd000e12887d10ff20ffc30580750816165400180470f8201dc03d807d18c21fe42d0825f104a31547de876f0e2a3c7420740478b2a01dc03e800300f631843e8859d0b32011c0668243038a315441381d90f89011e2ca8003008e01dc2ca807b00fa000c630859d0b3201e462287d10172090c0e2830318aa0afc3da404780ee01f463f804718f6167403d8c610fa2029462a81c504860a5414485dc814b019c03b807b00fa31842ce829118b601e462280a90ad6320c64085dd0a9a3d2c86a8193032a1ab461d8c730dce0bc4865404780ee01ec03e8c610b3a0a4462d85990fa2029400580ad015202ac1ca87b718aa071412181ff052a011c7cf8b8d1f5e1dea3dbc39518b601f403b856b1f3e15bc415456b8b32167403c807700fa311403d8c610baa31a2001c7d104a201d420587f907fe182c2b580030f810ae61a1848a80070ae42ca807700f6318c3e8825100ea31943fc83ff07f210f421c8c5f00062e2462e86bb844e1772001c0a500060ef403580a500ee01ec335871f0f16312215cc7d104a201d42b5829108161fe41ff86bb019a0a541fb834905711aee14887f907fe090c01683f7087a10e415cc07d00f615bc41582b90a3e165a32fc5530c8516563e8825100ea102c3fc83ff0c16165432f87c10d76143c074840b0cbe01f403b807b0b321edc6f98df11aca14043dd9117102d1ede05c82910486071462746bf8bd2138a35dc40b0cbe1fe41ff809f0096010c03e807b0d762f6c7bc8cb28d770ffc04f80170522090c14483ff013e010c026822c8cbf1fe431e807d00ee01ec2d0859d04ce09844128db31f7a1dbc38a840f0a6237d22cac7d104a201d43fc83ff0b2a02ec1fc45958ff20ffc2b5840d881a027a2b5c40b0c161eda205c7f900fa01dc03d882d0816166441181d904a61aec35f87350e2a103c1b0835d100e1fcc32f88311031103600c83fa80eb09443e8807900fa01dc03d84e500ea20b420585991046076412986bb0e6a138440640758fa20944272860b00ee01ec3e1880f0ad601d40e9863b1f9e103203ac07900fa01ec6a3819700ee31842cc860b0ff21edc1ff80751b661654074901b1bea37c48288011008637bc5ed83c90a621fc41f182af087e033a2cac07b00fa182c2ee85a70b2915ae40787d104a21f0c30587b7052215ac05c8243038a0afc627c59900f201f403b8c4f188a3154634c3030f69313e073822c8ad71f4430582510f6e0a4440787c30b320024055807d00ee3edc62d856b18d2313c0e281ff048632040238055052a2e3463b8c831f4615347c9456b80f201dc03e8c45032e0a4462d85d50512320464182430a9a007c0e7882b1e9610fc2b54c4f80ee01f403c8c45032e01d411680610bba1f9e2218295019d1ed603e807718e631a4627833106461f9c3da4fb785221fe41ff809f002e010c0268243051208b2407c7d10ff20ffc21d83f88f87182c3fc87b707fe1f063e185a50df201f403b807b0d7a1c4c3b68253081e165c0e983550a2a15023dfc43f1f551ede2d0859d222a2092206c07900fa10343e185990f7e3ef43b7873d09c21eda206c07900fa16842ce88251f7a1dbc39e84e1101d102e416859d0f8109463e8840d04a21fe47db88190816144a3f3c1d90fcd20c603e8e85101910363898392881709443fc840d100e102c3f984cd1062196e88c865b1d25102e03e80770896102a206c49d04a21fe426384c908191ff630c8fc48e231c44314440d80fa01dc3f9883108961614206862f0e231e4c388465f898e) (q (ReplayFast.packedGroup 6 0x3a3244fc3810b2f167c29e40758a1e01d43e1913907f6227c4a883eb12b6181c7b0894880eb44e42cb913907f61f0c03a889f07f60d3c30583430916041c7c9499983b243344cc4a578c1623a452b899918f707647a54c458b8217723e1c07520961f0c264850a8f8701d4825913707f20fec00c834f06861214265802d087a4374622859d03fe03341a88ec71aca084c89083f9019a0fec0168243069e032c1f5831f060e0b0c8468c7b0a32181c3e1913183b244c2846c9610c16291c535908d13453aee3058eba8217181c085504b8a1e412c89c83fb22862534499895509ce118444f87371d49450e82580750c220fac31f859d0b32182c3d387a11daa1cd48a190171d0a238c7e38994a28729147428a58a283266c89fc1d9219944ee074809aa11b1184855504ba2720fe421e908d0a1e44ec1f58917129e255c0d6904a912f021444b802f068610840ba848aa27b0c3418482938526090a84cc49d213144ee89c83fb06860d3c03a8bd18c0a1e9c76a8485091612740838bd1209d44e603a91378c223e2a89ac4210d4e0f8a899c4c5209d44c63d391239daa1d4416e91230a6d3a7674e8628a25f041c840512d811205c2895c52703ca14fa894c52703ce14fa893ceb90add44967e88a74a0af415c81c4fd18c0a3f443d3512386aa041c2454ef3a10e0b7a3f2c0e10fc9236689188d880eb01d47798a38913f166444f512383b243344c6512185fa0af41154f798c1628c47bc88dea1bb16642eb50b39daa3ef2779cef31fe23bcc1fc843d21193bce85980751de626da7ebc31f060d3bce03a90dd22423bcc305859b1fad3bce1f583f9087a3bca890c07514613bce30587a10ece175c779859d03b2237a86ec0751289427e8348755a13e1d52859c59921b93f262cd8f7282173af483440758216166c1fd83f9087a1674066802d0486006401580cb00ea42347e4812902f93f764c28be71425274628c86091c4a22e2085cf73021512f61b0835f13a1042e0858a4f12da12f454047c391de233447c87c311a5042e7b9810a98f7255c4b0893512ce1f0c495410b8a1e042a3e8c055071d042e86e810a8d27055c11a830c8c570d6c23cc4b30503117c7fc412b858a1e1c7ee410b825631ec1f5862b216618240858a75120607643d38ed51f7a26c2085c45f0c12170c8908f01102e11e43d387a10502042c3c9873509ba3ec421b818d02b21a4c3a087d10b5d448652d911f896a43ce30c904ea16718245218a55148e239425a877983b23a2a315c62b12e504ae09585978ef20fe2095c12b0b2e0ad48594c7ba1ba31ec879896d022618247c9ca6f1f2623f2879c165025643ca7edc243060d31ee86e8c7b1fb53de60ec8f1098f731ec7bc44798c1211e288bc5f10be6159a879cc4507f13de630483eb1ef243ca88ac5fb0bfe159a7e4c1631f9143ce4b090dd913e31141fe4fc9863e0c2a2c8c6bd0eda09547e48590a1ab125c61850cd858a432e3058f6c9f6708d47d950c5a0ce11ea85dc7630e1131de3048c76a11b0af42ee507d857e177a7f2c5450a7e0e147f24ef38c1618ec37a86d905b217ac1618fef0b2208d42d383070bba0c447795057a10a0b7a829c1ad21f1407e2ff8ec8856f182415b4ff98c12414a42ec2c510b93f6e7ed8ff8a02f266c7e388eca01b06b41944ff99ee629d27f8c2bd0b291f8e0ec868b8fc63a3a315c609122a415c4ab45e78e561a2c0aa44798f4e3b543c98edf05be0b6c2f685e708f214c43154fe9852a0c1a7edc6091faf0fac7bc4f53857e3d4a7e7c4cd1db51f4630b87d09f93169c14e85dc9f8f07647dec2c505b13ede23890389f3f0d8430487850f4e203438a8751081e092c8834f9383b220aa7bdc1d905bd3de678085a70bad3d2e7fc863a809b02240264ca9a10a0b7263bc7850da60b6c39485ed08f114b61a8852c988b10f42eb47c388921f0a3e8c5750c55176e30582b788ba4002095c50f1ee6165c15b83eb025628a44db8a23110231dc51f412b8bb6032c1fe8343005600640958f7307d632a46228f730fa218243c28ee50e7a1e4474289971d1e295278ece85137132a67b98597056e0fac4ab8ca9122d176e2cb85db061a17d431f45db82c600ac3bc83fc856f0adc135826d0bb6099c1fe85f500560c34183819502c53c4628c8f108fc70b143f14eff80e608b276ec1a71711392e2bf8583124d38ee0d288609903032c18f489787063f5a413c76b0ea241a23fac0f702451cde302860712bd1afe0e087f48bcb293c1f5862d14bd178e39b8fe68b2f225c11a83eb0d7e32042f285971f92182c41345979f92179435f8099046a0fac2f18e3b0c16165c2f585e10f4e055c76a907c946f041c16d45e38c16178a515c45d0ee518be16282dc8bcb1afc72585e50c5e3f24515462f946e182c2bf8ee50f2218ac30d898c8bcb3f2431744bd822212f42f2462f8d7e392c53f860b14de15fc7728791097a18ba40cc021103118b63058f608bcb17943164c81912e32042eb4e4b9ee62a0271dc45f01320fac3b5876f1dbe1cf47d8815702f6041c23c83550fdd320621e83fd06861fba43cc02b003204a235fcfc90d7d206606383fc8d7f08d41f588190c1232022f1c80d148d178635f85e10bc6165c43c84e28d7f1e847f787350d7d227e1a8889e98ab073c62a4c4f8af2431244bcfc9112d) (ReplayFast.packedGroup 6 0x24b64f68907125a40cc482492d88be0d6c3898d7707de1ca482c890e8f9b117c1ad84490e2635dc1f787230f9a3f9a483d033120d1e8e25f80b50fe227b43d18e8f12111a463f8892d123e24344aa89390d22251a25fcd15097d1c4e1ad844908e6102438987269d9b0d6c76647938a461e4a348c35b0c361a4225fc0b5097e3f8c8ab8a55143618ac4fe5157896a413c4cb84b5209e0a044c2835b12fd3f8e05a84b9097d1a467f18d76897312e4532464b82b21a4432544bf945228fc25f904f1321455623a815722850e2e62a8ec9227a005c016838b0a81454e7d88a1b07de2a028a8c45f1d2d453600b802d07154446024822c8973278c52190e309720a02871ca0d06b6278a739c53d1063149c2928d8889ff0dcc27f41c798aa167c29e853f06e6071c6c444ffa1c613fc29f40978b3e025c41844bf897e276a62ac5ff0a4e44f2627c3090616006c16987ca923704a40bb47f18fe224a44aa84b312851fc662787f1097e246a627c91f097224e22f2c0bd0bc9254e22e8ff88037020400d8e34929744cc183491d803e074412080ce903331543e5cc4f1b111f261d3856e8c2b07947f245858102009489e44ff83ca36220dfc819083106ae292853c816b02d41c08375070e13fc05a838106f616145e8838706ea06ac277895712e23a9c48c8615095639cc23e848320fe36240df86311c41161605a838706ea0e042c284ff859a047c17681e909fd1c463e587c91b11161605a838106f60ae41ba83fb06aa06ac38884d72222252c48c8e6b1cea16144b5893307de25322c2c58512951c464a3892d12a225544a9891f22a60fbc30c84ad08961c442044585a2aa161448e4919889a113c48c5149a27a31541865111894e12a44944ecf89522532754c4e7229214141f787470e623aa24a5c931129625a449383ef089245222f1cf2709ce178a754c90f0f9a2dd62308ed29293147c2d485928f9b139c4a443518ada159c10885bc816b0d443e682cd023e122c83f82ed08ce11a40fe8ea9016a45323e6c1ab12ae12ac3e691110f9a06ac5e8835112ae3a9c277897112da2474227850516ea3bc2753c4e7129d247648c909d12390d461a88ece8ff318143fc4c4f818a090a3e6c7cd0356047c4adc9731d263a9c4b947cd891a135c245846908ce17f483f9151035615043e68ea900c2019c1f147cd92e617e424e86051dca1e443e690e303ca256a3e6c7cd189e259a4adc1f51d191f360fa87cd12b545564b485851249454e48f858512a545460d585990a7a15142fe85ff0a4e14942458ec9022e047408f80810f9e00ba8a6c09f02f938d6184830b010644ca719c08101060c2a6c4d133005e36160b0913c89ff41fc0be817720a2058405a802e89fb13f471985031b1113f627f84fd1b09361e6c38e310a0238d28a5c2c51d7544ce16982d5005d42de77286ed1dd54276226865c93e726544c189a91027139c7524793a25e3ef232ec3ef229113b614f832489d70a24121441f8f421cd474b42b98c1e42720dfc60f05a6149c30141ab883e182c44b81ab06aa0e041bd81bf1412277c22490b7094e021c0be8179022e120c0af81351a5a04bc4cb41bf8c1606fc15c837b0702139c23084a71d4a275215cc37b094e27da0dfc60b07021e143a4914f06f60e045408a1517a227cc89941ab912e0ae48a58a0914aa2f44529844d0956293c30587850e9218ec32e86d90f42204c87c850509d613b40d58997058a188409782f305ea1e4c14181bf21561e528a5c4ab2296182c3c28749229a453e3d087350f4e1cc42738e8508c20fbc7698984a29b29fc50a844d2265452e3058bd114362a046c7c7a107de363a15cc2b91d9d452627385e31d0944ce2738504a1cf112480fc4c120a527ce226844913e5227e265900e8f27116c2f6889e883f182c52f8a43083e0d541c0837b141a278c37c83ef0e2610242258a6317a2299430c9132883f297c52182b90c161e4c532846117a2298c20f8a0d0df218ec3d083ef0eda1b6439a84e3216a055c52e85230a82074c76482c305b12f462cc8f728f27297c521860b0f26298c68a8a0d0df20fbc3b690b514ba148c52f860b0f421cd45e8845b0c023a5c0ab8ec90a811e4e30585991dd229743d386170f25402e2fc847d1db528de2fc847f1db5107e2cf841f1be605d451b4df38a7a407c2a24a378b3e439a3c9c793146d20b6083882c946f3b8c24e900a89eb15b42b4840b88820e9a15cc085057210ec20584f50bcb03240ce8ed685730b5c15c8ec70bca182c03a83eb22920d441fc843d1be61be43d0876d0e6a28da8a4c2b90c160fac3d087351d0a29542618996946f28dc85a8e85149528de7428a52857301d415c85e4913f28dc2454351913e17f41a842b987d6182c37c876d14c642d476382b914ba148c3118df30ada10f414c85bc8573182c31d86d90c1e452431f82c50b3e0b6c1fd8107069e0ae28a4c60f0c7e167c1fd834f06862f444cd51478b3e0e0485e5145858a41be30587a70df23b5435e82dd04a6021c8375143820e05da89cca6f06c22852827c61b209d44be0e98540a2430a7c2e850dd86223aaa846c5230a81412e89781769f2700bc16991029ec3093416f4f4b8e721cc47694d658e621ce244bc60b18c90d461c0848b0b3e20642ff852706a244f41fe80f70196225c0b1495b83ca)))) (q (q (ReplayFast.packedGroup 6 0x16140eb8a05101228f41f788310c0a129c3bb41d7896a18140eb846520662612232c4b52139075e22f8a190f421e1439a872922aa45420d0c1d714be34540eb8a81149e025c0d08465106e12e44b64465816a06842a4892f127e25a422684b71d51075e0eb8a55034215244a741d783ae29940d0854912ad075e68a846503ae07541668efa83af11940d080b509da3a9c4a2845f126a24541f781d689db0b3417c8eef05d20bac75786231d92041c24e815717a23c9c39c873b1dbe1db4838891088cb345404b80b50ba2075441f89cd1076240c51f86090f4218ec39a86f522a6055c8858465062213b454145d1834202d42e88549128917460d0860908be152449a8ea71d491526166854889730b342c28615106216642328bd9097214fa2a4c2fb1f9912e60b08f28894f0d540e5c1f30a81025e04b81d5059a3bec68a80b5039628a40e58097097111e676482e8839702d404b81cb140a28fc4ed89b70892181480f41cb8c12129c50489b921ce277a0dfc29f0f01025e0d085490396025c2cf9079037e0dcc2e889570a92072c04b859f20f206fc1b985d1034202d44a285490396025c2cf9079037e0dcc2e883550342253c23c81a1125517462cf8819059a0294186819502c217447f2801f0c5517460f4862a8397072c50680b5039628140e58a090a92129e0e589d5096618244da84e7071706b485141cb816a072c514838b13ba0d6c7fe438b88be278c1ad84a11ff1072e1ff80b503421744166838b02ae174c0e589db0892129c2f141cb816a0ffc0d085d1059a0e2c0ab85d30c12072a315c2cd0b0a00bc3e580c5063e02920e5c1cb0f421cd48a845d3816a288c2e989de8c2b046c0fe82ec8ba70d6c25989528ba317444ab4549834202d468a854912ae24d42e8c94f1256251425987cc8a930be46ba44a38f4644f21c2c017005204a20ebcf4b1d09068605a82d7094606846c641cb8c5627da0d0c0b505ae07540d084a30c161e843d387351dbe075c1c28c550c6a0bf480785fb1d9244f4186854103960f7c117438582ae44647938a2283af02d468a81d705ae07545e8838489ff0bf47ef438582ae182c05a82d703aa068468a83850f421d9c27f9113122113fe30587a10e6a1e9c8a88edf1d9a277a1c2c0b505ae07540d08d15142a34548898a051412182c22f8fdc83af0e2c16181d6835f013c0bd41ab88c2139c76941a1894602d40d081ab09fe06bc4cb81c78cb6288a0d7c60b0f0a1cf431d86d92136261482581571e4d06ae0d781a10946182c05a81ab1dca1e843bf87671222071c30587850e7a18ec36c845f070a284c4d3915102ae412a1c2c60b0f421d9c2a482c5070915263d0876721560e164d789091309071e5048a53149623944dc844d0b5244820d5c1af0342128c2cf8097038e02040af838506f206ac29e88190bfe20c418380c5063d0e1605a8097038e02040df8355070a0dcc0b0815f0b3e15242ff91330a7e1f640e990cc8a93167c04b8819060e0c7c0628614870b182c772877f070a117c14084b312fe2f9c4f84385946a26dc46f8a3d0ffe276a0dfc0970b3e06fc73941af97a207520d0c4a30c16075431380b50a5e1c4c1c2854709fe3b9431d87850dda1dfc36c873d12360ec451c89cb11fa20d453f8a15149e26ac14f844d0ba6174482583291d5616240ab81af03420c4c3af8fad1f6113fe0ea86230a46167c04b853d20f213fa1c2c713016a182c1c28ee50efe28e44e588fd14fe285453b8a4f13560a7c226861f08be174c2e885491c490e162cf8097038e02044948792838f167c6f981c706e60e12494c3790a7a20dc41847939dca1dfc53f89f714ee15ec3c947ff8af61ffa389c60b0f0a1c4c39e81571e4e293a48dca39142a27dc3158a4e922328145118a35147a24261f790b49027200c05b90be90070c3480283088fff0a7c74485cf089e27ba3fcc5a90fe30a7c2e747a3802e00a448d479391fa317c4e58e8914fd1df61bf85408eb3044415b465b858a196a325c7590ef9128e32584a28e2731543058599229214fc16181d31ed90e1606180c5063e313a0e3c59f1be60e1483c81c68cb7044475d464b82ae182c05a864b0f0a1cf452f8c610cb51a4650691511485196e50e90631401192e0ea859f1ee5185630a8d888987130c48444bf817613da251c99d058a075a21dc43b07ed075605a81d513da12fc4a680b5094624da25fc0b503aa12fc4a18d15126625544f6845f102625aa290d033122112fe0ea80b513da12fc4a284b50ff112fe05a84a31271127e088907288cb16648a48df305a60b541b741d5816a34540ea84651442290424f80b508ca2934510899508ba0b1430587a71daa3fe485583550f262922232c60b0f0a1cf45408a652136286a0eac1d508ca447c05a8a2288cb182c05a84a31439075668a84bf0cb60752231d04f1339103e2cc8d3e83af450c75d41d5816a075420781d707de18b20ebc1d71319103e0ea80b51302075e254904e83ab02d430583b102ca14bc40187ff11ae289450083ef0f0a1e9c38a873d1daa2624162861b05b60b640eb81d50a4217a423184651fde190412586fb06d2103a290cea50ee63a5c0c6852101e2192a25fcd15097e02d43f886910f4624cc4948943129a25ac22f83ef0e251e8e25f8d15016a1a443f889ed0f4624b4485d0331215) (q (ReplayFast.packedGroup 6 0x1814459812b11850fc61f882528bc3181437c87530c761b6477287910fe6413c51588c287e342441f844e9863e0a6c14b856e87e318147728791212e2642129c1ab012e29d40d583f111da094c8a0895487e328dc12981ab07e1127e4b98fc713610fc630387a71dbe25cc24f8a5484a706ac1298a648627166c2104253835628dc12982cd150229545fe8ec903a60b3447a8a1b06260bdc175431382ae05d453987270e421d4c39a90390e623ec2129c1ab120606ac51b89b1150229bc88580a502ae08d4166860702ca20e441e89cd14aa1e144da85e10c761be4394873d07e21b043a9903b09d229241898a7305da074c129824f2072035c01f870694e7041c8394a498c0e2922537c6070622292685b89cc946f06ac51f4a2b8c0e07647bd8fb71d15289635c84509217181c3bc890a944325bc7e389ac8f2f1d4c3cb4a1d8c0e3b943d08f110efe1d9c2e782471251284608d81f105d9209e41389288257186c09549dd8c0e266c28c90931499266e3d3878513961cf47938994931b181c4cd898d202d246e22e85190c0e277241bc6210bdd11c681c847105bd0afe15f85dc906318643038fb88eab3b4c396878e8e67181c81944df8c4204bc26f46938e663b4a26fc83109bd10267e1840883b71d5488341ab83b606ac2d5c09714b5076e0ed81ab14bd076e28c81ab0b561a4c0ed860d012e0be431f8333057a1692349c1ab0a321a4c2d5c607148616ac47746939f92076c0d582cd05f20ba417581d3020e047c5318a2920da1c9c3a98251214e2972348c6071486283423087a107de1cd434941db8356076c521869111dd20360148d848d27138c349880c8d23146430385ab933a28444ab41db859a20dc0d582cd03b6181c3c2873d0b56055c40945ab8d2228a20edc1ab11de06ac7e489c51442029411a83ff0a32181c0b286f91dca28747f786bd0eda1bb44948a6321ee16ac741891b030a20740ed80d51f5a42ba510cfc906222876303903114c528460ec82c508c228063108f2f1f7927b621f856e93bb272c3d3498d8c420b147974981858a044416d41ab812e06ac4c08a4712c2268c23084e70c163b94282c72f1da511ae16286071396116c891446583b245120d5c4650c0e11ac2828fc91dca1e9c397898d0356181c8a741ab835626aa282c6071dca1be43d3872f0e8a1d4c4c6846109ce12ac7698505118626bc22781d912fe09447b589a6931b23944cb81d9216511ae30387a71dbe11ac86d8a3888d7181c772872f0f4e146423588c71dbe127c4c649cb858a18843b9498d96ea2642235c6070f4e3b7c23548c7932e288c1628621145511ae27390db14451196303846b129e1184772872f08c911ae303846b059a0be41758107023e231c8508a22930311ac04b82f9130213bc52390ad1345260607e813700520b5489e497b80a23dba463c4ef08d60b3417c847905d6055c07e8107023e139c79387391dbe405485289908e630d541f5841a88d7025c2358731138e291c5088a6f07de139c0d6898c8e6311ac39888c70c0e25ea398c7310c0e23944a781d90c761b647de89968e631cc44638980936b0fbc7cf498d8956411c74248c78c0e139c46349818e620b343038785035a12ac34482fb132e0bac0978107029d1cc64dc846b136a272c1f7846109ce3c7439c87311da625d24bdc9b51372363c4e54969835a12ac49bc44d21f123d625b87a28e7f0fac14f86070c761b0412a80870df21d4c81c835508351bbe77286ed21ed11ae23581571f92025c37789c714e623d45238f270e7e1bd449b492d86aa14da463c1ad0956428a377c46b0c0e055c7e488c7125a1bba463c8e5118e12ac79384e7200d24b677287a10dda1cd44968937835a43da496cf2714a51bbe84989b88ba7076483744a38c0e3b92235c0970ba611ac16685fb05aa128c8328177020e0b4c377831106163b5c148828902f2011c868822c8947128c76d45d388d60b340bb810705863aec25586071d4e0e2c48b44a3899612e2235d13d061a3f242358803048202dc1608291002e3b242e984a321863bfa494c5190b2511ae0bb913d005a00a451b846a8ddf25844e389a3058a1bba492d04d22791d5e360875692370a7c88e49118b02242616281d91fed232e3a38731035520de08f90108ddf3bac37782da906b1b4434248319aca126240cc1d91ed91ffe4bd88cb18f624923fdc35f05011f36083847a8f470fbc1b08d7719661c9c0ab876d1f660c323c9c36112a51e0616284611e891dde3c2872921b51c4e2738506839b44f41868029005a11ac0e646178c123af488345d385f63afa23cc2cd05f211e22e8c35b1c8a39042018c7889db044483344b982ee05e4253c04b0251119648a8ea71da5075e08890c483ab196437841a18dda403205ac101026d025e68a81d70342189c0ea8097016a207c25c40b5816a075c0d0862703aa0b343028a2914c6119477d89c488cb23bc52f829f0f421cd4348815721ba442a0ebcd150342189c0ea8097016a075c2328837097111961668a39142a29fc25a844d08ca3bec4e541d7816a068431381d5059a025c0eb8599097245240ab88110ff620241f784b522a232cc39c83551f6a3ba430b882883af02d40d0862703aa0b340eb8a531446282425a844d08ca3bec4dc44658c0a414a0ebc0b50342189c0ea82cd0c2a) (ReplayFast.packedGroup 6 0x23fc0ec896e85bb181c7fc835f0ffd07360e682dd07c22a0452a87a314350f860e68a3f05bb3dcc2d284ff07c211c42398a39227223f44b68d7703b21c9c39587530db214dc2f5811105b911ce5038793143d11c61f0881302be025c4068475026a0e2451c84bd135604bc238424f943e093c4a943e19ee6169423981db08c214644098157012e0f843d188d3126a11944c241db94122394511894f06c211740ec81da88eb0bec31c447388e6204c0ab80971ee6169423083e10f462614230815709690f8628c88df140a17a41f78e970e721cec3a8903906aa0d744ed8591099a101c1f08ec71cd511ce5048a2306c2117423987270ea611d488341cd839a16aa2f2c15f0bc916ae04b8a3f14aa143c27289b109bf1174310812f09be12640ab872f02ee1c8c85444e38eae095223ac1d30b5511c617d8d0284a7188c7e741cd812e203423881cd08ea055c1298a391356117c25ac4df08f313942874253812e11c40e684c51f92094a23ac4790971094e349845f08ea188c12984e3119a04ac4f8447588ea138c25a8c6112551a4e4ed8a3d0e0e16043118f79096a25120e6c471039a025c51c84c50ff627da129c9fb04a629ea23ac519120227ec1af84730e4e3bbc3a982fb0a6e07644b841cd812e3f242388693039a13143fd89fa839b1a4c22f809709c607343118475098a233223ac12b098a27c20e6c6930c1a025c0e681571f9e117c27188cd08be138c303847518ba139475144e386be160484f447588be181c4d987850e521cf423a84e3020e1cfc0e981d905da24aa349cfc9147a1a4c311870791be04ac51a46938c1a07340ab860711be26dc3c284610e7a138c39f85e983a607644a285ab85f60ba2262c4cd0a25130e05d84f8896b0be47774471949e1464511860708e2231c3d3447188ba181c3c2872908ea041c808894e88cb181c232446b86be274a231ca1f11aa261c4ff89d704df0764162835d04dd093e1b0824e84a70d7c2bb909e849f0d7c4e7412b8ae616a450e4097825616ac04b81ab8c0a319204bc097025606ac53a412b88d604ac166824f12a22664474424f88d604ac16a82d305861804129824f08c612742438485020e04741aa84710bc21ee43de802f098a0db4464447184a604ac3008463093a121c08e8485049e11ac16682d30e2213141b6891e88c712d4127846b08c5093e0d5846b02560b344aa860104a623b4161824e84a717a4261825308d611c446b88b911c2186c22f89d088e311c43c045e984a61464235812b059a0b0c303890d1272186c79089468987094c2358463096b11ac09582cd12ad11ae09582d505a618040d584c3096a11ac24e8487090a04742548833105e00bc260836d13e911ae09584c30d2611ac16186070c761b6416c81d90bd111ae34984c3035623ec25a812b0c0211aa349c4c302560b340d5869312d512d6261812b059a094c38384b511b224fa383c25309861c1c345c8fd03b21a2c4d5470782560b3426182530d271ccc48745e183b232a481c45d39256430449a452185861782282c4610e0d130e349812b059a141426188ab09521d52261c4c30a0a04ac16681ab0ba612a429044c389861a4e44b85048bc3181c40c44c38a0a04ac166860709521784261424f8a32093a282c51902560b0c30381ab0a0a230447183f18c420fc2282c1ab0c0e04ac16182cd0a32094c3009131122618844a683f189ce11843c38504849f181c898412b87e2093c095809714ad1a462fe846709e904ae40583f1049e1464303869111c222e423084b102551a4640585190ef20fc416b824f03b213bc34886191d3e31a42c18a630d26278a40dc5292201202e12781ab14820fc428c846113191f2e2cd8f9488e3181c0ec87a71daa1d442384781a27e26223bcc7790962094a3bcc25307e2093c303877911dd0fc63c084b107e11f0e746879786e2122a3c0c83107e11b062bf86c087e3093c0d58955049e06ac129811f05da206c40685851185093e12784a907e117a682788bc87e30fc4879824e87e3093c25487cb12da17a412787cb0a420fc23aac8a709ce11843aa8e8e8a43184430c860709ce11847e28ea50afe241c7c585208d831e5c29a46938b361f0c7ca45e98bd2225c127426f84de40e22f4c24f0f9606ac45585d39d9e242a235c60703b21e9c3a88ed505be0b6408385eb125a122a232c1d9058a2802127c46b03561f2c349846502ae093a232c60708ca11844cd44658bd22772127c1ab0f9611ac3498607061a08d42328519049e07643c088c088cb23ec23289a8849f1a4c12986110356146430387a70f423c4476a87670b26093c7de88c0849f181c31d86c10f4e3b542e9824f0bda0b142e389f31f162882349c1ab0c0e244c3c284e708c21a4a235c25303561f2c4718a4d129a07644ca85190c0e11ac3d347e9835a1f660978ce08f970fc408f82eb05ee1f2a315c1e303e218aa3e5c11f05da3b240ab87cb212a1f2c254811f05da20342c281ab03c607c43ec861b0fd2202c46147e9823e3b8c3c8874f05da3b240af81d3101a40e41aa848b08ce18aa3ecc7d91185138681c83ef0e9a1cd427047cb823e0bac17b8607023e0bb40f881e3035620342c288c30b0a00843f487cb035a0c1c1888ee6918707c40f187f31d1a122c243836d09ad1fce0f181f1005d1cc61d1856c8e0f))) (q (q (ReplayFast.packedGroup 6 0x5ae476816b02ce312a476cc4102da34f246ac8d51851235e64b81691941235665181691931230e6558c3302d2327244fc16d02d635023e1c29b0b7900ee01d87798906144a364c1b10d3a1b2234dcba9029a050468444558052048a209c3750b490e36013838c8077144c46a88c30f8604ec46b86110a1e1efc46480d5010e0c8427d8bb3175e1cac213803b030a06045d58ba306560204076877908262ec4201825f0cee1c7c2288455038217247598bba8827104c44f403b807603540d8869b0cde02341ff8403113e2ec246bc14711ab1f0c28984c711da235c28785130f7e232446a48d791861f0c28984c711da143c3df88d691db021c0be887091d3050c5c848e382823252470c54f0c852366141874a91a70cec216839c8f87144c26384c90f8627f446185130a1e1efc241816902da234c07e88d511af2e6c68c8b9c91ab050476c83bd191d231e00a88c691a7326464d83bd172523260cd8138918f00ac1c648c3917222f6261850e91730124039889987be144a443c7010ced218e44381ad10c521be4378581113113f627e8d86916b011409448ab827204dc05b801500e5229e21c8349075d002e7d7839d001600343ca486b914e27140d2886a914f06b40d1888e913f0d0c21d48978222439241bc0dd1e6601aa418c0551e1207fa417c42508a520a602a81fe8bcf179c23d47f79d1a12123efc05501091f3e0728f508e43016479c465181ca0a94229871f0d99154620090fc8a2b35b46b4849719bd031e06e806a80cf20dc3e7882f018e1f7c40f806700ca018c30587e10c420b1409781c110761fdc265880908ba044486d8c8f19161c8432885150aa215b4414482f818e0074008812910761646265873a818f1f7c41780c71db620ea063c0c7018613dc40f806321161e643a485911c5220c469947df8fbe20be255881e8fbf20bc41b87eb103e018c44b87df05fe1fa244bc82f0fd6207c3f08063035a04bc670863119d120de0d5881e8407080c2ab48339a1635fc5f4479f886a06d43cf482f903e3eec41748318282141a417c82f10760074008900f0c6204a43ee482f838220ec44f87f6903304bc3ef4813827a04ec5e948118c22180c23f82ec901b168487585428f8309ec3e0480b8b3e3faa3dbc0d70f6d1ffe2d091288e6f182c39b47fb8c163892103c277040d0c5e0c283168f3f154c3cf8d1e86533b943d386ed1daa3d8419447e38c123fea3e1c6192132144a3dec10f20011ee60298ecb02491e8e0f78d3e8f1f011403947878192032c2de401b817a02fc18f801a8f03039c04f4779828e04ec5d344c5896213123abc0fd0e551d562b086028e7f1274289473b83821fda2d5c3870b551cce02981288e5b00bc0b08e348e5732345e290e9172d1c461c084208d270204041830c810b02143494707833a0c22356c03f0d591b0616682ea8d270d0c017468b8d16329c5cf814119251a2e3158bb5028e33a2315c13b027a2f3a261c0b70985170614d85c08c530eec1e98be08a7f14fc2ff85250a4e0bb42f4c115005d178616782d1005d16ae1ba85aa8ba70a6410945ab823e1e9417682cf005d164640f84e710211616746802f022e121a07dc9fb0892286207cc0f901f6180a259c449096514e64988449124d12ce1ad84b31c890c6e18d8f888a6f129425789da8a4307647794505887e0f9a276c4a5147512ee25d89fc898b129425789d888eb008424e847484df13e428541cd9f7e0292010c1cd004209bc2768521012e11d426384c5142a26ac47e89f706ba0b140ec85830a720b62262c5190a0a2614262897e8a0b14643f1850511c9148604b8475098e18644b6892b0a32160c74e85d289db025c0e6861108ea131c7c5826f004213b434585190a4214140ec87e30d8226ba290c9970fc62392276cf8b012e22cc72586190c521e3c396890b122a11840978479093109be04b81cd09da148428980970992131c5408903136227f41378a1a8a43025c23a84c91502132448186111f16131c26489fd150624444d844ed88ea025c0e68021099225ca262c6190b063a7486044bd876e054224fc5750afe258a23ac513012d11ce05c80b7063d08a614b822888e30d041d5446b846240f41154021839a0b3408f82eb05ee0082232c57714f100860e68021012e1844166811f05da3b240af82eb101a0bec10b862b08ce122c1a383410c4a15bc2d9846389f2143a010c1cd0c2218fc2d282cd023e0bb4764815f101a16145088463004218aa231c1e30f861fca16ec2f71fbd073641881cc849f1fcc17441db86c211aa0e6c1cd03b60b3430387a71daa127c48141db88e2025c2fd82dd1f9e0b0c23181db049e12f42768d7683b70b7404b847108c617ec7e782cd098a076a231ca390a32025c2fd8fcf08c6118446f8465132111c616682dd08e224bc3c9893e88e30b7416682c30a3211c40ed845f0c0e24d448a8361106d11c6166894485bb11c404b85fb1f9e28e4166845d05b911c604b82cd0bf60b0c23884731f9e11d4262c5210a6d11ce4a784c508e6239229bc45f0a32181c14087a706be272c45a447588be146430387fb1e8a2412239c91b12f20d7c08885e088e317d404b8f8b059a17ec46f8519144625142388edb099a11cc2c08474896b16a463144738a3211cc4bb4475931e11ce230846488e32514484899087c3) (ReplayFast.packedGroup 6 0xea48018f81066a0d046158c31184e410c81b86fb21fa30ca12bc27701c206d433f86a91e061bf412b8c310852432403e865e84af110475c87bf074e30ac61383350aa230ca0cdc2571706066c1d886430dfe30a212bc19b185a190c61480cb07a20f24524419b985a095c2148c31033629345c1419b985a095c2128c2b0c8630a40cd8c2f0f2b0f7475c419b985a095c2148c310336305433cc1431831095e12b8c250332067460a8c310cf2124461746798cf22e0c3218c2907ba1bfe06580b714ad095e616867d04ae19e45c186431852032c05b86ff182a1e541ee8a57874e288600c80728f2b1e5461746ff94fe3074616867d0dfe05fc1418f568e43050c61746ff8c8630a4065807d00f230ac60b83490326065c60a8c3109220e9c1ee8c2e8cf3306433c8079182e064c5104679985a19f412b8a7f183a05fc52b86788cfb038c60c42578a8e190c6148c2d0cfa2e0c60c872107b60f746198c27185e140c5ba86431852229c6168a7f183a01740bf80c91856273c19c84510e361c5c37f874b0aa209f413b8c1b183e30840e2825704851c863218c2901960eb233ec5470c8630a40bf80cb16521c841d49003068230ac613807d0cf92ca653f8c1d14af0a0c52b8c248e43151c5948643185205fc1ec8c2700721c845bac07d172119f601c87208c8729fc60e8b97182a06646128283185a3064071867d17060ef421386430aa630d46168b97182a30640718193182e01e40bf8a7f183a01740cc8c250506066c618867d17060ef450e85c31eb919f65cb8c15115630b42138b97182a064c60b807902fe29fc60e805d1832038c0cc8c25050619f478f819b18622e7c2478c2e8f2b1e545ba8c34972f30b42138a7f183a01740bf8493185e30640718497186206740cb8c25182e0a0c17880790cfa3c7c78d814117062e5c5cfc3b107be30cc78b8c26972f29fc60e80b7207a441460d4b93805604da526c19b14992e464538c2a94ff306453f817f0282305461181990326066c10d8c25182e30c46198c2100f22e44616805907a610a47954b91828230540cd8c310a0230b25c3c0e118311e566178b29170605fc06580c91832050c60a8c230326087c1138225182e30746108c1b00f2017414181b501c206143ca86c30a8e10342e185ba96eb3064611814d1706064c60b8079033630c40bf84371866087c1138225183a308460d854d0fc92ca6617814d183129fe51b8b8294f3050460c4a73984229be10d8c2294af0664526ca21183129266178fab184d0ebe22083ae948311042dd400d843a00346104a37843e308a519c5cb105d28ae2e48c7e9443050460a4a1f9e0a01aa50ec4291e6d286603080eb019d06160c282790e9528561dd8c3294230e74503c54f1865281601b8a0181be01aa149c293073927fe610822718451dd607285cb08ad1c262a7867e801b00346194295852a10f488483f7005a20041214293a176161a03dc07b1cb106ce2e3854d036601ec03c8c1f0606305a0d9c27700ba1e5477e81b3037a09141498c1e8def089461146c9884a197e75c8c2a8b5f04d460a400d8a960eec13d85c9084e00341ce87090e8216ba006c5c904f6152c213800d0eea16ba006c00d000e172413d80e50cbe0a94122854b0776199478d806b0cfe2e0c60e82191836091c1488c1e8cbf152c13d85c9084e1b0c37b85ae8357308413d80e5077a197c60e81ab042e308a0d5cc211866152c1de85c9084e039460d803700d619a433587630e3e162c0d584568647109c61642a385460c8c0c286c893eb35f44f9cbc5028a33824eec1450296053464449d7977a2f7a4e8d0371991273e4e78ccf080a30b24e7c407080230aa4e5c337204926d65c08b6b0aa62cc24d5c0550721247e027860f0c220d0c48f482f880220ba267c4fb099d26a64d4854d0a9e2db24d4cb330a962ca2488c04f1221266e49f83bb07a62a7243dc30d032a0c1a42ac87b022221524ccc111021e216a4cac45f1fc213724c7c10d190526360758989809201ca4c3c3bd07662fe24c2c2bd04651e4608f907e8cab131c28940bd898e121a013c0270f223a4c05e40278caa02f200dc0270026006a4bcc6071e011046044841092ef35cc0a08d00907f0f0c70b40bf8c163aaa05ec083010238cc05e830d0bf618d441f40bd817e02f418f48d5970e23524b9c5fb221925ae04180811fe9258e2cd841c92ab167c7f249538b3a3dca4a8c2c902120b6a49fcaa7127e2dda12cc2590d4d253630686110c2625bc0888a3a925f0ef41e4892e929717d434949478c7a177a497c92f16d524fe1de8b6a893f127c4ac857912b924e606f80dd169124c67a4856885b317ac16c492f96ca0154488492d836a249e13b867e923f10541c8491b8c1a1844513491380923ad2488c60f0c223ad243fc87f02222162487ca2f147615cc519489b913615cc450490d8a321fea485c0f9005d242611f830c920f005c7ba490588963922051c04b01451e761c084848e0f065c38344b58af612d20c6c1890302063467542c7858e0b6a3c0c32304f21e7200fc02d004a007c00b894a8087010c3c0490180a612123d1c46120e9146e2d087a286b3093400680070d5219bc35087b703be146c1ac906091fb167c2a248fb84ee002e2a7800a8cbf10d432f40d381a601aa47ac18501c61a0a476c4c91db5)) (q (ReplayFast.packedGroup 6 0x32ac4098cec911322246b585c71b4922262e585c51ae1117e22f89bf0346222250ac621136108161418204930f0eec4c347cf88561f3a23ac52f08e900862978020940b0f4c5024a118b361062069c03301a5137e25284de923b0b4c48e45ef8c1217ba315c0d7204504fe09f862a83130d040c44a079d721072432c2770e111a6e06b9021011506460c8907a89bb047408b881a88bf06940d688648503117c3c282810e7a1a6c26e46f3834e1bca4ffc59d1f3127d674c809693cf430c2fc863293cb04bc69649cb87d23d0c1f34507835a12dc283410181ea040424349778b463e622dec4430b79202e291880a8f9b0d543e649418c1e39823dec45d0c121ef232bc10f0cae41b249ec4c9201d23f614b8e87060d191653e8a830b522a021acc97717b90b266c18d0f02822fb2084c1b500ba093401e80770d520d6433786a10c8a1aac0ee82c902123aea443c0891d36095217ac12f05e921f6097867290ab014c2418ecb025120d66ac8cf502822f5a14bc29704251d3e0ca831e8c0b186c3028f2286cb00fc1b28887011914d60ec874f0da20b6429a415380b601640a947778c161dda0adc05f02b512a64fe84a913c520be2c0857f13f91e5615d83328f1b06747a3437986f223f23c5cbf308062fc23c4cc371a2d1df678583a68eab005c01481248e8300a4016914d12aa0e3a390c11b022a206a382c2e7204d1bfe09386f7916a03dc0bc46c990aa043c086893c8d37100477b468f885e40aa340c179009605da191cf5b0b820c1a0fccfd503f20c8a33ec0f702c519e662984051b250276025809c8ce704340a788352101194e78583aa8afb04bc4ce446590d635f2081c10314d211942c1857d14cd11965348a710a5e29a4232415b939610d432940d5807e03540b4867302b5138e271853483ef046c0fb4649823602b2321c5410bfe0bb21c1c3830915174e291877c8b5f168c13841f783ee02b22aec02b0032048a281c503021e044442b450390fa04344a041ab835631ac62b824718cd10e6450810d12dd10265578dee87530fbc20487a2873b1a6c4fa434b85a204547f943498b5215ec2e6433586ee1232191c5a10a850c5e0ce84f684e710a40c8874a84af049c39541b3808a3e420d5c1ab1bd6092c6db41ab849a09246da419b81c63e3a081c9e50f12279c4fc4009873a30540048334815b0b34176400d80720f24500400993fe30b433e800d033600242d7400b84ee109c1dd854f0eea1c6c78f8f1b1f09002613b8b87186630640c180091852109c1dd800a8013040c60c818304ee017461985cb170e002433c8c2f07ba1b2434086cb081a309461181b3044a30d412b8c1a801309dc619807d015a00246158349087206ac61783cf0eea1c6c78d8f410cfd06ae03e87951855040e60c819b09f61404618810300fa43ec61541039832060c37b8c190a0630bc2808c3109f62e1c6198c1b036a040c61487bf087e0f741d384d103130d2c2454103884e153c86c407b884e0ecc789400d8056190c614800d0846174a006c55d073a305437f800d183a040c61286431852281c0068c1d0312305c139807b0606307a081c64318520e7460a800d183a0bc40818c35062e281c139800d0f1a3072081c00d183a190c61482730aa61e341918c31005601f475b8c2a801b0c8c618800d019a066c27c400d8312305c082810300522aac1d48c2d001a2e0c3218c2914de06aa1d4c68f18690036321800d18510c5e015807d185610f41fe41898c8630a41ce8c1521aa008c0c48c21062e00740cd86490986033a0c4c189186a0e7460a802303360a3c1d48649831230d41ce8c150c8630a422190d48647190c614839d092e305218bcb87031230d41918c1d073a30543218c290056033414d8c2505e20c5c2e9c42d07fa30aa0c4c55d073a30540978643185210d41ce8c15031209cc03c8323183a154c3c6432380520c8c2e98b8718420a2e14582128ba70c8c382839d182a062403c8643185209cc2e98c351846087c6198b830a9619222e9c3230052174a382c643185200a421a85d318690c8e1918c32862f0e7460a807900b60c5c60c43238c8630a4191855d0a8e0e7460a818900f2190c61482731846087c3248b828cfb28dc60e4643873a305402d82730056190c211843f087211046188c2b185a30d40c7807d0cfa1a0c38f8491185e1c141d583b107b2309c61985c5105d1c16321843f18620e7460a8423031e30b433e8273087230ac03e805b0d021d042208c350a8e3d3c61946438056190c1d346ff83063062321c39d182a0cd41ee8721183115960668212840b0bc4102455d8cfa30b21cec19b02710aae2ae85650c0509ce1558273186a09ec5394273855609cc01482130c861104614843d18560cec2218c31185a0aac05780ef0056005400e80231556151c61983bb073a1c1434691330f16197c0828c168c87008c139801d055600ac00a8029155644cc321868f8426197e2ad87548c870aac13980290336040460a82130ac630a424b84f918610aae139801d004600a40cd8c1d050a09dc13e8c351842307c3218243055616f2321cc1d050a30d421e8c2b088230a419d8443186230b413e8c1f0506309405780ef0606305c3c5868f1e3e28545084551830e28721d4ca19066b29e45c1425784ee30640708441030601741ee82570a8e) (ReplayFast.packedGroup 6 0x24e2d18093104530d643d8fd6868f0d1c1c8c0530721207e40f87971869315605e9088971f078c0f882e7171d313e60587f105dd312e1678c0b070617825f7c49d0a26289a5c8c2f70c0211a4233824e817b0df41b68c0b0f6602f2526cb9114991e76274830683fb083c3ce4065823e019424581fd17dd311e17b833305622e2e2d2905a86df17fc16782d106de072a080c101026d269678c832e8ba707f42e9479d847e0742380cb8b0f650da62cf879c801f003c38083688aeb26842ba89a4971708fc5c54c4386ee1082620ce8704d5161e3b18586983b0bdc62047cb8b360ddc60e87ca9883047c5d982eb18770df41b685e0986b30dc0f881e3186930de17482ef0236178261ac5910bc20baa619c3a107c530c640c856c97f7289c3454191886e06423a7c2cd1d7e2fec3a78ec897f70b3475f8fbf060d20ee167883a97df07a43d9483f86ea0b3c60547b5907e1ed45fd8bee8c5318a45f283c31c292dd62738a46895b12b4847431d83e62dd20cac127001102960528ec9032a13a20e6c0c9063a0732617c7f1015930b605c821108d530ae40c8568985302ec160437386e6165a613c0f9024907d629190e1068213d20f2c1f503ca00ba612d0270e661502321c5410c8614942938c0a8887110c2874c238346218a3cec38120121e72610c4e714b9307e858804307d1307645391349837206c116458586da161225fc0b7097d3066027817c981704846054c179a0e05045f249019202121a60ac055222129fe15a8a7e981704640174bfd859a2ff417b81f118033b243608bf981ee04925f4cbe913f92fb63c8881e905f047c3c8882e97d325fc258903497cf02640bc4bdd8c0a27f2417c81f090d18164bf860513d620bc4fd4bd981fa442a204c089081119ce0d18672979f231c0084bc593fe025a43ec1a5095621f25dec74d0ece24a25c7c7b3090d0ace15482b3019d2e366968d1b080234aa202c405171a100c2008c6c971b38342038c6e86b30d645c78401080e2e32202cc711c3610147074bbb84ea37025c5c20f21ad29ce1178a4904552636117898d04552926075807293e703f40bb45718bfa18042b849d99b022fac0a08d0c92ab06540bb483b8eaa0bb23fbc2bb0fed00460088a7281070044041481f8022292229ec0110a79137600884dc903700447a941f9802207e23a0c0110e812066008881a8e43004439047df80221f7a404c0111fa91fde0088f548fe700443fb472d80221cb229fc0110a7d021600880848637004418d4585802216122f0c0110bc116ae00885aa8fe300443f947ed802244ca3f5c0111c691f860088f928fbb00444aa47d58022440a1b7c01106dd1f1e0088eb2819f0044067402f802200ba3d9c0111d191d6e3b4875a8f63200401041a7834e24da3cdc9f913a6076c3cd89e08f3f068c87b479b889a39123ccc6131f151e2e17b90128e93184c74c473b9c9e390c26d8d4e83b727640ed89e8849f004412747258fe2128c3bf41d5a1ee07543f845e99dda14222c8c011023617a21acc78b17150046008835905fa0d6475787250b220d6225ac51f09691afe19b879e80c7018c1764065823e01922d7c5af05d9195e0a0813b150d16be30084868383047c24540c591da132487840678c12195a032cfd300c7180424540618b423e62008c0610022018c03286bf05f61f1c06287ed0382196c3ea40658022019403382fb06b3018c41d406580c60184266883a80c7018424e90350fc10186876873a803b02642d7401180ca018c030801d00220d64094872a86b301941ac806300c20e74263806680cb0194392c8090fba041c061c72520d901961ac80c30fd6018c030839d0fba131c08f881f035a338440c8063103e06b46708061073a12746828065106a2ef430c8ee30f321d243d884971de90d6606187eb00ca018c03081c10d7e0d641aa879b17762ecc3d981a3106a33844f987d5177b0bc47924bbb80c6018426a839c8f371f1c06186bf0fba041c0e0806300c20e7424e86190f360b143ea4bb3823e186e245860105d50d660318061073a018c03087dd06b21fb424189d686b31f7408380c30d7e07043ea861b093a31ca062c4c900cd030e3f580c5018601940318061063e1cec31c881f0fc206b441a835905e233825d8c59d20b517362d485cc9753125c69b45338a2e15cc29941af80a606ba5d3c6071b65261e4c38c0b188639725d1c6451c71261e71e898718012e7e2fc84cb1f952e5e60881411a712e462e285cb1c092e1e7b186a697070f6c2384b758b3e34fa594c34107b602ec1d34aaf9b02172c6b34aab81ca038c6b446798cf2367a35cc4250806114435c808e94ff16742ef4a79898e1232539ce8d09151e2661b87891876101c6944a6f8b461082534c42b0b92115a519c43d07ed1f9e07283c71465020e04187e68f5301e43d44a67836a1c2252bc05b00ba33f2485c061008a242a515c42b1455293673b85c71bfd23de53e8a830ae629d23ffc8f711fe15cc479453d8b4214f43ff836e9493180423384690fe63f4a446c5fb0bfe15a22b8c77d0ae121a64468868946f1edc78a86ae913f227c6298167188d0e36009838c9287190434f81de8a7b250c29e499993322204086894492873f540fd854490ff0ec4035410f90fe043c0868942911b06b44464a1d9a1a33c42988d02937f))))) (q (q (q (ReplayFast.packedGroup 6 0x32418d439f819a30a21b7c0c9016e0b0218dc16310050bde07e813306110b3e1b785d2817b0bdc7ef82f70d8210240f981eb03c60bdc3ca80a90c2625ac05e832f06661644111831b073e18fa05ec409059e078c4b583e5015202f45c8908888130bdc75f42e59fa22a0a167c2f705ca0b3c411833304461caa172c2f71fbe0bdc1728332869b240c4528a2b0812286a172c2cf04460bdc411839d05ee0b94411834d0fb90e7e1cf8636869b0bdc16780a90c4e134c27781f3214e088c30a834c8fbb0bdc167882304461f7231bc6370b491f7617b89d88c6f0dac1f1461586de20ca172c2cf03c60bdc0f8896b05ca2fb41f2c1eb17f90dbe1b783e50ae62dd21f2c4e714950dbe52e857314b50d362e9883285cb0b3c111896b05ca07c40548613005604945c8836d06de403c1a683e486df0b3c0f8802b024a02a4265896b17220db430982e504460f8c1a6c3a1069a189430142cf85ee3f7c16742d194ca139c52a42cf85ee0ccc054836f0c4e0bdc17482d10c260bbc2fd85ff059e25ac48586371dde134c5138fd10c291e2e2db878a86df0bdc4b580a905a201bc17482ef1f0e30ec300836f09091e2e73f87fd0c890dbe05482f705d217ec777896b05a20bbc30985ff059e242c31b836f0f161f4e7e888f68f1702a417b82e905a2184c17785fb0bfe0b3c4b5890b0c6e3bbc24e85b70ffa1e2a31bc3a118dd0b4617b823301520bdc174896b055a0b443138c370c6e17ec77783a109a60f9a168c0a905ee0ba42fd8eef05a227b426983e885a30bdc156863705d20b3c168896b0152313c61d8c328f3740f4039804505dd18a631482dc8f2323cc2c088fe8f171914715463785d208bc16782128c53319c1c745e189061ee22a4c4db1809104e6d183bd1b350be64df814711c50b76634829707aa0f2c1e78bf285930e242094263939e274466341cd80560e3a054c1cd05ee02a482e82ee839b0bdc05481cd02361e5403940a9839a0b742f080a904c60be42a484d110460cbc287878d214e3e043148c47059115263c887dd1765098e054854901520be419982dd0c2618dc31f82630b4918de17c8ebe815302a42f0461b9a5a40a45da45e185ee208c1ce424f92fa093c4f24413852e0af6302879a852f2fd414b83c70792303a14bcc07079a39d2127c9f913a611344f040a9839a02a426a41cd85ee07320f4c8131771073653481cd0f2a23120e6ca690f1607a417482ef12d60b3c090905b17da07341b8883f130a16920e6ca69039a07a41748601090a132482d82ef024217fc3c58233057a150431b41e99fbe29a414b805512d607a43c5896b14d20a5c02a8413049e2e2a209c48305d625ac2f087dd0826416a14bca6919061e2c0e68a690c36048426481f303c61f4c14b905b0c6f18dc62b47d394d2078c30d812112d62fb40f9847f0f161f4c11882ad18ba3ae462b905a8fa7085419946379d721ed45ee41cd9d7e0b7431b8c7f039a12a40f98103130e303c63984710fa531e663c8c568c6f29a463f863703e2078c7e88c8912d62fb41a083bf13f932265348c7f190725ac5c88484895312bc25441e983d20dd45f64c7f839a135a63cceb90f6931ce25485b7188e39fa4c3c98718d312bc63449878952261c2778e7c97db17845f64c6f843a25ca636c5f906a5282e6988d1d080e30fa259ca0b142e28ec2598a6097b33c645ec4bf59c9a39141e98bf498d7014c1c74285805a0e9a13ec27d050a0a0c6f64c699c9a303c1e48e7498cf0d041df4c65805600640924c639f0e0bba62fc2cd015a44f40298bf898bb14a42b78df506a5261e4ef84e713c50cb601a803300110a5e118829706591ed63da898698af169489d841a983b0b9c24581890bf217f41d5821709e92f7e7408df70b1e39c250aca15183a0f4c1e38bde983b2fac1e48e12918b40f4039812105dd18a63148c1c8fbb120c1b888c4849f2e44242848706e204643ee824e989706d40848926949b293473f8e030b9239d2623c9ef13f530765f58e23077a38622e9c5d314c507363c582f91dde17ec75f86c11d92073433e4bed98160baa534c78b17f928ae53281a51149174e2738a52862b0dec2e9908d05ce0c5230ac6450c29207e314881e942b388c5f283cd1c1d27b662b82ee9377343c68385c919fd20366ad8d5f092e33722f2c5e509f216cc4f641fb83f6203218ac1e9002107ee0fd801082630c5409882f2918b1f7417547cd834a23121a5c1a310cd01d675b807483f3047408b880883ef0d2c0fb80ad0f9a07e2428c44f0b9918562db8e26897b126c25e84768a7f34d47b288ab19b2303c0a38da88a7b166430a853e80ff01fc1a5853c83832fb40e045ad83462142101c51f0b5a080a032c1f300c924be7c0850e90cf219c0d6888a90c321840d18e3b13751f763008c4a8c4f1e4460e46058c4e18122d5c0e514d1066e30c8a14804b00940cd4525876224ba1b9c3730fb901962d5879100c90dce29283728f2f119c3cb43298c160ca248ec27b14552386012891c840f06d41034741878623820cdc0170e8106160708184830f061c0cd42a381c20a8a497c3d3125d07e603f81f8896b187425a486190c206b44424851835a214240fce131c320ecc71140a9823e02a43c882f7103e0b746234c5780a63e1a411cf65026e0b44175479d90f61e722d5c7910b55) (q (ReplayFast.packedGroup 6 0x1384540416f8a222fea0a2cfbf1869024e037822c8043049417d912500c6024c08c849d0041046605e82cd012e04b408c8071028a15bc3e185bd0a2105164b580ad0e420b341d083a30b22144438388e0823302f4116836f07ce14441d184f8812702f4166812d024a02b4083896b1fa20bec03181c10232048410880930bf20c4453a83090c0e055c15e856f028a131c4528a6502de27320a2c311060e08d40e08fd10dc2286c16086071fa208b414e8903114a022488e4093817a018c166812d024a02b40e082f705f6184c0a284c7090618fc2d28093045a1a9c1ee841b0ade1f0c6fa40939fa2024c14b8ce31a2634442e98cf283831d5489e8bf900de08b42758093060d051605e82cd025a02b403181c10232051415e856e828b018c12780bd059a04b40e0896b015a046409082110bf20bdc0a282c187b612120a2c22d012605140a68143175505165e3814519c5093e09280bd059a04b40e0896b015a046409082110bf21b8417d8613049e1f0c3c38f9d0abe16f427482c109fa1192127cc1f05ee04b47e8856f07ea286c127822d07b629342048b8c849f024c7188c75080638ba108c2bd1855070605682cd0eaa317c89e8bf900de0fa2096c211052230d208dc26306b204f43c4410986da302a052c4b109d9024e2398f9680c7049417d806302063f442db8645059a024c0568cdb044a07ac76481c11825024e05e8063024a0bec16680931fa219142db816502060b9c08d82f71b7e36bc69d8141182643441138073190e381c239878105d1024e09282fb00c6040c05e8fd10b6e19141668b7f0126304c8688227044a087c6438e07015a36fc6f482f7008a06d40848d3b00e6081423982e88127018c09282fb059a3f444fe86450b6e040c0498e51014a1e2c09680ad19b607ac76481c181fa04f469d412d890604b2052c3d11cf5024e7e886450b6e0f2473d4063824a0bec03190d1044e087c0498fd102fa4344022811f00e63e742b791271d6a131426a841b149a27e450b85d11475024e0928063044a02b405e812505f6093c0318225043e3f444fe90d1008a0b8c03980b9016e02ec2398f9d1e0e15bc0e0809307ea144c2f08a7514361e240528581081102961ae80a4838315bc18382850485029650589050811018e05281eb015a02940e080630c26047c74c8388814b018c7e8812505f60b24417849d05da07041278021014a27a2164c2c900c50bb60318fd1024a0bec08f811b0382135475a8475077e27a2164cfd1024a0bec262802114e9070609282fb00c607042594063824a0bec7e889fd049e136416481eb00c61de42d782ed0bf617fc231911508860d42031c4d90f6a0b240f5806305ba11fc09282e3017a184c155822d055230d412d905a8593093c26c8fd1024a0bec4fe82c90ae20292231c7bf0a1d029609280bd059a02b423181e3042e18147d580a48c0b03343cd8fda8ae3049417382e3024204642418481077e09061a080bd0c2625ac2b882ab10320e9c0e88241185208b2164c4d9024a0bec7e889fd0f6a307405684d9059211fc090812505ce0b3430987b5055608b463c863e814b201c05244d9824a0bec26c80ad03e22f7426a862889b3049409682fb09670dc45ee44638c26121c1df85f90c023be43be437189aa0b7217cc43f0a1d0af63c3831a852f04bc4d8424f824a0bec12784d7020612a43c5424f817a049417d824f044a184c16680ad008a01cc05b8803052e27d408f8389144e136415e8fd109650a5e07b80b702c507a617c81e91741093e14b812505f6204c09282fb09ae0a5c09282fb06e2118c48388c70ae20d045ec83bf049d15c64b58c0b185d093e2548605049d118e16e8bdc86e30b344b58125017a2e3c3a480ad0f4a0b241b88c0b041e08b41b7831a859304944b58b8f015a0b343d280bd0c26118c1078570852f049417d82cd052e0b9c0f584d9144e3b2407e868a852f049417d8a2709b20b2430989f5015a04b414b8bdc8ae312142fc831b01961e1c2b844b389660a2c722481389ae20ba3fed03f0bad1ef6024907d00e51d3e1ef822e88c704843f9412d98ca31aa092c2cd1d7e049405e87bd025a3b243a7815f019a118a3e1c0cd0f863fa23f1c56f1f3a0b023eecfd113611ef609282cd025a025a3cdc0cd19011b062948c6d0acd11be37c87e31ff21d4c2374637817202ec2df42eb9fa22732160c28f05810af61c482bc85d3040c5d1428b85d20bac517422f84660a2c11746279fa229f2175c35b06be283a174c35d06be280a092c12505d218e417582e90a263f4430ac49d147e1ef445244659c6e37ec6eb8e31001638b2174c2e903e207ac17582cd18010e762558a5c85df06940d189c285d30bac09282ef05d2318c0378f6508ca0e722e9c53110c111962fd8eef09a50f963d98c5485d70b341758119017a3afc0f583e50e9d102609789ac824b04943cd88bd081104962328eaf0812119416686c11d7e07c409684c90249119616686c11d7e07c40968465024b049407b8ec888cb3afc0f182cd025a02f42e98ebf03e225ac0f187b308ca1b0460581f3090a0d041df8bdc88cb13541668ebf03c604b405e84650ba71d3c1578231185a23f2232cebf03e62f7436084831429102620482cd0259102620485d3017a3abc51384648ba71344204c0bd059a1b043a7811907cb) (ReplayFast.packedGroup 6 0x222a0f3c5a10a4e079c2a1411b94da046c85a42af914e11c420c42a18eb6164a0f6c57b03d90a5e304860b12750216042841c8517412479342858c0e11ba137c86b0a1106262ae818884a33c1c4f9424f821a212a120c55d0f2d07063e981c0835f04740d7848a842304741be848a840725bc2b9896483db07b442841fd88ba18742f741f98e5211da0f6c64b0969025650d8361147d014602881fe803f08fc00f4057812a07b4037837d023a015a0fbc5850fe507ce04c901902f203dc39941f181ea12e20f5c29d0b29078e0288f6f0245073e29581ce83b72e7c31941c9804207220c8c2870321056e1da815a83ab038c2a841cf85a607f20e5c321184503560c080d4838341a44028a7682df42143eb416b86c20d744ed414590b6022449a413181b21ae2096c5fd03f2122a092c9e308962832090c08911b9046e5078a4507de29b208ccbbd20ed045689e81051d2104263de822c817b1cbc24d40b38a0a272a056c0b300e5028e14581da8143181c768409d889e112c439409b82d6235c00440939db2379a041c13b175901960d6806480ff26842bc899e80cb068c422406385de21a2010c06317620082031c2cd12d60084031806503e614f2032c02100c6184c04b812505f6449439f87b080c7018c05e8065059a0c8c065860500520c6a032c02100fe0afc031812505f601943e580a10caa026c083808280cb049401080650107024c056406580fe018c1668021024a02f4173875511fa1814032407f824a008435d809d0126008403182cd12d6049417d80bd00fe20ec041822d055e18942898c35039e204204ec1250042024c09282fb017a008435d8063059a25ac03f8029002e3f4404e40839d0e020a03fc8fd0c0a041460d40638042184c4008063004202f4166812d012e17942874063804229fc0318021059a049417d80bd025a01fc2da85b3186a3efc0568065020e44dc051865501373f441a6407f817a0b340968063004204942b7807f074617742898221098e019203fc021024a01fc049c2210bb901fe05e812505f63f440318021059a04b42b783a3057e02b408380650242026c1a6859b1885019605682cd12d620ec89e810517f2206c049406380420b344b5861300ca018c0f582b50b3a09c405690d1009608b42b0865f0ab61c046134063817a0b3401080650b6a30d42d98fd1024a018c17d8fbf048602b4207802d0f320fdc0518907052e1e2450d40658042184c4008021059a25ac05e812d0ade1e640328f990b3201fc401831b0cfa00a400a8bce80ff032c142810480cb02f4166812d0ade049403182fb00ca1354262807e820b0324121887a813b135c2548063063613bc16880b71b4e34cc0398141181901fe17382250d15019616680ad1076319430283a680a706b42f44021824a0bec7e88a831fa2049417d8021059a04240298065013a01fc082864514fa2a0451f89030a3e1824818901d20bd041601081f30c9225ac05681151012072c03f82cd017a04640968104813b0084029806502123f440f9812505f6046c3228a7d150228fc4fe84bb0262240c04e8235129240bc0fb41318af63f4451f8609037d046e01081f300ca0b3409282fb017a0c74846851b229a025c89e860502be1354137405392d600840f98053026202f47e8812505f62a0408d8a7d0a3e00840f98645015a0b3451f883b0c1223f482f81c1046a0272029c109024a0bec7e888a503462a044d8802103e602b4083805313fa191453e857b0a3e187c0ea8903013a08d42c9876b0ee21da4343875d0dea1dfc2ab8555064e0d2417883b9029d04c61bd8642823700840f980ad059a25ac09280bd0a360c5409681c080a700840f980ad059a02f418e908d0a36014c3dc812d06ea1e9415e84810f9215bc05d80730481042605e81251fa20bec4e6410587be0f643f1822c80433f4409282fb150602f409282fb0042041404e8235048a3f4432282d70fa62a0453e883d14ea20e44e689b10a3e24a4413861f0ed61da43a886df0eba1dfc12882030aaa155c2e685cf00820cdc21381b50542077434f90450e960b2c098409d83d602b416680bd186a0c3405c82a90d6a09a40ba809c820b3f4454191250c0e3f443e98a8114fa240c4e690550ff1020e1068c3480c703f440181990611008601081eb017a3f44031812505f625ac16680ad020e05140418fd30b220e843ce823514ea041451f8a8114362954836851907de3fb4393410581320dac5374083804207ac1668145024a02b44b580bd1fa2018c17d80831816048408487b3074214a41a9879d07d608d489288171501020e0928bd9059a02f47e882fb00c6046c3ce81050c2a020c2b7821f07cd020e3c38f9d01061432082cfd10209051629581fc8237018c1d0802103d602b4166861302363ac4155410589a6041208dc12505f63f4430a80630746049401081eb12d60b34056811b047a02f417d8bd9028a05bc03880cf0e0e14420b7c063004207ac16680ad12d6046c309822d04b618fa0a2cfd1020b289c082411b861a21ec5fc82b301250416435829719d10086092802105c2085c11281f103c60b9c0e9806305f602f44b58ec90c0a055c07e814501921f0c2b783a10fe2041427c81610ade3b1c05c8fd1013605bc1ec841b0236286a0b7d1251fa205bc19a848907ca0d541688a551436))) (q (q (ReplayFast.packedGroup 6 0x5dc0ab865514c20a2c528407f94fa15cc010873702362964255807e8237008453e85730e6e0bbc37c876d023501fe52c8b89148901be037857f025e15d2037c12f00fd004601080f302220d8c0868107029204ec0a38fd102060d9453e83e506d627cc0818a7d004e0fa403783df07ba00441f5821d041a087c2dc8cff1a0e28742e58a7086d7121c24680b5176a342410f836a87d713bc1678d230a9e33ea1f4c4ef059e2eda1f2c89b11290d961b28a7886d72ed467c83db0a9e34821b2c4c7020222645da42ef82060bbc1b1cfd1121d0d163a28fd880cb01943e688408107024c1e983c701062e6219dcce5179204f4650432980aa072216cc6070c76028436c82d884eb044463b42379fa223020dbc275036e08da150c34506d50a3e07f8136839f07840e741fb9fa225ba08ac6010229079e0f381fa84ff11843b9416da236076414f82550c161b4c16f816d0ddd097612e886f112109762bb857b112509665538b6b076e2d92073c0d901cd08ae465871282e70ca40b942038c4623b20ffc4cd201d06ee0dd842f086e395a0ddce55086239a20dcc13b175d06ce28f82a10aa906567b289f2830f043c0ca4169833a13e20b3c04306390566868831c8267012c07b8175024504c6016801903fd03ce24f820281e3037411c80370f5503566f08e7b0aa6397203ecde30a9e397a03dc0b9051e24c203cc40d030a1b0a011c07d084a1004756401581ea0114099400f970e106a000cd59000204c45eb801519ea050c09d8dcf195e06cc0c380451b92371c6e683370766109c01080e31ba603c46a180f3001e31640b4840701ce1ab401180d500f6140433b89951b861c7c3f3400f802a33d409d8caf02622f5c02280010286373c0c38dc71b9a06cc6e483370766008407180f11a8603cc03c84270306016c007807b02b2059c3d6407b802a33d409d8caf02622f5c02280010286373c0c38dc71b9a06cc6e483370766008407180f11a8603cc03c8dd300b62c941118db1008243f437d87030c8201ec0dc81bb0c3a1254750400f9ba600041ff809f048a059c1119041001e36c46e0836106c606dc4a141679ba6370c11585cb05c609745dd400f844641046d88dc1008214c40db800e82b3374c6e185cb08a61c64346815881e303dc091812902ca05d42368c590047101c1b2401581fa04c45eb8f65195e05246e788c9000204dc00a807307ba372402f8dcd084e038c6e983b10056008c01481871b8e350c65780f102ce06046e8850101ce316412c8f191b89096603c83111e5609fc6e18dc10e5a09620c3c3df009229cc111846a82670084094413180d2051c6578f651069039e2038a250d5901de07381788003130c000407189f612fa000c0011b9a37442808d58800337440008dc900e231646ac807700be3734204813103aa04cc5eb80eb07e6370a098c3e91b9a10a40998bd701d6370c13c82751b8a370409887190e1e19bc1f28dcb0676100c347818687cb373406880b907d61edc6d88fbf048a0c0c1f2809087d70ffc2038dc7068628ca1f4cdd507d6370c6ac80eb17ae02dc24b83e919e90fae03b805f1b9a10a420480d104f616ac38b874b0f52063c1f543f38b96374a038c0e901ce08c2000cdd1000201c47638dca826704cc0a38cae87cb05a46a1413380d202dc1f940719b9a10a405b80710e361c64332870f0cde04cc6e180e901d631646ac840304be0f921f9cf07106904ce2048dcd04f209d46e28dc1026631641f98dc701a62ca45eb43f387e6136c0c3c3031a8504ce0738bd71ab2051c41a8133195d01c62048dcd01a211442018c5901d201c46e140019b9a374421484090002316407380e91b8601c45eb80591b9a10a406887170f5220d407e8d42826310240388dcc800300046ac40718eea374a000c0771b9a374421484090172103c0c3805900022f5c0758dc300e2372c0988245049a09246d88fbf1b8101c602c8bd700e23ae2207c4091b9a034405d871708a2101c2018dc71b963eac75c8dcf07b605345eb44099b9a02ec1d884091b9e0f141dc8dc71eee3722204cdcd017610246e983c71f56371a204cdcd1b920eec6e943eb9a8603f467a43e587ca20d21f4c14707cb3c1c657437395ae18fa11ec62309a902065f38081203203dc0f78372817f08f42dd401d8c1602fc31d829d0db24064416801c851712ac14543d19fa2043a1d1c4830e650df61d882c908e20eac01581370c3502ce059850a852f181c14b437b804224aa1b7c36f124615cc490436f8b0215ec4ac42038406257a1b5c47d071d005e00b845486b33f442c5434986920d641e183bb17990d666cb83d317950d4e7e887630b150d467e889ac869b04743d9434b8346263a056c48f1709004e00980ac8693104c5e94145828a22ca193cddb092233da191c43305d90c7637b817c8397218c0e581a513790c6e43381a50696270218ac4dd09150bee01082fe838b071401081fe85f307647c642f78c1620aa177c4c706690bb606e82770e810ba61e1858885c7039477e8f3d048a0ffc021413f8d162774171813f02922e92171c9dd11d22e52170c2f90ef9073600a81cc859b443c24442cb994a2f3409e8ce685930eb41d580bb14410b060c483aa857f330c65b40118f6600441ef8486857b00a400a81fe856722246d18daf0b9235ba04ec86d013a) (ReplayFast.packedGroup 6 0x1ec0428101004a281c1c480c50c1a089c5a983cb078e13545b94025818a183c308863d16ce0f1c1e98b5f004a2a72080c085010e008c062860f0c1a184431e8b7716d6281c1c48b65078a038e26a8b7a810b008c062808507860edc0718b64810b0214075caa701cf089c5ad4085810e008c062860f0c2218f41da83bb16c22a84012c389039a009404240e38512008c3088025048501ee0438023018a183c308863d00f60e240e68a0701c6039c1e1802501d60216024808481d72a4c1258a8e80f7021c01180c50c7a01ec0758a0701c60ed407340eb8046183c30686110201039e58f824b1679038e58c824b167101ee58b824b166d008e4a5860d0c22184c03d82270046049c1e88ac5150e05040a6846315aa134c464850e804701ec11383b10c1a184431e861302ca06c4546802301fa2a240a18657154603dc0ba84d307462a1421084fb15360f8c55080e707ea109454f402380f6089c10d81b1152201745468221151e03ac1d8860f0be617c430686110c2605dc5458179020e21e40c9818101d22a240a18aa309a613ec0718aa10a1e1394146856d0ad20f643e38a9b153214c417882831316264c0118994851b18347c18a9d0a9e189a071c0e3154106c603d822104360ec40d88af515ee0a340c98add0656037c582432b836a183473686611e1a081457e832b05f50a365628177027a03f456e41b18282051c0d8817701fa2b0a0d8c07b029a050406d816504420ec430686110c26064c5778adf09a639b427d86630cce19bc34e81b101ee05d41d18aad15d21ab457641b181b605943068adb030206c40f8c32105f5064e308861301fa07c2075c6110c7a184c5858aa708ca051c578837301fa0a3203dc07b01d62a5c57d86110c7a184c22a814703260d8c146c0f5081103ae5ad85f30be208741118001162a03ac5aa854f0ada183c3068a7d09622d64228819507be2b9c5a9812f0a62267a075c60d0c220f745f78b5880f718345ad807b08da03ac10e80011fa229f4235828c80f711b403d85f30be208743988a1888db2bec31e8a9708aa051c783836288d7153c2a68b5508822d72146c28d019d115622a8ae688cb05041138aa688a31834308863d0c26049c228407b8be617c4066807a88c71834308861307a22b0a146c5f5051a0a241834455952e050457d445187a20d8a221cb77154e031449f8f3507922d921bdc3d316c10d2e5488a9d0aa62aa2062cbe9018a3dca0b5c49d0eb103161bd844313662fa40b589eb17a227ec4a088cd12fe0d2c062887086970a7c1a540c582d627ac4a0809717d2452c32d8107018a276a0b5c16b119a182c63d897e82d7168c5f4895302d627ec3058443136627544b489e282d7168c4ea8be902d613244bf865b13b505ae4fb851917d2254c4bf816b0c4211441aa848508b61fea228c9fb17d2080c5d389f082d7276c0b582748887110c4fd8be922260bf44f785b712fe26946a3444389fe2fa206ac28512ad0146868878f02f9011e0238051001101f603e80d4886f0cc471987f68693123c5d4407d80fa15342a58dd88373024c0f4834907a60eec0dc8b9a861f167c38842ef85860c3a001c00305dd01e6001807885c7000c171443380061f920c8c0030321056e001815a830b000c0c24273800609ca0eac00303a910c6001891c8853000c47a44178006193a209c0030f750da600186828163000c0584317800619ea17cc0030c990b3e0018646850b246429c41ed8f360c5a0e7c1d9210e3ef20e3c1d9050906866308a2880ef007c396405785f2290c7e88a5500ee277c0f681db038e265c010894f102a13bc1b48a5303422394097887d0956220c02b819503ee34cc69a81cf059d06867e88a55038e403c4dc82f9148601dc4ef81ed03b6291c010894f132e0a7c7e386d103410da617c8a4303da0084209894e85f33f4452a807713be07b40ed8a470042253c0e3899704a6292c47680c50bf2041c242908106aa1b543a9853305f2294c53f88e483db288c0108c61129d071e010894f132e3f4452a807713be132c0e3407780ee3f4452a407780ee00844a78a23022211742578997058a18840978981112e1b5c342872f0e5212f203bc07706d226e203bc07714860bf48898fdf1496294c0f68a4e86d301dc5218021129e0c841b48a530827265c43e8bc511050da64dc8021129e0da42648a43137206b4306860b132e21f444189f50826290a1b4c5c30042253c30584af00ee290c0d68997082e04bc43e83691106291c0ca85811a6901de1018a4b073212bc4cb812f00ed106e088880e882f290c5298413895e24dc504440f881e092c1268b34881f2c441248b12881b0cc479844098972049a173c70505ce25ea1f9c3b1143d0fae01c86e887d33cc405a43e5882e05e40be80f70745000e7e88002877f131c0fb4003800620f21bec1111451000e01080031ee50b2e5698acb0b922b62080cfd1014501de264810106fa3482039c07700e5024e04982ca80c73f44031436b8ece24a4540402f805e1fb44844365805e4194091401f803e025a1b1cacd0c7d0a3e7e88902816b02d4147860282df05bc7e342ef80ba236216ec3bf08e20b72145c02112e108361d583ad005a15920c4c89d022628d208dc189074d01fe0398049091500460818107004203cc0888363021a3f441f2801100fe)) (q (ReplayFast.packedGroup 6 0x18443099027150e2a9c2e580999fa22532045c007004608b41d8860f0c22022c04c8a9b15421f441a08a9d07762a9a04cc08b15420f1c553408b811602645b0818116ed026604583b10496183c30880070046305475a408b8a4a012e00380a2808f18443098126801b008c5a48a95000e2c8c49c800d0cc619bc33080590046011c565813d15c63c645a0828304e623245a640478046183c308861310f2049c0b28047156e00cc356808d16860ffc1c840478c22184c01184a701ea2be40a08ae2801b008c30786110c2600345a180471cda034c0358b13156e00d45658b3f05ce21e409380990721011e011800d1686183c308863d07620ef41c48b451222281a003c0070046011c5a4821d0096091c7438b3a8097008c003804716ee037c10b863d188203aa023c047000e022c0638e8701ce03c4079860f0c1a18443098011158e012c0948af501ea050456f40f380463f44306860f0c2603cc0ec8a710b9617145a88299042600a4011860f0c1a18443098011094e2b2a078c023169e2c7c1238b3c818f001c743808b0046011c49c80070c7a09ac0758b4f163e2cf406383b1127e110c8018b81205a2dc2063c023000e18f4045826b01d6031c02340eb8c1e18347e887fe818f008c5a78b1f018e16dc5c040df8116008c119408b8386001c2fa88fc808f011c10b8a96808f001c5538fd10c1a183c0118a951542172c53886130c7a2a3c62083e0800f001c553802301d6011c00385470c7a2ddc0788b810ac62dac49f80df16b6085c04540f18be617c42d381210acd03ae023800701d603c42b18b77170204860908b1f042e2d6a090c5c904f6183c30880c707620f245b2838912220ffc51b8ac0818f00dc30686130b9207ec13d860f0c2220dc06381d90cd629c4516871f0c3243fc2d540f1804603ac49c820f008e001c2a3860f0c262ddc5b59117127e037c21385a706aa20a47d28b1f006e031c33086630e061a844698b71123e0a4459e81ab01e23ffc0ef40eb800e2a9a06fc93f07c60312045c271163e247c01b80c716e23d3479f4047800e008c5a74007808e008c0038217167d011e0238023000e2a545a483d30a8e2c4c50283530cd1011e0118007152a2d241e980c501be151c30686110c7a17145a88563168a0f8c1f38427093a011c10b8fa51626281401b86610cc63e9c381866f0d422d1c3bd891f067a2adc138829101ce077c0ee808f011615fc5ed8120808f008c59f80078a8e03ac00385c70b962de42b18b67078603141f180231272087401b8e6d1f4e198c5b7866f087a247c55e87b707fe433a003c0eb0a8e06c41d8804704f6064c10b8359004624e42a3875f0eca1c0c335806b1cda001c10e8b210ef6158c58c4193808e09ec2a380eb03620ec45ab819316ba1d7c3b285630e0619ac5aa8a01000e1dea023c54701d606c41d8860d041e184c0fd80231272183c10a821d03e208cc0c987610eca1b1c33582a51402034c1228035008d07c61d88023127218341ac87610d8e07c4153421d9636085c5ab4215806e031c41b866903b2161a0d8c60f0c2203140c083c307a62d9c5b08eb50ac60e24488805516f20ffc55e81b1163503ae30786111542172c07580c503020eec54d8a9d0712244475a856307fe2a1402a8aa9151e06c613d8a3681d72a842e5854703623f4455183b11542172c011860f0c1a18f4309858b14e21d7c3818a97042e2a3c07583e107b209c454e891f11a62a7a0d8c60d0c2202920c9c54702eb0ec41ac41018a622bd2075ca8f0a622a6a073c023081e2adc55882471569038e306861109a5028e011822c810b26a44da407b8a9e29f2012c1471615008e011860d0c22038c04280c501ce009403d84411eee096454d408580f6008c012840b00322922012c0a301ce038c011860f0be617c4306856d02060ad40428a9d16ce088c0808024810b008c07380e3018a0eec0428aa08147038c05140e781c603aa03dc0e300f6028e10e821b152d01ee0ba80230c1e183431e80a3044e01ec3fe810316b501ee0ba807b00460314307860d01ce040c4d482b514fa160c47840e781ce028e7e8817501c6008c306863d14fa028c157834a82eb17cc2f8856902ea445a051c0e30046183c3068611014505d631e802301c6183c3068611043a08545548aa7151e3f440ba8a0701470e240518a9a82eb3f4407180231d722a7c307860d1222431c54d8a930a62163c53640e381c6008c31e8eb9032605d450341938c1e184401183890361038e01180c50c1a18440c98b6b0782038a0c9c6110046031430683d5078613545b4407b8046031430785f30be21844309824500f604c411187d1042a13d41d5819284b30f2c26a8aa28363008c062860d0c22131426a8b63079a2dea0c9c259032643d454e4193876a0f0c54d407b836201ec042c22716ad01ee0d8807b010a008c06281931542092e5b383c316ed06c603d8085048a008c06281011336064e01180c50c1a184448883708203008c31e804302023ae40bac911083104061138b55044e008c06283bb16b5021601180c50c1e184431e8abd010a2ae41c48a07083a2aec1a183bd071e01245424085804603141e38ac080f701ec04382450046031430786110c7a02140808025140e0e240ba818106f62a6a0c0c3cd078e2a820bac60f0c22008c31e8087048a) (ReplayFast.packedGroup 6 0x22920c1cfd1116106067e8885882e73f44540415b9fa211d468a8a74828315dc062413d837a19d2094c31500e100ae80780c5127a012c0ac802a82430d6c06241159ca610b40dd40559282045432a901305fa01540038a7f00ae143c2728a811436015453a80c51506112c1ae83a8822b3f4480982fd0a1e139451f805709be26c2087c4a1018904260d1810d02e5040e0148bce81d707e436b40839c22383426d8d488057143c26483b100561ed401080831ef900ae1d88f2d005603aa041c87903d2024c04183d3078e2f22080c1b90189037e60a822d0542037a07ccbbf09b62fc2079c25d018903c63da80c480331334062801901d73df43da400180020ca205ac0010169039e00082e081c700041a340e18002194a06fc0010391034e00087b0818f00043be40af80020aaa052c0010529028e00080f881330004492409180021f82047c0010fa9022e0008f0a810b0004133407b800218fa038c0010c0501764f3805c80df188417a406b800227d202ec00100ba19544fa405d8caa3f447cc859f05a229d4303806b093a017419a406b9dca1d145328ef5114901767cc83770b46121408a8021002d015625680c4809700041f2863e806b207c06240318af60312012c4c10189008e10883be802b076416c401186ba1954062400d88960312005c35f0189001e74c80018c1a18445f78001004618f42ec800b0002001c30785f30be21834308800d004a2dec00a8b5915aa087c2b48010804b001c0188225004900c6000800707ba445c307860d0c2218f45ad8011002a0d8a012c00707ba0f7c1d88001006200945c040318002001c1ee911707be008c307860d0c22004410f8015010a0b2c5638f59159d00960038b6b16ca2c7c10f86bf16610036306861109aa0004003860f0be617c4306803080170004003860f0be617c4306800b004a0034018cb7b020615a410f8b58804b002c583800100162df40118b4b16f6171c1d88aef00b609ec0038183004a0f6c5b18b73085610c420382e3157d00965bd800116fa18345b491170a96189a005c001000e008c31e80250bb2445c01883b107be038c27d805d00aa00d42e3800b00962bfa01ac0230c1e18345718b4500de152c53e400b80aa001c01a8ae715d62bb410f800b15c100d6306860f002201bc01a8a7d0a962d7a02ec00100462e045788b4f16ee2dac585805b030609ec2d580e5084e1c7c1b44047808e055202ac001000e008c5a88b7915e62d745868b6d01ca109c0c1821f11f62cca025c007160a2c0457d8427066e152c1128101052500d602d85c704f6001c308861301c2060c0ad8b6715a210ac17186fe8063000488b80230c7a1764307860d0c2203140818b8115e22d3c5bb8b6b04f610ac02d85c901ca0ecc5b2838907fe2c2c0c184cf082d0096003860d0c220f7426a4001800e000411280311fa2000400380230c1e183431e8035043e00945a58b1d16f6012c1ed85df16e62d8c2e5853114e1012e5968b7b0be617c43068b690ada01ea012c6110c1a0094269404788361a12012c0250a1d00d6306861117dd00c60628fd10002001c011860f0c1a184431e8613044a43440ac8271021e011c0c38ac71596093410f803106e604243c840318c7a008c138860f0c1a0dcc5638acb159e0024298824d11e5009600080230f1a1032000c60d0c220004269891b16b10006003860f0c222d5c00080c516b60f1c1dd8b5312262d52000cb5b00462cfc5ab800d09f6001c307860d0b96144c1ee83df16aa2d4c005800104322c542988fd114e1001e003800d8046251a003c00700aa003401880350b96009201ac147160900c60038055001a1844309804b00622c14569902701ea050457640318c2218f430985cb16160dcc81380f502822bc2003c023000e08c4306861303f6008c02a893901160034003860f0c2200c413b8f3106420cc4153835106221b1c16286651e3639b40358005006a00e4493862f0c3e1b3c36d82f302822bd45628aff10f2049c17381f3135500c6011893916563cc457b802306420cc44a5803100d619a433586cb0e3e0a9c3e0856b015e2ccc597845700e21f1a018c60f0c22184c0188035007200cc01b8ac9164e2acc5878129024e04cc1738be71ebd01560488a87011e015454d800d000e2a4413b805d1542022c308861310f2026455280a5155210ac05183ff080210ec54f40a5811e184430680c7014a2a8a063c08b1542001c548805d001a09dc0478091150e1844309812701322a940b28a970046183c306822d09a60b9c27d8245151a0a8c3c68a9881472a5c047800d000e2a4413b8aa101ca022c229871d0d960a9c1908f308133075454640918132023e006808f15410156550800d00aa023e2e58aa680ab0034025805501462a140638007152209dc55080e50116183c30882a50d8a1b34337871f0122078404783ff08063d7c3ef8a9e811f008c31e80a301162a8400680e500962a1402a80c7000e2a4413b82a50d8a19bc366871f012209b4328808f0f9e10947628aa9153e151c88440918c1a184c0fd860f0c2220c446d88ff07fe024462d8458818f183c1228249038a2a4a051caa701462a8448f8a9f084a012c0068007152209dc072808b0c1e18442e58651054a0ffc36389ab1e3e0d0454e854f11a5028e025860f0c26091415e8aa1001a)))) (q (q (ReplayFast.packedGroup 6 0x6ea00ac65900220364012801503a6202c31387f902e5009606c805d009a004200dc01b00490136018824e804b0e4c0fd401b8de2008c37c860b0f3e060200ac29f0022036435e8255010e0c3a008c109048a04fc01280e9002a018c0d88187224a02840dc81c9020a181c3c28ee70d2e1c54008912d082211140264015802a195406c40158042256c89281090036028404a82470029042600d828e8143006c010817301d2009489282eb030e256c14782e103860282082c0e905d50286892810505c902260d1863b0dea1a6487b810903f5013630386f90ea642e40268887014240e4072851d047500460c3828f0372022409f80e905d60c44892860701b200440d8863b009a1a6411a817102ae00841778210827f0a3c89281d9049503a600c80e8823f182c4ad411389de3882074c0e90042256c0d8818710fa1f72082c95b02da0a3a04fc113013d036612580d90fb9031613380310189040e081829505562f92081c2dd17d5038e15782a117c100ae2ff85fb0ad211044b9401b8042256c00d860b0f4e3b54015818681b3196c0c9409585ae07140de90cc811704140b14083848e392202acd511cf2136c7374051973a33441368cd4805f2e7466a8295199500b660184db1811009600d80970042256c892802503b2008c0dc81730c2e064c00882d8804b006c14740238036056a00ec0250bc5006e0b9802112b603a402a82eb0036015c230815712824494303841f0372008c188801c8047015c230801b00ae055c4a09125005a0c1c161819b000e05cc30385190ee61ce4011402d8036015c0ab8941224a08d40b98519000e03643b7873d00473a5c0dc401b92824494303805700360c2c1848235058605cc28c800701b21dac0cd827e803703a402a801b033a1e6c27c401b81d2015400d8941224a022c04a81af12ee038c017802d004605cc028824703710146074808b012a015400d81af128225dc071802f005a008c010805700a201cc17f879b03720fe41f782d10746020a028c0e90116025402a801b035e25044bb80e3005e00b4011802100a205ec868807b010a099418f82ff0451038e01481170046040a04ac0070129036683581b8812b05dc083809480a3022c0748055003602dc0cc895517ce1a040838051005e045c04a4051805a041c0748be700aa006c4a09125012a008c08f805105f614440dc8855048e275a04ac941224a00844ad809518ee064a045c0e914fe015400d89410bf218041868235047e05a43c3895501b21a0474a834d027e00bc071815f01161b020b4c60101d20154401415fa24a0784107874d012a070209fc34f07f503a602b806b036205cc0dc83ef0c5a092a038c0711c3503660af8be6813f043c15b402ba1061f7200cc0210056256c015801922961f72025c0d901ae32e2015c1ff127a444c17e8021003200ac31a85f70076049c61287951a2a03dc12c402b89fe07fc010804b00aa01ec01585a4809707fc49e911305fa008400c81270077330401d8cbb08e232f41558cbe80770a2465f40198032008401d89988033143c083817700aa05f401d8197004200641978331086e0bf411380e90a2610fc26a83e30096414200cc10702ee006407e805502fa027c021813f007613540218169017610fc82883e2813f041c00c805502b50066010805502fa0bf480781ff0f2a00ac868809f20a20062159c19709f100ee01d82e7127a0ae48928513093a034a01dc1070caa24f401d82e302fa43443ab8176807700ec28741f1982215245e1403b919200ea036c06d1b2e368c14a8bcc80db01b415182ab17a501b65e582991b3500ee08386550076122c2fc860101ce01b404981f106760a841578bca83e3051c09d8bad055e2eba036c655020e00ec24586010bf2039c2fe893d00420894868817d03e2150403691250276097468e8d31055e3492036c541224a09746d18d93055e366a01dc107127a19540108f7f05d222e4868806d149205f40f8803b1f3a0aca01dc13b007630f461c82ab187d0ba608386551efe024c0f4829905563d9a173c93d05c70084170c95b021a061a0f9cd07027635ea038ce2109b6352a013d00b0a46188c0388375070e009c3f641eb90c2097418d4183830607cc0f542dd8546388a11ec4d5047a3bba168ce1d17c605346bc42cb89ce06c215ec3b106cd07761d881dc83ab0ec40ea40c587ae031215ac39701890abe1d980c485570eec06242a7888e0312152c3b901890a8e1de80c485430f24062429987a6031214ac3c301890a4e1e780c4851b0d5c0624289878e031213dc3b5018909ce1e680c484e3113c062426d87aa0312135c4af0189099e1cc80c484bb1604062425980aa42fa0fcc54f03f1093e8a38626849700844ad42498f1e122a056c24b015a092469340ad8a9602b2125c3491a4e12447324249864e12442a68e62848f0d74062423785ba031203ac07512c508766f28ddf09b6351210cc78f091613420f5c183229608da0e1c1d920ae3dec1aa86d506261af404381eb04a906f60de81d90385085622480c48423432c4ad420f9fa20daa0fccfd105d102567e8809483e73f4412741f19fa210e20f0cfd10c8907767e8858883ab3f442c641c99fa220e20e2cfd11305070e7e888d0837b3f4449941bb9fa222820dccfd1143506c67e88a6483273f4451f41879fa2) (q (ReplayFast.packedGroup 6 0x1562978cd5007e016c0388b9d043608846588cad006e06d4041808709e6335c2a6805503b9021e00b839e810700fc10d8cb1044232b40da8037048a0aa40ef86a50eca07740fc854d1996290466b4071844e00fa02dc03f044e0412029c14d0296329201fc03f17ca020c6bd403f80a6021c683803f07ba38540088639092e044a01fc0110042021c0f98cbf008a014c01f84c9116a049c07b8072807f004401090d118e2014c04381f3197e13442418e0f007e11fc0228a491bf21e3c06880bb016e004c683805b1af6388c27b827b1c4238541d6811b1d72188c094816500ae101470d8071011a10bc180866d030a3822043c011002e00840298087197e35ec05888ab0c72029c0d689b70222245a058c01100a6132c4554087802203d445a84cb1e0e02dc3c740539af6387c0a1814900a6341a041c069028e305c029cf65197d00ce13880fa801b005c00889c5001a0ae452d8053028229747b48021093a26744ab82c5006604bc3398bc5111d02062308056806728a4005803280a7004400682b914b6014c1238fc91419014e029802112ae00344ce82b914b605bc4ff88ee80a7003415c8a5b1452002c0108086806728a44ab80a7021e4312006c021001a0d540298a5b14c609740858a5e801b005c531805314b609744e28957103a00cc47781d90e4a0a7c29a86ed0efe06a487b83251d12067c14382a7001a10a418b86eb0cde0204290825f09c5020628b85190b6100ce0298a5b00661fbc531825d024a020c506405394c600cc02989570c161be431d870d0db202041aa8381024a09ac062802714b90206410812d225e255c16f810703ce025a029c03312ae298c5148053010e0d5487180810b3e23bc85e8a5d0062005c53189c50c1606fc2d48a5e810f28a44ab860b0f4e3b7c08790ee80a728a44ab8a5b001609d2019c957111e00cc04f80668067005c44789c5002e0174435826b021a00cc02986d70d1215f40a74053a1062672019c26b006609c40434033821a142402986f3104a1d143a3874304f2062c34a86d10d0e37c4841895105be0b6c163815302aa035c0198319049a17ac2f686e50dc61b9c35182cf0d1a19bc05881df051a0ad419f815d07da1eda043c87d135d0176084811f034625c4043896700ba00c413380d880bb04244b8811f0022076c4b0860700ba24d4265812b0a26255a095c4ab034d021e008810912e2047c043805d03b6094c49a896112ae113430384ab0f89021e00881090256188c4768086825704ac10180108257005c135810912e2255c138826f228e1d142518960823f005c48b4109802e245c06a89570572258425586071dba015a06cc2c11b35035600884c90a25021e00b8957034a12ac06a826f16063bc2033c9910042251416289991d75006600b8503010d005e00882fd0022019c807849d0eb2005c06c8881002e008406c80191452049c033810d034a327a082c02f19aa2e7423882731991026e04d88d504f603e644f88c281d3002c86240d981b2404c0748795217d036619982b10022058400b80fd214e03a401081670e560364813822e81d3004407c81ff00d5019e010806701d224d2033c0210212019c15c896080cf047c0088105004203e40ff8067012e216a08fc011004225b407c81ff12ae403c24e811f089a197402b411f821200844a0895c8213008400b89450022403c24e879281d3004400b900f01d23fc41458021000e22cc0108ec112c200844b6812b002200848898966820b008400b894481f3004400b900f01d3006426840d98042005c1c240a786fa255a02ac75f0eca3c34335867f014e21fa00bc01105fa005a013c0270021005e008900f00aa132c868801680ab404c02a40a9a14e004200bc011002e403c26590a70115015607480d90022015480784cb015224f427f88bf11d622bc43e884881b30044074900f0996005c889847109060154054893d0b8603e41c080d91c2a00ec08188ab03e503e6008900f00aa132c054893d01f2239c45688bb10fa211a07cc25d01f223ba074c0112226403c00b848300aa132c054893d09fe03a41c0803b020a04244ab8285028a31c2084c10d111e09c47118031113904164b8810d114503a600884ff201e132c0549113002e120c1aa8055127a00ec0748105021a255c1b780f8820b03cc44780f984e2388a074c0e901e6224c42f816f10ad03a6086897081b3036410a800d11d5036645b88a9119e21f4421401780220bf419980110c6a17e480784cb0576092400886350bf2122c00882ad0c6a17ec06c869305fa444c02a900f099602a42ae8017045e078c0f28fbf01ee0c3206cc01105fa404a04acdb91b7a0abc6dd405580220bf404a402d80aa028406c80e904e600b45e040e99c7e136c6a640d985320a2407c40a181420a641448bf6814330241398e4680ab07c439d82a100a90256008893d2026025a045c47101130224030c10300c23862044c10317c1021e010831b024e327a031c2990689011e088804680c30a6470a404d811644f2012c4ab094a28a2011c0230a2a171c6778dab0926367200dc01b14c5008e6cd8dad091e36a200dc4ab09ce369a00aceaf002303640088061004203a41758057023e00540dc87a10e6a05cc3d184e50a1e0b2a00ac023003600540c1401b8572004200ac01b002a07ec30580230112) (ReplayFast.packedGroup 6 0x36b433c808881ff06ac03240f1835a011a071c121021e075a054c00b0a2e043c0fe408b8c161eba044c4e71419001635d80048107087c00240618106001202ac2270009010e10d8004807f0894002403b87c603c2001c00300760aac14c8b9a80772e841518ccc806b0aac14a8c08801b00340784033804201c401a4019811a01c4514401580ba213a006ceb91f5600260168056800b001409b80ff1e3203f41844005800a17dc02a4005804200ec019801500e2074c24e8005020e0bdc15b8944800b008400482b9000a00ec0f78015006601c40068597015216dc00c81670e55006600a807100420064093872b044600fc4dd82bf02762aba006c009007614ec0064033815200cc0218061001200ec0f782b9041a0eb4043823080c3040c01f80e300c20492021c03301760eb40444033802a00142688009057243441878032807700240548043011644ac2a2822f00762632045c0430012001415c859f0065010e00480a9002a00840388379008601542fb854106fe0f7c119822f20360e140be825680870024054801522561d3c2a2403b842602e44c440358342255a006cf9b00a9002601a803b0012001400681ad0fb2268c0a08d8080670034019803e806b00240028015004201c40218957122a251401a804b89ce015a021c01500e2010c6308990808700540388005001204bc32d8a29035a338201dc0a9002a008401d8071146a269c32d8966807700240548005134e1fa4006400980a202a40028021025e2b940218009023e012c162851707e2015a01ac45d21be141a002c131004200540028035024e02344cc803a806b04fc0458131002a023409f8035011a24ba09fc015011a43440028021063904c600a8005011a08f2096c50f02ee10fc159408b802a0014046823d011504ae52e827114f50496705898917c1007600e8a5c8227032c0b1409d813a0854138887680b3017402c410b89ce0032084c179060604161348096802f005c0f540fb802e07b2032c01700c903de00b81ca81bb005c3cd40d9802e117a06bc01710c1034600b831a802323b400840c59f9e004205fc253002102d680580108163005c40140ab9ed60042046c4cd0021021676d8010810718c400840798c460042038c4cb0021016e00b89b680b3005c42640559dde0042028c01712e9012e00b89c68087005c4e44009802e2712002c4c90021000e66a801100860014665800300960f6c1ee82cd004a3342001c00519962e7400182730119000e00b8b9d00b2001466580031972014400489cb084611043cd8cd7194a33142e38078801301440018cb9173a0014665803f00aa0f646648fa30cc219a43598f0d0ec6016c0048cb1042e01c42988cac8013000c65c8b9d1f46198c33780051996229c6678021040215341168cd7075e04c41228fa1010a002202dc0051996000c65c802103ba05d429885c30b8e32b402d8cd7196211041d7870b026202fc65a40518022005c0018cb9173a037402c8005199600fc2a38623074200bc1ec8cc91f4619843348f0d0ec607740ba85310b8e32b466b82170ab232c405a82770e1632441058cb505e233140558cd3031e410c6678a33000e3f02017cf69002100160018cb9072a0144002802e80a3000c65c803f043e08940258cb1195a09dc2a78a670d621d940ee853119920f7c0418cd080870044028804b099a33440218ccb0107124c2478c911192334a021c01100a2012c129803f043e32c41128cad036a33544538b83199e332429883390082020c35486fd0d420af40ef83ff139e09140214083802201440258253007e087c6588225195a06d466a80031a5e335c1d78441172632441028cc5053631147b8404b807e087c6588225195a06d40018cb904ee33548688009009609347618cd700a624b44328547207e332a029c03d049a1aa478d86a10d8e077c12e86ae80a3004400b800319722e7402c80dd00a2133466a802f04e6332423883410f7e3ddc2a3840b19a61e6c66b8cc50b8e0642028c01100a23da405940038022005c01f821b1962088465680b10cc23c3404181b5044e2e740628139026e232478c817f0052334c66280030506014c217867f0c6201541f48ccf0a8e14b2062c03f044e024a058c083007e089c5ce8221195a00dc66a887f07d600bc046ccc91eee032c09c8092810700fc1138b9d01b63292002c011002e0f9c265805519aa0f8c6658b9d053a03740028cb1045a09dc191854f05da334c21a842d1192335c6678c9101560d0c66289ab05e21054105832d07e5001666a8ccb000a037401f8217195a00dc43f86610d6601c402d854702ea3e9c2e38ccf19ae0d0c0418cb50522001c519408392f208e202dc03f042e016c6564071807e085c6568cd503ba151c02dce87036e32d202ac2b900aa32e42978cd5173a01c4665802f000a07742a3854b00b5001606e803f0ebe1d94786866b10fe001401b8865195a085c658407180222e7415c803f00aa32e406e8cd50c6201c41398eb91992333c23881f50a36158c10b829119ae32b465a85c71e1d01c615c8055197214bc66a8b9d07b233247d186690ec607740ea85470b8e016e2db8cd680a7014c66840558022335401f80550c46016c0388227173a09cc0fa8cc880e3086c01f405b80aa00fc00886230436088428d90e1211a021c1ec83a10f05))) (q (q (ReplayFast.packedGroup 6 0x24401489890172090c00e83ff004e19c435b87b7036e3122013c0230036001400f9147001e00242458079000e0004055801521a20154010800d04820e0c0488029131202e4121801d004e04e400884f10106151c78d892d1019005e0078009003e0e0c00280790156008400682410916024401480150036451c003800121a201544c480b90486007404185471aae35bc6298b091896358200ac023001e002400f848b000a01e48a380070002006c0068011015601b406b8015002e01940ec8dbd1b760a8c5ea40278046003c004801f0916001403c9147000e00041c180ab00420034120801b0182033405d808701222624869802900da090c00e4023801e002400f848b000a01e48a38007070602140558021001a090400d8f77018202ec04387ed131202bc06f401f801200140558079001e122c00f8f770682030401181f5070e1fb40574023800a02ac00780090916007c7bb80bb131200347d4801b118e04d40b18093001200340028079002202ac04e81e905321f6a00fc00f0012122c00f80270009007e00780090916001405588c7071a04d4080800500f2003c024808f000a020c4b9401d801a001403c80110156005c07f401b8036007415c8009001a001403c80ab0042003c2458a7f118e241c1c6801f004617742d985b50236033c0768049010630c2011c005001a1754021888d0099007e002801b003a02ac15c800f0012122c4638135001a00842ef85d700aa16cc08d8100803b0034010824100e9006e004800d001e006c003848b0b363cec869401b801a006c53f90b080370024007848a801300340028079010a008424180090fea011401d8009000a02ac010800d0aba0e9c065867c802b003400280790042004402c4009800a02ac00a80bb0f1e002200ac00f000a01e400d82d5014602644bb80ab00420034042855d00ae0fec0088a7f061a01ec12d82350a4603d40778483020e046c01d878f010602dc2b784f10b4e005402f8022802b0034002807901560084008854701ae036400b89290232209c10e8a570ed601041468247036a3b5400a82f921023c0c104401b801a00840918045001300140558021001a01e4042855d090600ec75c8f7d001100360068177022e0072006c00500f2021400680cb04a202ac832800f02c2006c0158083003a122c0be804f01220e94098401d800a01e4042802100360034015808305a604742418365074a00ea006c005015601e4008808509de00740bb868100e6120c006401d800a01e400884ef0156008400780fd02c2006c182801d091604cc00f802d024a02845cb402d800a02ac03c801100b9007e00280790022015401f8104803b001403c80850156058400d85ff01fa3eac241856d0106040200dc00500f20214832800f0252120c60c808e800b03540168055005a001401f90d100360eb400e803d01ee187400f82671b7631f46fe824d00ca09a453f80d9046a03442d481b2807b00b4002803f21a2006c1d68071007a35546b58d9718a2020c029403d805a001401f90d100360eb41558c4d1aa635a4555803d049a172c0418d5b040e09dc0da81b7146e18ac7618d6307fe36540528d9c80e300b4002803f21a2006c1d68d9b1ade355c6298b09010635841338c4a80bf00fc868805f1aaa35ac6cb8c5100a7357413b81b500a61c2202fc03f21a20a4c14482ab189a362c6cc8d531ad200f412684830b96020c46a869b04ee356a011c03f21a2368c6cd8d6f1aae314c6a0805f054a0abc21380e51b52364c2418989010603e405b88ab1ac21aac27882770cde063418b401f8062050406882b901ad006e002802d001e02ec4c48248800b01c40078487090a0db44808005003a00843fa87ea800b00b406e801b0b82001200dc00f00e2121406e80fb090e0074016805701063d9402a8b831ee2007c6ee80f70046006a00fc07101ba3dc40078487005a121402b80831eca2e0c0568c20803b00b47cc906500ee012400e807103ee0214169801f0bee015401f808303a204241308096803b00b403b8b8300ae2f14868898902f2020c05b80bb02ae13c431b801d0216377203bc00f090a01c40168219016e015c05d84f109160114039815701060b245e2863700ee377400ec12b003901de007848500e201760858056805b003c02b805d004201dc030807d01c23ae4238903f1f020eb416a802d019603741068163060a05942458133012e091408580a11bca37dc5ef8c85182209f409e407d80ba00d602b84ef006901de11b805d801e01c404284851202121c2fd836d1396030406580dd00ee19f40584035821600d202cc5ad00b1003e02e800f0bf20044277808500e211a405a860100763ae406381130011017600780570bf20044277808508fe01c405a89f302160482007c5f9010a11fc03890d102fa01742fc808500e204dc04186910192032c02a8c450b7e015c00884ef0c02031c233800f07ee04540bf85fd016a00fc2a090d101e6027404a81031bc2380403e843280bb04dc06585f9010a01c405a805708ce003c1fb80110c02031c868847f0042116c02e809b0c16055c7518089021a098a007c467016a0ff400741378bf2021403890d108fe05f47488601016104c62418100806b04c401a8e5b05322ffa098ce7918220a8c73341259b4236b41448d90824302840f4410389de) (ReplayFast.packedGroup 5 0x1e0088003001e0094013801d000e29740468022800f005427d800711f2071c1b0806b1425001e27d8015000e015c5098c210501009e0088a6a804b1274011849d005e0e72011c003005e02ca00fc021001e005432d89a68013008400b400380420044007801f000605ac0174003803e01e40018009010a1274069800a803f007c00b8014803f003c00b8a6b003e269a000c0010311007600082968033000402d4015800228d2009c001132100360008a3880170004518400380060034005801880070004001800f00ce007443a885d01c5000e000801d0026000c442801b001e019c0878853024e035c0238cab04e60052001c0010012005c009801d112200bc2878595004601544298002803b0004033809f001d004e00480010026019c0058001002e019c00786c918ed000e093800280270004017801d0b2a143c02a8127004600ec0e6801280471efc75c8a10803b0004268802e8037003c000805b0cb6014200cc275001d005e0078017058a006400e81410152000428b8009039e006a00fc111021e0b14074401d8002007424e85130049007600b800f003a002400c80d30019006e53f88de8033000400b8011001e006400d8a31003b044430f82c508ba04bc44b86850dba1cbc0a8814f1dc201bc24c849b01b60e6c209866510fe00dc01c80eb0c5d006e00084a5146100661358001002228c400780170c3e0b1422e812f04ce225c05e401780022644630800e802b06b423d85e70e46018a009cf2d0201004615c8008801b000403340098042003c04580010012003c088899100b6003427d80110032144a008c0010012003c0888991025e28f429b801100f2018451a80310a7d004600080091332003c088899100b60b140838a3d00de08040068011032a039c0ac8100802300040ca85fb018a05640f48031146a04b44b9400d8002029c012800c801f003c0088915023e00344ab400f922a00040048999001e015c23c84de80230004012400d835a08ac02b400980120084006400f80022512006c00101862512004c0012296264425285da800b0684000c0050156008400680010196046c004800500f2004405580348013000405b8009000a02ac007807e8003001405580150026001403c80ab001e002400f848b002a262405c90d100aa008c8a3800700020e0c010800d0482006c04880290486007400b802b004e354c1558d548057005c00d8005003e451c0078009091601e40038001015600548688055004200341208383012200a44c480b9048600740118d6b055635a2013c01b000a007c8a3800f0012122c03c8007000202ac00a90d100aa008400682410706)) (q (ReplayFast.packedGroup 2 0x6c0078005096e03c2002c0050042003a002c2d7002e005400c860b005e1274025838a800301a40018021001e000405f8005000e004c0108777001d001e010800f000e196c00640078c420084007800701022432003c0210022000c00080bf001e296c3bb800a80030024010800f004a005400380010bb5) (ReplayFast.packedGroup 0 0xc0008005005e02fc01940058012007a000c0210002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24872 : (runProg 6 (evenMask 217) (s24872,get4 s24872 0) p24872).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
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
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h61 h63 h64 h76 h80 h84 h91 h93 h94 h104 h107 h109 h110 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s24872 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4562,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z917,Z5710,Z917,Z917⟩,⟨Z1925,(R Z6867 u116 116),Z1925,Z1925⟩,⟨(R u121 Z2963 121),(R (R Z7725 u104 104) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5020 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,(R Z7025 u116 116),Z2171,Z2171⟩,⟨Z3388,(R Z7852 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5311 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1485 93),(R Z6322 u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2463,(R Z7248 u28 28),Z2463,Z2463⟩,Z3641⟩,⟨⟨(R u7 Z707 7),(R Z5454 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1755,(R Z6710 u116 116),Z1755,Z1755⟩,⟨Z2678,(R (R (R Z7451 u28 28) u80 80) u116 116),Z2678,Z2678⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4672 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1007 84),(R Z5766 u109 109),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6890,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R (R Z7760 u28 28) u104 104),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨Z297,Z5054,Z297,Z297⟩,⟨Z1202,(R Z6010 u104 104),Z1202,Z1202⟩,⟨(R u43 Z2244 43),(R Z7074 u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3489⟩,⟨⟨Z486,Z5357,Z486,Z486⟩,⟨Z1606,Z6398,Z1606,Z1606⟩,⟨(R u57 Z2524 57),Z7274,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3707⟩,⟨⟨Z768,(R Z5496 u91 91),Z768,Z768⟩,⟨Z1794,(R Z6746 u116 116),Z1794,Z1794⟩,⟨(R u126 Z2816 126),(R (R Z7480 u80 80) u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4924,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1060 93),(R Z5821 u109 109),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2022 71),Z6924,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3317,Z7804,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z326 71),(R Z5220 u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1232,(R Z6094 u116 116),Z1232,Z1232⟩,⟨(R u12 Z2260 12),(R (R Z7135 u28 28) u116 116),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3534⟩,⟨⟨(R u12 Z551 12),Z5379,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u65 Z1689 65),Z6498,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2610 u116 116),(R (R Z7305 u80 80) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3756⟩,⟨⟨(R u1 Z827 1),Z5635,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1827,(R Z6774 u104 104),Z1827,Z1827⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7568 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4985,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1112,Z5850,Z1112,Z1112⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6976,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3351,Z7827,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z342 7),(R Z5285 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1316,Z6182,Z1316,Z1316⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z7192 u28 28) u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3579⟩,⟨⟨(R u93 Z631 93),(R (R Z5407 u63 63) u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1729,(R Z6610 u104 104),Z1729,Z1729⟩,⟨Z2657,(R (R Z7421 u80 80) u116 116),Z2657,Z2657⟩,Z3795⟩,⟨⟨(R u84 Z891 84),Z5691,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6841 u28 28),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u57 Z2935 57),(R (R Z7625 u104 104) u116 116),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R (R Z4366 u63 63) u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4586 u63 63) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5731 u63 63) u109 109) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6875 u104 104),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7736 u28 28) u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z267,(R Z5038 u117 117),Z267,Z267⟩,⟨(R u71 Z1158 71),Z5962,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2186,(R Z7038 u80 80),Z2186,Z2186⟩,Z3437⟩,⟨⟨Z446,(R Z5317 u91 91),Z446,Z446⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z6341 u80 80) u116 116),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7253 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3649⟩,⟨⟨(R u7 Z716 7),(R Z5466 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1759,Z6719,Z1759,Z1759⟩,⟨(R Z2690 u20 20),(R Z7458 u80 80),(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4706 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1017 84),(R (R Z5773 u63 63) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1986 7),Z6894,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3092 u64 64),(R (R Z7766 u28 28) u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z308 7),Z5197,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1209 84),Z6026,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u43 Z2248 43),(R Z7079 u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3500⟩,⟨⟨(R Z490 u76 76),Z5361,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6422,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z7278 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3713⟩,⟨⟨(R u12 Z775 12),(R (R Z5504 u91 91) u117 117),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1814,(R Z6754 u28 28),Z1814,Z1814⟩,⟨Z2826,(R (R Z7484 u80 80) u116 116),Z2826,Z2826⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4934,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1079,(R Z5830 u109 109),Z1079,Z1079⟩,⟨Z2041,(R Z6934 u80 80),Z2041,Z2041⟩,⟨Z3322,(R (R Z7810 u104 104) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z330 71),Z5251,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1245 57),Z6118,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2280,(R Z7147 u104 104),Z2280,Z2280⟩,Z3548⟩,⟨⟨(R u12 Z559 12),(R (R Z5393 u109 109) u117 117),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u65 Z1698 65),(R Z6514 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2614,(R Z7354 u28 28),Z2614,Z2614⟩,Z3762⟩,⟨⟨(R u65 Z847 65),(R (R Z5646 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1831,(R Z6785 u80 80),Z1831,Z1831⟩,⟨Z2888,(R Z7590 u28 28),Z2888,Z2888⟩,Z4286⟩⟩,⟨⟨⟨Z141,Z4989,Z141,Z141⟩,⟨(R Z1123 u94 94),Z5855,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2119 121),Z6986,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3357,Z7831,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z363 71),(R Z5294 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1336 u94 94),Z6202,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2405,(R Z7198 u80 80),Z2405,Z2405⟩,Z3611⟩,⟨⟨Z654,(R Z5412 u117 117),Z654,Z654⟩,⟨Z1736,Z6638,Z1736,Z1736⟩,⟨(R Z2661 u116 116),(R Z7437 u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3803⟩,⟨⟨Z899,Z5696,Z899,Z899⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6845 u28 28),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u57 Z2945 57),(R Z7632 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z950 84),(R (R Z5742 u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6881 u116 116),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7745 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z271,Z5042,Z271,Z271⟩,⟨(R u71 Z1167 71),Z5978,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2196 43),(R Z7048 u104 104),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3446⟩,⟨⟨(R u12 Z456 12),(R Z5324 u91 91),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1553,Z6354,Z1553,Z1553⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z7257,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3674⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5472 u63 63) u91 91) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1763,Z6731,Z1763,Z1763⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7465 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3859⟩⟩,⟨⟨⟨Z35,(R Z4715 u117 117),Z35,Z35⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5778 u63 63) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1993 7),Z6898,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3107,(R Z7787 u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z317 7),Z5206,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1219 84),Z6046,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z7102 u104 104),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,Z3506⟩,⟨⟨(R u43 Z512 43),Z5370,(R u43 Z512 43),(R u43 Z512 43)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z6442 u116 116),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2576,(R (R Z7285 u104 104) u116 116),Z2576,Z2576⟩,Z3719⟩,⟨⟨Z782,(R (R (R Z5508 u63 63) u91 91) u127 127),Z782,Z782⟩,⟨Z1818,Z6758,Z1818,Z1818⟩,⟨(R Z2851 u63 63),(R Z7491 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z4062 u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4945,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5835 u109 109),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2052,(R (R Z6941 u80 80) u104 104),Z2052,Z2052⟩,⟨Z3327,(R Z7817 u116 116),Z3327,Z3327⟩⟩,⟨⟨Z334,Z5266,Z334,Z334⟩,⟨(R u121 Z1271 121),Z6142,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z7163 u104 104),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3564⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z5399 u117 117),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u65 Z1704 65),Z6530,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2629,(R (R Z7390 u104 104) u116 116),Z2629,Z2629⟩,Z3778⟩,⟨⟨Z859,(R Z5659 u117 117),Z859,Z859⟩,⟨Z1836,(R Z6790 u80 80),Z1836,Z1836⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7594 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R (R Z4311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z5001 u63 63) u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1128 u94 94),Z5860,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2151,(R (R Z6996 u28 28) u104 104),Z2151,Z2151⟩,⟨Z3375,(R Z7840 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z392 1),Z5298,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,(R Z6226 u116 116),Z1358,Z1358⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z7205 u28 28),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,Z3617⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5416 u63 63) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1743,(R Z6666 u116 116),Z1743,Z1743⟩,⟨Z2665,(R Z7443 u80 80),Z2665,Z2665⟩,Z3809⟩,⟨⟨(R u84 Z904 84),(R (R Z5701 u63 63) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1885,Z6857,Z1885,Z1885⟩,⟨(R u121 Z2949 121),(R Z7673 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4659 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z999 84),(R (R Z5751 u63 63) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6886 u80 80),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u57 (R u43 Z3021 43) 57),(R (R Z7752 u28 28) u116 116),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z293,Z5048,Z293,Z293⟩,⟨(R u71 Z1174 71),Z5994,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2212 43),Z7061,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3458⟩,⟨⟨Z476,Z5352,Z476,Z476⟩,⟨(R (R Z1579 u29 29) u63 63),Z6374,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R u57 Z2512 57),(R Z7267 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3690⟩,⟨⟨(R u71 Z748 71),(R (R Z5490 u91 91) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u43 Z1773 43),Z6740,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u126 Z2809 126),(R Z7470 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4729 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1046,Z1046⟩,⟨(R u71 Z2016 71),Z6910,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7796 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R Z5215 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1224,Z6070,Z1224,Z1224⟩,⟨Z2256,(R Z7123 u104 104),Z2256,Z2256⟩,Z3524⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5375,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u1 Z1666 1),Z6466,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2586 u54 54),(R Z7290 u116 116),(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3737⟩,⟨⟨(R u1 Z819 1),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1823,(R Z6762 u116 116),Z1823,Z1823⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7544 u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4226⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4950,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,Z5841,Z1105,Z1105⟩,⟨Z2056,(R Z6961 u28 28),Z2056,Z2056⟩,⟨Z3335,(R Z7823 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z338 7),(R Z5273 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6166,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2294 u76 76),(R Z7168 u116 116),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3570⟩,⟨⟨(R Z620 u29 29),Z5403,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1718,(R Z6554 u28 28),Z1718,Z1718⟩,⟨Z2651,(R (R Z7413 u28 28) u80 80),Z2651,Z2651⟩,Z3784⟩,⟨⟨Z882,Z5670,Z882,Z882⟩,⟨Z1846,Z6815,Z1846,Z1846⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7613 u104 104),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R (R Z4338 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5015,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),Z5866,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2161 u46 46),Z7012,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3382,(R (R Z7846 u104 104) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5306 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1433,(R Z6306 u80 80),Z1433,Z1433⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z7223,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,Z3621⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z5446 u91 91) u109 109),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1750,(R Z6686 u104 104),Z1750,Z1750⟩,⟨Z2671,(R (R Z7447 u28 28) u80 80),Z2671,Z2671⟩,Z3824⟩,⟨⟨Z908,Z5705,Z908,Z908⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z6861 u116 116),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2956 121),(R (R Z7692 u28 28) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4539 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4563,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z935,Z5715,Z935,Z935⟩,⟨Z1928,(R Z6869 u104 104),Z1928,Z1928⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7728 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5872 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2177,Z7026,Z2177,Z2177⟩,Z3390⟩,⟨⟨(R u65 Z430 65),(R (R Z5312 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u93 Z1487 93),(R (R Z6329 u80 80) u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2472,(R Z7249 u28 28),Z2472,Z2472⟩,Z3642⟩,⟨⟨(R u7 Z710 7),(R Z5462 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1756,Z6713,Z1756,Z1756⟩,⟨Z2680,(R (R Z7452 u28 28) u80 80),Z2680,Z2680⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4679 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1008 84),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1977,(R Z6891 u28 28),Z1977,Z1977⟩,⟨(R u121 Z3046 121),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z298,(R (R Z5055 u63 63) u127 127),Z298,Z298⟩,⟨(R Z1203 u20 20),Z6014,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u43 Z2245 43),(R Z7075 u80 80),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3491⟩,⟨⟨(R Z487 u76 76),Z5358,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1614,Z6406,Z1614,Z1614⟩,⟨(R u121 Z2535 121),Z7275,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3708⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5498 u63 63) u91 91) u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1797,Z6748,Z1797,Z1797⟩,⟨(R u126 Z2818 126),(R (R (R Z7481 u80 80) u104 104) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4926,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1072 u117 117),(R (R (R Z5822 u63 63) u109 109) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2023 71),Z6925,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3318,(R Z7806 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5221 u63 63) u91 91) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,Z6102,Z1235,Z1235⟩,⟨(R u12 Z2261 12),(R Z7136 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3545⟩,⟨⟨(R u12 Z553 12),Z5380,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u65 Z1692 65),Z6502,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,(R Z7322 u28 28),Z2611,Z2611⟩,Z3758⟩,⟨⟨(R u65 Z840 65),Z5636,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1828,(R Z6777 u116 116),Z1828,Z1828⟩,⟨Z2878,(R Z7578 u28 28),Z2878,Z2878⟩,Z4243⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4986,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1115,(R (R Z5851 u63 63) u127 127),Z1115,Z1115⟩,⟨(R u57 Z2100 57),(R Z6977 u104 104),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3352,(R Z7828 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z343 7),(R Z5290 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1317,Z6190,Z1317,Z1317⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7193 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3608⟩,⟨⟨(R Z647 u109 109),Z5409,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1730,Z6614,Z1730,Z1730⟩,⟨Z2658,(R Z7427 u80 80),Z2658,Z2658⟩,Z3799⟩,⟨⟨(R u84 Z892 84),(R (R Z5692 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6842 u28 28),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u57 Z2936 57),(R Z7626 u104 104),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4634 u109 109) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z942 u20 20),Z5736,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1946 u46 46),(R (R Z6876 u104 104) u116 116),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7741 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z268,Z5039,Z268,Z268⟩,⟨(R u71 Z1161 71),Z5966,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2187 u110 110),Z7040,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3439⟩,⟨⟨Z450,(R (R Z5319 u91 91) u109 109),Z450,Z450⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z6342 u80 80) u116 116),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z7254 u28 28),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3651⟩,⟨⟨(R u7 Z719 7),(R Z5467 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1760,Z6723,Z1760,Z1760⟩,⟨(R Z2691 u20 20),(R Z7461 u80 80),(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4707 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5775 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1987 7),Z6895,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7768 u28 28) u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R Z5200 u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1212,Z6030,Z1212,Z1212⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R Z7080 u80 80) u116 116),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z3501⟩,⟨⟨Z491,(R (R Z5362 u63 63) u127 127),Z491,Z491⟩,⟨Z1637,(R Z6430 u104 104),Z1637,Z1637⟩,⟨(R u121 Z2548 121),Z7279,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3715⟩,⟨⟨(R u12 Z776 12),(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R Z1815 u107 107),Z6755,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2829,(R Z7485 u80 80),Z2829,Z2829⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4935,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1082,Z1082⟩,⟨Z2042,(R Z6938 u80 80),Z2042,Z2042⟩,⟨Z3323,Z7812,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z331 71),(R Z5254 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1251 57),Z6126,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2282,(R Z7153 u104 104),Z2282,Z2282⟩,Z3550⟩,⟨⟨(R u12 Z561 12),(R Z5394 u109 109),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u65 Z1700 65),Z6518,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2619,(R (R Z7357 u28 28) u104 104),Z2619,Z2619⟩,Z3763⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1832,(R Z6786 u80 80),Z1832,Z1832⟩,⟨Z2897,(R Z7591 u28 28),Z2897,Z2897⟩,Z4288⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4990 u63 63) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1124 u94 94),(R (R Z5856 u63 63) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z6990 u116 116),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3359,(R Z7833 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z366 71),Z5295,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1337 u94 94),Z6206,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u43 Z2406 43),(R Z7199 u80 80),(R u43 Z2406 43),(R u43 Z2406 43)⟩,Z3613⟩,⟨⟨Z657,(R Z5413 u117 117),Z657,Z657⟩,⟨Z1739,(R Z6646 u116 116),Z1739,Z1739⟩,⟨(R Z2662 u116 116),(R (R Z7439 u80 80) u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3805⟩,⟨⟨(R u84 Z901 84),(R (R Z5697 u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1871,(R (R Z6846 u28 28) u116 116),Z1871,Z1871⟩,⟨(R u57 Z2946 57),(R Z7641 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4466 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z969 u91 91),(R (R Z5746 u63 63) u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1956,(R Z6883 u116 116),Z1956,Z1956⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7746 u28 28) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z289,Z5044,Z289,Z289⟩,⟨(R u71 Z1169 71),Z5982,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2198 43),Z7049,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3447⟩,⟨⟨Z459,(R Z5325 u91 91),Z459,Z459⟩,⟨Z1558,Z6358,Z1558,Z1558⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R Z7263 u116 116),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128)⟩,Z3675⟩,⟨⟨(R u71 Z742 71),(R (R Z5482 u91 91) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1764,Z6732,Z1764,Z1764⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7466 u80 80) u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4716 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5781,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1995 7),(R Z6899 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7788 u104 104),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5207 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1220 84),Z6050,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2253,Z7112,Z2253,Z2253⟩,Z3517⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5371,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z6446,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R Z2581 u54 54),Z7287,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3722⟩,⟨⟨Z811,(R (R Z5597 u63 63) u127 127),Z811,Z811⟩,⟨Z1819,(R Z6759 u104 104),Z1819,Z1819⟩,⟨Z2857,Z7506,Z2857,Z2857⟩,Z4074⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4946,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5836 u63 63) u109 109) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2053,(R (R Z6944 u80 80) u116 116),Z2053,Z2053⟩,⟨Z3328,(R Z7818 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5267 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z6150 u104 104),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z7164 u104 104),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3566⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z5400,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1706,(R Z6538 u28 28),Z1706,Z1706⟩,⟨Z2632,(R Z7404 u80 80),Z2632,Z2632⟩,Z3780⟩,⟨⟨Z864,Z5661,Z864,Z864⟩,⟨Z1837,(R (R Z6791 u80 80) u116 116),Z1837,Z1837⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z7595 u28 28) u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R Z4318 u91 91)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5005,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1129,(R (R Z5861 u63 63) u127 127),Z1129,Z1129⟩,⟨(R Z2157 u46 46),Z7003,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3376,(R Z7843 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z398 1),Z5301,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),Z6230,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z7206,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,Z3618⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5417 u63 63) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1744,(R Z6674 u104 104),Z1744,Z1744⟩,⟨Z2667,(R (R Z7444 u28 28) u80 80),Z2667,Z2667⟩,Z3818⟩,⟨⟨(R u84 Z905 84),(R Z5702 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1893,(R Z6858 u104 104),Z1893,Z1893⟩,⟨(R u121 Z2951 121),Z7675,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4499 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4666,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1001 84),(R (R Z5752 u63 63) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6887,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u57 Z3022 57),(R (R Z7754 u28 28) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z294,Z5049,Z294,Z294⟩,⟨(R u71 Z1175 71),Z5998,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 Z2213 43),(R Z7063 u104 104),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3470⟩,⟨⟨Z483,Z5353,Z483,Z483⟩,⟨(R u93 Z1581 93),(R Z6382 u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u57 Z2515 57),Z7268,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3691⟩,⟨⟨(R u71 Z749 71),(R Z5492 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u43 Z1782 43),Z6741,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u126 Z2812 126),(R (R Z7472 u80 80) u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4730 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1049 u29 29),Z5786,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2018 71),Z6911,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7798 u104 104),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5216 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1225 84),Z6074,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u12 Z2257 12),(R Z7129 u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3527⟩,⟨⟨(R u12 Z547 12),Z5376,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u1 Z1672 1),(R Z6474 u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2605,(R Z7292 u116 116),Z2605,Z2605⟩,Z3738⟩,⟨⟨(R u1 Z821 1),Z5632,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1824,Z6763,Z1824,Z1824⟩,⟨(R Z2874 u117 117),(R Z7550 u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4227⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4951 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1106,(R (R Z5842 u63 63) u127 127),Z1106,Z1106⟩,⟨Z2083,Z6965,Z2083,Z2083⟩,⟨Z3337,(R Z7824 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z339 7),Z5274,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6170,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2310,(R Z7172 u116 116),Z2310,Z2310⟩,Z3572⟩,⟨⟨Z621,(R Z5404 u117 117),Z621,Z621⟩,⟨Z1723,(R (R Z6562 u28 28) u116 116),Z1723,Z1723⟩,⟨Z2652,(R Z7416 u80 80),Z2652,Z2652⟩,Z3786⟩,⟨⟨Z883,(R (R Z5671 u63 63) u127 127),Z883,Z883⟩,⟨Z1848,Z6823,Z1848,Z1848⟩,⟨(R (R Z2928 u104 104) u128 128),Z7614,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R Z4342 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5016,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5867 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2162 u46 46),Z7016,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3384,(R (R Z7848 u104 104) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z422 65),(R Z5308 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1435 84),(R (R Z6310 u28 28) u80 80),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2454,Z7224,Z2454,Z2454⟩,Z3632⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5450 u91 91) u117 117),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1752,(R Z6694 u116 116),Z1752,Z1752⟩,⟨Z2672,(R (R (R Z7448 u28 28) u80 80) u104 104),Z2672,Z2672⟩,Z3825⟩,⟨⟨Z909,(R (R Z5706 u63 63) u127 127),Z909,Z909⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6864 u104 104),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2957 121),Z7701,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4550 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4570,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z938 u20 20),(R (R Z5716 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1931,(R Z6872 u116 116),Z1931,Z1931⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7729,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5036,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),Z5954,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2183 u110 110),(R Z7034 u116 116),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3433⟩,⟨⟨(R u65 Z431 65),(R Z5315 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1490 93),(R (R Z6330 u80 80) u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7250 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3644⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5463 u63 63) u91 91) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1757,Z6715,Z1757,Z1757⟩,⟨Z2683,(R (R Z7456 u80 80) u104 104),Z2683,Z2683⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4683,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1010 84),(R Z5770 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1981 7),Z6892,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z7763 u28 28),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z5056 u63 63) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1205 u20 20),Z6018,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R Z7077 u80 80) u104 104),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,Z3496⟩,⟨⟨(R Z488 u76 76),(R Z5359 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6409 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R Z7276 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3710⟩,⟨⟨(R u12 Z771 12),(R Z5500 u91 91),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1803,(R Z6749 u80 80),Z1803,Z1803⟩,⟨(R Z2821 u117 117),(R (R Z7482 u80 80) u104 104),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4930,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,(R Z5826 u109 109),Z1076,Z1076⟩,⟨Z2032,Z6926,Z2032,Z2032⟩,⟨Z3319,(R Z7808 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z328 71),Z5240,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1239 57),(R Z6110 u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u12 Z2262 12),(R Z7140 u104 104),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3546⟩,⟨⟨(R u12 Z555 12),(R (R Z5381 u63 63) u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1694 65),Z6506,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2612 u116 116),(R Z7330 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3759⟩,⟨⟨(R u65 Z843 65),(R (R Z5637 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1829,(R (R Z6783 u28 28) u80 80),Z1829,Z1829⟩,⟨Z2884,(R Z7588 u28 28),Z2884,Z2884⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4987 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1118,(R (R Z5852 u63 63) u127 127),Z1118,Z1118⟩,⟨(R u57 Z2102 57),Z6979,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3353,Z7829,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1322,(R Z6193 u28 28),Z1322,Z1322⟩,⟨Z2401,(R Z7194 u80 80),Z2401,Z2401⟩,Z3609⟩,⟨⟨Z652,Z5410,Z652,Z652⟩,⟨Z1734,(R Z6622 u116 116),Z1734,Z1734⟩,⟨Z2659,(R Z7428 u80 80),Z2659,Z2659⟩,Z3800⟩,⟨⟨(R u84 Z894 84),Z5693,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1868 u116 116),(R (R Z6843 u28 28) u104 104),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z2940 57),(R Z7630 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4635 u109 109) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z944 84),(R (R Z5737 u63 63) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6878,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7742 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z269,Z5040,Z269,Z269⟩,⟨(R u71 Z1163 71),(R Z5970 u80 80),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2188 u110 110),(R Z7043 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3443⟩,⟨⟨(R u12 Z452 12),(R Z5320 u91 91),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z6346 u80 80),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R Z7255 u28 28) u116 116),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,Z3656⟩,⟨⟨(R u7 Z720 7),(R (R Z5469 u91 91) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1761,Z6725,Z1761,Z1761⟩,⟨(R Z2692 u20 20),(R (R Z7463 u80 80) u104 104),(R Z2692 u20 20),(R Z2692 u20 20)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4711 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5776,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1990 7),(R Z6896 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7778,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z310 7),Z5202,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1213 84),Z6034,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u43 Z2250 43),(R Z7090 u104 104),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3503⟩,⟨⟨(R Z492 u76 76),Z5366,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6434,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2556 u117 117),(R Z7283 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3716⟩,⟨⟨(R u12 Z777 12),(R Z5506 u91 91),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1816 u107 107),Z6756,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2838,(R (R Z7486 u80 80) u116 116),Z2838,Z2838⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4939,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,(R (R Z5833 u109 109) u117 117),Z1088,Z1088⟩,⟨Z2044,(R Z6939 u80 80),Z2044,Z2044⟩,⟨Z3325,(R Z7813 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5257 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z6130 u28 28),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2285,(R Z7156 u116 116),Z2285,Z2285⟩,Z3551⟩,⟨⟨(R u12 Z564 12),(R Z5395 u109 109),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u65 Z1701 65),Z6522,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2620,(R Z7372 u104 104),Z2620,Z2620⟩,Z3775⟩,⟨⟨(R u65 Z854 65),(R (R Z5652 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1834,(R (R Z6788 u80 80) u104 104),Z1834,Z1834⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z7592 u28 28) u104 104),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z4302⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4995,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1126 u94 94),(R Z5858 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2136,(R Z6993 u28 28),Z2136,Z2136⟩,⟨Z3372,(R Z7834 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z5296,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1339 u94 94),(R Z6214 u104 104),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u43 Z2408 43),(R (R Z7200 u80 80) u116 116),(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z3615⟩,⟨⟨Z663,(R (R (R Z5414 u63 63) u117 117) u127 127),Z663,Z663⟩,⟨Z1740,Z6650,Z1740,Z1740⟩,⟨(R Z2663 u116 116),(R Z7441 u80 80),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3806⟩,⟨⟨(R u84 Z902 84),Z5699,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1873,(R Z6847 u28 28),Z1873,Z1873⟩,⟨(R u57 Z2947 57),Z7659,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z997 84),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1957,Z6884,Z1957,Z1957⟩,⟨Z3018,(R (R Z7749 u28 28) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z290,Z5045,Z290,Z290⟩,⟨(R u71 Z1171 71),Z5986,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2204 43),(R Z7051 u116 116),(R u43 Z2204 43),(R u43 Z2204 43)⟩,Z3452⟩,⟨⟨Z472,(R (R (R Z5326 u63 63) u91 91) u127 127),Z472,Z472⟩,⟨Z1559,(R Z6362 u28 28),Z1559,Z1559⟩,⟨Z2507,Z7265,Z2507,Z2507⟩,Z3677⟩,⟨⟨(R u71 Z745 71),(R (R Z5486 u91 91) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,(R Z6733 u80 80),Z1765,Z1765⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7468 u80 80),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4717 u63 63) u117 117) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R (R Z5782 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z6900,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7791,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R Z5210 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1221 84),Z6054,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2254,(R Z7113 u104 104),Z2254,Z2254⟩,Z3519⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5372 u63 63) u127 127),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1659,Z6450,Z1659,Z1659⟩,⟨(R Z2582 u54 54),(R Z7288 u116 116),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3733⟩,⟨⟨(R u1 Z814 1),(R (R Z5607 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1821,Z6760,Z1821,Z1821⟩,⟨Z2858,(R Z7510 u116 116),Z2858,Z2858⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4947,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5837 u63 63) u109 109) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2054,Z6953,Z2054,Z2054⟩,⟨Z3331,Z7820,Z3331,Z3331⟩⟩,⟨⟨(R u7 Z336 7),(R Z5269 u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6154,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z7165 u104 104) u116 116),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3568⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z5401,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1712,(R Z6542 u28 28),Z1712,Z1712⟩,⟨Z2634,(R (R Z7406 u80 80) u104 104),Z2634,Z2634⟩,Z3782⟩,⟨⟨Z869,(R (R Z5662 u63 63) u127 127),Z869,Z869⟩,⟨Z1838,(R Z6804 u116 116),Z1838,Z1838⟩,⟨Z2908,(R Z7596 u28 28),Z2908,Z2908⟩,(R Z4322 u91 91)⟩⟩,⟨⟨⟨Z194,Z5006,Z194,Z194⟩,⟨(R u7 Z1132 7),(R (R Z5862 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2159 u46 46),Z7005,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3378,(R (R Z7844 u104 104) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5302 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1365 u28 28),(R Z6294 u80 80),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z7217 u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3619⟩,⟨⟨Z683,(R (R (R Z5442 u63 63) u91 91) u127 127),Z683,Z683⟩,⟨Z1746,(R Z6677 u104 104),Z1746,Z1746⟩,⟨Z2668,(R (R Z7445 u28 28) u80 80),Z2668,Z2668⟩,Z3821⟩,⟨⟨(R u84 Z906 84),(R Z5703 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1919 u109 109),Z6859,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2953 121),(R Z7676 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4669 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1002 84),(R Z5761 u109 109),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6888,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z7755 u28 28),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z295,(R (R Z5050 u63 63) u127 127),Z295,Z295⟩,⟨Z1182,Z6002,Z1182,Z1182⟩,⟨Z2242,(R Z7066 u116 116),Z2242,Z2242⟩,Z3472⟩,⟨⟨Z484,(R Z5355 u109 109),Z484,Z484⟩,⟨(R u93 Z1582 93),Z6386,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u57 Z2516 57),(R Z7270 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3694⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5493 u63 63) u91 91) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1788,(R Z6743 u104 104),Z1788,Z1788⟩,⟨(R u126 Z2813 126),(R Z7473 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4731 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1051 93),(R (R Z5787 u63 63) u127 127),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2019 71),(R Z6912 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3204 126),(R Z7801 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5218 u91 91) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1226 84),(R Z6082 u104 104),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u12 Z2258 12),(R Z7130 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3531⟩,⟨⟨(R u12 Z548 12),Z5377,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u1 Z1674 1),(R Z6486 u116 116),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2607 u116 116),(R Z7299 u80 80),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3739⟩,⟨⟨(R u1 Z823 1),Z5633,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,(R Z6764 u80 80),Z1825,Z1825⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z7559 u104 104) u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4228⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4960 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R (R Z5846 u63 63) u127 127),Z1108,Z1108⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6972 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3339,(R (R Z7825 u104 104) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z340 7),Z5275,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1312 u28 28),(R Z6174 u80 80),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7189 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3574⟩,⟨⟨(R Z625 u29 29),Z5405,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1724,(R Z6566 u28 28),Z1724,Z1724⟩,⟨Z2655,(R (R Z7418 u80 80) u104 104),Z2655,Z2655⟩,Z3787⟩,⟨⟨(R Z885 u20 20),(R Z5680 u109 109),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1853,(R Z6839 u28 28),Z1853,Z1853⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7615,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5018,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5868 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2164,(R Z7020 u116 116),Z2164,Z2164⟩,⟨Z3385,(R Z7849 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1438 84),(R Z6314 u80 80),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2459,(R Z7225 u116 116),Z2459,Z2459⟩,Z3633⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5452 u91 91),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1753,Z6698,Z1753,Z1753⟩,⟨Z2674,(R (R Z7449 u28 28) u80 80),Z2674,Z2674⟩,Z3826⟩,⟨⟨Z910,(R (R Z5707 u63 63) u127 127),Z910,Z910⟩,⟨(R (R Z1923 u109 109) u117 117),Z6865,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2961 121),(R Z7716 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4551 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4575 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z940 u20 20),(R (R Z5728 u109 109) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1937,(R Z6874 u104 104),Z1937,Z1937⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7732 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z247,Z5037,Z247,Z247⟩,⟨(R u7 Z1149 7),Z5958,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2185 u110 110),(R Z7036 u116 116),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3434⟩,⟨⟨Z440,(R Z5316 u91 91),Z440,Z440⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z6334 u80 80),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z7252 u28 28) u104 104),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3645⟩,⟨⟨(R u7 Z714 7),(R (R Z5465 u91 91) u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1758,(R Z6716 u80 80),Z1758,Z1758⟩,⟨(R Z2689 u20 20),(R Z7457 u80 80),(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4691 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1013 84),Z5772,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1984 7),Z6893,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,(R Z7765 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z305 7),(R Z5193 u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1207 u20 20),(R Z6022 u116 116),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u43 Z2247 43),(R Z7078 u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3498⟩,⟨⟨(R Z489 u76 76),Z5360,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6418,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z7277,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3712⟩,⟨⟨Z774,(R (R (R Z5502 u63 63) u91 91) u127 127),Z774,Z774⟩,⟨(R Z1813 u107 107),Z6753,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2825,(R Z7483 u80 80),Z2825,Z2825⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4931,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,(R (R (R Z5827 u63 63) u109 109) u127 127),Z1077,Z1077⟩,⟨Z2036,(R Z6930 u116 116),Z2036,Z2036⟩,⟨Z3321,(R Z7809 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5246 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1244 57),Z6114,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2279,Z7146,Z2279,Z2279⟩,Z3547⟩,⟨⟨(R u12 Z557 12),(R Z5390 u109 109),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u65 Z1695 65),Z6510,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,Z7337,Z2613,Z2613⟩,Z3760⟩,⟨⟨(R u65 Z845 65),(R (R Z5642 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1830,(R Z6784 u80 80),Z1830,Z1830⟩,⟨Z2885,(R Z7589 u28 28),Z2885,Z2885⟩,Z4266⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4988,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1121,Z5854,Z1121,Z1121⟩,⟨(R u121 Z2117 121),(R Z6980 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3355,(R Z7830 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z361 71),Z5292,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1328,(R Z6194 u28 28),Z1328,Z1328⟩,⟨(R u43 Z2402 43),(R (R Z7197 u80 80) u104 104),(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3610⟩,⟨⟨Z653,(R (R Z5411 u63 63) u127 127),Z653,Z653⟩,⟨Z1735,(R Z6634 u104 104),Z1735,Z1735⟩,⟨(R Z2660 u116 116),(R (R Z7434 u28 28) u80 80),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3801⟩,⟨⟨Z897,Z5695,Z897,Z897⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6844 u28 28),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u57 Z2941 57),Z7631,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4639 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z947 84),Z5741,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6879 u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7743 u28 28) u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z270,(R (R Z5041 u63 63) u127 127),Z270,Z270⟩,⟨(R u71 Z1165 71),Z5974,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2194 43),Z7046,(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3445⟩,⟨⟨(R u12 Z453 12),(R (R Z5323 u91 91) u117 117),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6350,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R Z7256 u28 28),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128)⟩,Z3663⟩,⟨⟨(R u7 Z723 7),(R Z5470 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1762,(R Z6726 u104 104),Z1762,Z1762⟩,⟨Z2735,(R Z7464 u80 80),Z2735,Z2735⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4714 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5777,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1992 7),Z6897,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7783,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z5205,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1215 84),(R Z6041 u80 80),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7097 u28 28),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z3505⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R Z5369 u117 117),(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z6438,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2560,(R Z7284 u104 104),Z2560,Z2560⟩,Z3718⟩,⟨⟨Z778,(R (R (R Z5507 u63 63) u91 91) u127 127),Z778,Z778⟩,⟨(R Z1817 u107 107),Z6757,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2850 u63 63),(R (R Z7488 u80 80) u116 116),(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4941,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2047,(R Z6940 u80 80),Z2047,Z2047⟩,⟨Z3326,(R Z7815 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z333 71),Z5261,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1270 121),Z6138,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2289 u107 107),(R Z7158 u104 104),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3563⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R (R Z5396 u63 63) u109 109) u127 127),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u65 Z1703 65),(R Z6526 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,(R Z7375 u116 116),Z2623,Z2623⟩,Z3776⟩,⟨⟨(R u65 Z856 65),(R Z5655 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1835,(R Z6789 u80 80),Z1835,Z1835⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7593 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4997,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1127 u94 94),(R (R (R Z5859 u63 63) u117 117) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2145,(R Z6995 u28 28),Z2145,Z2145⟩,⟨Z3373,(R (R Z7835 u104 104) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z387,(R (R Z5297 u63 63) u127 127),Z387,Z387⟩,⟨(R Z1340 u94 94),Z6218,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z7201 u80 80),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,Z3616⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5415,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1741,(R Z6654 u104 104),Z1741,Z1741⟩,⟨(R Z2664 u116 116),(R (R Z7442 u80 80) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3808⟩,⟨⟨(R u84 Z903 84),Z5700,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1879,Z6856,Z1879,Z1879⟩,⟨(R (R u57 Z2948 57) u61 61),Z7661,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4651,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z998 84),Z5750,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1969,Z6885,Z1969,Z1969⟩,⟨(R u57 Z3020 57),(R Z7751 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z291,(R (R Z5046 u63 63) u127 127),Z291,Z291⟩,⟨(R u71 Z1172 71),(R Z5990 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2207 43),Z7060,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3456⟩,⟨⟨Z473,(R (R Z5351 u63 63) u127 127),Z473,Z473⟩,⟨(R Z1574 u29 29),Z6370,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u57 Z2509 57),Z7266,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3689⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z5487 u63 63) u91 91) u109 109) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u43 Z1767 43),(R Z6738 u28 28),(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7469 u80 80) u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1044 u29 29),(R Z5783 u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1997 7),Z6909,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3121 u116 116),(R Z7792 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z5211 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1223,Z6058,Z1223,Z1223⟩,⟨(R u12 Z2255 12),(R Z7118 u28 28),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3521⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5374 u109 109),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u1 Z1663 1),Z6462,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2585 u54 54),Z7289,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3735⟩,⟨⟨(R u1 Z817 1),(R (R Z5616 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,Z6761,Z1822,Z1822⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7520 u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4223 u109 109)⟩⟩,⟨⟨⟨Z87,Z4949,Z87,Z87⟩,⟨Z1103,(R Z5839 u117 117),Z1103,Z1103⟩,⟨Z2055,(R Z6957 u116 116),Z2055,Z2055⟩,⟨Z3333,Z7822,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z337 7),Z5270,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1288,(R Z6162 u116 116),Z1288,Z1288⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7166 u104 104),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3569⟩,⟨⟨Z599,(R (R Z5402 u63 63) u127 127),Z599,Z599⟩,⟨Z1715,(R (R Z6550 u28 28) u104 104),Z1715,Z1715⟩,⟨Z2635,(R (R Z7409 u80 80) u116 116),Z2635,Z2635⟩,Z3783⟩,⟨⟨Z881,(R Z5664 u109 109),Z881,Z881⟩,⟨Z1839,(R Z6808 u28 28),Z1839,Z1839⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z7601,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,(R Z4330 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5009,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2160,Z7010,Z2160,Z2160⟩,⟨Z3380,(R Z7845 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z418 65),Z5305,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1431 84),(R Z6298 u80 80),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7220,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3620⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z5444 u91 91),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1749,(R (R Z6682 u104 104) u116 116),Z1749,Z1749⟩,⟨Z2669,(R (R Z7446 u28 28) u80 80),Z2669,Z2669⟩,Z3823⟩,⟨⟨Z907,(R (R (R Z5704 u63 63) u117 117) u127 127),Z907,Z907⟩,⟨(R Z1920 u117 117),Z6860,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2955 121),(R Z7685 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4510 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4670 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1004 84),(R (R Z5764 u109 109) u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1975 u110 110),Z6889,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3033 57),(R (R Z7759 u28 28) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z296,(R (R (R Z5053 u63 63) u117 117) u127 127),Z296,Z296⟩,⟨Z1197,Z6006,Z1197,Z1197⟩,⟨(R u43 Z2243 43),(R (R Z7072 u28 28) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3488⟩,⟨⟨Z485,Z5356,Z485,Z485⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z6394 u116 116),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u57 Z2518 57),(R Z7273 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3696⟩,⟨⟨(R u12 Z764 12),(R Z5494 u91 91),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1792,Z6744,Z1792,Z1792⟩,⟨(R u126 Z2815 126),(R (R Z7477 u80 80) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4732 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1054 93),(R (R Z5788 u63 63) u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2021 71),(R Z6915 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z7803 u104 104),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z5219 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1227 84),Z6086,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2259,(R (R Z7132 u28 28) u104 104),Z2259,Z2259⟩,Z3533⟩,⟨⟨(R u12 Z550 12),(R Z5378 u117 117),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1680,(R Z6494 u28 28),Z1680,Z1680⟩,⟨(R Z2608 u116 116),(R Z7300 u80 80),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3741⟩,⟨⟨(R u1 Z825 1),(R Z5634 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1826,Z6771,Z1826,Z1826⟩,⟨(R Z2876 u127 127),(R Z7566 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4231⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4963 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1109,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1109,Z1109⟩,⟨(R u57 Z2089 57),Z6975,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3341,(R Z7826 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5276 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6178,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7191 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3575⟩,⟨⟨(R u93 Z628 93),Z5406,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1726,Z6602,Z1726,Z1726⟩,⟨Z2656,(R Z7420 u80 80),Z2656,Z2656⟩,Z3793⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5686 u63 63) u109 109) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1859,(R Z6840 u28 28),Z1859,Z1859⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z7621 u116 116),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5019,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2166,(R Z7022 u104 104),Z2166,Z2166⟩,⟨Z3386,(R Z7851 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z427 65),Z5310,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z6318 u80 80),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2461,(R Z7238 u28 28),Z2461,Z2461⟩,Z3635⟩,⟨⟨Z705,(R (R (R Z5453 u63 63) u91 91) u127 127),Z705,Z705⟩,⟨Z1754,(R Z6709 u116 116),Z1754,Z1754⟩,⟨Z2677,(R (R Z7450 u28 28) u80 80),Z2677,Z2677⟩,Z3827⟩,⟨⟨Z915,(R Z5709 u109 109),Z915,Z915⟩,⟨Z1924,Z6866,Z1924,Z1924⟩,⟨(R u121 Z2962 121),(R Z7723 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4561⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24872 ok24872)
