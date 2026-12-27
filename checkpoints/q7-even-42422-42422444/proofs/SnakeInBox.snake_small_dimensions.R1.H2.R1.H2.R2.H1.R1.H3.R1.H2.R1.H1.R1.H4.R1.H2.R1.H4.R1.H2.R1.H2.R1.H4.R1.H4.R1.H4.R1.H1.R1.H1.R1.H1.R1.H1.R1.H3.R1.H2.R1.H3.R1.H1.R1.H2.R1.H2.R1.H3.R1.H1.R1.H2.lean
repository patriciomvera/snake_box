import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s31157 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100064887128118) (lf 57349) (lf 57349)) (node (lf 12013887651) (lf 837769593363054646) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177349128326) (lf 1130507970141470742) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056411) (lf 855766399552307222) (lf 2056411) (lf 2056411))) (node (node (lf 13490069641) (lf 1035947770391609434) (lf 13490069641) (lf 13490069641)) (node (lf 97318390243469) (lf 9150620990736868098106) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 1130534359494672422) (lf 14295916739) (lf 14295916739)) (node (lf 3309861) (lf 122058140155952) (lf 3309861) (lf 3309861))) (node (node (lf 3422773267) (lf 1008892085552283676) (lf 3422773267) (lf 3422773267)) (node (lf 105015777091763) (lf 8412724220483030745172) (lf 105015777091763) (lf 105015777091763)) (node (lf 23623114784) (lf 999880490263674888) (lf 23623114784) (lf 23623114784)) (lf 3318163)) (node (node (lf 981886983751221386) (lf 15435874390) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105565935583406) (lf 1103512759717183496) (lf 105565935583406) (lf 105565935583406)) (node (lf 13355938164155175485482) (lf 7305604284502109274124) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 85771235967004))) (node (node (node (lf 1597573) (lf 102261695397899) (lf 1597573) (lf 1597573)) (node (lf 125355869642884) (lf 9150485880549023481910) (lf 125355869642884) (lf 125355869642884)) (node (lf 110514207752328) (lf 1103486372645683226) (lf 110514207752328) (lf 110514207752328)) (node (lf 3227907) (lf 7010528444612839030810) (lf 3227907) (lf 3227907))) (node (node (lf 95118293049477) (lf 136347495776267) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468967) (lf 981890277923536960) (lf 7449468967) (lf 7449468967)) (node (lf 5839052823) (lf 1130512369932877872) (lf 5839052823) (lf 5839052823)) (node (lf 3244337) (lf 122058542219326) (lf 3244337) (lf 3244337))) (node (node (lf 10537312403) (lf 11543593004) (lf 10537312403) (lf 10537312403)) (node (lf 9076626847213796245654) (lf 1035953265466703958) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1876069) (lf 8781397851398063046664) (lf 1876069) (lf 1876069)) (lf 3285391)) (node (node (lf 121506572230797) (lf 136354877866086) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557171361) (lf 134702523580428) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407076245678) (lf 999890386136907788) (lf 131407076245678) (lf 131407076245678)) (lf 14227767307))) (node (node (node (lf 4630585349) (lf 1116998268757737479) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 8486511180285328752694) (lf 1400875) (lf 1400875)) (node (lf 182526178574404) (lf 134702523744288) (lf 182526178574404) (lf 182526178574404)) (node (lf 3178765) (lf 7010555471708161441828) (lf 3178765) (lf 3178765))) (node (node (lf 1187979) (lf 9150359765465805717532) (lf 1187979) (lf 1187979)) (node (lf 1369121227842879504) (lf 1035933474525855808) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 190221619183690) (lf 1130511271360757822) (lf 190221619183690) (lf 190221619183690)) (lf 3522875)) (node (node (lf 10805764245) (lf 12482953274) (lf 10805764245) (lf 10805764245)) (node (lf 103916399648923) (lf 1117015860944126048) (lf 103916399648923) (lf 103916399648923)) (node (lf 57731273252903) (lf 882780300735184904) (lf 57731273252903) (lf 57731273252903)) (lf 3391869)) (node (node (lf 4228112407) (lf 900814489246040108) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 1103466581033435156) (lf 14161633475) (lf 14161633475)) (node (lf 2023651) (lf 999910177346502668) (lf 2023651) (lf 2023651)) (lf 16644104312))) (node (node (node (lf 1105927) (lf 116557561544788) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 900822185827434554) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 1130514568150859812) (lf 16040714439) (lf 16040714439)) (node (lf 3195163) (lf 7453376409769309945894) (lf 3195163) (lf 3195163))) (node (node (lf 3288604689) (lf 9150449837458353291292) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 9150566955237920948296) (lf 3959873587) (lf 3959873587)) (node (lf 9224362949183415074970) (lf 1130534361642156102) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162443)) (node (node (lf 1269787) (lf 13422477384) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 1103475376321282056) (lf 1564735) (lf 1564735)) (node (lf 1108016365720617126) (lf 7231790286609372577804) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 819740903416971292)) (node (node (lf 15100813457) (lf 981879283881033772) (lf 15100813457) (lf 15100813457)) (node (lf 954873085387358340) (lf 134700107366420) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8121147479) (lf 7305631310497920057364) (lf 8121147479) (lf 8121147479)) (lf 94565113888779)))) (node (node (node (node (lf 548869) (lf 900822189384204346) (lf 548869) (lf 548869)) (node (lf 6778298403) (lf 864791189785149494) (lf 6778298403) (lf 6778298403)) (node (lf 40136939708425) (lf 134700241584150) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056381) (lf 6125039693076896153626) (lf 2056381) (lf 2056381))) (node (node (lf 221195) (lf 1117012563684425818) (lf 221195) (lf 221195)) (node (lf 846773498580123788) (lf 8043681241621995257920) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 981901281160872082) (lf 1130507971483648042) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3260711) (lf 104465953521726) (lf 3260711) (lf 3260711))) (node (node (lf 14161191059) (lf 9150611967044938924060) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 1026937270387376212) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709958095008) (lf 7305604282303086018568) (lf 123709958095008) (lf 123709958095008)) (lf 3424613)) (node (node (lf 15944730714125) (lf 125358956118106) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356162593) (lf 1103464381473275916) (lf 35738356162593) (lf 35738356162593)) (node (lf 893029) (lf 6272613637970259607564) (lf 893029) (lf 893029)) (lf 11543863340))) (node (node (node (lf 1597575) (lf 900825487919087680) (lf 1597575) (lf 1597575)) (node (lf 10846928735012479320070) (lf 954863183674900534) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7181262915) (lf 1130512368456482842) (lf 7181262915) (lf 7181262915)) (node (lf 3293443) (lf 122058139975706) (lf 3293443) (lf 3293443))) (node (node (lf 774704907479523466) (lf 105563585773596) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12819243183) (lf 1116998268757917760) (lf 12819243183) (lf 12819243183)) (node (lf 8120885333) (lf 134702926594110) (lf 8120885333) (lf 8120885333)) (node (lf 3391797) (lf 909835983359918150) (lf 3391797) (lf 3391797))) (node (node (lf 14295408773) (lf 109963377180726) (lf 14295408773) (lf 14295408773)) (node (lf 136902151184567) (lf 136347495776342) (lf 136902151184567) (lf 136902151184567)) (node (lf 57731139018789) (lf 792708308187611144) (lf 57731139018789) (lf 57731139018789)) (lf 3359091)) (node (node (lf 121506572181645) (lf 819749695953223724) (lf 121506572181645) (lf 121506572181645)) (node (lf 869299194305052832) (lf 1103489670241091596) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 974931) (lf 999892585160196108) (lf 974931) (lf 974931)) (lf 14630871130))) (node (node (node (lf 4630683653) (lf 109960223178824) (lf 4630683653) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 9150611981338590085174) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 1103489671583268896) (lf 1695823) (lf 1695823)) (node (lf 3244303) (lf 999903581887250468) (lf 3244303) (lf 3244303))) (node (node (lf 1433739) (lf 8412535038512355262492) (lf 1433739) (lf 1433739)) (node (lf 11879702701) (lf 8265096218100487585864) (lf 11879702701) (lf 11879702701)) (node (lf 1558295504352788506) (lf 138001460822078) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3350935)) (node (node (lf 12416458903) (lf 12483117114) (lf 12416458903) (lf 12416458903)) (node (lf 9224227824150620029098) (lf 1103458883646619656) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 108203214755541699262988326) (lf 8781541966586139164680) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3506557)) (node (node (lf 53330676293661) (lf 8043735273822407524396) (lf 53330676293661) (lf 53330676293661)) (node (lf 5704851525) (lf 1103472078591655956) (lf 5704851525) (lf 5704851525)) (node (lf 2056403) (lf 6125012668180596998164) (lf 2056403) (lf 2056403)) (lf 819749699509993516))) (node (node (node (lf 581639) (lf 123154362794070) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 9150485882748046737466) (lf 26941055082509) (lf 26941055082509)) (node (lf 1843407) (lf 1103512761596231716) (lf 1843407) (lf 1843407)) (node (lf 3375389) (lf 8781559997477323096102) (lf 3375389) (lf 3375389))) (node (node (lf 1187981) (lf 8486403079600620503068) (lf 1187981) (lf 1187981)) (node (lf 12550824099) (lf 9150611991234194735176) (lf 12550824099) (lf 12550824099)) (node (lf 14832853149) (lf 1130534361910591562) (lf 14832853149) (lf 14832853149)) (lf 3391829)) (node (node (lf 50031738707987) (lf 126457259802696) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362592311) (lf 138001058430984) (lf 4362592311) (lf 4362592311)) (node (lf 66527500755017) (lf 666609717644263436) (lf 66527500755017) (lf 66527500755017)) (lf 954848888546885643)) (node (node (lf 2617548835) (lf 9150593961442522431532) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276696404100) (lf 1103466581167652886) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 974903) (lf 7305766418486741418004) (lf 974903) (lf 974903)) (lf 837769590141796363)))) (node (node (node (node (lf 286739) (lf 981886979388424203) (lf 286739) (lf 286739)) (node (lf 10773348923200854310916) (lf 8486367065097252634678) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7047028805) (lf 1130493676758532122) (lf 7047028805) (lf 7047028805)) (node (lf 137455329837244) (lf 7305631313796454940698) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 1269899) (lf 1117015862219309152) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 9150485886046581620800) (lf 3288719403) (lf 3288719403)) (node (lf 121510330671253) (lf 1130514568553513002) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195179) (lf 122059348181066) (lf 3195179) (lf 3195179))) (node (node (lf 12013756563) (lf 105564659515436) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669463) (lf 1008926169741606998) (lf 135802102669463) (lf 135802102669463)) (node (lf 7181492323) (lf 6125057697579801018376) (lf 7181492323) (lf 7181492323)) (lf 3309929)) (node (node (lf 1279038238836817932) (lf 125359358771296) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926222913568) (lf 1130491476795719692) (lf 175926222913568) (lf 175926222913568)) (node (lf 7449960551) (lf 7453205258689818394636) (lf 7449960551) (lf 7449960551)) (lf 12483354682))) (node (node (node (lf 1335443) (lf 105558888153099) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 1026920777310191670) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416439491) (lf 137999044902938) (lf 120410416439491) (lf 120410416439491)) (node (lf 3547567) (lf 855771897110446112) (lf 3547567) (lf 3547567))) (node (node (lf 385041) (lf 125354795368476) (lf 385041) (lf 385041)) (node (lf 16040452267) (lf 981890278997311552) (lf 16040452267) (lf 16040452267)) (node (lf 6510256201) (lf 138001998348358) (lf 6510256201) (lf 6510256201)) (node (lf 3522869) (lf 1071965570348154950) (lf 3522869) (lf 3522869))) (node (node (lf 47832446984211) (lf 123157516910646) (lf 47832446984211) (lf 47832446984211)) (node (lf 1531963) (lf 1026940568922259546) (lf 1531963) (lf 1531963)) (node (lf 125909316706469) (lf 101164197412872) (lf 125909316706469) (lf 125909316706469)) (lf 3375481)) (node (node (lf 8117414157133615939724) (lf 819749697295401004) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5033746499) (lf 1130514566540247052) (lf 5033746499) (lf 5033746499)) (node (lf 679987) (lf 792710507210866700) (lf 679987) (lf 679987)) (lf 15301640199))) (node (node (node (lf 13221568645) (lf 109960223342664) (lf 13221568645) (lf 13221568645)) (node (lf 96218878664867) (lf 864793388808405050) (lf 96218878664867) (lf 96218878664867)) (node (lf 1695947) (lf 1103473179177041956) (lf 1695947) (lf 1695947)) (node (lf 3195157) (lf 7010528451209908797478) (lf 3195157) (lf 3195157))) (node (node (lf 1695919) (lf 7084387479601361141788) (lf 1695919) (lf 1695919)) (node (lf 11879686289) (lf 9150539933640156676168) (lf 11879686289) (lf 11879686289)) (node (lf 121510733373595) (lf 134705074176068) (lf 121510733373595) (lf 121510733373595)) (lf 3522881)) (node (node (lf 12416360585) (lf 12885606464) (lf 12416360585) (lf 12416360585)) (node (lf 9224227823600260169882) (lf 1103466580228128776) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 135805726941383) (lf 5682263784414951669772) (lf 135805726941383) (lf 135805726941383)) (lf 3408255)) (node (node (lf 87046201075363972919820304) (lf 981879282807259180) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111478853827) (lf 1103478675661520916) (lf 117111478853827) (lf 117111478853827)) (node (lf 1728691) (lf 7231817312605183361044) (lf 1728691) (lf 1728691)) (lf 954857688331354156))) (node (node (node (lf 1630343) (lf 9329000534) (lf 1630343) (lf 1630343)) (node (lf 11068532859376786292772) (lf 102261695627322) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1843345) (lf 134702523793446) (lf 1843345) (lf 1843345)) (node (lf 3490077) (lf 792726999885283370) (lf 3490077) (lf 3490077))) (node (node (lf 11879587985) (lf 954848890023739420) (lf 11879587985) (lf 11879587985)) (node (lf 169328146415636) (lf 1026937269984608340) (lf 169328146415636) (lf 169328146415636)) (node (lf 1008927827197329564) (lf 134706147213416) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3408215)) (node (node (lf 102814874558611) (lf 119860995244116) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228341791) (lf 1130511267736879112) (lf 4228341791) (lf 4228341791)) (node (lf 61030211084331) (lf 828744804203675660) (lf 61030211084331) (lf 61030211084331)) (lf 85771235803164)) (node (node (lf 6644129827) (lf 1116987273641803820) (lf 6644129827) (lf 6644129827)) (node (lf 98531217785703672605851654) (lf 1103473178237517846) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712130791) (lf 5903651740395191353366) (lf 16712130791) (lf 16712130791)) (lf 100064618528822)))) (node (node (node (node (lf 1106053) (lf 1026922978950807610) (lf 1106053) (lf 1106053)) (node (lf 125355869642914) (lf 900819986804178998) (lf 125355869642914) (lf 125355869642914)) (node (lf 13490512069) (lf 1130496975293464602) (lf 13490512069) (lf 13490512069)) (node (lf 25636552766) (lf 6272640667264605274138) (lf 25636552766) (lf 25636552766))) (node (node (lf 1946263557) (lf 1117018061242564708) (lf 1946263557) (lf 1946263557)) (node (lf 3154468903) (lf 8412670166292385923136) (lf 3154468903) (lf 3154468903)) (node (lf 9003002017000365523092) (lf 1103512761998884906) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3457325) (lf 999907981678657598) (lf 3457325) (lf 3457325))) (node (node (lf 1946329107) (lf 119858310889516) (lf 1946329107) (lf 1946329107)) (node (lf 135801968320663) (lf 1117012562409111638) (lf 135801968320663) (lf 135801968320663)) (node (lf 15369789635) (lf 7010510420318724866056) (lf 15369789635) (lf 15369789635)) (lf 3441003)) (node (node (lf 86322065875085) (lf 126459138850916) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389105) (lf 1130494775330652172) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449927727) (lf 738667311682322444) (lf 7449927727) (lf 7449927727)) (lf 12886040640))) (node (node (node (lf 1089541) (lf 1035933476740448320) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 8412697182392592056374) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119860392116362) (lf 1130494776672829472) (lf 119860392116362) (lf 119860392116362)) (node (lf 3227913) (lf 828755800930730020) (lf 3227913) (lf 3227913))) (node (node (lf 385055) (lf 7822194192156302082076) (lf 385055) (lf 385055)) (node (lf 8781505959783715651750) (lf 9150593972437638709312) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12691900407449786155080) (lf 16443179112) (lf 12691900407449786155080) (lf 12691900407449786155080)) (lf 3522871)) (node (node (lf 10256777044239291965446) (lf 136351656640566) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1414164371814629402) (lf 1026943867457142880) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 134155788124324) (lf 855758702970912776) (lf 134155788124324) (lf 134155788124324)) (lf 3539321)) (node (node (lf 2214846487) (lf 7379562415175108132908) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 1103512759985618956) (lf 15235326147) (lf 15235326147)) (node (lf 2007267) (lf 855760901994168332) (lf 2007267) (lf 2007267)) (lf 15435874315))) (node (node (node (lf 11074183301) (lf 1008922873824018516) (lf 11074183301) (lf 11074183301)) (node (lf 783720904639398026) (lf 8486367067296275890234) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198023) (lf 138001058660388) (lf 13893198023) (lf 13893198023)) (node (lf 3277079) (lf 7305766428382346068006) (lf 3277079) (lf 3277079))) (node (node (lf 2214731789) (lf 7379562406379015110684) (lf 2214731789) (lf 2214731789)) (node (lf 450611) (lf 1117002666804428872) (lf 450611) (lf 450611)) (node (lf 120410684874907) (lf 138003609075782) (lf 120410684874907) (lf 120410684874907)) (lf 3227975)) (node (node (lf 101165808402580) (lf 126456722931776) (lf 101165808402580) (lf 101165808402580)) (node (lf 12953559213) (lf 1103472077786349576) (lf 12953559213) (lf 12953559213)) (node (lf 1108016365720846534) (lf 6272559594774731063308) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 10470088732)) (node (node (lf 15100813469) (lf 1116987273641639980) (lf 15100813469) (lf 15100813469)) (node (lf 117111478853765) (lf 1103490770289606676) (lf 117111478853765) (lf 117111478853765)) (node (lf 2007253) (lf 6272613642368306118676) (lf 2007253) (lf 2007253)) (lf 981879286095626284))) (node (node (node (lf 9740205138888510980100) (lf 1008926169741606923) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390292621) (lf 9150566947541339553850) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 1130514568285077542) (lf 6107603027) (lf 6107603027)) (node (lf 3244321) (lf 101166479114282) (lf 3244321) (lf 3244321))) (node (node (lf 1543675923) (lf 85769021210652) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 8265123246295321624660) (lf 34638307581975) (lf 34638307581975)) (node (lf 123160269373646) (lf 630578721601978376) (lf 123160269373646) (lf 123160269373646)) (lf 3391835)) (node (node (lf 837755303000948874) (lf 14227947604) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 106115691372719) (lf 134705073684488) (lf 106115691372719) (lf 106115691372719)) (node (lf 13355938164705535475786) (lf 6493947545257412608012) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 1026906483658555403)) (node (node (lf 15235063971) (lf 8043618185729653817398) (lf 15235063971) (lf 15235063971)) (node (lf 927851487757353094) (lf 1130500273559961622) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 206716307161192) (lf 999890386807996438) (lf 206716307161192) (lf 206716307161192)) (lf 1008906381418037302))))) (node (node (node (node (node (lf 90117) (lf 1116992772475125814) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 9150422830154240180278) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 1130512368188047382) (lf 1646665) (lf 1646665)) (node (lf 2056379) (lf 999907978994302998) (lf 2056379) (lf 2056379))) (node (node (lf 900799099506311300) (lf 119853881704459) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915460010125) (lf 1116994970223198266) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916691) (lf 1130500274902138922) (lf 14295916691) (lf 14295916691)) (node (lf 3162407) (lf 891809490222497840) (lf 3162407) (lf 3162407))) (node (node (lf 10134659219) (lf 9150593952646429409308) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 1008922871877861460) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101321437) (lf 7305586267904576503816) (lf 15101321437) (lf 15101321437)) (lf 3408225)) (node (node (lf 1286173) (lf 868438) (lf 1286173) (lf 1286173)) (node (lf 105565935550638) (lf 1130534357481406472) (lf 105565935550638) (lf 105565935550638)) (node (lf 7315742821) (lf 7453178237092054122508) (lf 7315742821) (lf 7315742821)) (lf 1116978477548142603))) (node (node (node (lf 1138823) (lf 102263910383674) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 8043735279319965663286) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1130507970409906202) (lf 1663051) (lf 1663051)) (node (lf 3252619) (lf 7453250302382673575962) (lf 3252619) (lf 3252619))) (node (node (lf 6346382602072256233604) (lf 136348770959466) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 1008911876090413120) (lf 7449600047) (lf 7449600047)) (node (lf 12618104419007622332438) (lf 1130514568956166192) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260721) (lf 1071961172301643838) (lf 3260721) (lf 3260721))) (node (node (lf 14295408787) (lf 136350985551916) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651826838) (lf 125351439925334) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 57731139264549) (lf 7010528434717234380808) (lf 57731139264549) (lf 57731139264549)) (lf 3309935)) (node (node (lf 88521223348365) (lf 16643981418) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115288670369) (lf 138001058463756) (lf 106115288670369) (lf 106115288670369)) (node (lf 1958065) (lf 828755799320117260) (lf 1958065) (lf 1958065)) (lf 14228217940))) (node (node (node (lf 1409392645) (lf 1116998268757737483) (lf 1409392645) (lf 1409392645)) (node (lf 58827026571307) (lf 1008906379203444790) (lf 58827026571307) (lf 58827026571307)) (node (lf 182526178574348) (lf 138001058627616) (lf 182526178574348) (lf 182526178574348)) (node (lf 3244301) (lf 7453277329477995986980) (lf 3244301) (lf 3244301))) (node (node (lf 1187975) (lf 6863008536317934354460) (lf 1187975) (lf 1187975)) (node (lf 11215908654132681342992) (lf 9150620994035402981440) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 190221619183642) (lf 1130512370872401982) (lf 190221619183642) (lf 190221619183642)) (lf 3244351)) (node (node (lf 10134659209) (lf 119859250413626) (lf 10134659209) (lf 10134659209)) (node (lf 105015911276715) (lf 1035953265735155812) (lf 105015911276715) (lf 105015911276715)) (node (lf 61029808365607) (lf 7453376393276635529224) (lf 61029808365607) (lf 61029808365607)) (lf 3416479)) (node (node (lf 1318945) (lf 8412616112101741101100) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 1130488178797658132) (lf 15235375299) (lf 15235375299)) (node (lf 2023635) (lf 909804097522712588) (lf 2023635) (lf 2023635)) (lf 16643981323))) (node (node (node (lf 73735) (lf 1117009263874179083) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 8265042167208377647162) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 134705073913892) (lf 16040845519) (lf 16040845519)) (node (lf 3244315) (lf 999907980068044838) (lf 3244315) (lf 3244315))) (node (node (lf 9731940489) (lf 7822320292945868685340) (lf 9731940489) (lf 9731940489)) (node (lf 12550856883) (lf 8412724213885960978504) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956382669815962) (lf 138003609108554) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3195211)) (node (node (lf 50029725442067) (lf 119860189937736) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356244535) (lf 1130496974085505032) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076870067985174806694) (lf 7305577262904345001996) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 837755296490422283)) (node (node (lf 15101075617) (lf 9150566939844758159404) (lf 15101075617) (lf 15101075617)) (node (lf 1026930679425286276) (lf 137998642249748) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121147447) (lf 7453205263087864905748) (lf 8121147447) (lf 8121147447)) (lf 94567328989228)))) (node (node (node (node (lf 155659) (lf 954865381221548043) (lf 155659) (lf 155659)) (node (lf 3020201989) (lf 8043645207327418089526) (lf 3020201989) (lf 3020201989)) (node (lf 7047028807) (lf 1130534358420930582) (lf 7047028807) (lf 7047028807)) (node (lf 2007261) (lf 6272613645666841002010) (lf 2007261) (lf 2007261))) (node (node (lf 352267) (lf 123152416636939) (lf 352267) (lf 352267)) (node (lf 846771849111306380) (lf 8265042170506912530496) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1744981) (lf 1103489672254357546) (lf 1744981) (lf 1744981)) (node (lf 3309863) (lf 1071961177267748926) (lf 3309863) (lf 3309863))) (node (node (lf 10403111059) (lf 1035913683316555804) (lf 10403111059) (lf 10403111059)) (node (lf 135802505339063) (lf 9150611997831264501844) (lf 135802505339063) (lf 135802505339063)) (node (lf 1859683) (lf 693629116385280008) (lf 1859683) (lf 1859683)) (lf 3457381)) (node (node (lf 18143888187405) (lf 126458467762266) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926223028272) (lf 1103466580496564236) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315693613) (lf 7010483400919983849484) (lf 7315693613) (lf 7315693613)) (lf 12214919222))) (node (node (node (lf 1204363) (lf 954868679756480523) (lf 1204363) (lf 1204363)) (node (lf 10847144907794593103878) (lf 9150539923744552026166) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7181393995) (lf 1103492969715548186) (lf 7181393995) (lf 7181393995)) (node (lf 3318163) (lf 101165405372442) (lf 3318163) (lf 3318163))) (node (node (lf 774704907278172292) (lf 109961632350236) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040468655) (lf 8265123235300205346880) (lf 16040468655) (lf 16040468655)) (node (lf 6510272585) (lf 138001461477438) (lf 6510272585) (lf 6510272585)) (node (lf 3424565) (lf 8781560015069509140550) (lf 3424565) (lf 3424565))) (node (node (lf 117108525670533) (lf 116560447045686) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622839) (lf 8412724223781565628506) (lf 16711622839) (lf 16711622839)) (node (lf 13134568226422340206660) (lf 855785093397463048) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3391859)) (node (node (lf 6936696433977169445004) (lf 8043600165833586163756) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 869298094524989600) (lf 1103490769752735756) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 974899) (lf 765688909446594572) (lf 974899) (lf 974899)) (lf 15033491552))) (node (node (node (lf 9463472261) (lf 981894679258415176) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 1035927976967716918) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 1130514567882424352) (lf 5302214727) (lf 5302214727)) (node (lf 3260687) (lf 7305793448880598712356) (lf 3260687) (lf 3260687))) (node (node (lf 1695883) (lf 8486322014807327686684) (lf 1695883) (lf 1695883)) (node (lf 12953460911) (lf 8412670170690432434248) (lf 12953460911) (lf 12953460911)) (node (lf 122610379350219) (lf 1130534361105285182) (lf 122610379350219) (lf 122610379350219)) (lf 3408193)) (node (node (lf 12416376969) (lf 136351925076026) (lf 12416376969) (lf 12416376969)) (node (lf 9224227824150620029082) (lf 1103463281693196296) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 131407143526599) (lf 122054918340616) (lf 131407143526599) (lf 131407143526599)) (lf 3539325)) (node (node (lf 53330676293649) (lf 8265096202707324796972) (lf 53330676293649) (lf 53330676293649)) (node (lf 6778593349) (lf 1103473178103300116) (lf 6778593349) (lf 6778593349)) (node (lf 2056371) (lf 6272586620770541846548) (lf 2056371) (lf 2056371)) (lf 837764092583575563))) (node (node (node (lf 1122439) (lf 123151745466379) (lf 1122439) (lf 1122439)) (node (lf 59926672416805) (lf 954865382698156090) (lf 59926672416805) (lf 59926672416805)) (node (lf 1843401) (lf 1130534359360454692) (lf 1843401) (lf 1843401)) (node (lf 3391773) (lf 122056931606566) (lf 3391773) (lf 3391773))) (node (node (lf 10805715081) (lf 9150485866255372320796) (lf 10805715081) (lf 10805715081)) (node (lf 12550824083) (lf 1117002666804592712) (lf 12550824083) (lf 12550824083)) (node (lf 15101305045) (lf 16443490408) (lf 15101305045) (lf 15101305045)) (lf 3424597)) (node (node (lf 85231410240267290920763402) (lf 13422641224) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592303) (lf 1103486371437723656) (lf 4362592303) (lf 4362592303)) (node (lf 66527500738633) (lf 8781316788803793485836) (lf 66527500738633) (lf 66527500738633)) (lf 954848892238331932)) (node (node (lf 2885984291) (lf 8486529189186280128556) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 1130488178931875862) (lf 1630279) (lf 1630279)) (node (lf 7986798679) (lf 7453367392674450538516) (lf 7986798679) (lf 7986798679)) (lf 837769595577647158)))) (node (node (node (node (lf 548883) (lf 981886982677020730) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 864791191127326774) (lf 125905692565667) (lf 125905692565667)) (node (lf 4899512329) (lf 1103473178505953306) (lf 4899512329) (lf 4899512329)) (node (lf 7986864191) (lf 7453205266386399789082) (lf 7986864191) (lf 7986864191))) (node (node (lf 1400971) (lf 1035953267949748324) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 954868679890862144) (lf 3288719399) (lf 3288719399)) (node (lf 1098999269653364932) (lf 138003608846378) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3244331) (lf 111063023288394) (lf 3244331) (lf 3244331))) (node (node (lf 14161240211) (lf 109962706092076) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841239) (lf 1026940568519524438) (lf 105015642841239) (lf 105015642841239)) (node (lf 6913024067) (lf 7305649318299359805448) (lf 6913024067) (lf 6913024067)) (lf 3342697)) (node (node (lf 1279039888305586188) (lf 126458870415456) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691421881) (lf 1103472078054785036) (lf 106115691421881) (lf 106115691421881)) (node (lf 7449960527) (lf 828752500785184780) (lf 7449960527) (lf 7449960527)) (lf 12482723851))) (node (node (node (lf 1597587) (lf 981890277923356683) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 100062672371766) (lf 127005875298467) (lf 127005875298467)) (node (lf 981897982089117834) (lf 1130534358689366042) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3383707) (lf 7453367399271520305184) (lf 3383707) (lf 3383707))) (node (node (lf 647185) (lf 126454307012636) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 9150566950839874437184) (lf 12819226791) (lf 12819226791)) (node (lf 8120967253) (lf 138002266783818) (lf 8120967253) (lf 8120967253)) (node (lf 3359031) (lf 1071967769371410506) (lf 3359031) (lf 3359031))) (node (node (lf 47832447049751) (lf 125356540198966) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638576115739) (lf 9150612001129799385178) (lf 34638576115739) (lf 34638576115739)) (node (lf 134155788370116) (lf 7231979435594699227144) (lf 134155788370116) (lf 134155788370116)) (lf 3408249)) (node (node (lf 8117414155484147122316) (lf 9150404810258172526636) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13356277955) (lf 138003608600588) (lf 13356277955) (lf 13356277955)) (node (lf 1666396739890462770) (lf 855785093665898508) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 15301640203))) (node (node (node (lf 10000375941) (lf 1117002668079775816) (lf 10000375941) (lf 10000375941)) (node (lf 102816082665643) (lf 8043645209526441345082) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695943) (lf 1130494776941264932) (lf 1695943) (lf 1695943)) (node (lf 3162391) (lf 855785095410728998) (lf 3162391) (lf 3162391))) (node (node (lf 927837190414745734) (lf 8043618171436002656284) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12953460881) (lf 1008916274136924232) (lf 12953460881) (lf 12953460881)) (node (lf 122610245066955) (lf 138003609059396) (lf 122610245066955) (lf 122610245066955)) (lf 3547567)) (node (node (lf 12416458889) (lf 119859653066816) (lf 12416458889) (lf 12416458889)) (node (lf 12953559227) (lf 1130488177992351752) (lf 12953559227) (lf 12953559227)) (node (lf 135805726941351) (lf 5903624713299868942348) (lf 135805726941351) (lf 135805726941351)) (lf 3441023)) (node (node (lf 10625756967207516225552) (lf 1008900880974135340) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125907571876035) (lf 134702523645972) (lf 125907571876035) (lf 125907571876035)) (node (lf 9224480056518695862450) (lf 7305604288900155785236) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 94567060389932))) (node (node (node (lf 1122313) (lf 136348502523990) (lf 1122313) (lf 1122313)) (node (lf 11068532857727317475340) (lf 1116994970223034426) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 123159128375440) (lf 138001058676774) (lf 123159128375440) (lf 123159128375440)) (node (lf 3522845) (lf 855785095679164458) (lf 3522845) (lf 3522845))) (node (node (lf 1319057) (lf 9150539909450900865052) (lf 1319057) (lf 1319057)) (node (lf 20669825044) (lf 1035944469373567060) (lf 20669825044) (lf 20669825044)) (node (lf 123710025195727) (lf 5460866824533992112136) (lf 123710025195727) (lf 123710025195727)) (lf 3178841)) (node (node (lf 120407060603027) (lf 123159530176596) (lf 120407060603027) (lf 120407060603027)) (node (lf 96111964126363120197550110) (lf 1103490769484300296) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 59930564976683) (lf 6051225687487578062860) (lf 59930564976683) (lf 59930564976683)) (lf 981870486713761803)) (node (node (lf 11208532131) (lf 7379535399074901999670) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 1130494776001740822) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16712130743) (lf 6272586621870053474326) (lf 16712130743) (lf 16712130743)) (lf 100064886964278)))) (node (node (node (node (lf 1138821) (lf 1035930178205564986) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 8265042165009354391606) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 110514274869385) (lf 1130500273828397082) (lf 110514274869385) (lf 110514274869385)) (node (lf 25636487230) (lf 828753601236353050) (lf 25636487230) (lf 25636487230))) (node (node (lf 3020136461) (lf 126452897759334) (lf 3020136461) (lf 3020136461)) (node (lf 4228243499) (lf 8486457142587358347328) (lf 4228243499) (lf 4228243499)) (node (lf 1098999269653250196) (lf 1130534359763107882) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3522861) (lf 891817186803892286) (lf 3522861) (lf 3522861))) (node (node (lf 5704425491) (lf 123156845821996) (lf 5704425491) (lf 5704425491)) (node (lf 7010591510958326464662) (lf 1026943867054456918) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15369789603) (lf 7305658325498614562824) (lf 15369789603) (lf 15369789603)) (lf 3457387)) (node (node (lf 103914386186389) (lf 15301689444) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691389089) (lf 1103475376589717516) (lf 106115691389089) (lf 106115691389089)) (node (lf 13503516619794991923246) (lf 6272640659568023879692) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 13422362631))) (node (node (node (lf 872488965) (lf 105560230330375) (lf 872488965) (lf 872488965)) (node (lf 1035927981061849222) (lf 8486484158687564480566) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981897982089117834) (lf 1103475377931894816) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3260681) (lf 7453250307880231714852) (lf 3260681) (lf 3260681))) (node (node (lf 647199) (lf 774704903586414620) (lf 647199) (lf 647199)) (node (lf 1450033) (lf 8486529200181396406336) (lf 1450033) (lf 1450033)) (node (lf 1549304248285167688) (lf 16845832296) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 3359035)) (node (node (lf 84023517546408279781031942) (lf 105565599039546) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414164371814563866) (lf 9150612004428334268512) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1892455) (lf 8781505937789120135176) (lf 1892455) (lf 1892455)) (lf 3187075)) (node (node (lf 4228128799) (lf 864785693569187884) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 1130534357749841932) (lf 13624729795) (lf 13624729795)) (node (lf 2007251) (lf 7453367388276404027404) (lf 2007251) (lf 2007251)) (lf 15436177510))) (node (node (node (lf 13221666949) (lf 1026937269984591883) (lf 13221666949) (lf 13221666949)) (node (lf 837765199746654346) (lf 864793390150582330) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14966972619) (lf 1130507971080994852) (lf 14966972619) (lf 14966972619)) (node (lf 3293463) (lf 7453340380972290916390) (lf 3293463) (lf 3293463))) (node (node (lf 3288473613) (lf 8043645193033766928412) (lf 3288473613) (lf 3288473613)) (node (lf 483379) (lf 8265123239698251857992) (lf 483379) (lf 483379)) (node (lf 9224371956933029675210) (lf 134703462809670) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260743)) (node (node (lf 101165137297544) (lf 12885770304) (lf 101165137297544) (lf 101165137297544)) (node (lf 12953559197) (lf 1130493675550572552) (lf 12953559197) (lf 12953559197)) (node (lf 1108016365720846502) (lf 6493920523659648335884) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 10469212171)) (node (node (lf 106113677893777) (lf 8265123224305089069100) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907571875973) (lf 1103492969312894996) (lf 125907571875973) (lf 125907571875973)) (node (lf 2023543) (lf 828750302298767380) (lf 2023543) (lf 2023543)) (lf 1008900883859898412))) (node (node (node (lf 1188989884648439812) (lf 1008926172627337306) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 103915460059301) (lf 8486529196882861523002) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107619411) (lf 138003608813606) (lf 6107619411) (lf 6107619411)) (node (lf 3277089) (lf 999903582289903658) (lf 3277089) (lf 3277089))) (node (node (lf 1812111379) (lf 1116978477548617756) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 8486484175180238897236) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15034212558) (lf 5534689829625983565832) (lf 15034212558) (lf 15034212558)) (lf 3473755)) (node (node (lf 981870491076804746) (lf 136353669906516) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 105015911309487) (lf 138003608567816) (lf 105015911309487) (lf 105015911309487)) (node (lf 13355938164705535475754) (lf 828747003226963980) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 1026906486276390940)) (node (node (lf 11476983971) (lf 8264979114614571089974) (lf 11476983971) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 134702523662358) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712122612) (lf 122058139942934) (lf 16712122612) (lf 16712122612)) (lf 1026920777309929483))))) (node (node (node (node (node (lf 155653) (lf 864793387331960843) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 7379562420672666271798) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528773) (lf 1130514567211335702) (lf 4899528773) (lf 4899528773)) (node (lf 3113068) (lf 891795196571336726) (lf 3113068) (lf 3113068))) (node (node (lf 1138699) (lf 119856096428122) (lf 1138699) (lf 1138699)) (node (lf 846773498580123812) (lf 7822320312737077985344) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698569923) (lf 134702523826218) (lf 14698569923) (lf 14698569923)) (node (lf 3211559) (lf 909831590682116158) (lf 3211559) (lf 3211559))) (node (node (lf 10403094675) (lf 8486529180390187106332) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957911) (lf 9150593983432754987092) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101321377) (lf 7453160220494521352200) (lf 15101321377) (lf 15101321377)) (lf 3490145)) (node (node (lf 18143888236565) (lf 16643981398) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015844192430) (lf 1103463281961631756) (lf 105015844192430) (lf 105015844192430)) (node (lf 893035) (lf 999883789067042828) (lf 893035) (lf 893035)) (lf 1116978478823964700))) (node (node (node (lf 1204359) (lf 1116994970222805003) (lf 1204359) (lf 1204359)) (node (lf 56628540137507) (lf 8265096208204882935862) (lf 56628540137507) (lf 56628540137507)) (node (lf 6107553867) (lf 1103489671180615706) (lf 6107553867) (lf 6107553867)) (node (lf 3260675) (lf 999892586099720218) (lf 3260675) (lf 3260675))) (node (node (lf 702640716170477700) (lf 94568469331996) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11879702699) (lf 1026926274868330560) (lf 11879702699) (lf 11879702699)) (node (lf 6510272597) (lf 138003608895536) (lf 6510272597) (lf 6510272597)) (node (lf 3309873) (lf 999907982081310788) (lf 3309873) (lf 3309873))) (node (node (lf 117108525670547) (lf 102266795671606) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 1117018059967332438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 59930162520101) (lf 7305676339897124077576) (lf 59930162520101) (lf 59930162520101)) (lf 3342703)) (node (node (lf 103914654638221) (lf 7379517379178834346028) (lf 103914654638221) (lf 103914654638221)) (node (lf 869299194305118384) (lf 1103486371706159116) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1949872) (lf 7010528436916257636364) (lf 1949872) (lf 1949872)) (lf 1106006))) (node (node (node (lf 2483134469) (lf 1116998270033264704) (lf 2483134469) (lf 2483134469)) (node (lf 58827831877675) (lf 8486529194683838267446) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495254454881517580) (lf 1103486373048336416) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 3162383) (lf 792723701350400036) (lf 3162383) (lf 3162383))) (node (node (lf 1433745) (lf 7084369465202851627036) (lf 1433745) (lf 1433745)) (node (lf 1369129474381430800) (lf 1116998268758081600) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 190221619118106) (lf 1130514569895690302) (lf 190221619118106) (lf 190221619118106)) (lf 3277119)) (node (node (lf 12416376981) (lf 123157785346106) (lf 12416376981) (lf 12416376981)) (node (lf 105015911276699) (lf 9150621013826612281444) (lf 105015911276699) (lf 105015911276699)) (node (lf 65428391780391) (lf 999907978054778888) (lf 65428391780391) (lf 65428391780391)) (lf 3441021)) (node (node (lf 53328528793629) (lf 900814490588217388) (lf 53328528793629) (lf 53328528793629)) (node (lf 8338874188302428700867) (lf 1103469879568367636) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2023603) (lf 1071978766501003276) (lf 2023603) (lf 2023603)) (lf 16644137080))) (node (node (node (lf 188423) (lf 1117009265149542484) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 8412616119798322495546) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101190345) (lf 138003608797220) (lf 15101190345) (lf 15101190345)) (node (lf 3277083) (lf 891803992664358950) (lf 3277083) (lf 3277083))) (node (node (lf 10805715085) (lf 8265042150715703230492) (lf 10805715085) (lf 10805715085)) (node (lf 12282388643) (lf 9150593976835685220424) (lf 12282388643) (lf 12282388643)) (node (lf 15101305051) (lf 134703731245130) (lf 15101305051) (lf 15101305051)) (lf 3457357)) (node (node (lf 50031738724379) (lf 123158724870216) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592315) (lf 1130500272620437512) (lf 4362592315) (lf 4362592315)) (node (lf 66527500755045) (lf 7453151215494289850380) (lf 66527500755045) (lf 66527500755045)) (lf 837755301926486044)) (node (node (lf 1008911880453062800) (lf 8412724198492798189612) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8412670170696942895236) (lf 1103512760522489876) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 974951) (lf 8781370836397368541204) (lf 974951) (lf 974951)) (lf 1116987273641295883)))) (node (node (node (node (lf 286731) (lf 102260353220619) (lf 286731) (lf 286731)) (node (lf 6778363941) (lf 8265006136212335362102) (lf 6778363941) (lf 6778363941)) (node (lf 4899528713) (lf 1103469879971020826) (lf 4899528713) (lf 4899528713)) (node (lf 2007229) (lf 7010483408616565243930) (lf 2007229) (lf 2007229))) (node (node (lf 614411) (lf 123154631311456) (lf 614411) (lf 614411)) (node (lf 846773498580074636) (lf 8412616123096857378880) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5704818709) (lf 1103490771766001706) (lf 5704818709) (lf 5704818709)) (node (lf 3326247) (lf 122059079745606) (lf 3326247) (lf 3326247))) (node (node (lf 12013723795) (lf 1116978477548781596) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 9150621005030519259220) (lf 101717107859607) (lf 101717107859607)) (node (lf 6913040483) (lf 7305631303900850290696) (lf 6913040483) (lf 6913040483)) (lf 3408231)) (node (node (lf 1279039888305635348) (lf 14630600794) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 175926223028256) (lf 1130488178260787212) (lf 175926223028256) (lf 175926223028256)) (node (lf 892973) (lf 7231844329804901122060) (lf 892973) (lf 892973)) (lf 12214255627))) (node (node (node (lf 1335435) (lf 954868683447631936) (lf 1335435) (lf 1335435)) (node (lf 10847144912192639614982) (lf 981884780365398070) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829979639883) (lf 1130514567479771162) (lf 58829979639883) (lf 58829979639883)) (node (lf 3350935) (lf 7453340374375221149722) (lf 3350935) (lf 3350935))) (node (node (lf 139271) (lf 116558702215196) (lf 139271) (lf 139271)) (node (lf 11745452199) (lf 8412697187890150195264) (lf 11745452199) (lf 11745452199)) (node (lf 8120967255) (lf 134703329247300) (lf 8120967255) (lf 8120967255)) (node (lf 3473717) (lf 122059079090246) (lf 3473717) (lf 3473717))) (node (node (lf 954848892909928580) (lf 12214517814) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16711688377) (lf 1008926170412744794) (lf 16711688377) (lf 16711688377)) (node (lf 13134568226422340206628) (lf 891813890416492552) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3424627)) (node (node (lf 8117288054694580748428) (lf 8264961094718503436332) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4765294659) (lf 1130512367516958732) (lf 4765294659) (lf 4765294659)) (node (lf 811091) (lf 828759097855049740) (lf 811091) (lf 811091)) (lf 15033171979))) (node (node (node (lf 10000343173) (lf 1026930675263766600) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267570048622602) (lf 7379562422871689527354) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731147) (lf 138003608764448) (lf 7449731147) (lf 7449731147)) (node (lf 3293455) (lf 891802893152731172) (lf 3293455) (lf 3293455))) (node (node (lf 1433735) (lf 819740901202378780) (lf 1433735) (lf 1433735)) (node (lf 106114751766673) (lf 8486457146985404858440) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610379350171) (lf 1103490773510832196) (lf 122610379350171) (lf 122610379350171)) (lf 3440961)) (node (node (lf 10805747849) (lf 109964048269376) (lf 10805747849) (lf 10805747849)) (node (lf 9224227824150619963546) (lf 1103464381204840456) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 131407143526567) (lf 1071931485487693832) (lf 131407143526567) (lf 131407143526567)) (lf 3359103)) (node (node (lf 10625612834976808796176) (lf 954857686116761644) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55531042054213) (lf 1103475377126588436) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859795) (lf 828747003763834900) (lf 1859795) (lf 1859795)) (lf 837764098019508268))) (node (node (node (lf 1237127) (lf 125353654517846) (lf 1237127) (lf 1237127)) (node (lf 59926672416781) (lf 9150539925943575281722) (lf 59926672416781) (lf 59926672416781)) (node (lf 15101141137) (lf 1130496976098770982) (lf 15101141137) (lf 15101141137)) (node (lf 3440925) (lf 1071978768245833766) (lf 3440925) (lf 3440925))) (node (node (lf 11879456905) (lf 954848888681562140) (lf 11879456905) (lf 11879456905)) (node (lf 20669939748) (lf 981901273039814740) (lf 20669939748) (lf 20669939748)) (node (lf 15101304989) (lf 16846143592) (lf 15101304989) (lf 15101304989)) (lf 3490133)) (node (node (lf 85232590957989897477251082) (lf 136352864600136) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362592287) (lf 1130507969201946632) (lf 4362592287) (lf 4362592287)) (node (lf 1621353597059760200) (lf 5682272791614206427148) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 85770967367708)) (node (node (lf 2886000675) (lf 1026915280154820652) (lf 2886000675) (lf 2886000675)) (node (lf 56630687899719) (lf 1103469879702585366) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986798647) (lf 891794097059708948) (lf 7986798647) (lf 7986798647)) (lf 864791188308672523)))) (node (node (node (node (lf 548899) (lf 1008908580441292858) (lf 548899) (lf 548899)) (node (lf 125905692565637) (lf 9150449851752004452406) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259970569) (lf 1130494776270176282) (lf 57729259970569) (lf 57729259970569)) (node (lf 25636552814) (lf 6272631660065350516762) (lf 25636552814) (lf 25636552814))) (node (node (lf 1663115) (lf 125351439925259) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 8043735284817523802176) (lf 4228259887) (lf 4228259887)) (node (lf 1098999269653364884) (lf 134701583761450) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3260715) (lf 14899675240) (lf 3260715) (lf 3260715))) (node (node (lf 7748434236364146507923) (lf 116559775957036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 1035947767908483158) (lf 105015642742935) (lf 105015642742935)) (node (lf 6913024035) (lf 738665112659066888) (lf 6913024035) (lf 6913024035)) (lf 3359083)) (node (node (lf 88521223397517) (lf 15033253984) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691421873) (lf 1130493675819008012) (lf 106115691421873) (lf 106115691421873)) (node (lf 7449960495) (lf 7010501415318493364236) (lf 7449960495) (lf 7449960495)) (lf 12483387450))) (node (node (node (lf 1597603) (lf 1008911876090232843) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 1116992771199778870) (lf 127005875364007) (lf 127005875364007)) (node (lf 113263322349706) (lf 1103472079396962336) (lf 113263322349706) (lf 113263322349706)) (node (lf 3178761) (lf 891800694129475616) (lf 3178761) (lf 3178761))) (node (node (lf 253963) (lf 10469851164) (lf 253963) (lf 253963)) (node (lf 16040452263) (lf 8486511185782886891584) (lf 16040452263) (lf 16040452263)) (node (lf 8120868937) (lf 16443490488) (lf 8120868937) (lf 8120868937)) (node (lf 3408183) (lf 130856782774376) (lf 3408183) (lf 3408183))) (node (node (lf 10256632915856606773254) (lf 126456051843126) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576050203) (lf 1035947768177016922) (lf 34638576050203) (lf 34638576050203)) (node (lf 134155788370084) (lf 7305766411889671651336) (lf 134155788370084) (lf 134155788370084)) (lf 3424633)) (node (node (lf 8117414157133615890572) (lf 7084387488397454164012) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13624713411) (lf 134699570495500) (lf 13624713411) (lf 13624713411)) (node (lf 2023669) (lf 101164465848332) (lf 2023669) (lf 2023669)) (lf 15301959780))) (node (node (node (lf 11074117765) (lf 116557292945492) (lf 11074117765) (lf 11074117765)) (node (lf 102815948431523) (lf 8265006138411358617658) (lf 102815948431523) (lf 102815948431523)) (node (lf 1827023) (lf 1130496975964553252) (lf 1827023) (lf 1827023)) (node (lf 3211543) (lf 122058140074022) (lf 3211543) (lf 3211543))) (node (node (lf 1187857) (lf 837755299711893532) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 1026930672914841672) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610245066907) (lf 134703328591940) (lf 122610245066907) (lf 122610245066907)) (lf 3162439)) (node (node (lf 828750302433935496) (lf 123158187999296) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12685107373) (lf 1103469878763061256) (lf 12685107373) (lf 12685107373)) (node (lf 131407143297191) (lf 6051198665889813790732) (lf 131407143297191) (lf 131407143297191)) (lf 3506559)) (node (node (lf 10805813393) (lf 1026915279752052780) (lf 10805813393) (lf 10805813393)) (node (lf 125908377182403) (lf 1103486372243030036) (lf 125908377182403) (lf 125908377182403)) (node (lf 2040053) (lf 7453178241490100633620) (lf 2040053) (lf 2040053)) (lf 94563771711499))) (node (node (node (lf 1188959098322862084) (lf 136347495612427) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11068532859376786243596) (lf 8486484160886587736122) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728595) (lf 1130507971215212582) (lf 1728595) (lf 1728595)) (node (lf 3178785) (lf 909828291207708714) (lf 3178785) (lf 3178785))) (node (node (lf 1450129) (lf 1008892084881113116) (lf 1450129) (lf 1450129)) (node (lf 1499191) (lf 116555346788436) (lf 1499191) (lf 1499191)) (node (lf 123160269373646) (lf 7231754255613330292744) (lf 123160269373646) (lf 123160269373646)) (lf 3342681)) (node (node (lf 120409073885339) (lf 125358553464916) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405495) (lf 1130512367248523272) (lf 106115691405495) (lf 106115691405495)) (node (lf 61030076801099) (lf 6125012663782550487052) (lf 61030076801099) (lf 61030076801099)) (lf 981870490002604060)) (node (node (lf 11476967587) (lf 7822257256844736544822) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 1103475377260806166) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781943) (lf 828747003898052630) (lf 16577781943) (lf 16577781943)) (lf 981884780365135883)))) (node (node (node (node (lf 1204357) (lf 102261695397895) (lf 1204357) (lf 1204357)) (node (lf 125355399856260) (lf 8412616117599299239990) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490512009) (lf 134702523695130) (lf 13490512009) (lf 13490512009)) (node (lf 3187075) (lf 7010510430214329516058) (lf 3187075) (lf 3187075))) (node (node (lf 80999653353768227677749252) (lf 126453166194790) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 954868681233039424) (lf 7449468971) (lf 7449468971)) (node (lf 5839151175) (lf 138001058758704) (lf 5839151175) (lf 5839151175)) (node (lf 3178801) (lf 8781541996272953114686) (lf 3178801) (lf 3178801))) (node (node (lf 5704491029) (lf 125355869110316) (lf 5704491029) (lf 5704491029)) (node (lf 9076653869361651925158) (lf 123152416637014) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504007363) (lf 7453232278088559411208) (lf 15504007363) (lf 15504007363)) (lf 3506539)) (node (node (lf 121506572230805) (lf 136354743648356) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115691323553) (lf 1130496974353940492) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040911055) (lf 828753600296828940) (lf 16040911055) (lf 16040911055)) (lf 13422878792))) (node (node (node (lf 1409359877) (lf 105560230330379) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981531652230) (lf 981884781439172662) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7315480645) (lf 1130496975696117792) (lf 7315480645) (lf 7315480645)) (node (lf 3293449) (lf 765702103586127908) (lf 3293449) (lf 3293449))) (node (node (lf 647215) (lf 8412490002516081475612) (lf 647215) (lf 647215)) (node (lf 35737416605713) (lf 1026926275271098432) (lf 35737416605713) (lf 35737416605713)) (node (lf 1794139) (lf 134706147819630) (lf 1794139) (lf 1794139)) (lf 3391803)) (node (node (lf 12282159251) (lf 109963645616186) (lf 12282159251) (lf 12282159251)) (node (lf 1414162721943142426) (lf 1035951066711900256) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 61029942616135) (lf 7305793433487435923464) (lf 61029942616135) (lf 61029942616135)) (lf 3219847)) (node (node (lf 2080595991) (lf 9150449846254446313516) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 1103464382010146836) (lf 14161600707) (lf 14161600707)) (node (lf 2007219) (lf 999907978323214348) (lf 2007219) (lf 2007219)) (lf 868363))) (node (node (node (lf 13221798021) (lf 1026937272601968724) (lf 13221798021) (lf 13221798021)) (node (lf 837764100167843978) (lf 9150449853951027707962) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040714443) (lf 1103489671851704356) (lf 16040714443) (lf 16040714443)) (node (lf 3326231) (lf 855775195645329446) (lf 3326231) (lf 3326231))) (node (node (lf 2214731785) (lf 8412580074508629049372) (lf 2214731785) (lf 2214731785)) (node (lf 417827) (lf 8412697192288196706376) (lf 417827) (lf 417827)) (node (lf 9224371956933029675162) (lf 138001997692998) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293511)) (node (node (lf 101165808402568) (lf 136352327729216) (lf 101165808402568) (lf 101165808402568)) (node (lf 12684992669) (lf 1103473177297993736) (lf 12684992669) (lf 12684992669)) (node (lf 1071983720075411622) (lf 828743704692031500) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 10470121500)) (node (node (lf 123708011454621) (lf 8412697176895033917484) (lf 123708011454621) (lf 123708011454621)) (node (lf 125908377182341) (lf 1130514567077117972) (lf 125908377182341) (lf 125908377182341)) (node (lf 991351) (lf 7010483405318030360596) (lf 991351) (lf 991351)) (lf 1026915282369413164))) (node (node (node (lf 1188989885118226438) (lf 1026940568519524363) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 95119232770189) (lf 1026922976736215098) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151171) (lf 134701315325990) (lf 5839151171) (lf 5839151171)) (node (lf 3293473) (lf 909820590197129258) (lf 3293473) (lf 3293473))) (node (node (lf 1812127763) (lf 8486484144393913319452) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 981901274113589332) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967062734) (lf 5903624711100845686792) (lf 14967062734) (lf 14967062734)) (lf 3490139)) (node (node (lf 981886983818403978) (lf 15033172054) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 864796144299327662) (lf 134699302060040) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 13355938164705535279146) (lf 7010456379322219577356) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 1035913685531148316)) (node (node (lf 12013854883) (lf 8412553067204515938358) (lf 12013854883) (lf 12013854883)) (node (lf 1035937878814244998) (lf 138001058545686) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136905708437688) (lf 101165136936982) (lf 136905708437688) (lf 136905708437688)) (lf 1026920779927552054))))) (node (node (node (node (node (lf 286725) (lf 900822184887795723) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 7822284278442500816950) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 138003608682518) (lf 57729259987013) (lf 57729259987013)) (node (lf 2056413) (lf 122055857864726) (lf 2056413) (lf 2056413))) (node (node (lf 106507) (lf 1117012562409111563) (lf 106507) (lf 106507)) (node (lf 792728653582860428) (lf 900825484362317888) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569875) (lf 138001058709546) (lf 14698569875) (lf 14698569875)) (node (lf 3227943) (lf 122058542874686) (lf 3227943) (lf 3227943))) (node (node (lf 12013707411) (lf 1026906484061798428) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 8486529211176512684116) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101304993) (lf 675614717875765256) (lf 15101304993) (lf 15101304993)) (lf 3514795)) (node (node (lf 18143888236557) (lf 123159932829786) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 1130484879725854732) (lf 1581121) (lf 1581121)) (node (lf 7315742765) (lf 693631315408535564) (lf 7315742765) (lf 7315742765)) (lf 11543085067))) (node (node (node (lf 1335431) (lf 1116994971498381370) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 8486457137089800208438) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107521091) (lf 1130511268944838682) (lf 6107521091) (lf 6107521091)) (node (lf 3285391) (lf 855785094605422618) (lf 3285391) (lf 3285391))) (node (node (lf 774698310208405636) (lf 100066027552796) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702695) (lf 105560230510656) (lf 11879702695) (lf 11879702695)) (node (lf 5839167561) (lf 1130534360165761072) (lf 5839167561) (lf 5839167561)) (node (lf 3375413) (lf 891820485338775620) (lf 3375413) (lf 3375413))) (node (node (lf 14295474325) (lf 105565330604086) (lf 14295474325) (lf 14295474325)) (node (lf 12953526455) (lf 1117019159478976598) (lf 12953526455) (lf 12953526455)) (node (lf 59930430971941) (lf 765686710423339016) (lf 59930430971941) (lf 59930430971941)) (lf 3482023)) (node (node (lf 121506840682637) (lf 7822239236948668891180) (lf 121506840682637) (lf 121506840682637)) (node (lf 869299194305118368) (lf 1130507969470382092) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 974947) (lf 7453250294686092181516) (lf 974947) (lf 974947)) (lf 704523))) (node (node (node (lf 2483200005) (lf 954873081494143048) (lf 2483200005) (lf 2483200005)) (node (lf 58827831894059) (lf 1026920777712959542) (lf 58827831894059) (lf 58827831894059)) (node (lf 182526178525196) (lf 1130507970812559392) (lf 182526178525196) (lf 182526178525196)) (node (lf 3211535) (lf 7305766427282834440228) (lf 3211535) (lf 3211535))) (node (node (lf 1695889) (lf 7379517370382741323804) (lf 1695889) (lf 1695889)) (node (lf 106114751783085) (lf 954873077937373256) (lf 106114751783085) (lf 106114751783085)) (node (lf 1558295504352788506) (lf 138003609010238) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309887)) (node (node (lf 10805764233) (lf 126456320278586) (lf 10805764233) (lf 10805764233)) (node (lf 105015911211163) (lf 1117018059967381604) (lf 105015911211163) (lf 105015911211163)) (node (lf 61029808136231) (lf 891787499989942280) (lf 61029808136231) (lf 61029808136231)) (lf 3473789)) (node (node (lf 35736342732817) (lf 954857684774584364) (lf 35736342732817) (lf 35736342732817)) (node (lf 1613893) (lf 1130491477332590612) (lf 1613893) (lf 1613893)) (node (lf 2056419) (lf 5682272796012252938260) (lf 2056419) (lf 2056419)) (lf 819749693805658123))) (node (node (node (lf 319495) (lf 119856096297046) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 900822187169611834) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695945) (lf 134701181108260) (lf 1695945) (lf 1695945)) (node (lf 3293467) (lf 909818391173873702) (lf 3293467) (lf 3293467))) (node (node (lf 11879456909) (lf 8412616103305648078876) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 1026930673317609544) (lf 12282388627) (lf 12282388627)) (node (lf 14832853205) (lf 138002266128458) (lf 14832853205) (lf 14832853205)) (lf 3490125)) (node (node (lf 50031738740763) (lf 125357748158536) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356211743) (lf 134702523547656) (lf 35738356211743) (lf 35738356211743)) (node (lf 57731273498697) (lf 999880490532110348) (lf 57731273498697) (lf 57731273498697)) (lf 864776894657298443)) (node (node (lf 1335331) (lf 1008900881645305900) (lf 1335331) (lf 1335331)) (node (lf 1026937276495052932) (lf 1130534358286712852) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 974935) (lf 122058139926548) (lf 974935) (lf 974935)) (lf 1116987274916986924)))) (node (node (node (node (lf 548875) (lf 102263910219834) (lf 548875) (lf 548875)) (node (lf 6778298373) (lf 8412580088802280210486) (lf 6778298373) (lf 6778298373)) (node (lf 57729259986953) (lf 1130491477735243802) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810621) (lf 7231844337501482516506) (lf 1810621) (lf 1810621))) (node (node (lf 1155211) (lf 1117015860944044043) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 900825485704495168) (lf 1433647) (lf 1433647)) (node (lf 1531270608053633044) (lf 1130512369530224682) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162411) (lf 108864000032838) (lf 3162411) (lf 3162411))) (node (node (lf 14161207443) (lf 100067101294636) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 1117009263874359380) (lf 135802102669479) (lf 135802102669479)) (node (lf 7181475939) (lf 720650714149552136) (lf 7181475939) (lf 7181475939)) (lf 3539303)) (node (node (lf 1279039888305635340) (lf 136354072559706) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1441187619047604256) (lf 1103469879031496716) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1957999) (lf 7305631306099873546252) (lf 1957999) (lf 1957999)) (lf 12214951990))) (node (node (node (lf 1597579) (lf 105562176667712) (lf 1597579) (lf 1597579)) (node (lf 10847144912193109417990) (lf 1008906378532274230) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291233317385788735498) (lf 138003608715290) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3449251) (lf 891797395594592282) (lf 3449251) (lf 3449251))) (node (node (lf 253969) (lf 10469687324) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 8486484164185122619456) (lf 12819226795) (lf 12819226795)) (node (lf 8120885321) (lf 134703463465030) (lf 8120885321) (lf 8120885321)) (node (lf 3506485) (lf 1071978770393317446) (lf 3506485) (lf 3506485))) (node (node (lf 1237015) (lf 119858981978166) (lf 1237015) (lf 1237015)) (node (lf 136352328261814) (lf 9150593986731289870426) (lf 136352328261814) (lf 136352328261814)) (node (lf 13134568224772871192612) (lf 122058139828232) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3252619)) (node (node (lf 8117414157133615939732) (lf 8486322023603420708908) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5033730115) (lf 1103492968776024076) (lf 5033730115) (lf 5033730115)) (node (lf 811059) (lf 7010555458514021908492) (lf 811059) (lf 811059)) (lf 15033524320))) (node (node (node (lf 11074084997) (lf 1026930675532202056) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 7822284280641524072506) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 1130534359092019232) (lf 7449731143) (lf 7449731143)) (node (lf 3326223) (lf 999910178957115428) (lf 3326223) (lf 3326223))) (node (node (lf 1695879) (lf 9150404801462079504412) (lf 1695879) (lf 1695879)) (node (lf 12953460909) (lf 954873079279550536) (lf 12953460909) (lf 12953460909)) (node (lf 121510733439179) (lf 1130514570298343492) (lf 121510733439179) (lf 121510733439179)) (lf 3506497)) (node (node (lf 12416458901) (lf 116561118134336) (lf 12416458901) (lf 12416458901)) (node (lf 9224218816401005428890) (lf 1130485978969063432) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 127008828350631) (lf 5534689831825006821388) (lf 127008828350631) (lf 127008828350631)) (lf 3383707)) (node (node (lf 10625756950164884652048) (lf 9150539918246993887276) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 6778691653) (lf 1130496974890811412) (lf 6778691653) (lf 6778691653)) (node (lf 1859763) (lf 7010456383720266088468) (lf 1859763) (lf 1859763)) (lf 864785690750451723))) (node (node (node (lf 1368199) (lf 7114244107) (lf 1368199) (lf 1368199)) (node (lf 59926403915789) (lf 1026922976333447226) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646737) (lf 1130500274633703462) (lf 1646737) (lf 1646737)) (node (lf 3473693) (lf 828759099868315690) (lf 3473693) (lf 3473693))) (node (node (lf 1187977) (lf 8265096193911231774748) (lf 1187977) (lf 1187977)) (node (lf 20669939732) (lf 1008922871206690900) (lf 20669939732) (lf 20669939732)) (node (lf 14832803997) (lf 138004683014254) (lf 14832803997) (lf 14832803997)) (lf 3359063)) (node (node (lf 85232590957989897410068490) (lf 14227783764) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228341815) (lf 1103489669972656136) (lf 4228341815) (lf 4228341815)) (node (lf 61030211084363) (lf 6272568601973985820684) (lf 61030211084363) (lf 61030211084363)) (lf 85767678558219)) (node (node (lf 3422904355) (lf 9150611975841031946284) (lf 3422904355) (lf 3422904355)) (node (lf 98530627489893313900199942) (lf 1130491477466808342) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986667575) (lf 1071938082557460500) (lf 7986667575) (lf 7986667575)) (lf 954863185889493046)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026922976333217803) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 7822320307239519846454) (lf 94569074278532) (lf 94569074278532)) (node (lf 7047028745) (lf 1103475377529241626) (lf 7047028745) (lf 7047028745)) (node (lf 210014640652350) (lf 6493992588950267789338) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1155085) (lf 1117018059967332363) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 8265096213702441074752) (lf 7449485359) (lf 7449485359)) (node (lf 1098995421161226388) (lf 138000118644778) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3391789) (lf 7305793463174249873470) (lf 3391789) (lf 3391789))) (node (node (lf 1220629) (lf 11543429164) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 119853881704534) (lf 135802505322647) (lf 135802505322647)) (node (lf 15504023779) (lf 6272640657369000624136) (lf 15504023779) (lf 15504023779)) (lf 3391851)) (node (node (lf 121506840682651) (lf 136354475212896) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691421857) (lf 1103473177566429196) (lf 106115691421857) (lf 106115691421857)) (node (lf 7449927759) (lf 7453223273088327909388) (lf 7449927759) (lf 7449927759)) (lf 12885426187))) (node (node (node (lf 7158066364012550996100) (lf 1026926274868150283) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 8265123229802647207990) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119860593516682) (lf 1103473178908606496) (lf 119860593516682) (lf 119860593516682)) (node (lf 3211529) (lf 7010510435711887654948) (lf 3211529) (lf 3211529))) (node (node (lf 385035) (lf 136349911810076) (lf 385035) (lf 385035)) (node (lf 16040583343) (lf 1008911876761583680) (lf 16040583343) (lf 16040583343)) (node (lf 8120967241) (lf 16846143672) (lf 8120967241) (lf 8120967241)) (lf 3424567)) (node (node (lf 10256777031044682629126) (lf 12214681654) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1414164371814629418) (lf 8486529217773582450784) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1099004218327990436) (lf 7453340364479616499720) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3449251)) (node (node (lf 2214846491) (lf 9150422824656682041388) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 137998105378828) (lf 14161584323) (lf 14161584323)) (node (lf 2056437) (lf 7453340366678639755276) (lf 2056437) (lf 2056437)) (lf 15436144742))) (node (node (node (lf 13221601413) (lf 981901273039798283) (lf 13221601413) (lf 13221601413)) (node (lf 6862972516324592599178) (lf 8412580091001303466042) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1958095) (lf 134702523777060) (lf 1958095) (lf 1958095)) (node (lf 3227927) (lf 7231979452087373643814) (lf 3227927) (lf 3227927))) (node (node (lf 1140957193) (lf 9150422815860589019164) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 109958277021768) (lf 1466419) (lf 1466419)) (node (lf 122610245001371) (lf 1130514570432561222) (lf 122610245001371) (lf 122610245001371)) (lf 3211591)) (node (node (lf 87970997764232) (lf 125357211287616) (lf 87970997764232) (lf 87970997764232)) (node (lf 12685107357) (lf 1130491476527284232) (lf 12685107357) (lf 12685107357)) (node (lf 135805189808295) (lf 6124985642184786214924) (lf 135805189808295) (lf 135805189808295)) (lf 3539327)) (node (node (lf 12953329821) (lf 94565114232876) (lf 12953329821) (lf 12953329821)) (node (lf 125908377215173) (lf 1130507970007253012) (lf 125908377215173) (lf 125908377215173)) (node (lf 2007269) (lf 8781343814799604269076) (lf 2007269) (lf 2007269)) (lf 94567328825388))) (node (node (node (lf 9740205138888510980100) (lf 136348770959446) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390292645) (lf 981886980462428218) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167571) (lf 1103490771497566246) (lf 5839167571) (lf 5839167571)) (node (lf 3211553) (lf 122058140106794) (lf 3211553) (lf 3211553))) (node (node (lf 1204243) (lf 1026906483659030556) (lf 1204243) (lf 1204243)) (node (lf 34638307680295) (lf 1117009263874195540) (lf 34638307680295) (lf 34638307680295)) (node (lf 15034212570) (lf 7305541231908302716936) (lf 15034212570) (lf 15034212570)) (lf 3359067)) (node (node (lf 120409073868947) (lf 126458065109076) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405487) (lf 1130514566271811592) (lf 106115691405487) (lf 106115691405487)) (node (lf 61030076604459) (lf 6272586616372495335436) (lf 61030076604459) (lf 61030076604459)) (lf 1008892084880637963)) (node (node (lf 12013838499) (lf 837769592020877366) (lf 12013838499) (lf 12013838499)) (node (lf 127007486189767) (lf 1130496975025029142) (lf 127007486189767) (lf 127007486189767)) (node (lf 2039929) (lf 7010510428015306260502) (lf 2039929) (lf 2039929)) (lf 981884783653765174)))) (node (node (node (node (lf 1335429) (lf 102263641948218) (lf 1335429) (lf 1335429)) (node (lf 1026915284114751620) (lf 900819988146356278) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490495625) (lf 138001058578458) (lf 13490495625) (lf 13490495625)) (node (lf 3195139) (lf 828755800259641370) (lf 3195139) (lf 3195139))) (node (node (lf 95118293082253) (lf 1117019160754192486) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243495) (lf 9150539929242110165056) (lf 4228243495) (lf 4228243495)) (node (lf 5839151127) (lf 1130507971886301232) (lf 5839151127) (lf 5839151127)) (node (lf 3211569) (lf 909831585313407038) (lf 3211569) (lf 3211569))) (node (node (lf 10182981046450943836164) (lf 126455380754476) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651925142) (lf 1117015860944044118) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504007331) (lf 747672311913824264) (lf 15504007331) (lf 15504007331)) (lf 3211631)) (node (node (lf 103914386186381) (lf 15435907174) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557171377) (lf 1130500272888872972) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040911023) (lf 7010510422517748121612) (lf 16040911023) (lf 16040911023)) (lf 14228185172))) (node (node (node (lf 2483101701) (lf 105562445267008) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 9150566945342316298294) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5033730061) (lf 1130500274231050272) (lf 5033730061) (lf 5033730061)) (node (lf 3326217) (lf 828759099465662500) (lf 3326217) (lf 3326217))) (node (node (lf 81605370723245044590002182) (lf 774704904928591900) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 9150611986836148224064) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 50033349713947) (lf 138004682702958) (lf 50033349713947) (lf 50033349713947)) (lf 3473723)) (node (node (lf 100065692762246) (lf 116560715481146) (lf 100065692762246) (lf 100065692762246)) (node (lf 105016045559979) (lf 9150621011627589025888) (lf 105016045559979) (lf 105016045559979)) (node (lf 61029942616103) (lf 999906878543134728) (lf 61029942616103) (lf 61029942616103)) (lf 3375485)) (node (node (lf 4228112411) (lf 7822320301741961707564) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 1130485979774369812) (lf 15235342531) (lf 15235342531)) (node (lf 2056439) (lf 891789699013197836) (lf 2056439) (lf 2056439)) (lf 1138794))) (node (node (node (lf 7231862348606289805445) (lf 116555346771979) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 837765199679471754) (lf 7822320309438543102010) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14966972615) (lf 1103490771363348516) (lf 14966972615) (lf 14966972615)) (node (lf 3162395) (lf 8781505954281794551846) (lf 3162395) (lf 3162395))) (node (node (lf 3288473609) (lf 864776897476165660) (lf 3288473609) (lf 3288473609)) (node (lf 417811) (lf 8486484168583169130568) (lf 417811) (lf 417811)) (node (lf 9224371956933029609626) (lf 1103512763877933126) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3342663)) (node (node (lf 101165808386184) (lf 116561655005256) (lf 101165808386184) (lf 101165808386184)) (node (lf 864795044787617948) (lf 1130494775062216712) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1108012517094375590) (lf 7010429357724455305228) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 774704907143184412)) (node (node (lf 12953329809) (lf 8486484153190006341676) (lf 12953329809) (lf 12953329809)) (node (lf 1026937276696404162) (lf 134705073782804) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8121147495) (lf 7231844334202947633172) (lf 8121147495) (lf 8121147495)) (lf 1035922481624170540))) (node (node (node (lf 13490004101) (lf 1035947770123173978) (lf 13490004101) (lf 13490004101)) (node (lf 103915728511141) (lf 1035930175990972474) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698586323) (lf 1103512761730449446) (lf 14698586323) (lf 14698586323)) (node (lf 3195173) (lf 855785096081817648) (lf 3195173) (lf 3195173))) (node (node (lf 5570224147) (lf 9150566931048665137180) (lf 5570224147) (lf 5570224147)) (node (lf 11437512780695877238806) (lf 9150566961834990714964) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843297) (lf 7305577260705321746440) (lf 1843297) (lf 1843297)) (lf 3539291)) (node (node (lf 8043618171440365453450) (lf 15301640278) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105565935583414) (lf 137997836943368) (lf 105565935583414) (lf 105565935583414)) (node (lf 13355929156955920744490) (lf 7231817308207136849932) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 85769020735499)) (node (node (lf 15235080355) (lf 8486340043499488362550) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177416278150) (lf 1103486372377247766) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16712106168) (lf 999903580947726358) (lf 16712106168) (lf 16712106168)) (lf 1035927979182309430))))))
set_option maxRecDepth 524288 in
private def p31157 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dac06f8fb716d1316664e8c5904c6321a329c73b0ca53ede02580a69ecf01d405f8f670c693ed6159806f1f670c1c11b4fa78e4219927d1c6090c0603947ad4fa1811e03a405349478c0609142c889469eff24842c8891e9e7f180c7d04be78c12180c79f8fa3011e2f9c65f82b31efe0a147d0c1fb04bd3dd63018399060e0dfa65fcbe718d632040f480671e7e09843048603197e02bc05c8f75189e3e646538285055e0e141c08f8185ea0e1c7d54cbf97ce31ac64081e900ce3e8c0478fa11e7e180c65f8ca7055209e464d808b05323e041c2838105ea0e6411486870e5e3d9432480d3089202fa7c0cf3f1f4632fc653827917ce171c2e582051f32313c0478fa101ba2e0c0258f808c4f189c32c81349f0301ac15486030b9617242e385bf070a0e04069839908a2114c7708321078a04f477b4cbf97ce31ac64081e91f46023c79f82610c12180c15d8285055e097c0188f4d186602247c08f7101c2313c7c48cbe9f03180c1578fa3011e097c0138fa10892034a7b8c29300ce180c05f8f6b0c920e1c311837f0d0e0bd41144f51811e029233bc6770d052f9e7d18f71189e3ec46198f8105ea3e9c5c180631e7e0a04653827d19360a445f3861d0ca61a0c7b98c81062a302c7a88faf837a04d25f3cf811f463cfc1408ca71f4e2e0c06f80631ee2313c13e8c9b0522098430185cb0b7e18d434e80751f5e0afc01e838717ce0e040a782b306413ec60ca8f8e9f033dc462786031f020dfa7d7c06302823eb603a803d17cd3e9e7b88c4f02a632fa7b8cf711f4d3eae15f8eff04513ea639d86829f4f070c7d18f3f05021824301838507020c9c1d54f7f8552180c7bf83809f4b1cf43304fa39e7e3e74154860307023cfc7bf8f9d8c12180c144828d01260abc7ce4fa19e7e182430180c1018a0e0416680e905123e7e1468f9d83ea097a36ac73b0da93e6e39e86469f33180c1548f97873a0e0279fcf3f197d3e5630486070c06023c04881b10f0209143b24f938c060e04069838708923e460e680bf1ece19d27c7c6030c023e2e048817c9ecb172c2df806d00de0c847b24f3f8c063e2c7c48f3f194e3e361cc83809f13180c1cd83809e7f3df464d8f3f04c631ac1328bbb00aa023c1488f8b0c0618046278f751f1a060c0518f6302fa0bd418483071866302c64080fd03da3e227c6c2910c060e041c38f8c9f173cfc7be8c9b0c060314064828f0552329c131826518d62eec02a80a303063e2c1bf83870736313c7c6c0e11eea073433d86270d460b127c5cf7d19363cfc1548ca704c631ac1328bbb056632040f6828f05ea0c246058055042e00c47a68c33037a03f47c4c067026a08a47c3c6590e421a227c2c13500ea3e0e32986778e7618d2328c6770e7a19427c0c39b197d3dfe1cc8cbe9efb180c7bbc0931eed3d4607b80fd1ea13dee315868a8e2f1d0c38b4f798d1602fc315864c9edb180c3008f6c9eef0abc12d42198432007c1104f758c0618040db81b91866302c0488f6c9ee707b41144f718c0203447b7c4fd19dd3db608581809ed70afc7b4c0bf0d3a3d9e39d86449ecb180c06683849e7f3cfc7a0c2a90b493cfe7a08f3e9ec7180c7b0c0c507093d7e03782b31ebb07cc11b4f5b87560e027acc07107660ff27abc0211eab00d410b4f5380a23b827a8cf4d18653d3e2f28f478c2e18ce3a686330e7f1cfc3024f419e823d1a7a6c6031e9718047a4c09103013d1e6058601122e12847a2ccef19c23d0e22f84fc9d8f17747634f41861232fa79fc60307093c8630186b9856e0e02318c6310d7107fe79086ba83fb07f40ff85d29e7b175419685fc9e7717643084f39822e055a79bc5dd0c313cd639986a98e861aa2799c0f303c93cc62f985d5065617f2793c6050a023c9c3a04f2f8be6175419485fc83f307e401b4f2d8bb2045c24a4f2b8bd21862359c74f0d653ca606884fa9e4f1d0c3814f2583aa1aae09381ae8c5f1aac1c6862f0d993c8e3a68f218e9e1a9a78fc2ef1de7181477986aa9e3b12b44ea4f1b865a17fa396c72d0b651bae39b86ea8def1d3c37b4f198baa17ea78bc62f0d6e0bf2377c74f0ddd3c56301834b069a0ba412c42d38e6e1aaa165c2d30596034a789c2030562096212bc2af04ad3c4615682589e1f175c2994f0d8bd20da417d4f0b803a00cc1f04f0983ee07d477e4f0786963bf404981f5055e0962782c1f504f6095a781c09508b20eec21d4001800e0004149822b1e030b0477fc6830e761a721a7c60306aa0d3a77ec603069d3bee03883f89df31c8432c4ef78196033c01b4ef58c0a1c24779c7370e8907e60fb81f90ba53bc6038845907f13bbe03885fb0be21002776c46301a517fe2ea85fe9dd701ac07680829dd3141c3084ee78a061842219c095076a10ca772c4531dc701c420c83b307f53b8603580ef083e020a76fc50508aa13e276ec06b08a610741fd443388a210ca76dc453083a0fe276cc60507161d043a186ca9daf0d743084ed5885616142608ed38c0a1bdc768c74f0e7d3b3e158825a9d9b07ec12b427184e23b2e30286990e4e1d1a764c42b098d3aee2aa8eba88db119423680d29d8f17e430b87311d8b1d3c3a64ec3822605ea760c481090600da75fc5ab05d93af61708363066d3aee0fd82ad047d3ae623d84c09d6f3adc25684af15153ade54384b71545) (ReplayFast.packedGroup 6 0x16ca85cc365124942de3978657210d27de1b489f693f30da44fc4a0b8c02180c505836f14a542be03190aea16b0b3c1d450b3866a0dca858d0110d4101f6031807ca15f00fc03a50ad81ba0a4c7c24c6b9936423c63550ab85360a4464f50a98aaa1682853c57719c542960319030a1470a8c64d50a187120b1284fc29f1f0b018c7e387010d1608a400880071f093f1e031863d0cb63f1a7dfcfbf045d27e6300860306ca27e284ec7210d89426e30182a9070940fe81f8a5a9f37005c05f8f9b0c3d423e0fa908ea13307d414446df8d921b7a84bc08f0c0609e412d46678e02199a84ac05504fa07d410b50938c8e02fa848c09320c5423e301809304ee0972846c2b50b49422e80981cc9f6b07cc7da508980c6035c04e80772022190a843c0fd0269421619a8248a10711ec2614fbb81e23eea840c60320fd3d760378f5ca0ff0aa41c04fbb9e9a00940188c870122172c2df8f991f760c9283ec08b0491415e82b80be9f770a9c06982390b3a3eea83dcf4d020a06d283cc365071541de3048603051a0a2c83ac2a504bd418e3019062a0e7171c2db8534a0e3321c5e38154a0df1d4435ec7430d7919e603180dd0372073409a8fc30cf141b63908694a0d71804232c4f708ca13f2834c07108a60ecc1fc506781ce0a0416a50659f32306a831c1fb055a097a830c4ff09ed417e1538236a0bb17e430287330e861d0282dc01d009641660da817ea0af1c84325414d8c1205340a883a69ebb0a9c7ae50558ab629fa3a6d0530e9a1cc2829c5dd0bf1411e7cc8f4d1f6200c400e8f9d042d41063a886f98e861be235dc58f0ab505f62c785a4825f180c8238949025e256c1b281c3071a4104365412fa08e04bc0be8c230736307a0bed0470c021efc30181d702f904be35d812f0c0625242e585bf06c20dbc49b8327063d1cd639b8734a0a3193405f504f9846321c60046bba08e412c0a4860312920b6c35d904b05de045c82387bf0c022fac0be86031292181c2db85c903ae076424a895b132a25e41b284b3180240844d146bba096180c4a482db0d4e1d3c35d833906ca256c8178327126d411e30189490c12411c1b0836506de256c49b8327074d413622a84fca0972ff4824cc87183d411e30189491306179c30c87510e861af47bf46e98e861ba2820c7430d7a4102822c2db05dd41063018f7f129140fe1c38603208240fa821c399183d41061b78365142540fe1b48a008d3f093c34986910e5e1cf4343869f207b3dcc1b482c4a077179c30c503985b60bb281bccc5089a332a81ac0910c060974819c0311e9940c620a804100f140be170836f06713dfe16d83388e9b1d3c3a68f3698ab0aec2e385bf18aa2f9c5d18f7ea05b30642bb8c2ca057059c6174c558c060adc1c08c550c120aec1d58cb72053180476f502788ae034a812c291052631b2811c60306120e125e3c1051e992f0e5e38bc3170e06145c64bc38316061c5e14bc7978e303c0c48b90a043180c196832b06fd315662a82b7203f180c1c283270701407662581b91809402616d90089ff73fec5f581b717dd406e61e81b7037230646438bf69fbb158c7818fdca01f02fc7cd86908d1f1cec3474c55857616925cacc55172a2e72311c60119223c0c647461d80ce0a5c05f86490c461a1c322861d0d3a403a7b8c093055e180c12d825f04c2079c7b8500f8c06403c7b9501983da151c11850178e5e1a1a80ac13517ed3dfe2ad8f7e98ab09a41328c54a02719e4808c72f0c713fe60338ff8a01f0bd41bf83870589403603280bf1f8204ea805c60109fa31ea804c2ed03fe0ce2803c74f0d75337629f854719b940163009003812a10da800c0e101be2d5a7ffcf350bf13ff604780a69ff706e40de8c0e9f7b1a447de82c0972b098c5ca4ff9807a01d27fbc6030b9616fc7c4832107093fd663c854719ad3da67b482c09fe70bd47b94ff18c02305461685471e0630a2768c5b30c0a3b443944fef8c6618627f6c6331e6d3fae074805501453fa67ef8c929fcf022c03381ed1f96092c7f2c6851fc71cf43484fbf9f7e1a1a7f0c0671f953f7e22f8fc49fbb31e45bb8fcb01be3c027edc143035d3f663048607009601340d94fc988a23f227dbc44d089e335a316c6df017e18b4327462b8d061a2c30e862b0c6a1b747db4fd78c9202fa7eac0bf0c8a192430e86230c6a1b647dbcfb700f13f4e39786d89fa31a2c38086dc9f9f1a941604fcd83ce097a7e5c1ed04553f260478601086d3f1630084fc9f6700c412f4f6d855e097a7adcfb1187d3276300844d089e328c7818ca0990f02447b64c599e0633625d1cc591f3a3df47d98c871f660acc30486031eb632745f38c591f663e74159860307020e1418a8fc517453f1e03a800502693f165fe806f1f8a06f403280db04ca0e1c14e808b1f8e03cc06984491ed53f1e04a87e30aee32ca7e2cc1f03ae3e3a7dec73d0d3d327664e8fb38566180c183838498b30acc0378c5903e63ecc7de46278c4e02fa7e1c72f0cad3f0632b8fbf8e5e1922313c6270c953ef61598fa318b207cc047806f01a608e47ddc5c70b7e114c2ac46a58c561a927dcc1bd180d3ede00483f09e7f02240458c1898b30acc0478f3f00de2f9c3048603050a0e041c28387060e0c547d183ab01a63ec462c8c8717fa327460f829d037a0224224808f00ca)) (q (ReplayFast.packedGroup 6 0x323a53ac1bf198d0bde53a82f70b460aa45f3844d21ba3edc7ef8ce285ef32c453a8fc505ed32c67e68a750c060aa41c0839905ee3f7c65842bf857e324a621c2a90c060e041cc8f9918853f3653a82a90c060e041cc8f991f9a06dc6214fcd9f9a29d45f3860305520e041cc8c7314ea0aa4301838505ea022403182a10a8e3efe7df80bea17b06dc6264fcd88c60bdc53a4c6b85323dca53acc6b0c02413466349df8c02024c85e88849103332c63a86010b8e16fc30183eb0a8e158c43f8881166a29d406982a519120b2412289de98d71804635844909fa3f32860c6010892400c7db4fcd8c02168c8608cee98d743e463d8fcd0b46430c0b186010c0644b47818c6b226244ce19a90a714ed44c60389124a25f03d48944c6b837e022403180bf0c8e1cf4348866102c618043018c6b01ea0cd40f6881302da092404d818304c202a45dd512d82c618042e385bf0c06158c66c8cef0a8e21fc53a8335224b44946494fcd88ae430c7e6845319b13f362e385bf07d6158c63d81bf0112018c05f86490e5e1a1c06880cb02c618043018cef0a8e29d419a836f19263f3411846d78dae44ae39e86e2a253024c15280d2a24b0a94892512780c602fc322873b0c6a01e40038f78a24b180c049825b22470b44069512198da19345cc511f974e1934644511d806610e280fcccb056e180c1c086010c123b7c80f83aaa21302fc7e0813682c7058c300910909f9446e05f86450c921cec39786350db201dc00483eea233180488a51178b8e16fc14790dea22b3b7c623511382c2180c0db8ffb188e0c541c2511185524372887c601221b025421d510b9eca034a884c45502c5441e14b82a118dd441603782a701a5440e3008edf187d2e463008edf187a19345c85101993619345dd50fb8b8e16fc87d41ef8d2207ba854c2b5215143fe031853b1ef107be19a829b011207ba87ec6131da143ee15590dea1f31804826481f80c6207a635c6450e7618d48578c6aa1ef0be47c250f3a1e6438c64750f387d6112c8718c90a1df0a5414f8c6ea1d70ac487350d58c02425e23184fca0ab0be48064163886e058a0f8ccef03e20a74227808900c607b440fc5471ef110de3008169812a10da0b1c16919de171c2df860319c6058c06a80dd01be035c6268ca517663e640478cc70c9a324c2bb8335103e415415380d308a633642ac8ced0a7a29fa82accef18f6415429f8ceca0ab171c2df860320a9418e63d8cef0b8e16fc3018cd90ac640ae2a38a7e8c9b0a9484b416382d233bc671844d02c6331c15f8c930aee19340f8cc7b03e22e8a326c16919de0afc649808902c2180c17b8ca50c3a40ac4a442f78c060aa48798380857f022403186030126418c1578f7d18f6097c1c2838104c20a840f382f5070e08a434586830e021cec326869d017e0afc0db8ca51f3231320b1c16919de11340448063037e0a8c05f86470e7a1a440b1909121aa324a0b1c16919de113404481bf00c60a8c05f86470e7a1a4463d8163192615dc19a81ed049d058e63d816919de113404481bf00c60a8c05f84bf02c60bdc65245458aea3b4217bc093054602fc324872f0d0e180c7b4826104ba079c0fa8f79045231942a2854305ee09ac76841638126191c39e861f0c8a1cec320808900c6180c152909704b6097c5d9826103ce00ec04e842702c6005a21bc451086d437604a860108a203d4877843a99972f9c66545218a42086a802c32502920c727dcc0dd01be43ac62541698c0243740b4469f88ba40120b4c1690112018c6718fb9051e0aac15a82b70562329463d8cc71926037c0f681bf21ee336487c842d0d3d43e603180bf1ef2191429d873b1dca18d4669903119d943de2258f790a8233b27dcc45719c605a404486030b4632948738ced192643dc7dc81b700da3134079879501a543de14880df0b4214ec03190f519b242a463d81ed1f963de4343842d0e5e1a4c12750f581be112c8654eff9dfe3dca879c399196d2e7e06f80d7173d43c616583991ec943ae7cc8ca28f23115c2d190e70c0643ac878879101a543c665186090c0643c2873c6030126097c01390e6a1e3023c5d8828904ca1f32875cca319220d84304860301e603a462583a921d32ec414489b584ca26d2873c6090c06024c12d825f01a607d4873416982ca05a487590f1019a0adc8748cc6a1e3301c30190f1198e0e141c082f5070e19e46268f89196d43c6301833521d2324c013802304bd43be01480d2a1db098c62a50eb80da43a466382b7204632da874c6090c060cd464980930562096c12f81f508ae034c2d190e781d20a32872c60301260ac412f80350c02117421d50e388ae171c2df809320c6438615890df8abe168286ec09508ba10da86dd0911925436685485a31941435e32780bea1ab0cd40f7c57703dd434e605844d1809188e311844d193543468518c89053a332a867c12f205a30ca866c577085d428e14d90a29eeb0bd411b41f19eea32da0f7c24f049a184c25f81f103de163476850cb881e3f560318fd49f6f3edc670844b19d1432632280be936b0e2419a89b4a18f42ac14a8c88a18b3cfc60c81ed1ef1430e86182a1054631d2861cc81053e332a860c44d089e316662c8ce29ef33de411550bf86d208a284fc2f9213d42f62bb8c889dff3bfc16250bb859e3df2395c7430e56) (ReplayFast.packedGroup 6 0x58c86746e382c604bc068881f212230fc5c886e2987f034406785a3212230fc30086030196060401882390b8e16fc1f58558989f022c8064c4397ee19e461e4c3f82c604bc61990dd2059207e0b1845501a2032c09786010c06207c3718b8d030200c412f8b91996215dc86e845319ad2e362298c28903f034486e816302da168c86180d1019604bc3008603103e321c0c0803101ee097c5dd80dd01ae324c5c8857718963ec45d8481f889203440658163025e180c6198c15185a40b4046864d04be2e340f380d7103d2eee2248163025e018c5dd808b017e19243978657187e15dc63c8b99180930fe0318c0b173232025ddc44901a2032c031862318da2fdc04682f9017e3f0480a4bad8382302c6028ba78aee2fda5ccc2f902692e466278fb117752cd664d854718d92b7e0b18c2e94170a7c636498b8a8230c243fc0911f1e0604012810501a6039c07881b48dab1b5431a41f182c618043018c23191202440f8462382c618043018c2d192207c67d9818082db07046038c87185d058e300816302da035406e80df03e2188c5cf8c3f011e3f247dc898b17ce4364650845321ce21fc641498b856e115c7c4910a8c4707c40b680dd18850afe88c8cc683e30afc0b1816d01ae07c43008623174e332c7e48cc510ff15dc4c6469198ea332c30085c70b7e158c66185471669188e301860102c6282c15fc16d01be037415f910319490afe0b680d701ba2e4486d816d01ae448406e8b9103e244040b182bf0c4644c466c46238c02171c2df83eb0a8e158c43f9124857f058c0f885c70b7e114c2b18cd90a8e0afc2078cec857f18042338ade83e305b406f81630c02180c22b85a3057e282c64f416d82c607c40b68449017a2eb43488be717462edc22790e71316188a348cbad02da11240f881630c121804301858f056e0e041c2838705ea33845cc8361017a407c652869118f533862c783610cc2407c6494bad82da11243008bad193b13f46634bad8c0618040b18bad14170cd44a149f993f2282a5d6c16d03e2058c5d68bb718a6113c2268ce118b1325e1c48a0a98b3180462c4c538c1218046658cef1dbe0ea4627838912a52ede64e8ca6975b05b40f8866121aa324a330c44921d50afe8758c8282db07c40b190c102da19845f38ba31f560afc4c5c06300e618042e385bf0c06250c4c68591048a15dc7ee898a857f07c40b6866117462f9c0b186010b8e16fc15f90e7131a16444c58fe90ac50afe0b6866117ce115415f49df80c6277a330c16d03e2058c30486010c060adc1c0838508ae19845ccc06f060e0eac3d480f301a519860b681f10cc2163c1b0901f18f519868608661052205b4409c6030f230adc1c282f507020e1c348c0631dfd19860b681f108ae439c124cfc5192505b65cc8feb0112018c86081f102da424486380bf0c8e1cf43488661056a314c12484570b4242a429d8cc321963322124c2b500de058c04486010c060cd4409816f0022092413284570d3e168406987910a7603a45db90a921ea2eb2629c2b52122115c2d090a90a76323c8658c9682db05b45ccc1f10b4905b67f581f10112018c6299005215602fc322873b0c6a05b46618c7503da43fc7728cc1206233220b6c08900c602fc323873d0d22198486081630c02180c19a881302de05b400881830492098413282631732018c05f86490e5e1a1c322873b0d3a40f2802c45703e240148758c88a00b3fac22b90c103e2058c04480630b9616fc14a80bf0c8a1cec34e90eb058a42844fc900518793fae0df81b7223229d2629d08703e242ac86081630112018c3008603017e191c39e86610d22438c63a8335102605bc0b6801103060924130826504c62e665cc8feb18a5438e324872f0d0e191439d869d00c63dcc7e582f50a820b144fc8cc8a10f0fac860845721c6445c64481bf210e103c64b50e7855e439a86ccba318de329c30085c70b7e0fac2a38563131543060f885a503e2115c7e28ca4a10f022403180bf0c921cbc34386470e7a1984322873b0d3a18d40b18c6d191201e4002800702de08a41b182c4a0531b7c1f75025830602927d5d0c3220e32fa4efc0d10196180c12f825b03ce09847d542f7a04a0a6463741f182c6180415d82f700de424415381f10892277c86c9029199603d40698593110940a60b1913319c33f7c86049df854e0fac86e85a31f6d07c617b82a703e206fc8898f99205229d20f8c2f7054e424403782bb02c6058430486070c02180c0f889df1f320e041c2838705ea0c5467090d917ce421c07a90dd01a6023c44281b10aee1dd462581871761421e61e8bf701ea03f40698679011e061c5ce4ce18112018c65886e3053a02fc324872f0cae114c84349df83e20bdc153909100de0aec0b18ce121b244dc66580f521ba277c0694ce188aa115c899845319851b8e22b845319c107c617b90910c021b8c89685a309fa07c2896c6e305ee424422b845503e11b8e17b90910112018c37185a321a244d405f46e385ee4244044806308ae434405f86470e7a1b8c22b82f721221154896513b866644e62ba856f1da1277e4ef8cc4a26f42440b1860109fa44ce300860319b2324c6778f03226544d6323873d0dc60bdc848860109fa44b60b1808919de324c21b8fcd19c5421e8438c029f9b0ec486641f183e2324a658cc9308be))) (q (q (ReplayFast.packedGroup 6 0x3e6483842438c0600e41c08163025e207c60c8291048e090c60d86e321e20b3c3e6462380720bdc30182b3070a0c1c1c0806f00c618243008b9101223e3c0c080f70d060eac0ed80d308922eb405f808b011a188a5d6c0390c060acc1c282f500c619243978657026a00e430182b3070a0c1c0b1904a8d0718043018091030203dc0188f8f030600e41598385062a0bd41c08387212201bc0318f9910fe310c063844901163e4c05f868317dd2e4601c82f715bf180c1598385060e058c60f42f78072172c2df82f70c3a321c5cf8659a102426c1cc83208c3b037c06e803902c6419460742f7807218042e585bf0c0618741478381070a0e1c17a86590122321c7c781811fee0c840c1803101ee0e6412f82f7188519663018039051e0e040b18c150526410c60d461d8c3a00e40b1812f0cb2164c5f346598c3a112430086030cb202440c080251f1e00e45e382b71f11187632c80390d0e0abc30e808b011a324230ec163025e07c401c86590d0e0abc15b8ca717ce018c05f86450e7618d467085770c3a31e2343c6010c0602440c080f700623e3c0c18c870072018c1c083851fee097c1c382f51886022c05f86450c921cec39786750cae073409a8bee8cb307c401c836102c6306c6168c150cb2113480f8c2e8cb3058c616808d0072018c30180bf1ee2192440f8c190e5e0adc3438ff3070907c601c81630b9616fc30182a907020e141cc9049064100e60b186010c0600e46118091030200cc61f81630072413c61186010c0602440c080f7004a00c40f88b9f025e023432c8c7521223224650857719960ad44c58adf037244546634adf80c61a0c05f498b8892112c8548cc28d07018c324872f0cae3dd409a465982c600e4827865903720afa32cc1f10072327c0b18c230c02180c0488181020a2f5c5cf8ff90c6a1cec3228293011a018c05f8449193900e601c83f98c02025430183f9223a06021fcc1630c02114427e8c2e80f31804781816300c61174872910f00660ed47a68c27183630a460a8c190082102406f80790c6a1cec341898b1f9500e60b1812f15be00e4848881f190e2eb456f80392122207c30086030122060408280f7006600c40f88b9f190e428c5c880630cb2335c6028bdd192200f404583f9017e11245ccc4fd19c50fe603780630c8a192439d872f0c6a195c03b813508060bd41fc465995be00e4848881f0c02180c0488181020a03dc019803103e22e7c64390a31722018c0468659017e11242268f6e8cb3058c097909100de018c32286490e761cbc31a86570cb215dc6478bcf202a00f417a807708060fe611b80d107f11966322873b0c6a018c7d6403997222b7c0f881630c02430c01c8c870cb207040b68f43180519660f88adf1722430c01c8b9f190e3d6c56f90c303e22e4401c8091190e2e7c3008603030200c407b8bbb02c604bc32c8b99176e11342168c52973340d404686010c0602440c080f7173e321c03180bf0c921cbc32b8b99011a32c25ccc06317f22e6463746598cb23f14677403982c630cc40f8c1b185a30a4046844d00723f7c0b6403981be018c05f86450e7618d434e80df0126180c01c803104ba0984160403980e2024c0b18063215e01d46088039008207d401b83b3184d2e4656f8bbf212243e40b18b91025d2e9e5d38c0a994f328c6418577194d2efe0b18bbf02da115477f4bbf83e22b7c8618c310c02180c048818101ee00c46438b9f177613f456f90c303e230c40488c87173e18043018181006203dc5dd900b15be07c48618c311ee62e7c1f58fb7177e329481a8cb184c232c27b9c08d19c532c60318f68977f30c40488c87173e18043018181006203dc5dd83eb1f6e018c5df8c9319de022c0f68ff51ef12eee30180d104be2eea618c16321f230ba56fc1630c02180c22b8c3115be01bc15a90a9185202447c7818101a604147b94adf88ae3bfc22b860109fa31ec0f8845718622b7c0488c871f1e2e7c3008603030200940828f89056200cc8778cb11f823ecc2004fc1a1ee300a7d9c0630a763f2c3458c070e020be47e34f8981a63dce30486071ee532c687b8bf695bf180427e8ade9863115c30486070c02180c61880911f1e0604012810519620ad40698f7381e603a40da4cb188ae30c46438eff03e22e7c8778cb105622efc7adcc7921ee301277fc1630c0213f40b64b9f81ba037c7ad8b9e977f0ec4225808d21de018c05f86450c8e192439d873d0e5e18d430f868719c2402c30086030122060408280f7190e018c0f68017007a2efc17c8f7299c318043018091030204145e78ff918d930c622b81f102c6180460d8c2d052a023467082b50b4214ec61890f5037605b476f8c0e99c307c40b18c1b0c0213f40b18c1519620ac460c81ed0896023414a80df00c605b405f86450c921cec397869d0d0e42fc1624cb187d6171c2df90de994342ac8638c828dc7118c61741f182c604bc30086030b461b8c6118ccb0122060401981f10aee30fe662843b08b6331a0f8c6e303e20a9464446598c02180c048818101ee321c0b1812f00c60234226857718da2fdc17c81350cb21c8432580bf01ba035c61e8fb117391b8e371860109fa1b8c0b18601187e025421d80331e9a30ba61fc5a30dc6058c0978adf10fe0a945c8cc93214e33ba43fc6090c0e1804301887e903f) (ReplayFast.packedGroup 6 0xac4301825b04be07d4146866101ca009c8134661808a058c30480930562180c12d825f03ea0a34013826121de06fc04480390cc2220423180d301c621fc5b24881a1de06fc0448ca510fe038c813487f80722d7c5ab900100ce0e247b5481f883a020a0b1c1630c02425c67148139922328c304860321d1058e0b186910f23180476f86c582a632da348c6011dbe0bda0b1c0450c12180430183a902c631b46378c390d0f0cd41c48a5b0856294a0b1c4570c0213f40b140a7850a029a15fc1bf011218046418b9d187a061c06d838903a2237c46d867b085a415a123c64b017d058e0338609008a0ea487781bf0112180c17b8c93066a329415f8c4d0712038452d842d017e192c39086c52166091c0b142bf8c120ea42e585bf057e15bc4fc4647992e0afc2b7c14b06490cce30486030512324c6528c4d136a2eca15fc6090b9616fc18e83a513f109265b681531955059e2bb903e8173324c19a860319de31345d98577030e2352022c0390c0602e404982a504be009c0228b5301da034c0b383eb1719059e02285a3186630546168c230b96171c2df85631852151c124832517d60be42b740458c0602e404982a504be009c34180b904820ccc88f908f18b6011463a80670b4640dc66280892186180c04982a504be079c66183b102ce300407e81bd002e187c39e8647017e036415f41678072059c5b643338c0602e404982a504be009c199868381ea114c06941678172024c30182a502ce097a199c6030172024c152825f004e1874199467988f63b522b7c601147610ac525433399c6168c2df82490b960c940b185bf0b8e158c63d8601066628ec66e8cee8667180c25f8cef19ba292c4ff85750ade0ccc87e42498c0602e404982a504be009c124861d81ea10ee22a80d28493180c05c8093054a097c17b81678062009c2e585bf02960c7409f40b98b8e16fc30180b90492433c0df8a75198a31d46448ccb1fbe15dc2b18cc30d22151c0b38a7e849310ec611824902d910ee53a82499fbe090a05cc6010172168c8678249087619e464e845f0c3919e630086791e86338a33cc3eb0b9616fc19286790d061a1a34fc2f919011a1e1f586790c0213f40b1468388be058a33cc3350c02180c50085771e8910ee12485a3219e16fc01c85c70c06158c21d8b6d198a31d46618ccb00d603b42a385770d2229fc0b28cc712163f64311d06b010510ee2df85a30b8e158c12490cf0b9602e41928603066a10ec63c8c0519d23fd417c89fe887709242d190cf21f210ea309c8c306d22342124c5a3219e172c2df80b9064a18046448c9118da2fdc17c82491e86324a1fcc04b0105092664d86010b8e16fc3018c8f0ac62cd44ff8a3b149607c619984bf0c2644e20b1cc7b05f2301a05cc1630492433c1fc814702c6092486786230cf23f7c1fc80b9198e3f7c1f590cf1e7e1a0c62c83351fbe1804301844d0aee207453b81ef189a1cf432380bf01b22ecc20e81f08d073f7c677467987f2051c2df85c70ac60fe407686090c0e180c33c8cc518ea330c66588810a8e15dc53f81651fb6242a33cc6011732180427e843a8c4709240b184550c3b114c6718cc7087733bc19a857720c50fe601c85c70b7e180c5af8b6d16ee2e0c19a857716f63f7c2b1902b16e90bde01c8b7a8493115c87d8fdf00722dec123c14b196d058e0b18248814b3f6c05241f1809603b4036808282c7115464940b981720a6c14c8c748173282c6444079885627e201cc3f9007201e430182b3070a0c1c1c090910c1230c405c83ab1f623e740b18c55208e2e520b1c079007202e45d18c3101220acc0378f8f0c060e043048385060e0eac0ed80d308c6329205ccc31007201e430182b3070a0c5417a8381070e42447cc887f0c460bdc2318be680f300e43008603048e025403c8c87030200cc21d80d108b60e041c28ff7070e0bd417b4079848e02540f88079015e02e401c81630c02180c60a8c1b0c3a30641578381070a097c1c382f5006a277c21d461d83e2058c60d8c150c02091c7818423007204bc2e385bf0c3a2f9c2b18ff1128e247c7e48f9c8c3b01e405780b9102600e2123c0390c02180c1238091030200c47b686010c06091c0488181003a00c464381f10072058c097861d17ce329c3118fb11f3a315410b8b948c4701e40b1812f203615dc80e461d8072321c3008603056e0e041c28ff7070e0bd484b82f78c02180c048818101ee3e3c0c18c87180e19e4626424783e201e405780b90072058c0318603182a306c12380931efa0abc12f826107020e140f38f80848f058c03c80af017200e4301881f0f223062121c46321f501e601c8243048e01e417b869f17450bde01c8243048e01e430182b3070a0c5417a8381070e424404a86011f320bdc7c781810d0621fc0c180f708ba310c14e8be685ef090c01c824715be01e2123c0390c3a44445cf407984860254300860303e201e40c0803308760344224845d1f561a1a03cc24303e21804781803902c6018c2e385bf182a30a460d829300f22f9c2b1844f0a8e43143dc8f70848700e40b1812f0c02180c17b909105660e041c2838705ea0c541218fb90c3a02447c78181173e060c07b8f990b46310c2bb8be6848700e417b860305660e1418383812122182431182431f1e091c371c1d70755091e121803900e6)) (q (ReplayFast.packedGroup 6 0x16fc0da80e301063b8420e8cc11992330c2af848d0a8212845794221808a321c2e585bf064a182405383a90072181c2db85c904422ddc63c8ca31896301415f815105f20e245ee8495140e12347708cce844301140538c870b9616fc1928609075227e40b0842b025d07c66438bef17f206ec0708389017e191439d8675039a060c7c7418181f204d2053c0a700de011404886010c0607c40c080311f76417a0f8c0a700de011464385cb0b7e07c418f903320bd07c605382a703e203b402282bf00de05440418c870b6e171c2df85a31dc205fc20e85330ab208846038cef19b233b46328cd30a7a12842948b2083e3029c153806f008a00e45bd817f81221872053c0450122180430181810062029c0a6c60320e9029e02280a7190e172c2df83250072092430086030122060400e802500623e3c0788fb102c204bc64385b70b8e16fc0a6816d0106075c0bf81f11dbe3b8420e85330ab6324c10e807920ee31846748bb11fea099c4d741f18c02180c0488181004a058409782ab01a6118c03c8ce282ff0ccc5fe416d80722da20a6c3a302a627e401c842b16ed029e02280a7198a00e45b680910c12181c3008603029a1934152825f006205fc0da8151195505360b0812f191215dc2d18cca814f011464385cb0b7e0c940538161025e024430486070c02180c0b6864d054a05320b6c045190e172c2df83250b46430c304816d074e07c22fdc105006d0afe02682be83e305840f8812e82db029c07685b70b96171c2df81510c46081415f85fb065e0e1c167816c857f024430486070c02180c82d416d80d605840978c87012218042e385c901063b8420e846b078a13dc01b816d01ee324c3238c79180a0be415f464799262e9c2bb869f057d188e05381510b6e171c0278ee10a66088604886090c0e1804301821d044200c41409058829b097c018817f036a05340a881f086670be463942bf82ce04d432b872f0d860dcc122890e83e301e4659416780ca019c5f940a782c204bc04880390c062ddc2d18b830aee2d8c152903304bd01160229091014e30b486781631852112c1d881671102424479f8c23181e06ec0b18c2900d2306414d8c1b01c202fc324872f0db2191439d8675071218241d482b500de07c40f982390a76074c1f884ab07e907c660d909118321824608828504c624420b3c0a7008a424405cc5a3219d029e05387910d22029a056c03507cd029e02290911e7e02b40538cc50b4a327c62380e1036e00e45b6909119420ad40b1898b198601a41d880bf0c921cbc36c84570b4214ec66483f1080e3d4c66040a78c1202b41d48045212200e40538b771896204c671804b057d029e02280ad0c120ea405c816703e20cd43118333011e02e419a862301de424430485b70b8e3b8429980a708cb07cc10e43f9827a0452199d09106660afe037846483e303bc30483a9212232840378c83193630f41c482bf083a0fe461e86090c0e180430181b103e22e7215fd091190630f41c48c9301c211340df8f3f0c02323c03480bf0c8a1cec33a82bf011e191c27b42bf80d2324c30486070c0206c483082be849b031c27e4167808a02b430483a9017206fc8488ca11e7e01bc0b18167049a0cd423286238c02180c026804b1fb22f0c469842b11a911960778622849b320c61e90f3191e0384034869c82cf0ad422b80ef0c120ea4848806f0666023c06940b9a12200e4300860316c62d943438b56815b0114848806f007216dc2e385bf054e168c0568b6d198a3224665857702ce330c2ac8cc9047214f400f81f31dc2316c29a8cc10a522d0a056c5a3008a0a9c848806f007216dc2e385bf0c0602b45bb8c9119d20cd40b38cd70ab2339c11c853d003e07cc7708c610a6a333c2948a7a815b168c0568045054e01bc30085c70b7e02e407681670ab208e400f8465010507be29e84a11301059e076841d0106008476d40b9a1224344153806f007216dc30085c70c062e0c5b1844d0aee0cd453b81ef0e7a1c7c05c8b750b362dfc29d82391dca07cc5b8853316b614a453e40b9889a00e42cd853d16fd02b66638ce314ea011415390911e7e168c85182f701da02e416a826111a232dc40e80ad19de324c2bb833502ce093417a830d0d2642dc60348d1889a33ba40ed091214629d479f860319de324c2bb8335103a403c12640b9a122182430383a711a206c405c48d181da0a9c03785c70b7e012c0418327083a156411e416388c242a2022c04502c6220660f803902a62d4a022c163185a011461190ef1836303c4408c23182a23442258fdf1851234604680e10376019c34e48c381263b3a440c163185d1a7605f86450e761a74850416382c601142d290d5198d21fe15885a08d8b01ac027808282c718040b18edf0d89059e301833502cd12fe25f8ed0903f117c2b146c582c600e43628b7a82c718040b1904d19c5058e022887f21f2058a323c4ff01c6012c81281d082c701140b1888105ee313463d80e3009618241d485cb0b7e33bc32381bf0112038403390ef089a02fc324872f0db218241d4838900d6207c25f844d00ce171c2df86030ac633641d8854707ea296456085e72275220630483a90c0e06c462686010c060e246778bb303e3061c46d88d103e2237a43fc601209a3292330c0930c12180c7cf825a82c7182402281630126) (ReplayFast.packedGroup 6 0xa6c053868f172a00441274b9980a63d425cac335037e05aa5c8c2e31df92e361ae828a97070aa430e4103820604fa5bfc05d07c12dee036833296ef0c5c18985d296eb0a4c29f859a96e30adc7764b6d88be0ffa5b4d013039d2d961d98b6388be3bea5afc2db066d2d6e39486e508892d5e2298efa85070a0c3084b5387663bea5a7c3b307c12cd601a83e295bf17543084ac19e0208aa53fcf09042d29ee29d81f094ef01547a84a7588a607c252dc04b1ea1294e15b81a588c2034a051c05501ca0a0c0d280a294170adc1c149f99dea14ba4efc0e51ff926d602a89af81d23d424c5c6050da20e324a3c1a5034e18421dcc3b9076e174a47ec0751f06207246dc29104c607ac7de824a8c6718cc30a48d381e611ca191c4410dce1d1218dc31b0b8a0c8a468cfd107e122060338f788e9f019c7df474b811a43d2315c0690c55058e14d81628e93022c8424747852a42823a1c08d21991d060468fcc8e7b01a480c473b810e422239bc5d51ddd1cbe3018f06830306e40c0468380e21a0a396c1b921591c9e14c8fe68e4b016410b4723818a3e8a03ac06300e901ee031807a80ef018c03b416b811205aa114c0670451092e045824a82df02240b743f180d20fc204ec08701390fbe03483ee87eb01a41fa43f380d20fca116c067045908c603382308457019c115422f80ce08ba09dc065027504de03281368273019409c413580ca04d2127c08b049d10be046842e8e431cdc39646b78e6e1ada384c7370e111c1e3a187408d2f1d0c34b466b8e8619aa310c72f0c411b8639d90c88da71cec37046d18da61b42360c6d30d811ac636986b08d371b4c34d46738da619ca382c7070e091bf638386fc8ddb1c1c37646e78e0e1b9a338c7070ce11c6e393871a8dcb1c9c372470b8e4e1c2a2d9c74f0b651c563a787148d931b2439247138d921c4a37ac6c90de91c0638087228e231c0438846818e021a0233dc7210cf5187e39e861e8cff1cf433f46058e9618123a2c7490c091d063a086048e531d1c30246298e8a18122d9c7290b65005e31480168c4b189400b46218c42005a30fc61f002d0afe06e8063057d20ee0338c6a903b03f4409c0651f5d1e462778f248e3f43cc7db46d980de417a363c0931e251a7e0498f1084af024c12b469d81263c1234cc0711db502ae04780aa8a6b175c29a469180de3aea11bc06f046d10d604a84348873025421c423f80de08fa11dc06f047508e60378238847b01bc11e425f8126097a12cc09304b1096e049825a8d17024c766425d812609721a5c603069512562ec849489bb180426e44df8c02137a270c60109c1136e30084da87f701c41fd413f80da04fa051c08f014502a604780a88a73175c29c45378bae14da24dc5d90935125e2ec84968927176424944998bb21262041c06b010517f62ea85fc86a3180c1a8434d8c060d321a4c60306911a1e0488ec282f702440bd4179812205e2271c60109c50ff603883fc87ff01c41ff4079884601e20a6c0930299199e2f88f188ccb0eec778465f809e3baa32cc0391705195e01c8b768c9f00e45ba464d80722dc2325c03916c9192601c8b628c8f00e45af464580722d6a31cc03916ad188e01c8b4e8a6700e45a9440180722db2199c2b7204d0afe845807484931c9c34c42438c721cbc35090a0835b0d6414241ab835a183c0d542218442061c0c28d64844336440c48de282c7022c0df833502c605aa0f8c0710801058e12780bfa0da199205cc7010d8d0296333868a80f301142e585bf00f2321c32c407980f2426c0224079808a0aa43018381217607c43018045055216fc2e580bf06420e047cc8361014a01e430486070362050c5e182cf117e16347f68f2f121902962df85cb06420114076808f00963e643048607014901e602285bf1f32182430386010b8e06c403c8fdf0486158c5f390cf0aee31b461e8b9d191e061c2a3842b11f901e605c80451f32180c154838100f2313430486070362324c0b18bb280f301147cc822100f230f2110c04503e202fc7b282a901da3e6485e808d18f6324c5d980670532061c06c8f9283e302fc0b64163830e0b3c7ca875e817f011415486031f19029e39d865e80f315dc2d18cbe808b02fc6598045014e02fc0b085cb0b7e321c18f812f0c120e9403c8caa817f02fc0a98690817f00e4110816316da05440228161209e311c0538c9f01c23314046803916da0afc0dc80652122328403780910c12181c7c781b501c6020c770841d080607c46608cc3017e0ebc25090290c9d058e110806f008a00e40b18b7702a200e45bb82bf0c12181c7c781b501c6020c8358ce282c7029c1109091194201141248151008a029c30490911942092415f806f0122181c7c781b501c6020c0f8816320d631320f8c06f0892034c15a841d1f6d058e0228f8f0306029c8488ca10492058c0e08065011a07c407083891f2107c60378045057e18243038f8f036a038c04180a720d632920b1c08d014e42446508609075201146438bef17f20e2419981f10896434c0b18c0286674244034883b1806058c5d34249990e00e45b29001169e2d5c0e083890072321c5a78065011a18047c78183039a19ec390864b017e112427e8b7a844301140b080390442413c5b682bf02a23e3c2db86070b9212545eb8c7500722db403586090b8e)))) (q (q (q (ReplayFast.packedGroup 6 0xe7c3eb87d10fb21d7c047802b0036024425987db025a04740f18ddb1b9a061c6ae47d9902a12cc3ed47d78f920e7c6e480c9011e00b40488dc70fb208dc43087d70f923724064809102ca37d470d82f9070a389a430cdc70fb20b8404884ef0ebe05946ee8df51c36181417c8f908faf1d7c1ad8860873f0cb43e2839f1b2a35cc3e48e410ebe1f5c3e88dc70fb205946ee8f3f8c0a1b0481747d789521f5a720c35b102a22343ed84b30fa137762c287e29b97023c00d8093005a36be10e828a9adb36246c583351ad9369604780930511366e38586ac9b2b0e7c3e68d7386b2023c04982cf051135be16c82ee873f0e7c3ca488d811e02442778861824e06ca40ac35b011e02447d7480f822e06ca213c815095a203a212c425084e3e6a1cfc32d0f8a3724047809301223eb41cf88610eba22346c48f931b8e1ea40b2809b1aed22363ae839b1b3605943d484e709ca1ebe3d184b30f5d21861cf8dc9065a1f147d680c9005a08dc1308245111a0e6479f88010f0221846b681170b1a026c661ccc30c0935b604780911ada362a446c39f0c1e03244468385075121866ee84e709ca2182446c261011e006c016839b1ade0cd46ca8217111935be130801b005a35ca1cfcdc91ade0e7a6cdc0c9005a08dc04980911be6386471082f90f1d35be7d68d6e9b2b099c1318dae9adf0e6c064802d046e1d743c78fb11add35e677990389adf023c049809b1b3635bc17c8da49ae735e410b8d729af3023c048826704c635e2446cd9504ca39021cfcfad0eba22341cf8fad1f66372c7c98fb79b8e1ea27d9c261003600b410b8fb29bb308343da488d9f5a3edc4464dcb9b12091406483851f3e362a6c4c0931b9636240c381891bb136266e5808f012635640c28d88911b025404886110b762234270875d0f52023c048816517162f040c58c0c9f6f032404a838500893ece04780930122059404d8d731af2098c6bb4fb1848a1efa6eecddd0f013ebe27681dd03613eb6047809103ae06ac08b90451c2b1ac470a4e17885615e270ac58d0c09371e04a809109ce371a704c50f048a37c6215857e9ae7023c04980911ae638541328e169b8f11fc2704d7583ae06c26b6cd7505f2371c6f8818b1ad93726015813e9aeb023c0488e091b92062c6ba4e0b980a0a2a6e5c08f012602446bb8e0b0316372a7d1c71b0af53e7e1b788009f2b0dbc3fb4c0f8896303a7b9c28b1e2f006c016821c988f311c2bd4ddd82ca22126c5c08f012235f66be8f731bba06246c54e0d9e2e1d4a6becd7d1c193e4e015801b02593e4636083389f1b161c4004f8985b63c7a446c02b00361764096486190c212cc4464f8183ae0e9a7bec7ef09661fe27bcc08f012213b47bac1d90361373e39087529afb373c0c58d7c9ee706140c38d5e9ee30ab40fd82389edf105429489669e870a9c7a14f6d92ea0f2c4af426f8d521c1c13782f29e9f161c2c88f4e9ecb161c122873f200e0cda7adc2010406174a7a2c08b052241427a1c1f304711b5e7d0835d1ea110be22583b107ea1b5c2174f3f81e20e8c16a4f25889a0ec42a383f487e7151c1f94f13868e05e2788c5e50c2d3c2607880d29e0f0a9412c452184c21482782c50f0a5d3c0677580d301223bf25fccbf907dd3bfe82084c28deb1bd431f4ef185520b52777c4791da93bb628284729dd7024c15780d29dc30acc11b4edb82223d2230fc61f0c6d3b3e03291089d9b017401b4ec383d6099c83e4ebb8a3a378e2fa85d29b23113c29e83f099df042c09f4ce9868e0abc1be4ce7868e095a617c09b088e30bc0c84ce38af60d84120834899c3169c30a4cdd85a61b3266cc37505c60d2266bcb830755334e2758610999f13ac2494ccb820a05e2664c5cd1e1d331e1578382998b11fc2494cc38ce6064238cc7090e310fa62ea8ed687bf0f7c01083e89983015c65fc3b507c132de78c8cb38b8214d2658c2d90d620bb2655c6ed0e89329e273847f092930e62c18c38994b11fc24c4ca386ca0cea650c5870afb1cfc38a857c993f0f5c24d4c9d85b20da417e4c9b8e521c6c2bf4c978b9a14d4787805d076e0f82647c0890116312a644c1dd074d320e1b0834a990313a463c4c7b8ce21d1263cc17509b931d61eb8f0e98e70b5c1774c6f855e0e02636c51b0a3200da635c47f09b53196164912298c3070c2844c5b86aa184262cc1270929315608e819098a71cfc16d90070679313637286fa98970b6c19e4c478e2a1cfa61cc08d011630e2621c089010e30fe0e4818e987b115423880d29873143c2bf4c31855e0d1c1c24c2f8dca19ba613c0670dba3f4c7bd8fd7001a08aa611c08d089a1b8260fc01d042d306e02b8f509823016410e4ba781e62e9a607c3b1081e2ff2605c0f308751906021806501b202740c086530c8102760c5809c980f0a541c48372980b175c10e4c038082037c20a807681730a541c4905101720dca600c4ed03692ff61f88bf98daa01da5fbc10b02f12fce26a868697df070417c813497d705e47c5811309b52f9e02b8ffc8aa3115427d454b8a9615442e94bdd89de18421dfc3bf077a174a5ebc67704552f3e0d38f50978f0ee41f04bc3855203c41ce82d4977f11e42604bbb83d242bc33b822897230e041c1835717212ede15582d4976701b40694bb185aa2eb60688472974f14140f24b9f866a) (ReplayFast.packedGroup 6 0x1fc610b85368f3f0bd4674476d87320e0a3acc79f023a1d6201cc0391a8a102c250811700de01b475381c31c22141c3fc81d9105e1db47738873096a215424a85c30ba23cd41c68361064a0da43f84f358d9a3bb639a90529dcf128408b811d10aa1254761c5c31e313a9e08b8ea69ae3170c2e883248d031a041084d459ae2351420180cf018601c420b8eed1d5935c6036803900d63ce26a2cd710072045c6a28ea780d601b40ab4d4580d601c42828d449d4b168c2ae4d7180e201ac0678d3f89f63512694c2f90e592da65b480749a4f0d5c0bd4d0f8d620bca686c5f91e6a0bba685c0df05261b847678635000a01d267dc40b082234f267cc6110742142267ac413082e3a9a030c40d0826333201cc061081a00e23e9c1ed11010f9614c8ec287270a647f040399c2233ec03083e50a0a01b4035815d00c2105c7088cfb07ca1414281803900e238d466d87d30c2233d41c98e9a99eb01b40388e0503720374037909f1cc91f4e03680711c0a03740378e6505ea1cb474182f500e2336c0378e6500720334061832705aa168c308827f1d6239341508bba87cb100c0388e8d08263ef475240619c2233ec69f85031f82100c038806b00520064030840b08222dcc69e8fcd07c633dc7e0806b00e22dcc77385051a1a0f94038806b004e1c941aa835d1ae21d640c38d0887cb14d465b87c10a2e15a43db40618806140c7e0807100d601841f28fc51f9a33dc2028cf487cb01ac1f28fcd19f10186037806b1a3e01c40358fd11a8e3f0420183e51dce021c282806d00d601846838d0f094206e406c87d30b463534150844f0a8e3efa3e9c06b00da341c2508d291a163f6c69382650fa53f6e066802704b1342e03585051a1e01b468384a106aa0d746b88d0b030e1db27ecc2691ed13f46038806b1a83351c2028d409f7f3b3c7df801307e93f3606180190dae18427e5d01704553f1e1be8d349f8b01c40358b73080a2dba7e0c0cf1f890f9601480190bb2175c1f24d3f880601c40358d2f1a8a101469f8fbd9f7a00a400c849107c13ef60a785089bdb43b4324407980f2195a680c17505c60d2a67fc5ab05dd33f63548d6e99f733ec035807119fe105c6f64cfb881a01ac680806d19f63ef47e08cfd094214144344fc180d601b40e181569f7f1b6c7e98ef91fae002c09b4fbd89fe38427ddc5170a69158635482f28abb15842e0855c9efb10347474e1188063df26c7c4db02f536066c08e110312363a6c0c18b030a36027dcc65302693ec62eb86109f2b177430a4eaf86ca3cda1c9c0cd07260e0a5fec015000e2ff2731c3571f29380e1ac82cf07551e2e757878a9bf342c4160478b8f1601b40388e0300de37e470385410cce1eda3c5cfb1065a01bc03887a50942398c7d880cd06561e2c17c83831d313ec67578fb09f6712846fc4fb180da01c47468dfb1d6b12843d24eaf819e13ea736c2311f0e04ea735ceaf1cd6398c29e8e6c9d5f3ad4756853f1d5d3ad62a085471d693ebe1b48f2b1f5b0e2c7cfc6d10ead3e562748175035d3e4e30884ef07c13e4627486109f1b145c2af4f7d819e030c2394e0b8c1a382a603c1bb180d3a2e14988808c5718ac1154e4184be09641718e2986aa0d2a713c1e91c370a841154e1589de124a704c021005200bc01a8ec1092d37d606380c50b4137761da910c89ab13547a44ddb83fa08da6e6c1bd01fa04ea6d1c29904613676087813e9b2b038c0414d7b8aee35d60f6822b0d1a1b242cd4d718336332a66cc45d078610d265fc7290e3615e25ebc71b0df529d638a86a6910b0d4c66c47f980da01ac0f181568fef180c1a986108fd729d421047cd8a2e3c3a3c0c5351e1e017465f476b8b1a026c223c7290dca111a3b2c3d307b600da3b0c369071902ae02b80aa8ebf35cc21347058c520b4c17644f597ae01da213c4f50e0a209c21384f50fd603240168237073e1f346e4808f102a1d9404d8d711b3a0be41c28db28e0b0e7c2ff44f5873e1d8427a87050ebe17f43f180cb019217c43ef85a1070a16441b78e8a8ebf0e7c40a80c901261d7c3c08245070a0dbc739475f873e032c048875f097a059427e8e288ebf0e7c3af87f7048a0254048876b11091d7e7ca84e5012a02443af47f78192024c1c28e728bdb17b42888ed089eb13d4382c7050f891fce1348da28fdf161470447d7812a024427484de89eb1d841cf80cb01921f5c27a838506de3a1a3edc3b11f351f6601682368faf0e7c2fe87c98196025404885c30ee313ec27147618ee21fe43b087f71b8e1fbc25287f28ec3023c04887c90ec20d6c3eb87ef08f23b5440047c982ca1f247c687f31da6420a3b8c70510060e7c3b888150ec205943ec87c88ee30e7c04a80910fee1dae272875f89c2170c2fe4705873e1d7c382876b0ee21d843ed87ef09521fca3edcdc70fee05943ecc08f0122026c6bd477583c60eaa3b8c75f0eea0b843b847758ebe16347cf8fec8ee30dbc7b2476b902a1f6c3fc47058ebe023c04887050ed61dc41ad87d68ee31d7c382876b1b8e1dd43ec873f0dee1e043b8886188563ae23ecc5870f011dae3ec87db09661daa3edc2e1011e02440eb81ab022e385417747d989fe1d847be835b011e02443ebc4ef1ae91f4625688668e0b0e7c3af808f012602442c687450e0a12b443882451c3e368c0c385008ebf)) (q (ReplayFast.packedGroup 6 0x410a655c35505c60d3c1a4816106c216146ca8cab1db1379672083550afa41248668de52191433e06280d1059210d414480211ea1433616789b5850a26d414450c9896622da6f2c57d1bca12cc840c4a5155130fe1b49080871f19cc36881c906aa0d3c1a4816106c230fc1c78cab812e0aec1444abf8afa41242118abf19562ce44808589079e429e08e906d8e8a3bcc17786ed1fd316c42474cab86aa16147f48cab16753fa647a858506aa181408e86b105e60bbc10382d705160d3c04b81611b292afe55f8e41896640fa55fc57d20920d5421184b30b0a2afc6558908957f16141aa8de519562afa6f2c58506aa0724302811d0da219cc81e819302c2025c1a6828906c23792655c7450e520f3c373870b088a32ac6144de585760e3a655c207012e0a2a59bc207050915f62be825519562cdc13b85350786416a655ccab0066416a6ebcdd71bca061c6b54cab8a2e14d47878215076a3bdc21a4af189ca316a2bec25504a60d54301857d059e32ac21190a71fd215f41678e41161e17742c48af10c0a1c1c358873320da28a416c85f90a520bb2720c24108463f6a655cadf09a239046558b36a14f3fa42118b069fd30d5430190a7161243345a38adf09ca3fa2655d0cb1955429e1aa857d04aa429a859c4a911ed41b61aa906ca14f161416784230e8a1b9c2288443086a025c859506d86ea419619383a4995717c4655906ca0b7114421a5015812e0a32655c45d19b208dc8704b378b4a2c86228887e960f0f3c578c58906452136784848e8afb090486590490846213482d857d1fb62bd42c4873f1d8a22f45878f19183217cc51448bd895e12b4567846b160515f65848af1166e16145838605193615f4358850b0b5e163c8328b0b05de12bc25688bd08d62c02426c24120920d543018423109a2b7c272866716423f6c1e785891956240425288f8995704746558f190c0a17cc3588d6f14652c865908b371fd32c8c2528b38966f161480a4b21966e1294590484d84824124211884d1fb63fa44868b29023a0f3c2c48cab88ee32aa7f4d0c9095212d42358ad6909b090404a8423214e139428480f308a211ac4268fe8a14f090486490a7167543362548b229d77180c1718ebaa1970eec22c8434a19312cc2548b1d1fb62c6a863c5850e0d412627481752091431616c847b1da1430e1b48a2291eb12a447a50c18bae316a6d7c019004e36ba65fc50f0b0632fa85fc569133142f659684ad162d42ee0b288e6a16f176462dc60318b521462f38fee8bf702542498495076a17ea38cc719185121364288fdb00722132428c03910a142ce82c828ca15b00c4019825f01a24432855c0ef010542a62568af0a14f129459250a38b620bb284dc5e906d2185a0ffc1ff16bd409639f8c9b0dee4092848c3c3076a3c3a847c20303ea14d2776ceed0ea5422e25484b515ad42262548b1ca10f3c8c30b5085821605ea840c62f1add39061ba8e40a0fb12a447c507786c2185a67fc7070c521ccc1698cff0bf141d628b9064a0e307240c94cab9956123a836cf2f046e1572835c1c91e4d41962f88558958f12b425b8ac6a0c7158439950618392243282fc05d0439416e54e8fdb15314166010821ca0af16d4308410382060572827c2cd0519312e62581ff2071160628885910b01412e0668036a09313742dd860118b5411e10a8536a08718a41698d6ea0831c1c3999052a07f1294594500986ca402281ec1c9031940de57884ab159540c615885a4a02707ec156825e95b312c425984a515b13fa612980d29fb7160c7824f098b620bba782c50f1935365608e8cc28bdb11dc2f64b6981ba2da2617c58d185d1b1e2e786c699eb03c47f44c338b063f6a616c40d19e90fce22783f2813b0aa4784404380860272264c47b09911d2614d87488e8f03843a34743889a1d0a3a0c44b0e811cf614e873c8e7700ec39d4c298b063c1260cc3691e551b5e07486d6979f03945e7418180ca0602391c0e70e4530560448601011a30b47818c29011630648488c1521ca30cc2e385bf2025033e0358601019e13f417b433f855e0cfa025c04b1b291a2e156868aa037406c8168ffc98f3400c21a8035078231e412e502d803e0084815c25901a210d2814c5470c5540962d684c6a03f05d480ec4dd0ba23bf280dc0c5018e096480cc035086940562888c9aa027151c2b187b8a01f049c24c500b811a21bc75c8882a00b08341394ff983e608da7fbc7290dca110a7fac2e306393fce2f386149fe30a9c11e4feb8062007410e4bf9a236000c0078bf88d8f0d2c1a883550d8d3fa61d181e49fcf07cc11d4fe18b9e157a7efc0df0c55040e081815e97fb03a4054462b97fa18aa6d1c1ed1b453f7602c812c9fb70f3c7824fd189d612527e6c5f50a2e156252dcefd04ee1cba45ecacb023a239a26ac11309a9038e0718a5a917322f41e788b89f8b27941e789ca9f8311fc26e4fbf8a3e00da7dec38507063cd61a98efc8d3f07ec34f4ee788b6135c27c4ea7914a08344584e8b89da3b5a18cc55d0ab20c6409f4a979d162a5c2548ab89d1712942568a9e90d30a9c11c48598b1214aa42ac86910b212b442a4869896612a44344e1b85b23b426a2c5471c3500e601c8d45081a01b4035840b1a0d384631a8074905f07a4745469d89ae05ea19fc33f0d391fe60dc80e11d9d) (ReplayFast.packedGroup 6 0x378e2eb85171bc527862c289e0a26311e4261512d8b0a16344f34b05960a25da581c58516052c162b4895e95b3173c28d90e6958f02440119122915b22b456c8ac722592b2688e8348915b2b24456913095932bbc58284af159144c657284a7163d44b657b84ab15a11e4627781270f222f9c0d9512588b613ea891c34b069a024c88e51218122024c1a6511f93c6420c4ec511d85d20bac01b511b8122023c0d94651853e2eea08fc11f0ca2073a88cc73f0dee3b2288bc3b508693c46215857e99c714442c88ce31e2144562c2858d13e132c61208cb0a22713bc888c3570bae180c308510b89de43c24f0c58d13c144262c689ba93d710ac4f5510785ae0bb2881c16106953eb67d68616a0930dd482448dd9e1e237429c51018abe156c2308efaa1ff426c1b48faca1bb0d84876457f8e7e1bdc394871b098a13040b085ad0b5215fc7f7824121b943b62f982e306ae43b2407c6290e520b4c12482f104e6025c40750fd8d960e420c9c1c918f6064a87dc5170a6d43b61a4869f21d9133e4428375099d43e613482f2a1eb16243a250f38b122af2878c12709352b5e25684b715ad43be2c590e8a1db0cac7fa50eb86d240ea51fca3f06d22aca874c20d167d3aee10689228ac7439c2e285631d761a7c159834ca1cf3bf41a582af04b117ee2fd8168a1cb15ac4a650e38b624342870c34d0482326a86fc16121bb0d841a650d185a61c2417890d10a5d436e31482d31e5a35ba86cc4e708fe124c65383b500b60f8a86ac1171add434e2578b1a9213242461445fb871e11fc27385fb09b9246e106891a8bf7114421a8035005200842fd50d1878e045c24c50cf80ba016424c4c839e6e058464150cd86d23b62859c5d50c060b8c2f985d2a0fb17142af5049864e3fd2818ceb915ed40b61718350a05711ec57b501f8b161c1a7fbc20d12213afe0d0828a9c37143c70d89ac9d7708dc2b14daf8d623afa6cdc5910bca185261fc1c9187d343e2c48706996305841a6438f871e05a2655c5b50b721562630c7110db90ca6171888506ea17cc194869f06392b4e00f86d8952f0da47f749eda1522c02484cd9b05e523762e7872e917f142c45cc2070a6922b625484b515a51fc63018caa899f1a7c7fa43c185e60bbc2d885ab091e14a42fc438f952e27b41e088ad071e0f0426789cd0136108c2c68ff6899f0f041c784230b0a318448a43c1952e27b41c787f1078222fc2678cbf120d133e2c6820d079e41f448686290e1214bc286866712150f061c78cbf071e2a5c4f687f10846343c2c290cb0c06108c45c87290e360f04442835318e6242465885d515be241426784d10be23bf41a685cf06ee376c2af43c18b0a1ca438d87070ea2432c2118c7311ba242465885d508a2241421a85f107820f0c75d85591192163c84d48b98b0a108c45c83229a1f27b46d78d0ea03b08347e2c2d905d936be63990b29a1f27b445dc4a9117531ce1e785850e8a18a47ed86e70e1211141338c3293db13a41ab901e8fe30e3c65f838f0fe22bc408e842318c227b25adc3cf16b527b657889ed079e1d14376848f08ee275a59bcd0f0c091fc61c78cbf0fe127ae394871b19611fc654b838f0b0a047430286b10fe227ac30784d118e63bf24f5c9eb0b0a026c6ca816109ba0f0482d49eb8b0a1ca438d8423166e27bc658866713d51fc62c28daf0e8a1b9c21187f09c8312a42598b1a9bcb08341794daf8b0a04746d787450dda181435882ef096a16c4247846b079e270a6d7c5850e8a1bb430286b1023a12cc1778fc51fd132fe82d857d806a00842be4cb18a2216442bc4c7981ea0b52630c09b1fed1fc604d844288631fc4816901b0d3e025463c835702ea06c406884311dee13740d98f150402170c0a0814f03ae3182655c35702ea13742dd861098c30c841c14b3f9962181259bc3cf06452c1e1a982e306ea0d2a578c5890b1a27b254dc20d18652a660f18508952f0e3c2288435006a23be12c82a5206123b610688bd8b1a026c76582728fe300c4019902a8afb0f0c1da87f0871f0d5430190490afa0e3c56f84d1069a3bf417190cf219a0e0a424c1c913150e3e424838f161e22f457a438fa09221241c788e391e623b425784ad11c611ac477438fa09221241aa857d219a432c2118a97153e1614302838f160a2bc42da85b90bae2c2c65f858f0b2215645864a97a196108c5838a9715e216d42dc85d7153232fc2c785910ab22a6a54bca9715252c1e1aa8423160e2bc42de834906c216143a28ed90dce0aec144809708850e3e35886d106aa07241c7839105ae0aec59b82ec960f0d5458382d705c6161430286d10d620bb4103828505760e2c1c881c906d22892583c35506920d842c28fec957f1ac447ac5850c0921262be8de511ea41241aa90cf08462afc57885bd0bae0d244248b07168d2afe8448b4091eb37941aa90490afa433455f88a906aa23d42728af10b7a0d242c283610c0a1b44630838c91eb23d44814abf86aa15f404a8b3f157e37941aa90490afa433454b8aa2957f0d542be8095157e2cfe2728af1203a175c0b085851b2a025c1448daf167d212625484b508a211ac23888491e012cfe2288c64957f37941aa90490afa43342118abf023a32ac2c286050e521ac438d82ef05e616bc10385791f76164459f4cab823a12a46558a2f0b0a))) (q (q (ReplayFast.packedGroup 6 0x1d1442886fd06c2440c2614a498b06331a2a2c4bf040625cc254897c897f0d5c2a284bf095a2a544eb85dd0b16292254ac4bf0b0644ea524c20d1fde18a43a2836105a61bf41a582ed02c228b62d884c28f2313bc1ab910b024e1e4424a816108ea44622bfc58b0afd203e39987310df23b1464184c2897f203c2b18919041a162c40785630a8a18a438490bd097e30a2407c545101e27c625684b315d9203e2a2835702ea0d2c1b0880f13a312b425989c6901f162c7f645ab8b5612b44e845ab895a43a4516457f841a18a42bac70905a60bcc17681170b5e444424c45458a8a12f410184ef06521aec1ab86290e7e1bdc86f82410aea058488f84c3041a11d42d690e28aeb1c1c3a8835706960d84428861913b216ac40745458aea05d42a2457584060ca435d83570696158c1b088511631158e23f8c808a8b0ca44c744bf878e442a101c329032e0d5c10189ef16162d1c2c384bf0ba20b5c2e782e905c629242f487070ea2158c59984790afe15146584563949217a45a3835702ea13a42708d9b0c2a2d142c790cb0ac512fe1018329032e2c2c5a389ef0b0e0d5c383875113e22ccc2bf8cb10aea12fc59249f186ae05d41a5836120762c9234fc69f2091277e16c85e90e41080e19486bb06ae277c10189f113c6143c2bf84bf13b1080e19489a306521aec663820293bf277c525c5d11901277e0ba835721ce007c1a5836106521aec10186290dd613a44ef8117079e28de7f785a9091d1aee2c5858313e1080e1948b0f0a1e25c41ab820315fe15fc25f8af684070ca41ab8175139e083458789710e0e1cfc59f87510e2a28ac1718efd21ce338c120869f04062c347aa85f50d75288e2b2899292e3162c2c189cc886331342204329832e10c44c884310652279c106858b0c520b4c7e28a43163a43b41b0885086532a542878583086225c41948a230cf2274c517820d0bd20b6421586291da231cc23a8aef09de4342511c50f0b06276c5888a37041a179c16c8a2309de292c7684a2385b218a47688a23149711dc57c49dd8bce11ec77f861892e33cc42188a950a1e160c4ee897113a6292c4d649718862160c54a820d12e21cfc59f86f710c228ba4b8c58312e1292e1b4885093bb2aac5518a0d0bce43124b8d0e9146d10c6218819706ae25c454a89dd16622c8c5788a9a93bb065c218832912e22a54861858506ae44ec4ee85871559288e16c8aaf08ea43424b8c19708622a5451e897115e225c419483570e0e1d445258a2295370ca4383875114460d8439f86f7210643740b080931e2a0a9419683a492e30d5c2c18f110b061ca4385897113a22a6c5764971894a25c251ec4ef14792abe16c85ef0e412a5621885d515292ab67f78a4b86c226aa51ecf3d1473170c62c4a23a0763cac51949ab865a3e02218c431032e26ac6198357144628e41ab87071e221d445918c19222640ea51ccb130bce3fbc1b0836921da28e2511cabd1e222ab24d5c197135630cc1ab8a3d1e221c1c3a88c1913061cfc37b87070ea20d5c2f3903b21ba3ae4841861506c21a7c25f81610b1e43b4285850d0696292c2e2855a897f1cfc37b87070ea2179c81d9083144612fa51ec357147a3c444dd4a3d86ae3c4438386050e7e2a9c3a886b10dee083481d908306c20584883834a94470d840b082d7069526ae0cb8c3308622abc51189d10bce3fbc1b0836921da26aa511cc330e0e1d4460c8a23162e338451e4a2398661ca438587070ea22a6c5118ab189de3b0c62c4a2395da33845114aaf95621c1c3a88d9b0cce2aba86fc3491dfa0d840b08fef0b52130a86ed08321be40ea670d0dd207532c63838cb10ea23382658c7070e7e1d4437b87150c3644c42bd83611961444e1b090ed148d44461e3852ea213179c31950c38bce17a4518480f841a203a81fcc191f473c8c7e24f558a1e15ea218c4e902ea0d5c64085c30ba2439c77e801f0d3e277c21884fb14fe031c1958ffd064205040d8443189d205d421884de990313a40ba8c81224a13827a7c7290a1e3e8a66eccdd05dd2f5e5eb8578834b01c40d24eef841a1c12663c20d15f530ce2c28af0962b0efc0f84afb9dea30ca56cc2b51bb52a86787805d042d2a5627487f691bb116c80145ed8dee130a0cec5c51e79065e77785ed06ae180c46e8f2f19de2b7c0ce8197065a056251dc057036517b677783570c0617b445fc4e915bd1cbe3b28f0e8bdb3bbc33383571dde1cbc8898f310b0a1c1c3a88f11117e28ec16c8a95155e17b45504a9586d2426c81d8591162928ee6cd8a3a93c301744e4cf5507c122fe4e48afb152a430c7a7472f9dde444c1ab8f31117e1c1c3a2872f0ea21bf40b08ad922622ac451e90eb162d22fe4f09137221244e423c82d90bd230643a886a90e5622fc7e24ad9953a30645144a7f9dfa331c1a548dd95b2237429a805d14fd1cbe56c872f0a6a0b5c10387049ddf3bbc2749110a063116c21a4eefa27a3bbc597911315fe129458c4eefa0623bbc81f8b40a063444c88a87450dfa2c3c2159030a27b44f489f84b322813c1e0fa8f06a283444c89f84ad15d944fe8898af909522c4289ed13d09663bbc844513da22644dc4bc913b88560d5c2bf51398b1a16144d851378b1a16144e651359da644c25dfc42b177d277e0d789df036544ce00f803507c11cbe56c872f0a69) (ReplayFast.packedGroup 6 0x33861b28338836706c40a781b29983030406482d4959f05cc5674c1f8afa10d2391c0d10e452c6627784ed16322ec44f0c7cd13c23eea5dbc71f160d075602881d497632d146fa85a4975b01747874b198e3e13b4583c0f517612a866fa8bb68e47031c16a471f82ce1c8c27681dd0e3d1c8e0b388ad09de075c38fc5d706b61aae141861083ef173c0fb8aa08cfb03145d646458062307a175cb1908562ca2141d07b0361092e1da803683a303e409b41a9859e0a320b3c24b0bae059c3fb81a70352380c67041a984960d6c0b385d70fee069c0d081a903a20e643018aaf1982065a0e8c34b0752173c16780e717ce14da0d4c1670496175c3fb81a1160e069c0d4835b0096425477e815705d604fa0b3c24b06b6012c2eb81d109de18442e38601050614dc02b8169008a059c0ee871f03ba1914277835b0732192c6f6867d1da21aaa0b3c24b0bae0d6c0e884ef0c2218041418169008a012c0b3839b02d9059e12585d706b613bc30880450b8e14dc02b81670e3f380c3918ffc82cf092c2eb835b09de18440258657011a01142e3853707aa19147dd83870732192c8008ded04c2027c142867d175a09047b88ed12046191c7fd816707fa0a4c38f8f6a8507092c2eb835b03a213bc3088eef03ba0a0c78087231dfd3c0612585d706b613bc30885c70b7e17241cc8fb5024e12641ea91010b4a11a45d14eff80aa380c7fe4eef8496175c1ad81d109de1844025816d05060e641cd86ab00aa3b4410b8cc1813e2d12141c5d706b613bc308860102d201120e8c24b06b60a0c0e881a70a72015c1f08035196219f6167828507520b0e157825e83a33eec1ad83870096023c0c185d70c22171c067816d0c8a14dc660804507320e6c325863920023bbc29981b7115a13fc0e8867d0d4a0bdc6f68261013e0a141618b711ee23eaa6f6cf771bd93bbe7858f4c8507092c1ad804b0bae22b42768aaf0506171c7874eed859e2d12141c28319613b460188f4a9a17443c0224b279d82403a125cb270496342c670462f8c5e0bb2685c0a1013e180c2eb8357155e3c3c29c85cf0a32146c13e834f02e23bb2670c6030bae0d5c5578196993b076428449e58bce27925fcc2b304712e8e15b85a08cb30c94197464f8bd23272125ced100aa092c7d0464986ca0e32125cb270f9a012c2eb826106ba342c67084ed155e171c3008537087209f41408bf90cae0114324864b0cb20dfc5d1829107fa15dc17a86470c9e07b439e8fe50495338604f8b2719c214e2776cef708e53b4659385389af713a424381731af6386e81884e09af713a457c84dd086a05cc77b4d0b8a322c9c7874ce185022d12141ccc1011e175c04f828105061694067804516e20bda599c5f50636174a589cb13166527ce1b289f2998f24ec85c892698e72a7c1b28a6c86370b9463940cd80de033418d4bf997f21842593cb271963015c7d04c83827a055a593cb271903114488b4c7385ce00da614c45508e52c9e5938281013e0d742eb8c29168931664c289610ad2260249dc36906de24ea3cec0390f39313615a823898532abc2d28bf99e4201125a2c47308ae1692540c2a11af5186e30a861b0bca2a041b28ac2957f2afc81c4b3b80ce342a599ca5d06de2852596c3e10a3214d219dc3650c3241bc19d4b2780ae2c9a595ca830b222a02593c35d0bae14d42e385191f252c962778ec1006e049424a49f786ca27da58bc365066d293e0348bf8940f293c1b78a0696270da41b28a0294d329b453484a714e52c4635b8752821313b456f4107820e04242e949718bba25c20eac1d501052c360ea80d2960325b44bd84a713092be627484da83ff40e41b281fe95ef3e8c84d4af19d8a186a577c3ed1d190c6e036838106352b3e24384dc955f13b43084aad9dda3e52555c37701a52a8e2358a92938f0064014806b00e20f9c21049c1895e275a4dfc9bf096a12a44e049bf938e12bc4df4a93a1162b3c2578af4950b2a142578a92949705d427049e58bca2c9a4f1c0c50705276e23484711e0126ce1548382935b1d4c84d49878d62428a2f6c5ed0e7d25c62f385e91469130e7cf8616897f179c23d8eff0c290ca63a88616840711e48154197897e065c1018b3913ca161c1948b3b0986174416b8f1f022e390458086ad89de1252261c4bf032e080c59c89e50b0e0d5c35685631656130c58d46ad897e065c1018329167639045804203897e0ca40cb8203168e15162568b228407080c25f81970a8a161c78e45458a8a158c10184bf032e0d5c2568f111625151610184bf032e39048544203832e12fc19489ef0b0e0d5c10185d119023c445994203897e0ca40cb89ef0b0e080c1ab85631666130c59244bf8a8a12fc35689e70b160b8c8748a428d5b12fc2e887910406151425f82e30d5a160c4b889cb135a276c2f184791c3525c62c18a4921d228922a2c4bf0ba215143c8c4ef18b115162a284bf05c6080c2598971145243a44e645ab88f6245a2a2c9870d5a15142c184bf05c61e442d549878a8a12fc16b89d10b063bba356ca4b097d1516194850f0b0612fc1718545136627642f78a4b218a278a2a2c4bf0ba2080c16b820d09de0bb4356870b18520f1c80744bf897e261c4f3858b0a8a158c596835709862c7254dc1171e3d261e2a28563097e261c33c897c952b14747df44c388f6)) (q (ReplayFast.packedGroup 6 0x224425288649a1300bc00d83e29a07199c3e24cf7819613ea44cc3650f31214e3af83e5812602441f245fd812602441aa834c87cb0d4c1a6439f9a060e7c45180951a86226469f846b22aa214c1e58d3c873f17c42fe832b0be214ec0648093005a024411b855f0b9e0f9479a839e87cb032401682371a36006c68980931a4a0f947f2839287cb024c69281ed012234240478cf70192099c1f2874906623f1a681c7bb0f8a454c064802b005a08e468d832b027e1e3c68182f91a6a3c6c1c15155805e006c1f3842b1b8e222269fc0cb1a7d454e2fe80cb019200b42f985a1047e35266a4853f1a35344e10e8d12a247024c69280951a8635242bb88a320ea2272831d06320a5446e1aa911b04aa2b2288dc03702ee448a823c3dd208d039e14580e71ea1130e1b284c30c91046616f811905dd42c62de860d0126023c71d8289084d33d65d9815a8cb342c416243a38c16183467a80f1223602762da85bd0baa02741d191050cb108b60f4822ca2a317542ec88aca29f178c7ff8fc4a29b0cbc65c491b923626428a5c5af05d945262eb804f043a07d410c860d0096197c14446d58bb225ca1f7c6d507dd21ce0ee850890ab17542ec80d310aa21ca8a3c58f1f2944fe2ea913f130a12d4259896108d625f28a2c11d1155450e20e804a9e97167c7a551418b3e169289fc5d912dd0cf616d8245067944f684a913b9fe2169289cd09108692f762ec835d17b92cd600f8b34a2630b74177511f806a00b4013801f06ae2b22889c1f31821047e2ec860109ce184207cc0f90372047a888c60f0511342e68583b50089441e02d8492a0530dbc17083369f3f1a841604eb389de1262755c09305623d2a14fc29f045d3aa652c836f142139a622790289ccf0ac412f4e6188a60ffa42cc3cb10b11d867cf87609c1f37bc7338ea90a8e3aca6f7cdef1cc214f47344def8a8214fc7554d8d8a82151c6f74d7f9afe06240c28d8c9aff35fc0c58e0e9ba7374c6b149bf937e1f9a6f0cb571bbf00840414dd19ba2061c6ef4dd39bc2061c6e951039ac2355c6b1844f03d20eb42028f80a1fb0dbc6be47d98fb2034a87cc03f00ed43b633d86a2861f08f411c830f03f9438e07e8136a1bf0d6c0d850dd897a05ea86cd0d909c1434620c9068a18b0ec422583f0a18700ec03b4d9d89d6057c0ab8495064e367285ec01d217943061708338a17b00cc1f150b985220b1272bc04f1e1e0872723ce570a82391c2948e969caf38dc2948e56a16b07ec156823688b311641dd81f0a15303d4713c41d01051c4e29f8e270d1a1c4c2b64621984e0fc4007c00f002a220223ec3b5206107467e1862108fa074284ac2b50479423e279845109b537e606f8df900ed422e02e9101210f08cc10b43c38b9a137427083c32061373e6e78618917f180445f507b86b242d2125c05d0495413e0369123021600da7efc2931fbd38362f48e0d1e55412e2c48b46a093024c04782870f1140ae077806b0875408e04982ad01a50fbe22583b107dd2d9620c8b64872f0e5c3084fc189ce3f02791c5891e4d33f667e87508f573c8c82247a582ea0d5c1a5478b8f161eac25687a48f8304746b7478b8f161f02807cd6f1ffb1a9c7fdcec51e553efe00281368c3f187c03b4fab85c20d8c17d4fa3859e16927c9c3d70f99292e2748a4a808703640214acf89d22b3a662c4e71989109604684248c4f019431340b9837602e27c0c54711a235127b2c1b903a10b36780819684df0b34136c26d04de43f2166c7070c521b2c16990f907210b1e16682c701a53d5602d83e09e9703cc8134cdd99ba1922790c09f209d3b5e048809509c137b618585d2993b04f41904c018b86171408a4ac786ae024404980c917222b1a596c51907aa3c3a593cb2d0a712c66064904a93cb3e64022471f8bba27922a9c5530ba51ab61ad81dd1801123e23c848e85070d9476c41678bea157a066c79d0506059c1ae8ded019a32741098b19111a08540eac4ef164d06ce21c8044819b37b458c84ef05060d7438f816703aa3b5c01280cd0366049c7a4847f0d593b5e141835d163222341ea8f1d07ba2c920eac71f05060d7458c888d065e1e74141816706ba13bc1ea8f1d07ba00dc09281b503aa05b427785d71dae0a0a78ec51b042614d26f6cb1909de37b278ad08f04bd3c462cf825e96330a0c1ae81670bae2c6445681d90d553bfe80180449bdb43041414cbf8a3614d264ec28b051a14dc164851b04bd31660b88bb782420fe258cc4ed11592b0e145828d0592097a51cc12703b214240d584d509290a0e14187cd15860f547dd805d0a2e2c6410b81f314724402561c9e1050529a61b2908720710a0e2eb81670e3e2c645db8a69050631647808cbf124632745614a698e3e31642eb8bb71e0229a44f2911512ba0d947f74c9d88fe329c0cd84e098b3316477f8b19176e11a427e8c9c85072abc14185c9199d31665db8aa3137e161c8208b0509523162542ca85095212d45434ca18106055a141c5c9050612540ea814f02d92b0e6f68ac51586297455982450b2210ac6504ce185b63382780c60306ae2aba77fc127194d3bbe131838a9bdb252c16d8dec9da316348204e6f8b1a18a2721c24116bd38ee04880931df937b64a589a306ca3d926cbcd971c86099471d47f39cde1fcc71c424b812a092a5dbcbb71761) (ReplayFast.packedGroup 6 0x168c2eb85b90b6a176416483df08321564056823920be31a462f8c51054239a2056c5d70bb2007c05648998542449a43dc5d70c1a0b446329129011e3dca436c95f09662592433c46903c9217677c863b10a71e8c03b484f8f4601ea425c02500560b4416480d3108f17542ec846708d222b241cd13f105b175441686d50952265a416c5d50bb21294256897a905311840f8481988ce034a404c8090a7e150466f480998fe14f463b47e389522b523eec5d5065e2d9a3dfd14512bd1e8e3df87a30fba33542058ccc8fbb100c3cc47d19ee23d0c14547a38f461efc20187d120d22dba3e8c4170f7e100c2eb85d907be33523dfc41308222df43d187bb880a336a3dac5d522991ea601a80211c151e8e20182d11bc11e662eb85d907bd1e56566811d11d11e3e28388d2899b13347c54789864a1d860fb82188c2f0d941b489fa8af30da44f945719fee255a139c58d04e50b568228a62844303b410dc051010507fe08e8fe91e3d008e11087bb0046086c130801b005a1d82011c0230436088416a87bf0f761e243cc8fbb040e15e42ee879506ca07fc81c86a71d8a185c2b888188af303243be83830bf915ce41c88291f2620b21e0c58522310b566b9821b0442006c01682171f761eea110c7bf044210ac2c28511005a032429d823901960254017873f0e2a15e42c781f11c1d0a0e1b28808843f1064787421b85061e2410d87b505060f0400d8093005a083410f87990f7e15cc16a88850fba1e522b9c32705ab43a43c7421b8f6a024c3df80c101920a0c1c382d5005a006c10d878904420254047820d0856365a1e0c5830b161f8a141c85304c21ed4047801b012600b410e904905160aec1aa87bf0f2a160c141422184420f047db85730f511d7623584fa8ae7006c015812d09d2024404a84e10b9a008c2b98f0f011e02440d8835d004617dc3d78aa308d626fc3ae856b096a21723aec84f1492211a2b9c02f1eaa11ac3d7422184420f061e085731b8e1ebc0114573812a0244272850509bd0f061e0887b0fa2008a1e0c02310ce12bc235884a84431ea41108023011e02440d58dc70eba1e8c08e8899095221c2110c08f012206ac3ae8dc7044204743d142218f7e08846c48dc7004615cc3d187070e8a18a439986ed05a612a41e0886c913f047478f489d88563f6a429cd730f31208e1228095011e024c048809b1b4e35dc21581651045088604a808f012208844298e130316360a44cc8531b12032c064808f012215dc2b98dd70c520b4c17982071f761682429c095011e02441108dd4903713ac64f48199af21e52401c08f01262e323b0c2171f750f963b08c188047008c1f28dc71112228c2c2842b10ee3b4c75c47fd885616145eb84c0891300bc015848887cb008c1f288648047008c065802f0e6d1f660178efa8ebf023c015801b012204b40a781b08d670d94428461f86a638ea1f2c023005e11ac5ab439f8b8a173c2ac419d85b63372011c39f0f8a3cc40ce80c900461e541c1809301220d441bec5c51e31008e0ce83e50eba1e3c3cc80c906620b841b1837d0046081c30f86b31b15187e3cc81c30c5d008e064819d06620df46e487990f1e0d8c1f2875d0046032c06087d90c3e1acc6b681c30cce3c643dd85db0a7e130a1f2c6b307c9187e0318095011e021404980911ca238746cf8e5b1bee396471b81eb01ae00ec07e840f0762187a359c1170f1e1e6401180cb018203243ec82d905de1a9c76286b321363c342c7853f0aba1eea1f2c78f0f32008c06580c101921f64047802f003602440d581c305b22b1c2f4893b0f2a0e3426186cd0b1e1adc2ae8f0d0a7e1eea0cecf2f0ebe0324797809301220f940ce8fbc8fb7112c3ed47df85c638ea1cfc7df073d1df6049809105c60d3a3bdc2071af11b1e23581e4873f0e7c3bd80cb0192008c06087d91f1a15743fe85f10b1e1b1c40188a3104e1df4170858515351dee1cf8819019603243e28f191a0a16843bd9122903300b43e28f19196e17047a98e568fff36046e947fd8192024c04887fd1f791dee06480cb0b4200b411f8d490a82344a1cfc39f0fbe1dec3e247fd8b8a3f82363c55d012602441a886c720f91df640185e90192023c04883851b92209c42988450986070c0d58d6d0f091dee06580c900460304015801b012600b404887d91e323c6c09f85c50be217fc1c1835102a2054c3bd821d1ea61df4723893b0f1d1df6047809103561df440d90fd0ffd1dee047809103561ff43bd8d6d1031224e6aa85291ac11f2604a80910b861f24448c4e509c11f7e79887c48fbb091471c439f9a061eec3ee87df1a060e7c2a087c5019200b4797838104721e5444c8d188fbb1f7c681839f0192006c049802d01220b8c1a7821f0f76150444887dd1bb208e46884891873e150400d802d043e340c064802d04721e241068d108fbf340c1cf80c91a0a344c2a08893113e1ffc44e858311221f7c79e83828fbf17f487487de912303241c288909a2f0dbc7f74d138192032c2d080c9005a08fc04a8d1d0126344c690853d113934162e280c9005a08fc04980911f7a0d444488801113a208c2a0836f1a3122466e480c9005a08fc06580930b4222446828d130a821ffc1b7881a9a27345c2bb8d209a0b348c2bb8d3a91230324016823f012a34dc6828d1d1bde0be43ff486590ee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ec85488030ab208f418f8b831969029e03780a712764542080c1c30202057205fc02703860064425860b0bae18342ea85d9059e0cbc186830702722d340ab8b6b0ebe444c5ac81810bb2098413c88d116c206640f580bf16a106062d185b90b6a183416487d10d06156209cc0270b7216d430685a3027215643e8816b80960506235883882731a6401090a881f7175c2324027803209840138b5d18e205440a58bcb17e244fc32084a1172e450c63b40278202009a053c06d08d221ea013c027013b01ac07d4027804e00645a68b730372128409c865d0dbe168c3d183f31701009e01380190c1616d42de860d0baa17641678261013a0cbc19280a7169a2d243208b4b0ebe01c45c18b78814f16d42dc82d10b46114c20e855b010600841fd409d803216d42de82d1059e098419087dd17422fec3208bd3009a389a013c027011e0b2434140278b461e8c140827900320b3c04e80270b6a16e42af85d516b22d345b08b8116e62df40f481b90116113c2a388090e2625644d0888108d6072c511409d80d624ec025402785320a8464c4019813a037405382cf0baa0cbc0a08309060e0bd400c8279004e00fc42582610f4643e431a86370ca63ea433f816b177608b4150853b03d220ec1088c950a8214a464c8c8d19161184771416b8bb22fc40c0881d1796304c0cc88d0813b029c16785d5065e0504183809d05ea006413c8027007e30ec61b883b1f5218d44274141813a0b3c2ea80a7065e0bd400c8279004e00fc039884b0bb205ac0ca815711a206640a0801900e6175416780a7013a009c13c832f02d606540ab85d9109623440cc82f504c207ac15f80dd03450afe6228bed017e30320d1c01900e6175416780a7013a009c13c832f02d606540ab85d9109623440cc82f5007e068c5ff88fd184102fe05f881c8347009c0f5801900e602740ab85d9109623440cc803f04c2068c5f487490d26404442941a383760064039809d02ae176442588d10306009c01f8b690376009c16785d5014e0cbc17a803f09fe20b442e8138832b0bd40a2830d178a2f345ea8bcb01ba0a6c5dd416b813a01cc08b8157020301b407dc84710f5027616785d5014e0cbc00c8279011e009c42585b50b7a0b441648261029e052441c81d901f602741a78f97064a11a4882409d8c1617642dd817b211e1d6404e40fb8c1616ec5e68bbd01f62f040bd908f013a01c475a8bd881f707ac17a881d0caa196c7f18f7b0e922f54183883b179502fe32a8fe30e91029e2ec884b0032029c0808279004e0b241678261190a07ac5e9816b0306065460e80fb172232a43a480bf172905ae0538019011e0b4416482cf02d6219c5d9416b8bb2212c00c80a7020201cc0ad410183462342053cc4101ba009c00c8279190a07ac01f82d10576098403a86350c6e1a3c053867f04220e3c0c183a3022e066460e8749036e0afc1c586cb0d524114177810102d50e8e039815e871f306c65685291971050660b8bf51876037447e40198f46183401382070516212c2ec82d105920b3c130838f02820e8c096801900b60f9c39d8527087e10e46728451225110e62eb85d50bb214a47b7899d12ea11ac25984388a4f31240c38c2502fe334221cc5d70daa26442948527214d0f9e2eb85d50bb22ea45da85291ede25d44ce846b1c810e8e01f860b0c1a17540c181b10e762e3c06e80770c6a18ec329867b07462e940dd81cf174213fc197814505ea2e24416813887470d1c1c041418126053c0a083e707460764416884710a90e8e2ec812d00320e8a1f3c5b50b7a0c7c85a8bfb174232a463880d705f219421d1c8671dd50e3e3d1860d004e081c145806310960b3c130838f170a168c06b873b21862f940c1863507462f145d38bde8747060c0c38bc11e262f540dd82a318462f6c34e8bde871f1e8c3068027040e0a2c30582d1059e09841c783a3036a168c3d1860d004e081c14580930b7216d42ec82d105921a0c2ac87d107ce119c3ac912887cf16e42da85590bb220243ca8cf119b6151c63e43a38b46024c2dc85b50c1a0b240a486830ab21f441d188091812336c250913e8747175c2ec846b08ce271c1d1438f97421cec0c1818b0f7e1b1c620402787ce23a413b87a90bae176439e87a307ce23a413b87a9004e0e3c82d8bae871f168c5dc82770b722ed45cd85d71e2e16d416485770d062eac2ac853d1e86226c49d8808804f0f9c47482770f52009c42582d1059e09841c78439087e1cec0c18ba719a110e62ec873b03063f745ed81e508d61efa1c7c60b0bb216ec1c781830e750e3e8188439071e05e426e48e987ce009c167826117261e8c39d8183174e318a468c05302591efe2ec87be87cf0a04047802705a20b241f388e900e22342474c5a30b7216d42ac88e900de23466058c6287cf023c2eb85d900ae3d441ef83e708ce00a4586402785920b3c01380dd01ae30d48338b8e8e7b01741f340ad80b604b2013c5a30b7216d4013855b0ab201bc229887a804f1e8c2d182c9004e01bc7a1823918ce31a401a893b07fa317c29e8968804f02b43d185a305920b3c474906704ee1ea439e893b004e0064602473d87fa202466a87b519e231f464a8cdb05ea0eb4227873d0a8e2342404c80912d124ee233887a91d3175c2ec8c6718d2314462e853f13320f3c4bb40ad8f46) (ReplayFast.packedGroup 6 0x357c087810d00662e1c5c28ba30a76152c6b18677005600942ab80d301aa0a646ab810b1aa204dc22586218c4206dc34ac0f31aa518860ca86208cef10d46b244658f46358a12cc46510a61a547d384650cee042c6a883610532355c087810d00622e1c5c287d30a76152c6b1825910cf06fc09b80f700660cd41c7885d82de112c414c4bd221a35923e9c5a108c91a8e4148d628d2b11940858d51037e022409b82991aae019c33b82470056009422480d31ace1a8c079861d1aa642846ad4677804a00ac06a902688cb009401584650ca30354069855788aa359a12cc2591ab111966b582991aae119429f8d688a9f113c226865088cb042c6a881bf06c20a646ab8067021a04dc01882591ab207b419a8465049e15dc6b2838f0066112421a4465811204dc07b86951fc63e9c849816f089e113425e8d6305473c0c6b2425984be38a412c429988ca0a6214dc54f0aae174a14cc031046d04de14c828f006208dc14c81371ad60a8c3e9413790a60a641478025005600c4069885d04be356414d8d5f047219dc09b485d80560a3c0128299006600740188b87170a447442e82390aa715342a9485d890e13f46b34299851e009401580311aae0a4c14c8d5b1ab22174632825890bb355c15088559ad6214e2318d66828f0a846b58457028d213e12b8d52909717d4119855a88c3113c2268d631aca025434144398292354a18bc461055609e418b40098d1a3ea436f863507e2002403d433f81de11544238d630446354c0358d690046102c069884b1ab6038421c833f056a0ac46af8d571ab20e242a08393202e1a8485c44399ad203bc6b18d6b1ea61b1421c484b80d611540778d690046034c6b191050556355c6c6855d12d1211e5b180ef1bbd20ee7bd8da2839b0a840e648098c6a01f23fec0e101be354c1118cf28fbb0a5c16247d387ce357a1d1c65307451f4685a808b1ab11efe2d18d5a8f6b0bd411b47a991021b5637080071c211b26038802301a63bac14782b3055235646ab8d5b03da1b54115868d0d922dd42bb90cb1ac91e8e22f8d668f2b119c882475f85221d6607a8d5a8e9342d46ac473d88b6359a21ccd61075a10e239dc41d1bbe3b72389cd5511261c4a1fdc403082a0fec1d98d608dab008c2a0853f1ac6294c6b54231855a356404582a71ab6019414786e10cea03446b384fb09fe14146a9838903a500460e0806505f21b1c7eb900d202e004411846c780160034736469d851e0a9c1548d571abe07b417c82311f0e373233fc44d15010c560dc81bb1a9e0c546af46778cee03bc67946778aaa358c6b480d5007e103c03b863d01ea1a946ad865d8522098c16046519aca11646b14643868e404a09bcd5d1f6a3552009c013002a04dc7c3822a88db1b6c36e8ef91ef604dc008822a862f01ac07680d286270cc40c18178853f06ec14a86e0817b022c14d8fd680db01b405e8257829235720a3c2930532356c8978d5880db2e1c5c2814700da357c1898317053e358c2278257056e35aa14fc3bf0d3102f60af83091abe01b66a9806d017a030406280f501de356c0af8389064e0cac4ae8951095a12bc4aa846d129902f603682f5016611245c38b85028633cc0af830d06220c146ab80bd1ac62c541df853b16ae10646b08d69214a18d47d4829e817b02cc05e8449081a112c2278d651ad6025406982b11ab207b411486418cee01f21ddc3bb0d3118de6ae830d1aad14a61dc8ecc8a4f15046b444f59ab235546ad828704c6247212bc2571acd11961868d5c887314f46b08893080e3644630856c87e72b4c04143e7860e35721d8c6651ac50e8e40e8d50871f022c3e9434399d2354215cc22f0e9e3ea40018e1083df03bc0f784030d8907be0f780e11aa6088e0a98d5c83df35a4150844f0a8e08f435080ef00d60aec31082c506da357c0f78d671f0211541d88eeb0446359211ec547089e3f4c80b83f1002a3512111cd5b1ab20a641118cf301be39a42048c811ac1088e2288d5b1ab2163c111809500d603bc6b4823d0572034a11ecd6708a208f41088d53036e354426b9002867f01ac07782bf96e209e60118d6884af112c6b28095205508f62a0808b089e07ac0708455045b354c108c50509f507be011829303ce001c0f68d59055e096413082c10d42404403b8cf31ace0abc81541eb8526019c440882f1ed2079c0f68d5504c2356419f8ce704ae0d0c87341cd8a7e073444c41e1837e359c26b8d50839b000c00684f48397117c0388d690046167c069845f03c213ea0d1c07d19e5066687b8d4e832b35740c0c14b081a33ca0b5c44f19b235aa0a1c14b1ab904e62a383ad089e0fd204fc35d013e06d2080c101141e0dbc52b410186d20d944fe40fb9d520da41b289fe814f28341b78a54813b03740e64043953e0474470402788f61ff200cc019004e02745aa80a702922d3489f84a116e62de40388042814f006404e8b668087117c43d402780320b44167802705ea1f74021804d0286020c2ea832f17f616e42da85a3083a1ed465e8caf0ab207ba021c2cf0032009c17a87dd0baa0cbc0e1860b0c1a09845e980a7036a2e8402186431fa6168c7a987a30f6a32f465687bf083a32bc05fc3ad1b21029e167802705ea00640b587dc804f009c03781c3109616e42da85bd0bb20b2405f81010b46029c0ac804d025a)) (q (ReplayFast.packedGroup 6 0x35421d4111821a35440198031011602346ac8d6508ba097c0bb910c801f309c00783f4821b359c08a81eb022202940b08c01001a358c086844b1aca05ac2af410d82e6357c01581151ab6043401287fd03da034c0528d4f037a0224032813701ee424c7d2823d05ea0e14198816f097a093211ec0890222355c0528d4f037a04546ad87fd03d614ec09b874e82e704546ad81111aae02946a782f902e5045608a8d6b004a00ac15581ed01ea034a0f6c11510a907ae08a8d6b10a604546b58d5b021a00ac0128df501a505ce08687fd0222355c0b980a51a9e0094015844901a603bc0798cf31a52354a086c7fd022a35ac0888d57014a353c0de800d1ac604dc07b803301a20adc1588d5f1ab20be419a810d10ba05ca08ac1111aae02946a781bd001a358c09b8547089e04540f68d5b0ffa07ac17c829b1abd07b608a800d1ac604446ab8547014a353c1528d5909421a7208ac115001a358c22781111aae02946a781bd0112019409b90511ef607b46ad85211a8a1b5467941ed814a353c0888d5703d6357417c8d5f03da1db20f5c00d03d6358a0f6c00d1ac6113c0528d4f037a022409b80f705ea189c08ac02500561942088c031022204543fe88691ab504560b08111022a00c41238172822b00346b180a5004a00ac0188449089e35ac6b382b5047e034c1738115090e09320f5c44f02e702946a78089037a03dc09b862682230294006816102220ad42a68033003a00940158031170e2e146b3846309fa121c5998236822330041cf85590b9a0452006c25919e608f429d811105ea02946a78137006605cc6ab82f91abe357400680af037206f46b38d531aa2117c1cd8ce91ab207b41158fa90c6a0eea006c1731aae00ac0528d4f02220be46af8137047a14ec121829b001a1a0c6ad400d826e1ff4121823d0a760e3c6ac80a51a9e044417c8d5f05ea07ac0068089070e0d0a006c7fd03d60b140068fcb0d410a6e15482af1ab635643fe838e82e7090c08882f5014a353c03280310db242d411b8d5b1ab20acc3fe8d5f038205cc7a283630d4a42e2121c24319e6096601986988487090c059844900660eea121c449014a01cc0888d670302356c12180f302ad090e31e86a50c6a3ea40598449047a0444012802b01a6090c6ab85550566408c6b58d5f1ab21f741b18172848708f429d8111014a353c01282f90726357c7758d58830302946a780250056060211ec0330f4607c20c0cb8301ea357c88282f91aad04463d180331df6100c0888ef90c76107467981811ab61ff403e41cb883235a48528d60822302946a78033170e2e140e58d5f047a02ec0dc81bd1aa63544088811303e2152c07982991ad508f60528d4f01ee04d20e5c0a51a9e03dc0e08134830302946a780f703020aac15382a9054a35ac6ab8d5f1ab235a429f8da31ef6196c5f7418180561a0a0b9c08b014a353c09b80f7006207040b98d5b0302355c15381cb0c4e11846b585550471072e15380310f6906063d180a51a9e0be40f681731ab607040458065026e00cc0e586931fae093c2c98d6b062e3e146794173814a353c0e08137006606046a8823d1aae0be43d181cb0d860dcc60383871aa6359c5d381731dbd08f63d18b85170e06046a8811102260a6c38841cba02e29ec6d14181814a353c0e080f7030205bc25e82a301ee02946a781c1030205bc25e87a3047a355c17c8d67006607c429d867f1b4635ac34481cb213a301c6a9423d826e02946a781c100ca08f47a287010066090c6b587110a763c0c6b285770b35091e17a823a847b00cc224823d048715540f8423d9ad611341514181814a353c0e0808b00ca04dc3318fa7202206041234229980635a20c0c44900661a6477d8cf3080601f2086c663202e07b417c8228814b00cc11e8d6b014a1a8c12c823d1ad60aac6ad82b71abe1ff409b8d5d029633cc0c0814900fa090c6a940a584b208f46b582b51aae0ac46ac81ed0556356c3fe82b71abe03440858d51021e043409b8b87170a14ec2a58d6310ce0294115423d84b208f46ad82a5054e35646ab856d0d0a10e429d8392887315b412c823d1ab60a9c6ab80670216354433b8089026e153c84981431aba33cc06e84388e2300cc0f8456d8216354412c823d1ab60aa46af82a51ab20cd41538d5703da19dc068813701ee00cc7f18fa5049e05bc2bb8828847b0964068810f021a00cc5c38b85047a355c2b68d63053607c22b6c23d1aae1ff40a18cf3089e35740858d510cee022409b8031061a08ec29d81811fa908f611e8d668a431ff42a3882f03de35520e6c1cd1ad10eee03e84031df508f63fe813700660074018823d089e11342a78d631aca14ec5ab8b650776100c6b08cf31ad2300c389863d0d4a1c4416085210ad908f603387fd0cee09640858d51011204dc82886a51ef61f4c6af823d19e6088c3a38d52847b19dc033810b1aa2022409b8fd704b20344019887b1ac6065411e487b83e23bec29d8403224d1f4e06880c5055e35640f68d450532358a33bc25901a203140858d51026e009401580af017606dc0df8d671aa6357c5b88223056635ac6798d570532358c310c40d1cd10a663648d6884b309646b1802b004a155c069803308de2d5a12cc2591ad600ac012855701a6035414c8d570216354409b8547089e188212cc55704b2) (ReplayFast.packedGroup 6 0xa4c3fe806b19e600540398d5f1dd6356429d83930cca3ea431a81ca8053359c00480111aae0a4c3fe806b19e600540398d5f0026358c03882be802b00340144013801a005405d8013005301b409f40158022355c293806b19e6002414987fd007235a2009c0090022355c149806b19e61ff46a780130a7600546b58d6908ae00e46b38211001d00560358cf3001200446ab82930ffa1882009c0090022355c149806b19e61ff403180131ad6151c22787b90f51004e6a780090022355c149806b19e61ff46b48541081e3f7c3a58d651ace003c0098d590c820e4a009ceab005240c2008c0130012004414782b51ad60ab46ac82b31abe029420180d10ffa01ac67980af1012022c3fe806b19e6018c34786d30dc20a7c0df8d5306e2359c6a8850509f2093c77384bd002a1d0c6b240af851e0ad46b582ad1ab20acc6af80a500d633cc3fe844f089a358c6b28d67083235a46b08c030c6a18f43528747058a354c1c38505174e060c5cf8ee71aa102960358cf30ffa100c04580630aee35946408d61008201dc31a863d0d4a1d1c6ae8d530292353c0e086e1089e00968658d628023004c1568d59056a35ac00487fd00d633cc6b480111aaa236c32e85770d4235948088c8118063582008c009002635a40358cf3051e034403787fd001a07cc008824b1ac2300c31e86a5058209847ab8434802307cc004806b19e6004c1568d59056a35ac14780d1019201bc0068d650aee00446018d6100ba00dc1d98d63081e25aa009c06f1ace115413c80d28013356c6b480230012004c6ab80a508a6358c29e885480270024011853f0a8235ac6b182ab0349002600487b7001201c40378ea4801302bc6b5802300d633cc00980b11aae1574059912901a6356400483931f5218d403e806b004a33ca058c0230aae4412009c023021a355c05282a71e86355400980b10d06358a08ac1fd047102c60358cf3007e303c058410d815e35ac011806b19e60a84059912901a6356400483931f5218d40868d63089e00e2086c06b19e60fec03581a281670a840358cf30892004c2328039881e18aa009c06b19e600e400940af80460432035c0ef1ad204540598d6b004601ac0578d5b021b0aac42980d2815f355c0598d6b1ad2008c03590271ad202bc6b18541016635ac1118d5305620adc6ac8d5f021a0e4a08ac0b31ad635a4011806b056a03bc06980b310a9043680b86a10e8d02ce6b480b30a7614f46b180bd81de1cea059c0af1ea602f405991031aa902ce0578d63089e35a47a98d61080e0eb41f886dd1ef602cc05e8d57054208bc077802300d607bc6ad81431a9e0be46af82a9103102f605e87b9016602bc6b1844f1ad23d4c6b08407075a0fc436f80ef00d2008c1118d531ee2356414e810d062a435c3fe87951ab504367b88d591fe23f9c6ad82871aaa098c48f40bd815e358c2278d691ea6358420383ad07e23f4c034858f0046088c6a9806b001a1574086804f03e600dc28e8559063217d46a78f5d216a3d7c0dc8d5b1ab2357c3fe80bc821b163c057855d01663d4c077806b21f60434233902282230a5c7eb410d9ad23d4c44980b301de008c3ca84f481670cfc6b340b18e7a3592057cd67083a211a052c0f5220901ee3fe901100f901ce6a781c1033100e606e884e8027008c3fe8d5b00e600243418d631a9e12846a780230ffa356c03980090d06358c20780b3015e02c46b3861d00de355c2a0801308da0fc2004ccf30ffa356c05982ab054e0a946b58d571ab214fc1c980391ac6103c004403999e603746a982571a9e1ff46ad82a71aae0aa46af82f9055635ac29f82a51ab20e4c7d486350d123be40578135000a01ec012c403082a41a46b0401180de18f4352863500c6008c0699105056a0acc6ad8d6b1abe1ff4611836d0fb9003e6a98cf3001e00443df400f84f2003c155861c802302cc05d806f1aae1cb4694803905ea357c03e8a0b0c760e1c33d81d309fe0042007cd5319e6356c0078c3d0023112427d400f856a0adc6ab8d291abd0036019800d1ac604346a8800f0892112c0b78d66801f04346a880a51a9e04dc07b80250056359c0f58011001e35ac088846301a603cc0bf8d530ff2356a007c00d1ac605ac6ab85471ace004408a81eb014a353c09b80250056003c0dc8c0b1aa500460f5816b1aae00346b180a51a9e04dc0b9813b03da35ac2a380111abe0abc6ac83930d1a1b7c79281391aca10cc6b0413b81a207ac0b58d571ace00346b180a51a9e03dc05787fd1ab6060415582a5027635ac6ac865b0a8e20ea0f6c1eb02d6355c0528d4f026e03dc15b82b11abe35640e082f9189d05ce0f5816b1aae359c0868d51014a353c09b80f709ae3594046817303da35ac15b8d5f038241520f6c173021a35446b384d71aca12f40f5816b1aae00346b180a51a9e04dc2a38011085e357c2bb82af1ab105ce06881eb1ace02946a780f7015e1ff46ad818105560a9409d8d6b1ab21954895817283d700346b180a50942353a0b7c16f1ac905ae0b582a71ab61ff40528d4f0566357c0e0823082e704346a8800d1ac612f426b87411ac905be26b910c82d7359c08a800d1ac602946a780250056302c22a8d5301a606e40778cf30942359c0868d51001a358c0528d4f026e03dc7678a4f011a10246b28d6109ae10ca08ac0250056))) (q (q (ReplayFast.packedGroup 6 0xc4e259892a85330a6478e8764861b135466584cd09290bc622d8f4d0066443a172c5c50b9e156a162c6bb13de161c5a342bf85ce0fe215cc35d116d0ab63538ec5018509960b28264855703ac36242a9865e0562150c36305c2178c35a86cb05f60bf41c6838b1eca038414982a0854b1af435b81bd05f50a8e114813685433f3c32d429f99fa306214ec08f050d0a6614c8f0e825b00cc010812c853743944ab429998da085429c42979e3a1cba059c16501650a3e3098365051d0a5678580ac851f0dbc46242799d5e41bc670426586c6430212ccc650b49095e0e484c2849f183c1e18536833b04740ce424d91aa0474535424b8f563aba123c1850c9106760e4819c837b430419b81bd1f0e0e4a121c17909c108fe1b7903a847b0dbc7954231824604a401b416f89ce05ba117c0f3066507f60f18d9c806300c40fe422d86b63c82039c5b900e508ae07683f281af035c86141ad859e06b20f5c02f03d5033e0798601019e0ccc0118edf19d908a60748c1a84473e5430d42118b122bea0fec01d1af507e62768a3883df162c80241ed81be303a0f5c01b158d06a61ac81a883c313a43f841d38ad642fa0e6c219043a07d488841cb81ca306a0e0c05903f106f60de90e28377036c7ec40738b82173c2e38072834b02ec14641a38b4a3d74868855c83330b3c05d81a8832b17c483a8f8d1f760ad47fc418983920f920c0cf31027d00a61ad8cd7005105fe0b285ec82e713b4439416f998a3204635416b8ace14342c48ef510b1051e2758a9882871764669402586b2009209dcf5302ad04e604d8ecb04e904de146828706aa399a088c6451fb904362f1905c81eb1ca4302870b0d62452c296406d80d201b206ac00b0ab5030e1b2903a817f0b2c00340bb8432426410e40b98b9e0b9c172872e81673cdc3a886bd0df228b419c40b1812e09943f940af877e3bea052cf6d014a0f244b340a5879e3db204fc08d0fb5027643f8ba3069101f61ac811e80f704140bd407580a626ba039c3bf07f901c64fb8a0880df11746ee406d817e113c316406b8b063d3a031c35d035d01067448e79066a38aa01fcd27069100160028db11b32098c6d5403986a60e9a014c35b1911009616783a4802b1614215843110c1004e037802880230b6c2c1820d067a0914802818905e1003e1eb8cc9092d003623d880e8017173c2e0831c80130384088400786b60ea2002c0051ce2099c722400584d2099471e4003800a0bd40058d57000600243af8748800b002c6ab80111a9e01ac67980050006002406a800d0026356c1488295000e35646af8d631ad207ec207807d001e0e8c31a400f868e3c4c6738f4909d2027a005c0090006030c0a3400780060a546af82911ab20a5c6b582931aae0f9c3484003801203cc00180071aca002c01240078022353c035844d000d002e0088d4f001201ac22780f3000f35ac0078d66800b03cc004400380da002c0018d57000e00446a7800901aa01ac67980631ece001401f86271aaa0bd401c4007811602246ac86431aa1000e00480d50026356c00a83870cb2002406a806b19e601d40368003000d005600580111a9e002400a8041000d01b600480111a9e01060dc8694800f004c6ad80111a9e002406a80c700d633cc03186e11fae3d9c59d8635202e001c03e822b08060fb429d83ff1ac500560088d4f001203540358cf30116022405a8d591aa21e7c7c2400b801203540358cf30022353c6af81c10016427c6ab400b801601ac6798015007e355401cc1f30012031411b40158022353c6af81c100d633cc031800901aa3d9c00580111a9e357c00a8d5705f21e3200ac7d1001700446a78d5f0382002406a80c300d633cc00682f5002a355c01c808b011a002c6ac8d6503f601046b0824b1aaa04d47c190ae808300243ac8039001600446a781c105ea00446a78fb900d633cc31a822880730bd40088d4f0382002406a806b19e6018c3708fd70cea3f0c0088d4f0382002406a806b19e6018c00680f301ea354c6ad881d071202e46a88313013900a60f98528802b00446a78d5f0382002406a806b213e33ca008c00d027e18dc0088d630a4e004c6ad829300d633cc0088d63001a04fc036800901aa0654315401381ea0022008c00d027e01b417a800901aa031c0358cf3170e2e1407980f51aa6057c6ad830d06120c441828d571abe2c5414981bb0a760ae2004c0150026358c03880090022355c149806b19e61ff40318453005235a401180d30562356404580391fae0e3c808853b18063b946b040398052004c6b1807108a635a401180d3056e0102014c0390026358c03d80291aca35ac0098d6308a601c403980411dd635642bb80111aae005400482931ae901ce0148d65011a01cc0098d63007201ee29d8e6080e7005400480111aae0a4c0358cf30ffa018c3d440419abe114c0dd822d1acd00e66b580131ac6114c00a80090022355c0358cf30ffa100c03d81cd1ad21a8436487dd06da357a014c0110026358c0048d6b0052357c00a8d5700d633cc3fe8039080607340f08f028073004c1d840298026358c2298299002b004c6b18071001200446ab829300d633cc3fe8449002a01cc6af8eeb1ab200a401c8d6b1dca358402080750c6a35a47d4853f072500e60098d6300e200a46b5844d1aca112400480111aae) (ReplayFast.packedGroup 6 0x2cb4880831b0466155c01b854d04623e3c1fc467589d6176409381d903f20fc41ab8c5b196206d2331c58513d519761e886128a531394308405f8cba196402f8528875b115c23783ac8cbb017c23581d28cb714a432cc97f095a2642294ca23095a14a22b2cfc108b618ea294c5651301074e0e9852903a6259a0aec15902ba195602690aa8c7711fc273856f8486041427042cb80460b2c8a080d283330d640cc44c3895e25fa1f1c5d90c0211fc2e943b188d6119c27d432982ae0c240af40d589860ca202fc05f00460f8c06a859f06710b960e488ae81ab008c7a0833880bf0f8c02f859f0761017e1f1805f0bea008c19c82350ab6157417280d50b9a0c940a28419092d155e2ec854d0c6903562fa80d480bf0f8c23383e30eba017a1d8c0230673119c170405f87c6119c02f823500460b8623780d284eb15bc18e40a9867225bc256897280bf0f8c02f836108d60ce42918fec80bf0f8c23782e10046017c054855c80bf0f8c23782e10046017c17280a98b3e034a02fc3e30bea432c20c841d08de0b842358023063a0c9409e814501a6167c2ad85cd0c76008c19c89790a46169415d855f04320ec402f809701522be430287450d361b9c13a8443123610ac4f8437b86f6034a242c485090e10d40bc84de8a4f152c39f43e387c60b5428ec961095a25921f1c38907c614742cf85570a4d14762fa855916ae12041d98cce87c713ac2e6851d099a0f8c667452789d6008c284862b0a4d0cd614283350511155e011855687130e2431ec9610952257a293c5f50a4e08d4011847108d2034a293c55d0ab614745ab45238b0a25e2266d1070929130e6198706871315ac25a89748383070424c42e18b3a0fdc2ae42d5896e15ac86940af88a602ba09cc58d027100e61ba803885430b9c64e424b864e00a20dec23302cd05ce092838881f3186c31040b392520a8416a80f9049605cc1b780b309862b7207cc2d501f206f449482a1127a0b840b9c1730987196c65386a721a905ce4b1858902e50b861b786590caa2b744ee8ad485ab03e445542a58ea23caa13cc5890c0906f607c8579037a09e4261824b1d6e178c26682a507ca0724059861915b61d4465386a9022e0b52152c2e10bc62394256874d0c3238342b28751054a1d4a266c8e703122b8a261c2790bc615e4261852311b202cc30c8a890ea2133435490d48a470b842f185230e9a18642b287510ea61af435b902905f63fb480f85830e4d148e27588e707ca070c284830d01662b7423f90d88987130c53242798af209e450e44c38b123fba217c4eb0a1106f62bc81bc81f303e41ad84c3024e10ba261c86d03f20a86494893d06de06f60de82798b123fb20dec7e3159503e62bc865d01f209e415081bd05c2178c31e879108ea148c3a642a183f203e213cc0f903f2092e2618a6281f303e443641bd951612b454340f98a4e15e432e8279150a13fc1708183037a38347d783e5049640fc070820f01f106f617085e309521d3430c8e0d0aca1d443a986bd0d6e06f47d54279951a0a841258279207e3ebc08b816104d6018c4e142a185c221443028d790e0e3c7c36886c106c60a82293c52714bd197632e81f9142e12a450c465d943612b450c465b86de3fea32cc4e708fe051c18690d88a47373c291903e82e7059479f402983ba205401481728cab42ec56e45798af228142bc836f149919467ad825c8c874214192464197ba065a2a5c5890a95135616d8d0c8893399c144442f89de329c24a849b090612047a4842f07c507e627781f90f22049c0ec83f10a12015c26a84488c7b2b8c2568ad48863178482e438988620e221d6c43107590d0e2188342867f10c419f437188620dc20e0c431038109662188258846310c4118429988620a6218ac43106290a5e2188296845f10c41174029886200a205cc431017118ee2188a94817f10c405f46378862446a31ac431166518b62188c6c83ab10c40ea462b88623d2a313c4311d5518862188ac8858f10c4163461d88622c3230dc4311555184e2188b248b9710c44ed431b88620c6a2cdc431223915de21887648adb10c4775455f886231922abc431187915562188b708a9f10c430e42cb88620b2a069c43101a500de21880368a9b10c4760454b8b0a2b9a296c58b041a0c5a294c56512d1149e2548a608a43174452544f5992e136a26bcad1079e2ba2266cca71509130e2568a6088db162431444658b0a385a230c4e71949117678c85c31fa1113e1ab8d00889b3a8c72f85411d390d8e1b18eef1d7911260d786d7035510ee1ae82848873161482e437386e637fa218c78b08d61e72217c05b14751026103871887ff11fc34343fb92da26742b389a087eb177c2f18934873f173c2e285cb0ba2157c56c839e87e7163c57b43f189de126a1f3c0eb0436126a1dfc5c118e90eee28d81f30a690ec64e889d30952272a1d6c09101a50e9e1318d92874b021c0468d8287471624428439386aa0d2219ec1f3067a0e3e62688690b490e26760849886e7128474c43718462125a1a1c6010ba60cfe243833e80c707642768062867f121401b433d9ea607cc027821d0a2e395a19cc4a9096625f219bcfdd015a14da19ac05504390cce1f687fe863316246294317823a2cda01fc03f06a1037e3458f770639000614980df000237e218ac31b1bd9)) (q (ReplayFast.packedGroup 6 0x2d605a86c6886b448482743138bfa18da165d1210c4107ee31d8435199615920f3c00120b906ee04381ba838318a482e87090b4e17842f1852b146105fe120834e81f3049c06dcf5303f902ee23d817e81670c4c2d98a2480b3078c0af40018166070434180b308d6000432d401187ae14e2000c011038200041ae84ef1e7617243c84001859602cc23781c100223e4c0008359059e3e8c309801f1ea20662000c0b308ce0044011855f00be0b2c008837f038202cc7c980f90bee0cbc237853b04c2100c73f81fb14ee36cc06d80010c1e09ec739829100b208740f381f31582394a02cc3d900b2126a000ca771cfe098426180bb216a013c00041fb80be0b2c008837f038202cc07c85f7065e39fc237853b04c2100c342860f0b4a1a1c36b8137050e36cc0f381fb01b6394c1498ac08d0f007c1ec813700ea126a342ce7f04c2130c14690b501c600060008e52859702cc233846f08d6070430182cb0c82004405984670382017c2fb8023065e157c1aa846708de3e4c01184c304a60954342821d009e016467a4685804611bc233828d00ea038c67a467f8b0a266a33bc0590355196615b83848c27399c19a4001800234aa2d9c4a9145d16ae2c28b388ad30d6434281ac8a5f0d54019801d0c42094c06944df8ac21d421f9c5fb09bd0e7e2de839e85df39044f64011816611ac05480110166196c63a83d7001e146c392853885ab29042598a268537161445a41119ea614e2008c0b308d602cc0e080111f2604440cb8c3301f23fb2088c1c10022065c02f802302220d6c277910b024e075c5f381b4838302cc23580a88223031406381db070a02fa07cc05f198d02ae1a980f8802302cc0088f930f9a3eec05582070222017c0e0829b05aa44dc59f42d591761f042548ef30b0a275a14dc9a7095226a20e0c05f03823f1435882d305360fcc45a85870c510a6e89b86048383229c1f9892a802330cc00881c10bc6229448e89210c521cfc16c850f05a60bbc44f85b3022e245465385ab1231070602f890e8023017c00885f7065e02cc5fe81c10432017c4538933041a026c6c94011802202cc0e0c46b21de1962008c1c10c0a1b0434d86290e120b4c02f82d500220a6a28ecefd082305841e04011914e24cc106850f002222f4176852f05e6249412082d7078e045c1a98efd092e331434342d580be2924499429b80be24aa0e0c05f126d068e39f87510e2a338a059c0b303820a6c0d1896b0b0a1474275862921b60b4c2e688b91f8902ce05985f70c26070401182d5082213ac361829a882302cc33b42d5816610442b441c185aa0702309c0cd03a507060598b05038222ac0d1896b05b2161444f44c38d0a0a1216ac5f7019a0a6e05981d2838302cc25a8b048347017c49440b38166068c14d84ef216e130a059c2d500be068c14d84ef0986008c0598f1d03822cb4309429b89860a6c28b81a31e3a008c823854d165a19fc16a851c81cb039414445278e222d1214dc05f03460b54261871301660d5430181430a4e152c14d45278bc60b54261805f034602cc1aa860302863e8c2c7859d11a6149c83d8ec520ed1c4e05983550c06050c50e8a1f118e286c2c1873f1d8a1c4c8358a048e27451c7d146dd8c76329a261c5f70986033416a87011f76081c3e683c700be2cfc36e47018b1a16144e246dd934a1dac46346d58dba1cfa14dc29b06d2259442488aa89870b5436a896721de244a16ac1a300460b5438084eb09861b0e78e8b2d03821b0a2b5c40b1a69130e2b584c28e2303a41444701895e12dc4be42d585aa1f341e385f7019a12bc48b876b115d1b86322817a85ab068c370867505a91b862b58411123a1dac45843f38136047400141a383460e26380895e83470e243708fbb040e1f3402f84b50952068c54283f314311b8637083890f9a17dc06685d700be0d641678fa31ea616742cf822905123c5462d878f1e160a54385c13f02ad1c06257896e8dcf139412146e193c20e2236ecec518311b5602f89290ad624ca119c51700462cb4787910104660fe22abcf710aad0c7e087831e80ab015402c81b48da7145c7c683b322011b262c6858513750fe61ea83f88d1b3d4c0af463d94d224fa2abc239054e0a121fcc51707ba155a02fc3f908d60fe402f80230c7a13ac59681c10d1a3c74361c54d0cff08c47e841c1803a0f740e0867e8d1b0fe42fb805f019a18f4275868d0d860f1c29c864503811b0e2b488ab0ed6244a0e0cb2d0bae008c78785cd0b8e17040e0468d965a17d43e68fbb0a2e422a31ec3f90d1a18f2151cf1d054614e2346c05f00461f3428b869d0d1a0ecc7e6859d08e2034a2b4c569123e1dac459463d8c7a15a425789808d77008c2bb862d1e1d1a962d282c906710fe61fc805f01521a0e1eb86828d4708a414446a18b0a2bf2090c12119051a762fa859f046a156a20dc41b067a3e3234ac7cd08323f32349c15105ed1a46083815a8d1f44b425991368d1b3c3c5bf853487f30fe428e8677896e19da344d0310bf51a1653b82888d072cb40118f0f0b9a146c1b843218b9e0c8233fc0230a7214d41ee862c83ef173c0fb43218b820c820fbc1f70a690aae0ad82ab02b10eee7d1822f00490c8619083bb063d19ee28d82308cef15a44c943bb87762fe21fcc5f700be03343e68fbb00ba145c2fa8023115a) (ReplayFast.packedGroup 6 0xa342388c1a825304a40e5c001049d04a62358128824b1c0482e40059f76001201cc35b064e1b8a002c03900220012005c5cd024a3aca002c00501660c9c01c824b0a6a14e465f838f0b820a843d78576800b3eec01c80110166002c01c800507320e540fd83750a6a14e465f838f039607f42e685c10a320f6c1508bf709e23bdc27d85fc800b02cc005803906f2001419c424f8d1e4102005cfbb01660c9c29a8cbf071e002a0fdc46b007101661938024807317dc0668059059e00e20adc6dd194e33141da81fa8073056c0948039016504a6388812a80b317dc06680b300b23eec094405981660164127815b8256056c896424f864e0c8202cc0b30bee0164456835b035501662fb88ad0bee02cc1fa83270356078c307850902ba11545fb813d09fa0f0c19b824f1ea601621fac353035622b216ac5f7019900e619381e3028e00e422a8c1f05a906b6448847d09b904a60d6832706b20a1401281290a5e0b0a0d6c359051a06b42e082290a6d0c86275877503c6051c1a9845505aa13f423e8cc485ab051c36e904c83970c8429a41ad910a09541a9837505c6155c7fa8325029241ea0d5c3270ee904a61ac828d03960eaa059c0b3025206ac7dd83f5035904a605981290bee1352094cfbb0252000434782d4825302cc094835b0355135600880cc87eb3e8c0f3c45710fd04a62eb9073155d02ce09581290a4612a425a812903ce286423580b283cf079c00085e305b2343408e829a8253004400081291f760fd42fc8733096e431c4b541298252000449885e30bf21ccc863899482530044275810d02520d640fed0731f6104a6275847103fa086c0418129093507f608685d709d61fdc21381fd0252048c3168537078e051c22a8c1f022e1b7400085dd09aa25244a08015128513f627e850881cf01c42bc83ed01f503160738b99018a097a321c6431c511c4638084b5226d1c2627284dc800b024c00246e98c5a0d0a002c023011e0012363c42b14f1001600290488a5714ac69c46c383ca055a34dc58520950b5616a905c8d1b031416482af09851a1e4e789d9094a27a2342c09b13b11a0e0548997130a12944bd465b8576405226bc3c909ad185e4518785104e1f9c41188888bbf35fc6e8800285ab177c2f182d4814f185c053464187060d2231dc4a711e50cce147857900e20ccc07d463781a20e0a207cea31d3a103c69d46238a7e14f472c43c58b8617041e246218c023e42038c07106de27dc52840e781ce0a121e4c3cb07922c2a309ca0706ca0da44fa45fda0b6138a294c6010a5117263d788648b4f180477f4545985e248a299c1b7037214cc6438622887b30b467d843c8a5f146c29b452b9a0e0be468f43bb9c0635cc1dd4525932612c44bb446d9d0e37ec17c8e54807b09dc783403b807a00ec001443d985a35021c2cf7d1a610d9e068838486c718042748fb0838311fc29783b509c104360e0812b021a04bc50981ab119a000482987330d521af439c86d1048e280430186e906c620042fb858d13620d540a1832f1452047442684b5087a14ac50f424799c2091c8224363825e043452382658b1204aa0d5c12f021a28cc0e085f7095206ac51441c1825e043451984ad148505ce1e38446825f1614095c0012081043608680010bc60b64686812b025e22d408e8978825f0b6400085e31a1a045c0b98367025d04ae086812b0bc600040e085f90e661ce435486bd0da20d8c09781730bae3c020e0c10d0256000476889ba82e70434095812f0bc600042fc82d91a1a045c39986a91f8a081c0f3858d13ce12cc4e6854502b712dc380412f825630cc0f3412b8bc600042fc87330d52043409785c9021a04ac45a412f82e6178c09780010bf21ccc354810d1ade045c8a782d9025617dc2ec84eb194e3f4424d8475078e056c2f180010bf21ccc35e873508da07043958c5b0a4a29f41328b30838300040e0446d88da241a0b9c001021a178c2fc87330d5205cc2d385c98f8225e22d9c04b0519169e086812b02e6240425988f082e705cc2f180010bf21ccc354810d1ade045c8a782070a8a152e56b89948a8b0f5c29b85cd092d05ce08681e70b12151459c412f82e604bc095810d11be178c00085f705b2343408b811d02b62a720b9c10d156e12b4553412f821a2af42c481e68257178c00085f90e6605cc08686a921aa018c0b0812f06ba17dc0f38483028611ac09584b50a95079e2f181e682e705cc08684b3211105ce2f185a7000217e43988ec5021a16cc0b990eb15e905ce1ae85f7111a05ca2d9c5a7021a178c00085f90e623b14820858921d62c8a2d3c10d154e169c23586751525169e08684ad156d1596049808f0515120e23580cc87cf0a6406643678bee056e40d832f02b506ae09381aa85fb049c1aa8e3b0aca08c2099c36702660bf20adc4eb0936056c1f3868c82b73f440ad8483027d1596174825500f63bf2086c0010b0a04320d5c4ed03b20aa467781af03561b5c00e813e8a5f11fc70d8fc086c73f144908363129104ae2c48b08824b04ac092862c82e713bc066801105320f5c78e821502e514ae14c8e9300661a221dec3fd077a124a1fdc02b0a5d074e3018640816f074c1fd40b5816e02d21d2c51f109500c6019803083a302241d2414d8c120a340a6828a81ff03fc0e8409f80d2027a058c2bb0161)))) (q (q (q (ReplayFast.packedGroup 6 0x23ec00a88fe807f141401f846b0a0e1a840b780cf008205242c7822f056e03342eb8609072e0d8403d80a3007e078c62d838083c7008c76380230fce1e1445183371111052628385d70d42033c3048041072e01ec23885a504fe3bc2067c5d71dd21d6406789e50b490106141814903c60764307846b02de1a8401f807b0bae0a5c13f8c5b04f616945f5858f056a010401181f28083010474986c715050ad602f8e94852f07d414b428383c60764307846b02de01ec14185a5007a09fc14bc6e10db90a0e01f860f08d605bc0f1858f021a1f140f9c62b052d0526307846b02de0d7c0a483a100f6054c307846b0d4201142eb82b50a2e1f34369805d21a207cc2ac82170c560c3c62d80230912122c1418d4b081a3ab2141c53b12c215cc1418372856b0d7c0a483a100f600fc15a8f4304fe1e2419742b588d60e84234803f0b4a163c2d082b5065e053c0a48d711fa20e221afc14f074201ec307846b0d4200fc2e185c109b63f44787835f00ba16941f0858f005e18ac1c4c389052d00fe03d85d7090a3c3c23584690a0a141c35090d10cce17fc78c81530b8616fc2f9847d09b633e41af85a510fe2e8c01f814918b6331c1b9856b12c100fe2e2803e86bf171401e827f178600fe32281d9007e0d7a242c5c11e3101ee65b807a87e717947d6407b8a0e1414235807b02df05bc35084f480f707641f9846b00f605ec00e8b2687e700147dd81d90eba141c282846907e61214384475d9346078c4d085110b221d742c885110bca16143318f47188e0d841b28a3f048240b453c475d958a2acc0138aa88eb3175c29484690a0e1ce23a7c74f0ffd15ae2b58417081a3a6a2b5c56b1a7113f62f284fc8e9f26844c283ed12d91d367418e651c0a38d474d8d291a8d1496292896883eb07d4477474b921e08344994749886e315a290cea7123607242b841ed8a423bf201dc03b03d912662e6853109311d1e3e68fbb032a01745a74431800210c23a1cdeb1c66062c6dd42c3868e0b0a1f7c40d09420fbc06b474197c62f8430846e98426085437445338a6618e232dc1c90da219cc1c8865b20e1126e275849a8e7b18143608d79040e3b645af82bb048210ea39dc46317451ce677f86108e6b3e8c22b8ba28017002c0664199988e16bc78f405583ba13b41ad81a900aa0662398c36912511cbe467811d1455115622a80d283b712f427b40bf817e076c06945a780aa085a21bcebb133908de0008ec680f3008401780350b4e08dc21b804500f23d8c2d2855505ed08de36c908d046d169e3018083018e3d842d3472d8c0a36bc82e42fb8bd20bec5888f2a8e4f145c2f891011ff2034415a8efb20e91c9610381fc8e331c4c01243f98bea175c30183f905c62f1a344c6d10d621b041234313842a0c4a2bec57d0d1105960b290088e270cbc0ef907a8e23085410980368dc7166c1a846dd86be1d841a846a1a122416a34fc95d06ca252a2a9d07b06b20392187c2b5061e154c181839e8d1f017402b8ac284b7065c12d467f87fa10f233dc1750c4216f41a741ff879e07fa32ec37f008917f61a28eda815f02bc21e45e39d86125a2efc1790aa2138a2bccfff05e514be231881e851331bc83f8288852f26844d185110a5d04862fa87cd1f76145c20d8121052d15362a683ff199d002e1eb800b1e1d15a62ef84050ffd155e7b88bf906910e761ac839d01c9153628d82130a6d0ffe2e690470a99039607284c2863f0c7c2e9407b87fe01ec7e8452f930a263c01389a28a4731d40078b2d0cf513f62c885870c650f562fa87cd1f761b4c02e9086818b11fc66284cd07aa0c6c062407380e63d6478744b1896240da26ac42b1c9d12d608e897a8967273c08e88c089071294258896086430f3c1904389871212a425a8960853b024c14e41d58cba075223ec5bf20ad101e01a905887eb08640fe43bf9d36151c72e43b583c641ea1ccc03302f50e564ee818507c90de653e83638e661ce435486bd0da2091a029c05315850cde04d842b1b850c861e58acc8383139c0e042d5877e3c62119cf9304650a862f38d1681ff019407f406d880e01b2127c2cf0ad109360da81051e9107f600090410b12001433f904080b30dd402c41cb8d3e2212003c1d7000d02ce1ad8620801b0d741b140059f76003412781cb10060a6465f8535000a02cc0fe85c10b9e0d742ab813d064a41fc12641fd8a6a173c2e6880318b20a620e5c24f002207f40e5424f85aa0032126c2c3050907f600681fb8bee120a094c5850a9503162eb85d30cf61252029c05301890036094800d002200042ee84390a9504a6002800120a61ccc3988ec50e721b4435e86a9001a00442eb904109d616342c281fb18b604a42578a671d5e2a3a094c129049907ee4e08700825323e412382a0801b1774000800d0bf21ccc82081fb025212b458141fb896612a42c28b1c8253431c57a400d8bba04a400280b30002175c2fc87311d8a07ec006904103fa3abc2358a84801b17742fc82e306aa14a4006904083f712a42ee8001000a17e43988ec50e6607ec12790411d5e0a862c28a70849f093438341fb895214e4094835503f60aec65f85570bae14a405982e30bba001400085f920821ce4368824d07160d846598642849b1614553424b8b0a09320fec58514d50036350800d15e62bb43318af483f7) (ReplayFast.packedGroup 6 0x56e22f8736828f17ac2f7893482530ff47ac8e08809f0a3402781cc819f15541d440a98152033c09481470152033c09485d909d61fda0a3c0f9028e056c826412980024104054802702520e5405480cf0cea009c094810d09d617642c18587154a275447b8c5b02760d8c5374129886212bc2f080010bf2161406780a9025220fc54786c9046643ca094c0a9019e13ac2ec8589004e19d44838c3318b60de2067c389019e162421840cf871212a409480cf16110e261cb8129804e02a6054800f8002003c08b8129025e0e8439283888743045c0008cff10e216242918b22871317842bc4129801e045c000854b19fe160c1c48005040e418a007c725001e0f0c00083a10e59003e0008005040e1cb40078128878712dc2568961001e12b41cbc00103fa081c1cb872c874316242d543978b0a0e562c48b228713259c25b90d312cd05ce2778f27038606d41f8809702e50b9e173893086df1ac48a541859efe0614822435f8c060fa42fd84e911b90d061ae8ebe83db05d40f643379db235e430282bb040e1b047218284865b0654188c02704850c3e106858b1af10b9e49381c9114d08ce1eb854c83d30b9c5db41d988b617ea0dec51f037905762db8f8f0c12181c81985a705021aaa099c5f5046503e627680f921e100a61968028826309a4135819282070cdc1878ab102060e244b24103866e0764098893d066e0c3c798892906de04cc081835b06ba2534489903f041a0c42081cf3109da06c40258109020640842004133925204c449e830f02c233bc817815d0d820cb43ab8c19129904c619b830f0c060d5c084896106820d7c81d87530d6e1d4437c86a912520b642f383370f360e544a6903f1f5e0f946b781330c9e3c3402380e10386045c098829303d2398c4b1847b084a13021cac965066e0c3c51e83898906257a1afc33706ae0c3c1b08731135625321a0cf31061d06ce1bf860100f206ca19bc337129a22ac1878f3112521cc41a0895f1ffa1f021a0c337129a0c3c79887311252403c1878f3112520cdc4a687311156045c6538963072a258219bcf1b061d0c460138966861f25b40fe820712d60004182c5850e590ad62c78fa2852f177402f8438852b078c14a41958f9a3eec0ca83b30e4d0a564a28f190b82176c2f88535040e0ad414b829514190a5e14b8994856b290459e82978b0a2cfa14aca4305071644534427b94820da455a42778726079e13b81e70b49096604e8e3b04b107ee167846f03f5093e00e8457059e0d6483d83fb179e1122121cfa308ae234c39a907a83c70eec0f1832d132d078e6b981e31f46163c315907b06c208da0f1c2cf03c607ee39a80071f46115c6b9824f03e70ac406941e3877617dc39a8712835b1444232419b864e0eea0b7c5851be104ee02f905282230d641678526818b1a1447d405da16a3d7c142403f8d121812013c46b004e049435084e502de175c01f803300422cb41218b2718b63d5a01fc02709ca049435080c5112233bc0b7803f0bae11c4088805d18b6078a02ec03f004e1a84272812509b60314238811109e63bec4488cef02c205bc02e81ad033610f47aa813a833725843808f39024a175c0cd83c71e1e170478c896c8337179c0cd41118d8a04420cdc19b0fee078e2b781568337066c15d85a50b1e18ca0d6c16f004e13940928ed70d42031444881610bae14a4300803f02b6125466784cd06a60d040bb8117078e3d4c31681030a6a174c19782070bb6199c0d685a50b1e137c30a41ad857606b44888c2f115106b67d7890f035a078c6cd90c70ea1078e61788ca835b30bc466419b833626e47d789a48337066c7d78c2f118d066e61788d88303273c259906c818b009c272812502de175c01f80c518b611c435086e70ade00740418c82818b009c092816f00ba1a844488161018a17042f9853502923c3c1e38181022e329c4e441818a8a22da062c02709ca049476b8601018a3c6402e8b0082df175c01385290062003401f846b08d211c40668c1f024a22440c0819b196e1b140ab415f9d3e380469c8db907de3a6a092c47f192d01760fd8005004e13942eb852900ba3c3c1e1815f0a321f3400085dd08d611c4362867f0249057e787851b0b82173c3e685d706b2316c13f838f021a2fdc2d286b906490176002805d02be175c01384e508d63c2c8998c97035a05e462d821682bf009c23f8ccf004e001423f82070002175c2948601038214c40af83410ba6176c2fc8ca70e66045c2b0415f82b6009a095c02d0036369410b40a38c360dec08640418e9e0ae2013c0270292170478c80270292413423580210a2e0ff401f850909d613b4051812b000a14e41e382291eaa055c842874f008104ae013814908d6008428b83fd0146085402e843d0e0204ac4b64149975a14d2013c46b209a00fc28484eb09da181c23880a30bae2c9c0138f0f0292009c787904d007e1424275846b1e1611c42768295030232820a4c3e12266085c14a815702be05bc1978311060a0ee2013c03f08d6028c826850909d62c9c2e085190a363c6428b83fd0a6210f44b0850b0d420e3c0a489a115c22bac2158e0f0b1e009a0b7cd731f462dec83d41499526033e2f080010871028e235904d007e175c05185350a72171c2e785c100a210bc5e340a388d6013c238808280f70b8c3214041921a)) (q (ReplayFast.packedGroup 6 0x113c01882cd1c560c2c374403d808a001c1c382970219001e02281c3033e1ccc00380b3007a01f43d987170d2e021c0458c3903de1f8201ec6bd0cd600f4051c265008900f6022808501120234043808b007a216c62a877909d205d43fb8b8b03c216f46158c1708b61e9480d80a304fa08b2059c7330df21c5c02282650112022c43e88951d9216b40b7403d991e205a003c0b3007a07a412d800704be0114002802703a209f408841d18bae1fdc14f827303a10a7e26585fa84e7011400085d70fee023404384d11b85097e0228001000a0214044808708de0a6453b81771b0d001e02282cf0bee021400380cd06ee0ce212dc733008a001410386f90d5202240468fc50fea428c26341f9804e13c20f4c0450afa07a40fa800483d30114000808d011639f201ec045000a0dd44428353007a4192059c5d70e661be43358089011a021c0fc825b06b2131440880b3023e07a212dc045000a1f2c34b80870116081c13941f98e661af464741e9901631543b141c38002414a0cfc045033e20d40138265106d067e02284ad1061011602283ef0f2d01160fc878704be021c045825b033e070c0e487ad008a19bc124802703de1eca022c78d04be0224043804518aa1e82022c25f008a022404381e9194e045c14f419f84be0224043818f04b61e3433682d3033e081c7e2419f8cda0b4c12d878d033e407465b87b284bf01143ad41e98322045c0f441f98566097c0fc808910f2023416184c910d50b0e159825f0dfa1d142c2888a84bf07e4044808d0116097c38e86fd2016009c17881f9011a022c7ed887c84bf067c0fc82c320160234045825e8587067c046808b0dfa009c12f90f511290ace0fc8045011202341598773098a1bf43a285850efd0ace0fc8089011a0acc62186690ce61bdc26284310c090ace0fc83ef0112023441984c50dfa1d142c2883c84b73cc40cf423d89ca2b7a0fcc7bd056607e4046808b191e08f47ed8816847b07e41598c8f07de201412d8027128a161411e42b3833e023404586bf0e36097e2c086670f71096e0228089011a022c3b1877f04b61afc38d8c390b021de43dc8fbb040e312a12dc04507de0224045876319461d9a0fcc1f906aa067c02283e104b62b7c27284e71116217c252886e84b70d5412d8585033e01141f08089010e2b7c27284e70eee36544b9425b808a0d540cf83e10b0a08f43b78adf094a0f0a11ecc7b188507e61aa804507de02240438767107a161408f8d951055067e022878307de210c0cf888f188619cc47a88a0833f009c44b80450f06022c0cf88ed0fc9067e0fc88630bb2067c44384e5004e225c044808b18b60c6441241f9808a0e843c1419f808a1e0c0448087097a067c37f86730322063c08b81c303d2315443141e989d6126c7e88229086614245f981d0833f02248418874816b00c41f340458f860fbc0fc8045032e02d2068c17103d102d63cb80d1016a1e4c195808d011639d463783651d09034605a804501120234043839506fe034411e87e906d238b46db819f034202340458fb1102e30cc7828820847b02d4068837f072a0224046808706ca38b46db819f03422b7a068c089047902d604480b501a208f640287ed205e41bc11e40d1808a02d406887930112022c19d8c4b0bca17a4103820d0f723eec3fd40d18112022c21240b58f2e011405a80d11dce305412d87510f26030c3d3425b8be61754044808d01161af437c8ca3098a20442698650816b1e5c0688ee70112022c05a825b06fe1fa41b48e2084b70224045835e816b0224045833b06ca17942f485e71c420dfc1c082b31c3e386418480b51be5034604580d104b6201412f837f0fd20da473d425f865639da12dc08b0112096c2f3833b0f2d096e41880450116097c044825b1945097e044808b0f9e1f2c19d85e70fa9096e360886f0b0e1812068c0d1008a175404390350d16230c12f84d90ca217c422c87b90586011412f84e9206a067c56f40d1808a0e6412d825d01a240621ccc089011638921afc32b1c3d01160228087011a0d7c1f88dc086bf0d7c043804501160fc46d4435f86be0e6412f83f1008a02240438d8487e30e6427b435f873213dc1af808d010e3704022c045182a0d745ee88bf07e210f421785850b122252217c439085d10f6044808d01160d7c711827d196d10e6046808708722d6c42b44398112023404384c50df61b9438d844518720f3c42f442f811221f489a885a87e30d7445f83f1085e1cfc218c585110510be044808d098a1bfc360842f191e2012217c089011a131437e87550dfe1b040458ca318323cc43f443f18112022c80383f11066328c40843f18dee022404684c485e316148124045834201120fcc4ed03f2011602283e8858736846e285471b79097e8568f48808b305481986010c060bc4161825f008a034480142f1982a02340458c9105e2324a0fcc08d010e022c0fc8c15206a2e747e48c9083f30fbc235810906ae3cc40fc842f07e2202c40384a7101910be044808b0f9e10963ea87cb0f8e17bc19d43f18112022c625820d004e1eca1f7cf1b0f850f867c78c14878713a42738768874302240438d950b0a22821ccc4e90c020fa21cac6030cb90e264758a211522062457241238246055a1bcc2cb07320d321b1d099051908ce1678552839b257445b81c9132d) (ReplayFast.packedGroup 6 0x1cc01280331e3a0034013803700ae3ccc017404180f63c74006802707ba08c401b8f33190500be00e82150d1e016c0bc80050081009601280cb018202fa012c013005e032c0f88f1d0056006c0518027001a032403d8033004a3c3c2e785c108420e0413a402587ae1722009c07b00b200cc78e80270bae145c3e68fbb0bea0524009855b0da616747c991390156009406385d10172024427140ab9f26145c34e80270b9218740904013801a00cc02c807b002617d428b869d0f9a175c18183070156119c7c980d102161f5c05a410b9a16174c244833881a300cc03d80271f761f3428b81490bea3c742eb80c7004a43447e640ab80260c1c7dd833d0152009c06882f70155034634f8ea0818f0d0c1f185c8802717d47dd87cd004e004c369833d1d2a05b400980ab826622b203dc00d00660cbc086805906fe2c4c74340338066016601385508067003403d85351e1e00cc05580590da617c42fa9069021a081c2ae858f12722bdc4ae405980f600cc29a8355004e01640638b2d115a079c1be8348818f0d540a4853503ce0b2a02cc00d00b200cc4f18637017f009c2394059806601ec78785350c06175c17180bf00b22cb41db83b921662ddc18580cd025a0aaa02cc2e30efa0524787853506aa180c00680270bae1c44063834f02e2044c0858105062a016416886a2818f079c29a40bf85c601ec13b853481570d5478e80ab04760b8c2ab40ab82923c3c1aa8f1d01563b8485a834905960ecc1cf40ab82923c3c78e877d07f100ce03d8f0f07a614d41aa800d015600cc189868d06721f7c1c14033815601ec0138c75006502ae03d83551e1e0f4c0a4800d03d6166c14c81711dfa094c19c407b8b9e145c055839303ce170428c80ab017e180c2eb85170b9a173c1c98253018e04540688e2906aa38ec14c817700f60414085800d0022043c197846d0e5e379a063c5cf0a2e02ac05f85c10a32180c2eb85cd0726094c08a80d11e32031a068c00d021a01ec1898004818f003478e8027018e085429c83dd1159031e4d083fd06aa10d4192832f130a2bbc1c440bf8b9e02ac71483551c7617040b882991e320332056c02705aa13c2055c00d015618dc06383550b9e38ec28c85cd0bf63cc405f80ad09c605dc1a387110516306c29c40bf86aa173c71d85cd019a034414c40ad8bae316c1aa85cf1c76009c056852309e102b6055800d018e009c0f285d718b618dc28c85cf08ae1694056832905fa13c2055c51706aa173c12c408d928a2afc5a0406d8b0a2b1202fc5e50505016636281e502a900ce2eb84f118b500962c7802500be2ab2012c00d0b1e081c01288e111ae0d9481c8af10d4d00960068027004a2bfc53c8b2f033a2aca012c207001a00944a7816514d90096006858f040e047417986a70d5e3b14376848f078e1f34111400d8336003419685d706b200947d182b1059e003406682a304fa198430884570b1e3c7401381e304861e3c788907b06c2040c11b84ab00b100960cf800d9ae60a642378f1d1f4600740198457004a02ac32c8457001a0d642eb824f0e7100967d184571ae60a6400e8f1d08de003416783590562009405f861b1e2207ea012c2b1004e175c7a886610c2213c47c985a0801b0d646b9800d004a1a3419c802702220eec193802507363e8c006807d03863eec0d4808d009617342438537027e01b20e1c02518623e8c03e8d73004e0854109833f011a145c2ce87810ee102360128c310e76138c2288ba2804b00341198d73004e009414c86a11f46121c15883ad011a138a012c025064e070c03e87470621070e16780270e322d120cfc027022105fe103898102fe28444ff82ad207105fe103898102fe296481c86a71d8a08fa0bfc981040e3f143538ec521d505ee68787511831059e0568167198e0d5c1be864082cf398489e80270802040c2d18c79081e2f7429281598c460efa087c3550c0607e456f410782c205fa044c20d011103fe2c28632815b197c110853880db02b40ab4007800e01b2004c007001103de00380fe81af001c7cd40b3800e189200bc007002d01be0038f688077001c7b540138a2e3c3c00983db037a3eec10b85f501663eec20d816d0046004c7e6851707a60f6c18d8de3037a1aec2eb8107068601bc089853b01ae0d541a78a5b212e09f47408d2f1d1a00ec74840d787a602cc01183db063617d42eb8517002606f47dd841b02da059c11a8de30d76043c18f81071e2a05641c081d70739004e1fb80b3004617d42eb85171f76106c0b683d307b60c6c6f180f70aee0e94009831d056e0b82059c5170a6a145c0bd81671d1e1a54201853b067a34c422b87cd222e3a4c86286df0c7e02cc04780d71b6902ce0bd8e8f080614ec34a84570f9a445c74990c50db63be41ed83d30a2e06f465d85d70aee02cc31a417b8a2e087a07bc10f0d2102ce17a80f7021e044c6fe88131c5502c629a8fbb0a360e3a051cb1904710166051873f1d8a0ad402c89710c29028e2c28b28811b118c27d408b8c6e13ea044c58b01e9013e025804e810f3c7478a8e6705921692042c7f30162099c71f4045880a040a01ecf8b02f600741bc4031a07229d43f74007814601140038387021a00f4044808b02761ccc35e8ca310420b8c37c866b112a175c0008085011a0014013888b098a310c441877f02ea))) (q (q (ReplayFast.packedGroup 6 0x2a409240db81b6126a092c00d0d35048605489a2823f159c081411581521a6a089c0a9004e0f3c4ce410f959e0232086c47f011902fe30182e3017d03e6446800a81e319fc08140cb822e0156230808c808300a45ee403989b60232015ca4518322aea014c00106b6180c300860700520b3c14281d700720ea41d58367186213e434981ae8053181c1ad81d70052075c300860300020d6c01c83a906ce13e417b81d70c0e1804301835b005609f41d58151035e40cc006833480530a040ae81b080030774276835b005203e4235800d00aa135c00081ab0082032a02ac00d08d603e41ef80f100aa012c3264105820a09bc0c9410b8eae1862082c26d20e219b433882d30d9e0bcc098839081ff0ae407f40af8796040a001c003015d03fe001862081e3000c74540ed8006251a068c0030fed033e0018f008197000c35540c98006376a063c0031dd103060018610817f000c2e9403d86fe00f401740b9966e410c3a540b5872e2612058d07904c62c5a037c0e100dd0006132800103fa081c8a78305148d02b601380b681270e1420584171a59023604989531e360232049c0ad0daa162404940ad811a3cc449740ab85b20da431740a386ca0cda049c08d001e2622046c98d025e263a042c589010327e41b7827880c30f2c2358102805b0f34081401998b6000e049913f000611ac416400380c20064306802d0b66000a016d14900c1000e030804b00c202140a88081020600b4305860d0baa17640da808d0006028c61a8b93031618ec89f40a3805a175c2ea8436800700645e48bd104d2000a046c1030baa17644e784a713b10206042815300c100b6042806102a6023423180190c1a0204095802d09f5020604680a3022e02ac056808500c202040a585b50b7a1554192833d03f902b60308081010a052c00c860d0baa0aa485880ce8157040c257913e81470214030860b0c1a05440008740811b028c3058508810b20e42eb85d50bb211ac0818cb907be32b400083c880c3018423585510119018604280610155021604280ab8206175c2ea85d90f322dbc05483c8811b05045bc8ceb0206175c2ec84150119024e00c85a4811b0f7c668408781e615b2042c45302062d4c042402d8c1a16f471d8019053a182c2dd8ed70baa3de40fe86168033168c01680870206175c2ea8019016e2df407682210106335401083fd0f75006601680870bae1754655808d16fa000400c8219086e2d62046c0ed1bc100b6049802d010e175c2dc85b516ae398422980350032168c2ad82a70db231e41fa808c8127021c030c1030bae17641ef8060810b105c2098cd4805b18342de8e3b011e006c049802d1c16330421383270036024c016808f1c16175c78b81fd0109028e2ec85d704ca0bba046c327058e0212043c0a908d6175c00c82190baa10dc2a88c62810b175c2ea82190e9101ee07881e480e71a2413c406d8856131200bc5150a261a0400b405fa102253a02bc7f3010a0e9c6d64041850207f2015c35b049a437a012c585148d003e02c8f1b1e62009c0078025160e199c89e8025001e26cc66087231e321a8465b85c50b823d5c32281491e1e2a840fa87370aee04fc017802b007b39ac07d402b996e3d5c88f86e300560d22017c373130205642264025804a003c2d2866708ae009c0fb887f032e2e8c2fd809d06a200ae3078cb71e3219142e18d8e804b199c78d800f1e6216942c780251e3232dc2e082070c8a087c01540258b4a115c0138024805704fc009c37f198e0dcc4a88af71259003e24280130a6a003c13f8f310b4a115c0138195004b19f42d040138a6a003c13f85a50b1e0d74019800d040e009416a8f190bb6015c009400f801a3c3c019802b001e00bc01e8f190f920a6435085c3004e3d4c237804100b2138a020cbf7020a1b0a01ec027024a1e0478585de805f003c015802709e200340158f31005e00cc0d98ade805f3c64056847c801f003c23e8f18801f3c3c333802b00660b5424881291e3217cc0068229010e0dfc08f80271e6600f41998535001e00cc006837f040e35f414d8d78805700cc5588f31001a14d410380250d4200bc020802b0d4a163c78c85db0cce015c4c0898312a2017c4a04057894a18f44a740419e1e0f4c333800d06fe05240128f1d05321aec77b813f011e07c47a9815f00e21294309402f8cce00341bf8027010e2ec41648166804b00cc013802e8027009c0128013005f3cc414a4025804a003455385851af22942009c00f05b6004c012870480270b6c00981c906ca18bc012c207196d004e2c288f8801f00cc00785851291003e019800f002600343338f19196e17cc10386290e0e05fc16987511f8a366c500400f8bee00160098027006601ec0078004802700cc0068027004a01b402b80410026268403982070a720044017407386ca0b6c02f808d20c218ba012c03300f63c74012801300820ffc30286c100e63e246bc8117040e14d429c85cf0b820f7431682bf027a05847bf836101620c92039ca731656442202bc58515050106019800d004e004c02040058276001439982070d521c1c81c824b05e501064d085e500822a0c59580fe808301042c28b411652129458740418e0e18147c486cb0d621b04021824706ca0ae419b402f805e03bc10d402f804e00bc59688ac805f00940208f0b0026) (ReplayFast.packedGroup 6 0x170c24b800f0bb63c6c00a8c331fde040c007801f129e129c4a8401f86d205ac499401b9e36256400a891f1e6224d41b4800f1332162c4c081471fdd005678d801381de17fc0a88f531e32170c24b8f310cce44f405e801300320d54301800f02a6052c00d81030096013c2d1806b002a11cc6148637005e007c4c0897d02d612c200fc667227a39ac08184ab04f50056281823d0212023400a801f08f6040c2b481611cd6267c2158ec90e861bf419087550055007e4c08e0f0856260a00ac8af1cd6242c48283210029006e79880ef0cce3c642e28f5300260d5405e801908ce01fc00d809d1366169200dc3550b8a38ec1a483fb04aa01ac1e280368027006c2ff8f531e323cc4333913d083a003c0a58013080e0f1400f803d0b462c8403e401f8762006a009c01b0bfe052c03f846b1e621074233837f001e007c00981a5198e0d7427d85a50b1e3c642ed837312a225f445782571281004e00f85a50b1e006c2ff814b00fe03bc0a88f190b8217142df8f310cce44f420e846708d6023c07186d707d222fc0d084f7180200dc0698251040a081c009401f803617fc0a580ef083a11ac79882c90b46199c89e837f198e00bc67b8455005d006e7988f5301de020c362804b003e006c010804d0d3203a416485a30bc608ac1bf85ff018e052c2ae854f005d03a609b85a4818f040c03884a70c2502ce77c80b28143085c4fc408b928a246c6bc4005801e0012035c29f02d101763f580f08007000c02e8361005200cc08a810710a22542001c033022a00a41aa806b00060a14145809705920b4415d856500ba02840638641011617441a285fb09c5031e1bd80c703b207b2050c121006602a4287811500520d540358003050a0a2c04b82c905760d840508641018e0d54035836100660484054850f01423bf400183410031028616b82e301d5000e014836100ba081c0908033022a03cc03583550cf6000c2fe80e8800700a41b0805d040e0484019811501e601ac001834f01da028433b40f38152084403d40ed80660ba410e40eb811a07ac4b88dce81d30234019811500d60d5477e816103d617b2063c36105c63bf43028ed902c219cc0aa8043032101ee03d897280d701ac019802906c2045415d8ed9025d01ae0908241006602a40be806a812700cc0548121010f090444e407b929e21244714079825a1b54097405d86aa033c346802907060b8c2e54003800601e40148f9905760d8402e807b006602a401481210082160c76c81ab129e12944a84079800600a483f4003810e00a41bf807906020c2c04980e902a6031c079846b08d215b408184c30c1216940018d09045d03a603c81530306021c01480ff06ba0a2476f82f701d9021e1aa808681a3009c0798339019a0792063c027012700a40494079805201e4049c0f303ca0d74043cda5045e169203cc07901d611ac23480870d8a01f6143843b01c501e623584690b4a040c11787d9012501761aa80c680530d6401480011ae60b3c7d189b508d211c40f9402980760034014820301520b3c09081250a1e3e8c0888b450b1e0904074857b081206a201dc19b00fa0d640d384eb028603440908029076a01e40468359059e0e1c1308f9d06ce0174025910d02da192c323865707360a4c033842d200214cc01d41a7834e00a41ac82cf001a0704068804f03be03a407981a906c63fac608870a83bf0b3c0148b4483830d9c7b08472834f41ec01481df1dd903960968141054204ea014cfa303820d641678467174641ec014887f01c900a61ac80290182069c3139110838311bc7d1859f1ae6119c06941938956040a0b7c107024206ac03e808d0cf206ca083c17f01f20484054858300820e1c0838103095605ba083c12101f202a42c180410e521c6c302867306aa372c2878193011a041c76a801f00420f6423a83708327329c66281170382058481e819e82df25440d9906b0255041e09087450dfa0d54046810703262544095816f109209041b08378832702340b9c12102bf1d1437e8860820f21840d940418082048407c80a90b06041c0e9815f032606c4150895082bf0d740af80a30369057e36a815f0187030c6878750820f048407c80a900820d742c1810703ee028c4a2812702e507de2c181ab03623e2408b8172820f03e409080a90b06143c02081070ac619e4046410786ba04844a887290e7e1c6c37b80a3036a0b8c2b1808d03ee05bc08384c481f300141ae80f8820b072408240a98152267207fc0a901fd08b6054868680bf02a402f4223815212d20e6c0a90399031605480c4830302a40c0421f81521cba10dc0a91341085e0548436842b02a434f421381523aea101c0a909ad07f605482c483f702a415c41f981522c4a021c0a9008507de05482ea83eb02a463941f181522caa0f5c0a9040507a6054911483cf02a443b41e3815221020f0c0a91089075e05484b883a302a425d41c3815228d20dac0a914e506ce0548b1e836302a452e41ab81522ae20cfc0a9116d06760548902832b02a44604193815228520bfc0a9132d05e605489ce82e302a44f44167815226f20b2c0a9136d057e0548a0282bb02a453641598152209a0aac0a911c1052605488d6828302a44a5413d8152276209dc0a9130904c60548922825f02a44ae412d815224e2095c0a911f504a6054897a824b)) (q (ReplayFast.packedGroup 6 0x1601f8005005e04a485390c9033900b601f802d00da000c03dc093128901b60168087025d00b6001803f025e00bc0ae81f5005a01ea01fc12f005e01b4045817900060574016803e8117009c0548005005e022a036c02f1de604bc046833109fe00140178365019e1c1c39f87450c0a1b2c80386ed146e0474036809c819f009c05484ff030640e41068605013b0b6c36886c10c9241e46708b1701c206dc14882c121da073a046c02701520234013808f02810236002802f214e02040a4820d00060602045c20d01010016002812e80fb085c59b4005800a04a2016c365005e1cf2002c07d016e0164017802d0e7e1c541e383cf01521f3429c821b0ef604840f88159035a0012016c07d016e0164017808d013a02a4016846b005e022a04ec02702fd01661ab8058811b13fc05583c7011a35e4049c4a5036902361038539042d01f61e3808d02520274049807d094a04f2036c14900da0b6c058407d80fa432204ec1130251024e0ce8171005e14b418b80a9040e14e2046c02f000602340ae803f807e238a043c02f010d0236001802f0282021e7c4811d06ca07ec19b40598c063ec4047400580b2001408783e680fb0474082406da072033c179405f821a01fc06b849307a2010e6658033813a40c40464003806602a4090858300da000c02186290dd6007c02f819d03fe25ca02fc06d00be4324471405f824202a42c1906b00bd007e0018043006602a4090858300da043403f810702de0554796801e808701f400c40038006010c17180930725010e0438161006602a4090858300da038c02185830c0a1ac478483c081c700cc05481210b060d54301814302be041c4a840878242000c01980a906aa021c1a64043843e1b5402140df8ae21d2c29083e481b7037c100825c81a315fc09840cf829204740ae40b7805e020c39f86f7016e2efc09040b789de02dc041815d129e0d947f785a9019b3b5409040c18c0a261c2f6408f811e02aa04ac0950139023e276806d06ae030404780cd0ba2023404e903100423e847ba40cd811e0d5c1a58efd055e172a060c0a9024203041ab842b1cde08347ed82d305da09042d882d70a390306055806d0242009c0548217042219d40bc40b7819e02ae0cb806d806602a4090850f00da020c04783570b12000c1a585d1013a108c870406d80da00cc054835702421624001842b0a1e4382036c161024200cc05485891da601b2031c1270f220484031847508220432000c0ab00023c6c111819e800313b408b81dd06b606bc00086ad1f4200747a680c08157045c06d40978ab2086a03ccf1b1e65008e01186670019009603f803880470f1c0068025012e0f6420c846b0152008c2c48079005204c43b5819f03a607540de80e480f311ac0bf8589004604bc03c80e3037a075204bc025015202ac04b83c7016e19d407540b789d6162400c813b042a214204bc0a90b122cd409783c702fe038c0428447030613bc1038217012e07ec0a680c0815b058404e40ab804a00a410b80a9078e00a4098858b13f2143c09040259ea600341e380271f26033433e8025005203aa012cfbb040e3e4c0668027004604bc06881cd0c7204cc055812c801b003401280ad02fd02863b58170801b009407480a1016e03b4006812e81db02dc06683c701d704c43b5819e8143009410d83c707ae02a428680eb03fa0282075c0e9004a00a409740e9804a0f1c07480b7019a067c3b580f9026103a601280ad078e0f5c054808501c6010410b40e38b120e1c0e68f26804b02b41e3802501c605ec78d80e91562162478d88a9088e3c9c0c5904281d305ec4aa40e39e36003c01280ad156226444ab81891161036606c811f1326064c4c040d9801e26440c9897e804b3cc478d80ad001e2ac4493893101b223240e480251e4d03661738f2281af043403f8494815b11ac0568f1b1e32176c2f980d7004e24d408f893281af009c06a811f1336255c2c28a9681ab26642c486d512b101de201807681a7100c0eb40c78806074205fc40d020502f62098102814b0fb4081408d89ba023204ec4e1011902660bb808c811f05d4046408389d2023203fc4e7011901f6272808c80d71804046400b801e002a027c707034500f628b85f5017d00be2c2812080570f540f8871f0c65007e00183550c0a1ac43398f1f166e046489885af05ae081c71483930cb60584120812103c606340c881991936071406c80990b26165421480d6803706540e48166802b3c6c33380151e62003c00d858f003e3c642ed8959133224d448f83690b163d1a00fc01b003e3c6c78c85db0b1e0054798800f005e035200fcf3101de17fc0a586670036425400f802b07da040c235803d19ee15540258541094237da025c4a11c0100f67d985410942381a015c01b003e3cc478d8667017a00ac5058e9a805703bc7a98f310cce02f478d801b0bfe052c0a8801f08ae0054011802b17460dca015cf190b86125c2aa8e971bd212344a791370daa24aa00fc0ef0bfe05447a98f190b86125c78d8667017a0054798800f005611ac08186c5014a0fb4725801f0ae100ae7988f1b1e32170c2e284570cce1544663809d198e0d842c7860f10fe17ec1a884db02c212fc046401b8cce02f4798801b005611ac89d85511cd500be4a88369125900ae7988667003617fc0a88f531e32) (q (ReplayFast.packedGroup 6 0xfe001803e80ef01dc001803c80ef0da42cb85990bca000c3d8806f80ee193c1f28faf037201ba03bc631021501d616c836905f501ce034800500e3008424a4007828a001a036c151000d01a60a7800680cb14341b482d90bd240fc60c82fb1c1a373c1f28209041a083c3a88227037203843548d6f01ee3e7a031c5830da9015e041805680c3001424a40398cca2db401c4015802a037a02fc01501cd00060ad800080bb0054663405b802a029a02cc01500e1015e1f4800080ab1174000405385aa0002028c015051d013e00a8100809b005407d4049802a282a022cf190001010e2f98000808317c4000403f802a2af201ec01512ad00ee00a894e806f00541bf4035802a2aea019c01512a900c600a8958805f00544a8402d80ee1bd40634025800201fc086849307a2199c0ad8459004900ae68a80bf1c9900a60028f590779009e75880bf1a9900867618000803b3cc4000400f8002003c4ba401b8bca179c4c040159e360002008c0d90001002e0058045017a34d2005cd33017e3a5a002c001002a00040028f190b86006c0058491001e17cc27584ef08de007400881571fd604fa00ec0011e360792002c0011e32170c00d80050016003c27784eb1e362cd410e8f330021006e0008f190be6171403f84ef09d6183c78d801d003629fc67790dd1e66048a00fcc330171007603f84ef09d6000478c85f31e360dfc007821901be076c6638e488037005400040138cce0002008c00b04520004307828d1e62003c0058491002242f4110870a8023119c307828d0aca157a005c493199e125c70a80050002000c03a807f0c1e3c6c00981a505763c642e285f300023c6c08b801b0cce0174203803500a60044005401b9162255c4c88c3f126500462c480011e360044331895a8023433402789368017035449a40078bfe0002002c0010042001433383d9092e01343f54005800e125c0268004800f000426684ef09d60074248805100f23c642f9870a800b0004010805b0cce03c2001c00f0003000400180f900090006000800702ce00144a881e100061634013800b035605cc0088192800f000c0138007003e00440f48005021a01fc39486e5003600a4019819d078e026c02a8443022e108c0568cc2805318143398005032600dc062812b078e032c838401b827a064c0b84011800a01fc086801b000631d4008851b0a321264867802f0059007e003800500fe043400d800b0005006e0488094800f07a4003821b13d60482003c00700061cfc762801b1832070c01e84750199006e23d80cc800f00040018005000e06d42f386331fde07e40f88f930055001e001800506ca1acc0f38031001604aa001c0b50006023c08a80430d660502001c0030152045400382170075001e00d80a9022a04ec021847b0bda1cfc37785e7000e128c07e86f71d72007c1b6836900ca1814358820d1bca02041768049075e0b740598134803f00a4001c0010006045400f885100ae06d200fc00100060454021873f0dee006c01f80408037045402c801b0002000c002805f003d01660028061003700140868791003e11ac000801b01520014086807f0afd007e00f805900020852030c06b17b9016600f80a900ae0e8c0da4057808602a4039802903f6162419b401f8152015c10680050002007c0fe80af0101015e0028001003e023c0fe80a9042600ea021c001025d01061b281b4800f015c00380430082001202bc0070086018c00240438152001c047804300ae00140da820d0b1613bc1f5857f221203d42e185cd0b1e14f404b405780860c3c05440438002001c04780a902ce0594061813c800f001c00080030152010c0aa81b10b120b6c000800512a23c7c05d811701ad010e0038001000602a402181fb029216240514043808601cc0544043800e00040018140807f218409040318c0a1b0431482d3030a262a003c02903fa0004054800702ce0dac1b680010c0a1b4431482d30e521b940ca8167023200ec104820f006200fc1c881c7013e110201fc069088e0c8c22581ba80630004018403b80020204018c061003705c400d8f26800f00a40fe80a9000a001c09587290c521cfc12482d30dee083401f82ed00623ae443082df05ba10fc060816303dd00c61068084800f02a400081fd0ed6018438387030e7e3b1430286730da2026c0148031031e06fc28081ab03660dac1c882bd1fe6001c044403180020732014c1fd10a204ea000c029006200040138121042e009c0548061121100de0c980c5088d00ce050819c8063001401d803300da00dc10b82190062010c301812100ae01ec79481db021a13ec02c85c50b9e0324297407b89aa009202cc61f1e520ce202bd1250bf5010e018805901c900c603680050076085c018803300b2010c2fa80570576072c090813904e209140a44057806601b4002803b043200c402185f5064e2ff402b84cf01b500c6002803b00da085c05484ef024202ac021800501a20504018810c80db00cc0028f93006d0166002803b03d1010e002803b026100fe03f810d0ae900ce0148032806f04ec0c9817e8067086c09084fd026100960868024805f00dc04c8032805b01fc0868042800b0014014802f0d06009c000807c800b04bc01f8005005a00bc6bc873f200e1c1c36582db016208b2002c03f000a02dc02c807b02b9) (ReplayFast.packedGroup 5 0x1801d0002009402285db00110006009800100062662000c005002200040018007003a24ca003c0030f6200f4006826121362bdc3a886a90f8235bc45880470236001c00b84790015001600885e5001a000c01e891d003a24cc00290ff15ee09ac7a340018002003c008c00d0bca0022005c00d13be26b2004c5890c65001e0358056800b00f41b489328003004c000846b0002001402a806d008a010c00380730042333c01190d10012009c84a80490e9a02fc683852b094224b2004c003008a010c0124005800601540368021199e008c86880450086168c012802680030084000806d00c1000600480010006074c0148005003200740088015043200aa004c0050042125402280430002006408b8053003d000600e800900360004029804f002601342c4800d221100060008009001600dc27f81db01ae001c019801b800213fc00581db021a004c0178059003618643ab86d10f220b941c6400b806e017400280451d42170c01184928013011400285c30926000427f80370aa2008c750819300b10006004805b00e6002c2758509000201142e18041199e133402f80231c6a19d44d78051061a36fc0c38e2e80170024235805a8013000c009802d006200dc4c08e61001201540058655004634e405f8e9a801300bc5178b1b001201941f9402d806e00c4002848b008a170c24a8493000e01a4011841f1c0234e471880d301ba06e4379802d0ca63efa018c03700620014019800700e100ce00280450b86124c20c8023006500c601b8005008a170c0208493092a00a401180308067012c74d40319d36001c025400b8caa002a000d0d10002120466740258026009400680311686003401a85850da900c6012800d0062018c4cf4025801a004c49a400d803a00242c88936801300ec00685470a7e002428682d90bca14ec01f82f9004a1cac37884a3005d00960198475005e009423d807f0072381400380d6807f0a94004803b0bca0b64286872b0d5235bc08b8033005e11ec06b403b801a019c01f85970b3217941b4806e801b01d4004800d023e143416c85e5005e02942a4870d0e1e1cac318849f05fd0036004850d05b21794006802f004a1cac35a870d05fe12842a44025805e11ec23b803b01ae0094003849d093e3812019c03b08ee00ba006c53b006600ec00280450b8600342494033805e12942358032807f43bc004c591007e3ebc03b85e50b2e01ec03e82d31f8a082c0338543044a01e432782d90e4235bc1f281b901ee002203ec753183101e61b4807880f70da416c8f0d00f31ad435b86a90d9a3f141c5826b0e0d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31157 : (runProg 6 (evenMask 217) (s31157,get4 s31157 0) p31157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h44 h46 h47 h63 h64 h76 h79 h84 h90 h102 h104 h107 h116 h117 h118 h120 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31157 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4356 u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z854 65),(R Z5427 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1817 u107 107),Z6200,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7263 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z185 76),Z4632,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1114,Z5579,Z1114,Z1114⟩,⟨(R u121 Z2117 121),Z6448,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3495,(R (R Z7694 u28 28) u47 47),Z3495,Z3495⟩⟩,⟨⟨(R u1 Z404 1),(R Z5038 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1368,Z5768,Z1368,Z1368⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),(R Z6745 u47 47),(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64)⟩,Z3756⟩,⟨⟨(R Z651 u79 79),(R (R (R Z5160 u20 20) u84 84) u107 107),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1603 u79 79) u127 127),Z6026,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R Z2745 u61 61),Z6925,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4407 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5452,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6258,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z3321,Z7334,Z3321,Z3321⟩⟩,⟨⟨Z290,(R Z4715 u117 117),Z290,Z290⟩,⟨(R u7 Z1148 7),(R Z5617 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z2198 44),Z6508,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3547,(R (R Z7794 u47 47) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1391,(R Z5802 u107 107),Z1391,Z1391⟩,⟨Z2560,Z6817,Z2560,Z2560⟩,Z3823⟩,⟨⟨Z687,(R (R Z5185 u20 20) u84 84),Z687,Z687⟩,⟨Z1644,(R Z6062 u28 28),Z1644,Z1644⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6968 u47 47),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4151 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4461,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,Z5489,Z1023,Z1023⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),(R Z6310 u28 28),(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨Z3372,Z7513,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z318 71),Z4935,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5643 u117 117),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6572,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3596⟩,⟨⟨(R u76 Z573 76),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1479,(R Z5848 u117 117),Z1479,Z1479⟩,⟨Z2623,(R Z6861 u116 116),Z2623,Z2623⟩,Z3874⟩,⟨⟨(R u7 Z722 7),(R Z5249 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),Z6106,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2955 121),(R Z7024 u47 47),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4182 u20 20) u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4576 u117 117),Z88,Z88⟩,⟨Z1076,(R Z5523 u107 107),Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z6380,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3443,Z7612,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z342 7),Z4989,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),Z5685,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2346,Z6652,Z2346,Z2346⟩,Z3661⟩,⟨⟨Z599,(R (R (R Z5129 u20 20) u84 84) u107 107),Z599,Z599⟩,⟨Z1553,Z5982,Z1553,Z1553⟩,⟨(R Z2664 u116 116),Z6893,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4064⟩,⟨⟨(R u76 Z802 76),(R Z5288 u117 117),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1760 u102 102),(R Z6162 u116 116),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z3021 57),Z7075,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4376,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u26 Z873 26),(R Z5434 u107 107),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1822,(R Z6226 u116 116),Z1822,Z1822⟩,⟨(R u126 Z3199 126),Z7294,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4644,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1126 u118 118),Z5590,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2131 u107 107),Z6460,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3503,(R (R Z7739 u28 28) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z422 65),Z5045,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1373,(R Z5775 u117 117),Z1373,Z1373⟩,⟨(R (R Z2503 u108 108) u128 128),Z6772,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3778⟩,⟨⟨Z657,(R (R Z5166 u20 20) u84 84),Z657,Z657⟩,⟨Z1614,Z6034,Z1614,Z1614⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6934,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4424,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z938 u20 20),(R Z5469 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u38 Z1877 38),Z6268,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨Z3325,(R (R Z7359 u28 28) u47 47),Z3325,Z3325⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4908 u20 20) u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1163 71),(R Z5623 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 Z2245 44),(R Z6534 u28 28),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3564,(R Z7821 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5090 u20 20) u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1427,(R (R Z5812 u107 107) u117 117),Z1427,Z1427⟩,⟨Z2576,(R Z6837 u116 116),Z2576,Z2576⟩,Z3833⟩,⟨⟨Z696,(R Z5213 u107 107),Z696,Z696⟩,⟨(R Z1656 u128 128),Z6070,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u57 Z2940 57),(R Z6979 u47 47),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4160 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4478 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1044,Z5497,Z1044,Z1044⟩,⟨Z1977,Z6318,Z1977,Z1977⟩,⟨Z3385,(R Z7536 u47 47),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z325 71),Z4960,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1212 120),Z5665,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6596 u116 116),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,Z3613⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1495,Z5954,Z1495,Z1495⟩,⟨Z2637,Z6868,Z2637,Z2637⟩,Z3878⟩,⟨⟨Z774,Z5269,Z774,Z774⟩,⟨(R u38 Z1723 38),Z6114,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u121 Z2959 121),Z7055,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4196⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4594 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,Z5530,Z1088,Z1088⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6398,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3451,Z7622,Z3451,Z3451⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4997,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1279 121),Z5696,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2384 126),Z6672,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3708⟩,⟨⟨Z618,(R (R Z5133 u20 20) u84 84),Z618,Z618⟩,⟨(R u63 Z1560 63),(R Z5992 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2674,(R Z6899 u116 116),Z2674,Z2674⟩,Z4083⟩,⟨⟨(R u1 Z814 1),Z5296,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1764 u102 102),Z6170,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7138,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,Z4315⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4391,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z887 u20 20),Z5438,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u44 Z1832 44),Z6240,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z7300,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4668,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),Z5596,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2180,Z6472,Z2180,Z2180⟩,⟨Z3519,(R (R Z7756 u28 28) u47 47),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5060 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1377,(R Z5789 u107 107),Z1377,Z1377⟩,⟨(R u57 Z2518 57),Z6793,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3799⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5172 u20 20) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6044,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u63 Z2836 63),Z6940,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z4134 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4435 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,(R Z5475 u107 107),Z943,Z943⟩,⟨Z1908,(R Z6288 u116 116),Z1908,Z1908⟩,⟨Z3339,(R Z7459 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4915 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),(R Z5628 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u44 Z2253 44),(R Z6544 u28 28),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3570,(R Z7832 u116 116),Z3570,Z3570⟩⟩,⟨⟨Z509,(R (R Z5095 u20 20) u84 84),Z509,Z509⟩,⟨Z1447,(R Z5824 u117 117),Z1447,Z1447⟩,⟨Z2596,(R (R Z6846 u28 28) u116 116),Z2596,Z2596⟩,Z3858⟩,⟨⟨Z702,(R Z5218 u117 117),Z702,Z702⟩,⟨(R u1 Z1672 1),Z6080,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2947 57),(R Z6990 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4165 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4498 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1050,(R Z5512 u107 107),Z1050,Z1050⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6350,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3413,Z7569,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z332 71),Z4966,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1224 120),Z5670,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2330,(R Z6618 u47 47),Z2330,Z2330⟩,Z3619⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1499,Z5966,Z1499,Z1499⟩,⟨Z2656,Z6885,Z2656,Z2656⟩,Z3882⟩,⟨⟨Z782,(R Z5277 u107 107),Z782,Z782⟩,⟨Z1740,Z6126,Z1740,Z1740⟩,⟨(R u121 Z2963 121),Z7060,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4216⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4608 u107 107) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1098 u30 30),(R (R Z5555 u107 107) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z6410 u28 28),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3456,(R Z7641 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z368 71),(R Z5017 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5755 u107 107),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2396 u102 102),(R Z6710 u116 116),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3718⟩,⟨⟨Z631,(R (R Z5149 u20 20) u84 84),Z631,Z631⟩,⟨(R u63 Z1569 63),Z6000,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2723,(R Z6907 u28 28),Z2723,Z2723⟩,(R Z4088 u107 107)⟩,⟨⟨(R u1 Z830 1),(R Z5308 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1788,Z6182,Z1788,Z1788⟩,⟨(R u121 Z3046 121),Z7173,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4334 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4400,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5445 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z1845 104),Z6248,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7320,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u38 Z265 38),Z4688,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R u7 Z1141 7),Z5611,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2187,Z6490,Z2187,Z2187⟩,⟨Z3531,(R Z7779 u47 47),Z3531,Z3531⟩⟩,⟨⟨(R u26 Z446 26),(R (R Z5065 u20 20) u84 84),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1387,(R Z5794 u107 107),Z1387,Z1387⟩,⟨(R u121 Z2541 121),Z6809,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3805⟩,⟨⟨Z683,(R (R Z5178 u20 20) u84 84),Z683,Z683⟩,⟨Z1637,Z6052,Z1637,Z1637⟩,⟨(R u63 Z2843 63),(R Z6957 u116 116),(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R (R Z4140 u20 20) u84 84)⟩⟩,⟨⟨⟨Z35,Z4452,Z35,Z35⟩,⟨(R Z966 u84 84),Z5482,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1922 u102 102) u117 117),Z6300,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z3353,(R Z7502 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z314 7),Z4927,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1177,Z5636,Z1177,Z1177⟩,⟨(R u44 Z2263 44),(R (R Z6562 u28 28) u116 116),(R u44 Z2263 44),(R u44 Z2263 44)⟩,Z3579⟩,⟨⟨(R Z518 u12 12),(R (R Z5100 u20 20) u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5839 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6854 u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3864⟩,⟨⟨(R u7 Z710 7),Z5235,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),Z6098,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2951 121),(R Z7007 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4562,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1072 u117 117),Z5516,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2016 71),(R Z6364 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3427,Z7598,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z336 7),Z4979,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5678 u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2339,(R Z6644 u47 47),Z2339,Z2339⟩,Z3645⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R (R Z5122 u20 20) u84 84),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u126 Z1541 126),Z5974,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2660 u116 116),Z6889,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z4050 u20 20) u84 84)⟩,⟨⟨(R u76 Z797 76),(R Z5283 u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1753,Z6142,Z1753,Z1753⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7070,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4224⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4623,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1105,Z5564,Z1105,Z1105⟩,⟨(R u57 Z2089 57),Z6428,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3471,(R (R Z7650 u28 28) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5025 u107 107) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,Z5761,Z1358,Z1358⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6729 u116 116),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3735⟩,⟨⟨(R Z646 u79 79),(R (R (R Z5153 u20 20) u84 84) u117 117),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1584,(R Z6018 u47 47),Z1584,Z1584⟩,⟨(R Z2740 u61 61),Z6921,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z4099⟩,⟨⟨(R u65 Z847 65),Z5423,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1813 u107 107),Z6192,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7224 u47 47),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4344⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4364,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),Z5429,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,Z6208,Z1818,Z1818⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7275 u47 47),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4635 u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1119,(R Z5582 u117 117),Z1119,Z1119⟩,⟨(R u121 Z2119 121),Z6452,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3498,(R Z7716 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z415 65),Z5040,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1369,(R Z5770 u117 117),Z1369,Z1369⟩,⟨(R u104 Z2482 104),Z6757,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3759⟩,⟨⟨Z652,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),Z652,Z652⟩,⟨(R (R Z1604 u79 79) u127 127),Z6028,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u62 Z2777 62),Z6926,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4408 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,Z5465,Z917,Z917⟩,⟨Z1871,Z6260,Z1871,Z1871⟩,⟨Z3322,Z7337,Z3322,Z3322⟩⟩,⟨⟨Z294,(R Z4716 u117 117),Z294,Z294⟩,⟨(R u7 Z1149 7),(R Z5618 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2215 u47 47),Z6512,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3548,(R Z7796 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5071 u20 20) u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1392,(R (R Z5803 u107 107) u117 117),Z1392,Z1392⟩,⟨Z2564,Z6820,Z2564,Z2564⟩,Z3824⟩,⟨⟨Z689,(R (R (R Z5188 u20 20) u84 84) u117 117),Z689,Z689⟩,⟨Z1649,(R Z6064 u28 28),Z1649,Z1649⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6972 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R (R Z4152 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4463,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1027,(R Z5490 u117 117),Z1027,Z1027⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),(R Z6312 u28 28),(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨Z3375,Z7516,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z319 71),Z4952,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1206 u56 56),Z5645,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6576,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3609⟩,⟨⟨(R u76 Z574 76),(R (R Z5107 u20 20) u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1484,(R Z5853 u117 117),Z1484,Z1484⟩,⟨Z2626,Z6863,Z2626,Z2626⟩,Z3875⟩,⟨⟨Z758,Z5252,Z758,Z758⟩,⟨(R u65 Z1704 65),Z6108,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2956 121),(R Z7025 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4583,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,Z5525,Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R Z6390 u47 47),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3445,(R Z7615 u47 47),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z361 71),Z4992,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1274 121),Z5687,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2347,(R Z6664 u47 47),Z2347,Z2347⟩,Z3663⟩,⟨⟨Z606,(R (R Z5130 u20 20) u84 84),Z606,Z606⟩,⟨Z1554,Z5984,Z1554,Z1554⟩,⟨Z2665,Z6894,Z2665,Z2665⟩,Z4067⟩,⟨⟨(R u76 Z803 76),Z5290,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1761 u102 102),(R Z6164 u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z3022 57),Z7076,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4383,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u26 Z881 26),Z5435,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u44 Z1826 44),Z6232,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u126 Z3205 126),Z7295,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4659 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1127 u118 118),Z5591,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2136,Z6462,Z2136,Z2136⟩,⟨Z3505,(R Z7740 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z424 65),(R Z5047 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1374,Z5777,Z1374,Z1374⟩,⟨Z2507,(R Z6777 u116 116),Z2507,Z2507⟩,Z3780⟩,⟨⟨Z663,(R (R Z5167 u20 20) u84 84),Z663,Z663⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6038,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2790 62),Z6937,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4130 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4431,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),Z5471,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u38 Z1879 38),Z6270,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z3326,(R (R Z7360 u28 28) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4909 u20 20) u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1165 71),Z5625,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u44 Z2247 44),(R Z6536 u28 28),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3566,Z7822,Z3566,Z3566⟩⟩,⟨⟨Z484,(R (R Z5092 u20 20) u84 84),Z484,Z484⟩,⟨(R u76 Z1430 76),Z5817,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2581 u58 58),(R Z6839 u28 28),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3835⟩,⟨⟨Z699,Z5214,Z699,Z699⟩,⟨(R Z1658 u128 128),Z6074,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u57 Z2941 57),(R Z6980 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4162 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4484,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,(R Z5499 u117 117),Z1046,Z1046⟩,⟨(R u7 Z1990 7),Z6328,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3386,Z7539,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z326 71),Z4961,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1217 120),Z5666,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2323,Z6600,Z2323,Z2323⟩,Z3615⟩,⟨⟨(R u76 Z580 76),(R (R Z5113 u20 20) u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1496,Z5958,Z1496,Z1496⟩,⟨Z2651,(R (R Z6881 u47 47) u116 116),Z2651,Z2651⟩,Z3879⟩,⟨⟨Z778,Z5270,Z778,Z778⟩,⟨(R u38 Z1724 38),Z6118,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u121 Z2960 121),Z7056,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4199⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4595 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1089,(R Z5547 u117 117),Z1089,Z1089⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6400,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3452,(R (R Z7630 u47 47) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z365 71),Z5000,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1280 121),(R Z5703 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2386 126),(R (R Z6702 u47 47) u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3710⟩,⟨⟨Z620,(R (R (R Z5134 u20 20) u84 84) u117 117),Z620,Z620⟩,⟨(R u63 Z1562 63),Z5994,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2680,Z6900,Z2680,Z2680⟩,Z4084⟩,⟨⟨(R u1 Z817 1),Z5298,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,Z6172,Z1765,Z1765⟩,⟨(R u57 Z3032 57),Z7146,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4392,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,(R Z5439 u117 117),Z897,Z897⟩,⟨(R u44 Z1833 44),Z6242,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u63 Z3229 63),Z7301,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4676,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5608 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2183 u108 108),(R Z6484 u47 47),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3521,(R (R Z7757 u28 28) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5061 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1379,(R Z5790 u107 107),Z1379,Z1379⟩,⟨(R u57 Z2521 57),Z6799,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3800⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5173 u20 20) u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1633,Z6046,Z1633,Z1633⟩,⟨(R u63 Z2839 63),(R Z6949 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R Z4135 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4439,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,(R (R Z5477 u107 107) u117 117),Z958,Z958⟩,⟨(R Z1919 u102 102),Z6292,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3341,Z7462,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4916 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),Z5630,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2254 44),(R Z6548 u28 28),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3572,(R Z7842 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z512,(R (R Z5096 u20 20) u84 84),Z512,Z512⟩,⟨Z1459,Z5826,Z1459,Z1459⟩,⟨(R (R Z2607 u116 116) u118 118),Z6848,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3859⟩,⟨⟨Z703,Z5220,Z703,Z703⟩,⟨(R u65 Z1689 65),(R Z6092 u47 47),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6992 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4167 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4508,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1051,Z5513,Z1051,Z1051⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6352,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3422,(R Z7588 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4971,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u120 Z1228 120),(R Z5673 u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2332,(R Z6620 u47 47),Z2332,Z2332⟩,Z3620⟩,⟨⟨(R u76 Z589 76),(R (R Z5119 u20 20) u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u126 Z1530 126),Z5968,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2657,Z6886,Z2657,Z2657⟩,Z3883⟩,⟨⟨(R Z783 u12 12),(R Z5278 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1741,(R Z6130 u28 28),Z1741,Z1741⟩,⟨(R u121 Z2964 121),Z7061,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4218 u107 107)⟩⟩,⟨⟨⟨Z141,(R Z4614 u107 107),Z141,Z141⟩,⟨(R Z1101 u30 30),(R Z5557 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z6412 u28 28),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3458,(R Z7643 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5019,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5756 u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2429,Z6713,Z2429,Z2429⟩,Z3725⟩,⟨⟨Z632,(R (R Z5150 u20 20) u84 84),Z632,Z632⟩,⟨Z1574,Z6002,Z1574,Z1574⟩,⟨Z2729,Z6918,Z2729,Z2729⟩,Z4091⟩,⟨⟨(R u65 Z840 65),Z5419,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1790,Z6184,Z1790,Z1790⟩,⟨(R u121 Z3048 121),Z7176,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4336 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4404,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z913 u84 84),Z5447,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1848,Z6252,Z1848,Z1848⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z7322 u28 28),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4694 u117 117),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u7 Z1143 7),Z5612,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2188 u108 108),Z6492,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3534,(R Z7780 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z5066 u20 20) u84 84),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1388,(R Z5796 u107 107),Z1388,Z1388⟩,⟨(R u121 Z2542 121),Z6811,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3806⟩,⟨⟨Z684,(R (R (R Z5179 u20 20) u84 84) u117 117),Z684,Z684⟩,⟨Z1638,Z6054,Z1638,Z1638⟩,⟨(R Z2848 u56 56),Z6959,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4141 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4453 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z967 u84 84),Z5483,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1923 u117 117),Z6302,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3355,Z7506,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z315 7),(R Z4928 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1182,Z5638,Z1182,Z1182⟩,⟨(R u44 (R Z2266 u12 12) 44),(R (R Z6564 u28 28) u116 116),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,Z3589⟩,⟨⟨Z519,(R (R Z5102 u20 20) u84 84),Z519,Z519⟩,⟨(R (R Z1471 u30 30) u61 61),Z5841,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2613,Z6855,Z2613,Z2613⟩,Z3866⟩,⟨⟨(R u7 Z713 7),(R Z5243 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),Z6100,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2952 121),Z7010,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4172 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4567,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1073 u117 117),(R Z5517 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2018 71),Z6368,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3428,Z7599,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z337 7),Z4983,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5680,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2342,(R Z6646 u116 116),Z2342,Z2342⟩,Z3647⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R (R (R Z5123 u20 20) u84 84) u117 117),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u126 Z1542 126),Z5976,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2661 u116 116),Z6890,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4051 u20 20) u84 84)⟩,⟨⟨Z798,Z5285,Z798,Z798⟩,⟨Z1754,Z6146,Z1754,Z1754⟩,⟨Z3018,(R Z7072 u28 28),Z3018,Z3018⟩,Z4228⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4624,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1107,Z5572,Z1107,Z1107⟩,⟨(R u57 Z2095 57),(R Z6440 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3472,(R Z7657 u47 47),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z392 1),(R Z5027 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),Z5763,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2452 u79 79) u107 107) u127 127),Z6731,(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R (R Z2452 u79 79) u107 107) u127 127)⟩,Z3738⟩,⟨⟨(R Z647 u79 79),(R (R Z5155 u20 20) u84 84),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1590,(R Z6020 u47 47),Z1590,Z1590⟩,⟨(R Z2741 u61 61),(R Z6922 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z4100⟩,⟨⟨(R u65 Z849 65),Z5424,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1814,(R Z6194 u28 28),Z1814,Z1814⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R Z7254 u28 28) u47 47),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩,Z4347⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4371,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,Z5431,Z859,Z859⟩,⟨(R u44 Z1820 44),Z6212,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64),(R Z7276 u116 116),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z194,(R Z4636 u117 117),Z194,Z194⟩,⟨(R Z1124 u118 118),Z5588,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2126 121),(R Z6454 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3500,(R Z7735 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z418 65),Z5042,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1370,Z5772,Z1370,Z1370⟩,⟨(R u104 Z2489 104),Z6758,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3762⟩,⟨⟨Z653,(R (R (R Z5163 u20 20) u84 84) u107 107),Z653,Z653⟩,⟨(R (R Z1605 u79 79) u127 127),Z6030,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6929 u47 47),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4415,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z932,Z5466,Z932,Z932⟩,⟨(R u38 Z1873 38),Z6262,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z3323,(R Z7340 u47 47),Z3323,Z3323⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4904 u20 20) u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1158 71),(R Z5619 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2243 44),(R Z6524 u47 47),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3550,(R Z7800 u47 47),Z3550,Z3550⟩⟩,⟨⟨Z473,(R (R Z5088 u20 20) u84 84),Z473,Z473⟩,⟨Z1393,(R Z5805 u107 107),Z1393,Z1393⟩,⟨Z2567,Z6822,Z2567,Z2567⟩,Z3825⟩,⟨⟨Z692,Z5210,Z692,Z692⟩,⟨(R Z1654 u128 128),Z6066,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z6973,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩,(R (R (R Z4154 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4464,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1032,Z5494,Z1032,Z1032⟩,⟨(R (R u38 Z1949 38) u46 46),Z6314,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨Z3382,(R Z7520 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z321 71),Z4953,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5648 u117 117),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6580,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3610⟩,⟨⟨(R u76 Z575 76),(R (R Z5108 u20 20) u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1485,Z5855,Z1485,Z1485⟩,⟨Z2631,(R Z6866 u47 47),Z2631,Z2631⟩,Z3876⟩,⟨⟨Z762,(R Z5254 u117 117),Z762,Z762⟩,⟨Z1706,Z6110,Z1706,Z1706⟩,⟨(R u121 Z2957 121),(R Z7035 u47 47),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4184 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4584,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,Z5526,Z1079,Z1079⟩,⟨(R u104 Z2061 104),(R Z6392 u47 47),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3446,(R Z7616 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z362 71),Z4995,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),Z5691,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2377 126),(R Z6666 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3675⟩,⟨⟨Z609,(R (R Z5131 u20 20) u84 84),Z609,Z609⟩,⟨(R u63 Z1557 63),Z5988,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2668,Z6895,Z2668,Z2668⟩,Z4068⟩,⟨⟨(R Z808 u79 79),Z5292,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1762,Z6166,Z1762,Z1762⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7081,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4387 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u26 Z882 26),Z5436,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u44 Z1827 44),Z6234,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u126 Z3206 126),Z7298,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4660 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1128 u118 118),Z5592,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u44 Z2151 44),Z6466,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3506,(R (R Z7751 u28 28) u47 47),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z427 65),(R Z5052 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1375,Z5781,Z1375,Z1375⟩,⟨(R u57 Z2509 57),Z6786,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3786⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5168 u20 20) u84 84) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6040,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6938,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,(R (R Z4131 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4432,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z941 u20 20),(R Z5473 u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1885,Z6272,Z1885,Z1885⟩,⟨Z3328,Z7364,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4911 u20 20) u84 84),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1167 71),Z5626,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 Z2248 44),(R Z6538 u28 28),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3568,(R (R Z7830 u47 47) u116 116),Z3568,Z3568⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5093 u20 20) u84 84) u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u76 Z1439 76),(R Z5819 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2582 u58 58),(R Z6841 u28 28),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3837⟩,⟨⟨Z700,Z5215,Z700,Z700⟩,⟨(R u1 Z1663 1),Z6076,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2945 57),(R Z6982 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4163 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4490,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1047,Z5509,Z1047,Z1047⟩,⟨(R u7 Z1993 7),(R Z6340 u47 47),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3388,(R Z7550 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z328 71),(R Z4962 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1222,Z5667,Z1222,Z1222⟩,⟨Z2325,Z6602,Z2325,Z2325⟩,Z3616⟩,⟨⟨(R u76 Z583 76),(R (R Z5115 u20 20) u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1497,Z5962,Z1497,Z1497⟩,⟨Z2652,(R Z6883 u116 116),Z2652,Z2652⟩,Z3880⟩,⟨⟨(R Z779 u12 12),(R Z5273 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1726,Z6122,Z1726,Z1726⟩,⟨(R u121 Z2961 121),(R Z7058 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4200⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4600 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1092,Z5549,Z1092,Z1092⟩,⟨(R u104 Z2074 104),Z6404,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3454,(R Z7631 u47 47),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z366 71),(R Z5012 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5753 u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2390 126),(R (R Z6704 u47 47) u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3713⟩,⟨⟨Z623,(R (R Z5136 u20 20) u84 84),Z623,Z623⟩,⟨(R u63 Z1563 63),Z5996,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6901,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,(R Z4086 u107 107)⟩,⟨⟨(R u1 Z823 1),(R Z5299 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1773,Z6174,Z1773,Z1773⟩,⟨(R u57 Z3033 57),(R Z7156 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4396,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z909,Z5441,Z909,Z909⟩,⟨Z1834,Z6244,Z1834,Z1834⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z7308,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4679 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),Z5609,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2185 u108 108),(R Z6486 u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3522,(R (R (R Z7766 u28 28) u47 47) u116 116),Z3522,Z3522⟩⟩,⟨⟨Z436,(R (R Z5063 u20 20) u84 84),Z436,Z436⟩,⟨Z1384,(R Z5791 u107 107),Z1384,Z1384⟩,⟨(R u57 Z2522 57),(R Z6804 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3801⟩,⟨⟨Z680,(R (R (R Z5174 u20 20) u84 84) u117 117),Z680,Z680⟩,⟨Z1634,Z6048,Z1634,Z1634⟩,⟨(R u63 Z2840 63),Z6950,(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R (R Z4136 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4443,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z961,(R Z5479 u107 107),Z961,Z961⟩,⟨(R (R Z1920 u102 102) u117 117),Z6294,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z3351,(R Z7472 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1174 71),Z5633,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2256 44),(R (R Z6558 u28 28) u47 47),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3574,(R (R Z7852 u47 47) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5097 u20 20) u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1461,(R Z5828 u117 117),Z1461,Z1461⟩,⟨(R (R Z2608 u116 116) u118 118),Z6849,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3860⟩,⟨⟨Z704,Z5222,Z704,Z704⟩,⟨(R u65 Z1692 65),(R Z6094 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2949 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4554 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1054,Z5514,Z1054,Z1054⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6356,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3424,(R (R Z7594 u28 28) u47 47),Z3424,Z3424⟩⟩,⟨⟨Z334,(R Z4975 u117 117),Z334,Z334⟩,⟨(R Z1229 u84 84),(R Z5674 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2334,(R Z6622 u116 116),Z2334,Z2334⟩,Z3642⟩,⟨⟨(R u76 Z593 76),(R (R Z5120 u20 20) u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u126 Z1535 126),Z5970,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2658,Z6887,Z2658,Z2658⟩,Z3885⟩,⟨⟨(R u76 Z795 76),(R Z5279 u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1746,Z6134,Z1746,Z1746⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7062,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4219 u107 107)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4615 u107 107),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1102 u30 30),Z5561,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2083,Z6416,Z2083,Z2083⟩,⟨Z3469,(R Z7646 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5022 u107 107),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1341,(R (R Z5757 u107 107) u117 117),Z1341,Z1341⟩,⟨(R (R Z2449 u79 79) u107 107),Z6723,(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,Z3732⟩,⟨⟨Z635,(R (R Z5151 u20 20) u84 84),Z635,Z635⟩,⟨Z1580,Z6004,Z1580,Z1580⟩,⟨Z2731,Z6919,Z2731,Z2731⟩,Z4092⟩,⟨⟨(R u65 Z843 65),Z5421,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,Z6186,Z1791,Z1791⟩,⟨(R u121 Z3059 121),(R Z7178 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4405 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5448,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z1851 104),(R Z6254 u28 28),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z3318,Z7323,Z3318,Z3318⟩⟩,⟨⟨Z268,(R Z4696 u117 117),Z268,Z268⟩,⟨(R u7 Z1145 7),(R Z5613 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 Z2191 44),(R Z6496 u28 28),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3545,Z7781,Z3545,Z3545⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z5067 u20 20) u84 84),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1389,(R (R Z5798 u107 107) u117 117),Z1389,Z1389⟩,⟨(R u121 Z2547 121),Z6812,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3808⟩,⟨⟨Z685,(R (R Z5181 u20 20) u84 84),Z685,Z685⟩,⟨Z1640,Z6056,Z1640,Z1640⟩,⟨(R u120 Z2857 120),(R Z6961 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R (R Z4142 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4455 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z968 u84 84),(R Z5484 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u38 Z1930 38),Z6304,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z3357,(R Z7510 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z316 7),Z4931,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1196,(R Z5639 u117 117),Z1196,Z1196⟩,⟨Z2295,(R Z6566 u28 28),Z2295,Z2295⟩,Z3591⟩,⟨⟨(R u76 Z522 76),(R (R Z5103 u20 20) u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5843 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2619,Z6856,Z2619,Z2619⟩,Z3868⟩,⟨⟨(R u7 Z716 7),Z5245,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),Z6102,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2953 121),(R Z7019 u47 47),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R (R Z4175 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4568,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1074 u117 117),Z5519,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2019 71),Z6370,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3430,(R Z7603 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z339 7),Z4985,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5681,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2344,(R Z6648 u116 116),Z2344,Z2344⟩,Z3649⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R (R Z5125 u20 20) u84 84),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R u126 Z1546 126),Z5978,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2662 u116 116),(R Z6891 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z4052 u20 20) u84 84)⟩,⟨⟨Z800,Z5286,Z800,Z800⟩,⟨Z1758,Z6148,Z1758,Z1758⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7073,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4232⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4627,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1108,(R Z5573 u117 117),Z1108,Z1108⟩,⟨(R u57 Z2097 57),(R Z6442 u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3473,(R Z7676 u116 116),Z3473,Z3473⟩⟩,⟨⟨(R u1 Z398 1),Z5031,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),(R Z5764 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2453 u79 79) u107 107) u127 127),Z6733,(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R (R Z2453 u79 79) u107 107) u127 127)⟩,Z3739⟩,⟨⟨(R Z649 u79 79),(R (R (R Z5158 u20 20) u84 84) u107 107),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R Z1600 u79 79),(R Z6022 u116 116),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R Z2743 u61 61),Z6923,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z4104⟩,⟨⟨(R u65 Z851 65),Z5425,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1815 u107 107),(R Z6196 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z3120 u108 108) u128 128),(R (R Z7255 u28 28) u116 116),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩,Z4348⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4375,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,Z5433,Z864,Z864⟩,⟨Z1821,(R Z6224 u47 47),Z1821,Z1821⟩,⟨(R u126 Z3198 126),(R (R Z7290 u47 47) u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4643,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1125 u118 118),(R Z5589 u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2128 121),(R Z6456 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3501,(R (R Z7738 u28 28) u47 47),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z421 65),(R Z5043 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1372,Z5774,Z1372,Z1372⟩,⟨(R u104 Z2495 104),(R Z6762 u116 116),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3763⟩,⟨⟨Z654,(R (R Z5165 u20 20) u84 84),Z654,Z654⟩,⟨Z1606,Z6032,Z1606,Z1606⟩,⟨(R u62 Z2781 62),(R Z6930 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4123 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4416,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,Z5468,Z935,Z935⟩,⟨(R u38 Z1876 38),Z6264,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨Z3324,(R Z7353 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4906 u20 20) u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1161 71),(R (R Z5621 u107 107) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2244 44),Z6532,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3563,(R Z7801 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5089 u20 20) u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u76 Z1426 76),(R Z5809 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2573,(R Z6827 u116 116),Z2573,Z2573⟩,Z3830⟩,⟨⟨Z693,Z5212,Z693,Z693⟩,⟨(R Z1655 u128 128),Z6068,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u57 Z2939 57),Z6976,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4155 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4476,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1038,(R Z5495 u117 117),Z1038,Z1038⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),Z6316,(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨Z3384,Z7532,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z322 71),Z4954,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1210,(R Z5663 u107 107),Z1210,Z1210⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6592 u47 47),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3611⟩,⟨⟨(R u76 Z577 76),(R (R Z5110 u20 20) u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1487,(R Z5858 u117 117),Z1487,Z1487⟩,⟨Z2632,(R Z6867 u116 116),Z2632,Z2632⟩,Z3877⟩,⟨⟨Z772,(R Z5268 u107 107),Z772,Z772⟩,⟨Z1712,Z6112,Z1712,Z1712⟩,⟨(R u121 Z2958 121),Z7037,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4195⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4592 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R Z5528 u117 117),Z1082,Z1082⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z6394 u116 116),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z3447,(R Z7621 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z363 71),Z4996,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),(R Z5694 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2380 126),(R Z6668 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3677⟩,⟨⟨Z615,(R (R Z5132 u20 20) u84 84),Z615,Z615⟩,⟨Z1559,(R Z5990 u28 28),Z1559,Z1559⟩,⟨Z2669,(R Z6898 u47 47),Z2669,Z2669⟩,Z4071⟩,⟨⟨Z811,(R Z5294 u117 117),Z811,Z811⟩,⟨(R Z1763 u102 102),Z6168,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7134 u28 28) u47 47),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4388 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u26 Z884 26),Z5437,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1828,Z6236,Z1828,Z1828⟩,⟨(R u126 Z3209 126),Z7299,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4667,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,(R Z5594 u117 117),Z1129,Z1129⟩,⟨(R (R Z2161 u46 46) u58 58),Z6468,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3517,(R (R Z7752 u28 28) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5058 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1376,(R Z5784 u117 117),Z1376,Z1376⟩,⟨(R u57 Z2512 57),(R Z6791 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3792⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5170 u20 20) u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6042,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2825,Z6939,Z2825,Z2825⟩,(R (R Z4132 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4434 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z942 u20 20),(R Z5474 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1897,(R Z6284 u47 47),Z1897,Z1897⟩,⟨Z3333,(R Z7381 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),Z5627,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 Z2250 44),(R Z6542 u28 28),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3569,(R Z7831 u47 47),Z3569,Z3569⟩⟩,⟨⟨Z493,(R (R Z5094 u20 20) u84 84),Z493,Z493⟩,⟨(R (R Z1442 u84 84) u90 90),Z5821,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2585 u58 58),(R (R Z6845 u28 28) u47 47),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3854⟩,⟨⟨Z701,Z5217,Z701,Z701⟩,⟨(R u1 Z1666 1),Z6078,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2946 57),Z6983,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4164 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4492,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1049,Z5511,Z1049,Z1049⟩,⟨(R u7 Z1996 7),Z6348,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3390,(R Z7554 u47 47),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z329 71),Z4964,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1223 120),(R Z5668 u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2326,Z6608,Z2326,Z2326⟩,Z3618⟩,⟨⟨(R u76 Z584 76),(R (R Z5117 u20 20) u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1498,Z5964,Z1498,Z1498⟩,⟨Z2655,Z6884,Z2655,Z2655⟩,Z3881⟩,⟨⟨(R Z780 u12 12),Z5275,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u38 Z1729 38),Z6124,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u121 Z2962 121),Z7059,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4203⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4607 u107 107) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1095,(R Z5553 u107 107),Z1095,Z1095⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6408,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3455,(R Z7633 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5014,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5754 u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2393 126),(R Z6708 u47 47),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3716⟩,⟨⟨Z625,(R (R (R Z5148 u20 20) u84 84) u107 107),Z625,Z625⟩,⟨(R u63 Z1566 63),Z5998,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2722,Z6905,Z2722,Z2722⟩,(R Z4087 u107 107)⟩,⟨⟨(R u1 Z828 1),Z5301,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1787,Z6176,Z1787,Z1787⟩,⟨(R u57 Z3034 57),(R Z7172 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4399,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5444,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u44 Z1838 44),Z6246,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7309,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z247,Z4687,Z247,Z247⟩,⟨(R u7 Z1139 7),Z5610,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2186 u108 108),(R Z6488 u116 116),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3528,Z7769,Z3528,Z3528⟩⟩,⟨⟨Z440,(R (R (R Z5064 u20 20) u84 84) u107 107),Z440,Z440⟩,⟨Z1386,(R (R Z5792 u107 107) u117 117),Z1386,Z1386⟩,⟨(R u121 Z2535 121),Z6806,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3803⟩,⟨⟨Z682,(R (R Z5176 u20 20) u84 84),Z682,Z682⟩,⟨Z1635,Z6050,Z1635,Z1635⟩,⟨(R u63 Z2842 63),Z6953,(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R (R Z4139 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4447,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z964 u84 84),Z5481,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1921 u102 102) u117 117),Z6298,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z3352,Z7492,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4919 u20 20) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1175 71),(R Z5634 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2259 44),(R (R Z6560 u28 28) u47 47),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3575⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5098 u20 20) u84 84) u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5838,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2611 u118 118),Z6850,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3861⟩,⟨⟨(R u7 Z707 7),Z5233,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),(R Z6096 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2950 121),Z7003,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4170 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4559,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1070,Z5515,Z1070,Z1070⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6362 u28 28),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3425,Z7597,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z335 7),Z4977,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R (R Z5676 u107 107) u117 117),Z1235,Z1235⟩,⟨Z2336,Z6632,Z2336,Z2336⟩,Z3644⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R (R Z5121 u20 20) u84 84),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u126 Z1536 126),Z5972,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2659,Z6888,Z2659,Z2659⟩,Z3886⟩,⟨⟨(R u76 Z796 76),(R (R Z5281 u107 107) u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1752,Z6136,Z1752,Z1752⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7067,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4220 u107 107)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4616 u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1103,(R Z5562 u117 117),Z1103,Z1103⟩,⟨(R u57 Z2086 57),Z6422,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3470,(R (R Z7649 u28 28) u47 47),Z3470,Z3470⟩⟩,⟨⟨Z387,(R Z5023 u107 107),Z387,Z387⟩,⟨Z1352,(R Z5759 u107 107),Z1352,Z1352⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),Z6724,(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,Z3733⟩,⟨⟨Z644,(R (R Z5152 u20 20) u84 84),Z644,Z644⟩,⟨Z1581,Z6008,Z1581,Z1581⟩,⟨Z2735,Z6920,Z2735,Z2735⟩,Z4095⟩,⟨⟨(R u65 Z845 65),(R Z5422 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1797,Z6188,Z1797,Z1797⟩,⟨Z3071,Z7218,Z3071,Z3071⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4406 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z915 u90 90),(R Z5450 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 Z1857 104),(R Z6256 u28 28),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z3319,(R Z7333 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z287,Z4704,Z287,Z287⟩,⟨(R u7 Z1146 7),Z5615,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2193 44),Z6500,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3546,(R Z7785 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5068 u20 20) u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1390,(R Z5800 u107 107),Z1390,Z1390⟩,⟨(R u121 Z2548 121),(R Z6816 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3820⟩,⟨⟨Z686,(R (R (R Z5183 u20 20) u84 84) u117 117),Z686,Z686⟩,⟨Z1643,Z6060,Z1643,Z1643⟩,⟨(R u120 Z2858 120),Z6962,(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R Z4150 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4456 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z969,Z5486,Z969,Z969⟩,⟨(R u38 Z1931 38),Z6308,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3359,(R Z7512 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z317 7),(R Z4933 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1203 u20 20),Z5641,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2313,(R Z6568 u28 28),Z2313,Z2313⟩,Z3594⟩,⟨⟨(R (R Z545 u79 79) u107 107),(R (R Z5105 u20 20) u84 84),(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨Z1475,Z5845,Z1475,Z1475⟩,⟨Z2620,(R Z6860 u47 47),Z2620,Z2620⟩,Z3873⟩,⟨⟨(R u7 Z719 7),Z5248,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),Z6104,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2954 121),(R Z7020 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4176 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨Z87,(R Z4575 u117 117),Z87,Z87⟩,⟨(R Z1075 u117 117),Z5522,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2021 71),Z6374,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3441,Z7604,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z340 7),(R Z4987 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5682,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2345,Z6650,Z2345,Z2345⟩,Z3651⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R (R Z5128 u20 20) u84 84),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R Z1547 u90 90),Z5980,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2663 u116 116),Z6892,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4056⟩,⟨⟨(R u76 Z801 76),Z5287,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1759 u102 102),(R Z6158 u47 47),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z3020 57),Z7074,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4236⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4630,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1113,(R Z5577 u117 117),Z1113,Z1113⟩,⟨(R u121 Z2115 121),Z6446,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3489,(R Z7688 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z402 1),Z5034,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1365 u28 28),Z5766,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2454,Z6741,Z2454,Z2454⟩,Z3741⟩,⟨⟨Z650,(R (R (R Z5159 u20 20) u84 84) u107 107),Z650,Z650⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z6024 u116 116),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R Z2744 u61 61),Z6924,(R Z2744 u61 61),(R Z2744 u61 61)⟩,(R Z4107 u117 117)⟩,⟨⟨(R u65 Z853 65),Z5426,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1816 u107 107),Z6198,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z7262 u47 47),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩,Z4352⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31157 ok31157)
